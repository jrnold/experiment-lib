module

public import ExperimentLib.Papers.LiaoKroer.ObservedFPPE
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Liao and Kroer (2023): counterexamples on a one-buyer market

One buyer with budget `b` values every item at the same `a`. With `m` items of supply `s/m` each
and budget `s b`, every observed FPPE has revenue `s min(a, b)`, so revenue is proportional to the
share `s` of the market. The revenue estimator printed in Section 4, `REV(1) − REV(0)`, compares
arms with shares `π` and `1 − π` and so misses the effect, for any numbers of items in the arms.

## Main definitions

* `HasObservedRevenue`: an observed market has an FPPE, and all its FPPEs have revenue `R`.

## Main results

* `oneBuyer_hasObservedRevenue`: the revenue of the one-buyer market.
* `printedEstimator_ne_effect`: with no treatment effect, the printed estimator is
  `(2π − 1)/2`, which is nonzero for `π ≠ 1/2`.
* `printedEstimator_ne_effect_half`: at `π = 1/2` it returns half of a nonzero effect.
* `lemma5_printed_price_fails`: the printed second display of Lemma 5 fails for one item.

## References

* [liao2023statistical] Liao and Kroer, "Statistical Inference and A/B Testing for First-Price
  Pacing Equilibria" (ICML 2023).
-/

open Finset

@[expose] public section

namespace ExperimentLib.LiaoKroer

open ExperimentLib.Economics

/-- [The observed market `(b, v, σ)` has an FPPE, and every one of its FPPEs has revenue
`σ ∑_j p_j = R`](goal). -/
def HasObservedRevenue {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] (b : ι → ℝ)
    (v : ι → J → ℝ) (σ R : ℝ) : Prop :=
  (∃ β p x, IsObservedFPPE b v σ β p x) ∧
    ∀ β p x, IsObservedFPPE b v σ β p x → σ * ∑ j, p j = R

/-- With one buyer who values every item at `a`, [the price is `β a`](goal). -/
theorem oneBuyer_auctionPrice {m : ℕ} (a : ℝ) (β : Unit → ℝ) (j : Fin m) :
    auctionPrice (fun (_ : Unit) (_ : Fin m) => a) β j = β () * a := by
  simp [auctionPrice]

/-- **Revenue of the one-buyer market.** With [value `a > 0`](hyp:ha), [budget `s b`](hyp:hb),
[share `s > 0`](hyp:hs), and [`m > 0`](hyp:hm) items of supply `s/m`, [an FPPE exists and every
FPPE has revenue `s min(a, b)`](goal). -/
theorem oneBuyer_hasObservedRevenue {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) {m : ℕ}
    (hm : 0 < m) :
    HasObservedRevenue (fun _ : Unit => s * b) (fun _ (_ : Fin m) => a) (s / m)
      (s * min a b) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hσ : ∀ c : ℝ, s / m * ∑ _j : Fin m, c = s * c := fun c => by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  constructor
  · have hβa : min 1 (b / a) * a = min a b := by
      rw [min_mul_of_nonneg _ _ ha.le, one_mul, div_mul_cancel₀ _ ha.ne']
    refine ⟨fun _ => min 1 (b / a), fun _ => min a b, fun _ _ => 1, ?_⟩
    exact
      { beta_nonneg := fun _ => le_min zero_le_one (div_pos hb ha).le
        beta_le_one := fun _ => min_le_left _ _
        x_nonneg := fun _ _ => zero_le_one
        x_le_one := fun _ _ => le_refl _
        price_eq := fun j => by rw [oneBuyer_auctionPrice, hβa]
        win_bid := fun _ j _ => by rw [oneBuyer_auctionPrice]
        spend_le := fun _ => by
          simp only [one_mul]
          rw [hσ]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le
        x_sum_le := fun _ => by simp
        beta_eq_one := fun _ hlt => by
          simp only [one_mul] at hlt
          rw [hσ] at hlt
          have h1 : min a b < b := lt_of_mul_lt_mul_left hlt hs.le
          have h2 : a < b := by
            by_contra hba
            rw [min_eq_right (not_lt.mp hba)] at h1
            exact lt_irrefl _ h1
          exact min_eq_left ((one_le_div ha).mpr h2.le)
        x_sum_eq := fun _ _ => by simp }
  · intro β p x h
    have hsb : ∀ _ : Unit, 0 < s * b := fun _ => mul_pos hs hb
    have hβ := h.beta_pos hsb ()
    have hp : ∀ j, p j = β () * a := fun j => by rw [h.price_eq j, oneBuyer_auctionPrice]
    have hx : ∀ j, x () j = 1 := fun j => by
      have := h.x_sum_eq j (by rw [hp]; exact mul_pos hβ ha)
      simpa using this
    have hspend : s / m * ∑ j, x () j * p j = s * (β () * a) := by
      simp only [hx, hp, one_mul]; exact hσ _
    have hle : β () * a ≤ b := by
      have := h.spend_le ()
      rw [hspend] at this
      exact le_of_mul_le_mul_left this hs
    simp only [hp]
    rw [hσ]
    congr 1
    rcases hle.lt_or_eq with hlt | heq
    · have h1 : β () = 1 := h.beta_eq_one () (by
        rw [hspend]; exact mul_lt_mul_of_pos_left hlt hs)
      rw [h1, one_mul] at hlt ⊢
      exact (min_eq_left hlt.le).symm
    · rw [heq]
      refine (min_eq_right ?_).symm
      rw [← heq]
      exact mul_le_of_le_one_left ha.le (h.beta_le_one ())

/-- **The printed Section 4 estimator is not zero when there is no effect.** One buyer has budget
`1/2` and values every item at `1` in both arms. For [`π ∈ (0, 1)`](hyp:hπ0,hπ1),
[`π ≠ 1/2`](hyp:hπ) and [any numbers of items](hyp:ht₁,ht₀,hm), [the printed arms
`(π b, v, π/t₁)` and
`((1 − π) b, v, (1 − π)/t₀)` have revenue `π/2` and `(1 − π)/2`, the full market has revenue `1/2`
under either treatment, and `REV(1) − REV(0) = π/2 − (1 − π)/2` differs from the effect
`1/2 − 1/2`](goal). -/
theorem printedEstimator_ne_effect {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hπ : π ≠ 1 / 2)
    {t₁ t₀ m : ℕ} (ht₁ : 0 < t₁) (ht₀ : 0 < t₀) (hm : 0 < m) :
    HasObservedRevenue (fun _ : Unit => π * (1 / 2)) (fun _ (_ : Fin t₁) => 1) (π / t₁) (π / 2) ∧
      HasObservedRevenue (fun _ : Unit => (1 - π) * (1 / 2)) (fun _ (_ : Fin t₀) => 1)
        ((1 - π) / t₀) ((1 - π) / 2) ∧
      HasObservedRevenue (fun _ : Unit => 1 / 2) (fun _ (_ : Fin m) => 1) (1 / m) (1 / 2) ∧
      π / 2 - (1 - π) / 2 ≠ (1 / 2 - 1 / 2 : ℝ) := by
  have hmin : min (1 : ℝ) (1 / 2) = 1 / 2 := by norm_num
  have key : ∀ {s : ℝ} (_ : 0 < s) {k : ℕ} (_ : 0 < k),
      HasObservedRevenue (fun _ : Unit => s * (1 / 2)) (fun _ (_ : Fin k) => 1) (s / k)
        (s / 2) := fun {s} hs {k} hk => by
    have h := oneBuyer_hasObservedRevenue (a := 1) (b := 1 / 2) one_pos (by norm_num) hs hk
    have e : s * min (1 : ℝ) (1 / 2) = s / 2 := by rw [hmin, mul_one_div]
    rwa [e] at h
  refine ⟨key hπ0 ht₁, key (sub_pos.mpr hπ1) ht₀, ?_, fun h => hπ (by linarith)⟩
  simpa only [one_mul] using key one_pos hm

/-- **At `π = 1/2` the printed estimator halves the effect.** One buyer has budget `1/2` and values
every item at `1` if treated and at `1/4` if not. For [any numbers of items](hyp:ht₁,ht₀,hm),
[the printed arms have revenue `1/4` and `1/8`, the full markets have revenue `1/2` and `1/4`, and
`REV(1) − REV(0) = 1/8` is half of the effect `1/4`](goal). -/
theorem printedEstimator_ne_effect_half {t₁ t₀ m : ℕ} (ht₁ : 0 < t₁) (ht₀ : 0 < t₀)
    (hm : 0 < m) :
    HasObservedRevenue (fun _ : Unit => 1 / 2 * (1 / 2)) (fun _ (_ : Fin t₁) => 1)
        (1 / 2 / t₁) (1 / 4) ∧
      HasObservedRevenue (fun _ : Unit => 1 / 2 * (1 / 2)) (fun _ (_ : Fin t₀) => 1 / 4)
        (1 / 2 / t₀) (1 / 8) ∧
      HasObservedRevenue (fun _ : Unit => 1 / 2) (fun _ (_ : Fin m) => 1) (1 / m) (1 / 2) ∧
      HasObservedRevenue (fun _ : Unit => 1 / 2) (fun _ (_ : Fin m) => 1 / 4) (1 / m) (1 / 4) ∧
      (1 / 4 - 1 / 8 : ℝ) = 1 / 2 * (1 / 2 - 1 / 4) ∧ (1 / 4 - 1 / 8 : ℝ) ≠ 1 / 2 - 1 / 4 := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  have e1 : (1 / 2 : ℝ) * min 1 (1 / 2) = 1 / 4 := by norm_num
  have e2 : (1 / 2 : ℝ) * min (1 / 4) (1 / 2) = 1 / 8 := by norm_num
  have e3 : (1 : ℝ) * min 1 (1 / 2) = 1 / 2 := by norm_num
  have e4 : (1 : ℝ) * min (1 / 4) (1 / 2) = 1 / 4 := by norm_num
  have h1 := oneBuyer_hasObservedRevenue one_pos hh hh ht₁
  have h2 := oneBuyer_hasObservedRevenue hq hh hh ht₀
  have h3 := oneBuyer_hasObservedRevenue one_pos hh one_pos hm
  have h4 := oneBuyer_hasObservedRevenue hq hh one_pos hm
  rw [e1] at h1
  rw [e2] at h2
  rw [e3, one_mul] at h3
  rw [e4, one_mul] at h4
  exact ⟨h1, h2, h3, h4, by norm_num, by norm_num⟩

/-- **The printed second display of Lemma 5 fails.** One buyer with budget `2` values one item of
supply `1` at `1`: [`β = 1`, `p = 1`, `x = 1` is an observed FPPE, but after doubling the value and
halving the supply it is not one at the printed price `1`, while it is at price `2`](goal). -/
theorem lemma5_printed_price_fails :
    IsObservedFPPE (fun _ : Unit => 2) (fun _ (_ : Fin 1) => 1) 1 (fun _ => 1) (fun _ => 1)
        (fun _ _ => 1) ∧
      ¬ IsObservedFPPE (fun _ : Unit => 2) (fun _ (_ : Fin 1) => 2 * 1) (1 / 2 * 1) (fun _ => 1)
        (fun _ => 1) (fun _ _ => 1) ∧
      IsObservedFPPE (fun _ : Unit => 2) (fun _ (_ : Fin 1) => 2 * 1) (1 / 2 * 1) (fun _ => 1)
        (fun _ => 2 * 1) (fun _ _ => 1) := by
  have h : IsObservedFPPE (fun _ : Unit => 2) (fun _ (_ : Fin 1) => 1) 1 (fun _ => 1)
      (fun _ => 1) (fun _ _ => 1) :=
    { beta_nonneg := fun _ => zero_le_one
      beta_le_one := fun _ => le_refl _
      x_nonneg := fun _ _ => zero_le_one
      x_le_one := fun _ _ => le_refl _
      price_eq := fun j => by rw [oneBuyer_auctionPrice, one_mul]
      win_bid := fun _ j _ => by rw [oneBuyer_auctionPrice]
      spend_le := fun _ => by norm_num
      x_sum_le := fun _ => by simp
      beta_eq_one := fun _ _ => rfl
      x_sum_eq := fun _ _ => by simp }
  exact ⟨h, not_isObservedFPPE_scale_value_supply_printed two_pos (by norm_num) h (j := 0)
    one_ne_zero, isObservedFPPE_scale_value_supply two_pos h⟩

end ExperimentLib.LiaoKroer
