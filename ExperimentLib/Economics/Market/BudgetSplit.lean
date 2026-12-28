module

public import ExperimentLib.Economics.Market.Observed
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# The budget-split design in first-price pacing markets

An A/B test splits every buyer's budget between two markets in shares `π` and `1 − π` and sends
each item to one of them (Liao and Kroer 2023, Section 4; Liao and Kroer 2025, Section 4.4). Each
arm's revenue is then of the order of its share, so the difference of the two arm revenues does
not recover the effect. Dividing each arm by its share does.

The identities are for a proportional market, in which each arm holds every item at an exact share
of its supply. Nothing is random here. The counterexamples hold for arms with any numbers of items:
one buyer values every item at the same `a`, so with `m` items of supply `s/m` each and budget
`s b` every observed FPPE has revenue `s min(a, b)`.

## Main definitions

* `HasObservedRevenue`: an observed market has an FPPE, and all its FPPEs have revenue `R`.

## Main results

* `budgetSplit_estimator_eq`, `budgetSplit_estimator_eq_global`: the rescaled estimator
  `REV₁/π − REV₀/(1 − π)` equals the effect in the proportional market.
* `budgetSplit_printed_estimator_eq`: the unscaled estimator equals
  `π REV(b, v₁) − (1 − π) REV(b, v₀)`.
* `oneBuyer_hasObservedRevenue`: the revenue of the one-buyer market.
* `printedEstimator_ne_effect`: with no treatment effect, the unscaled estimator is
  `(2π − 1)/2`, which is nonzero for `π ≠ 1/2`.
* `printedEstimator_ne_effect_half`: at `π = 1/2` it returns half of a nonzero effect.

## References

* [liao2023statistical] Liao and Kroer, "Statistical Inference and A/B Testing for First-Price
  Pacing Equilibria" (ICML 2023).
-/

open Finset

@[expose] public section

namespace ExperimentLib.Economics

variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J]

variable {b : ι → ℝ}

/-- **Budget split in the proportional market (Liao and Kroer 2023, §4).** Arm 1 gets share [`π ∈
(0, 1)`](hyp:hπ0,hπ1) of every item's supply, so its values are `π v₁`, and share `π` of every
budget; arm 0 gets the rest, with values `(1 − π) v₀` and budgets `(1 − π) b`. Given [an FPPE of
each arm](hyp:h₁,h₀), [each arm's `(β, x)` is an FPPE of the full market `(b, v_w)`, and the
rescaled estimator `REV₁/π − REV₀/(1 − π)` equals `REV(b, v₁) − REV(b, v₀)`](goal).

This is a deterministic identity for a finite market: each arm's supply is an exact proportional
copy of the whole market. The paper prints the estimator without the divisions, and its arms are
random item samples; the sampling error of the arm revenues is not treated here. -/
theorem budgetSplit_estimator_eq {v₁ v₀ : ι → J → ℝ} {β₁ β₀ : ι → ℝ} {x₁ x₀ : ι → J → ℝ}
    {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (h₁ : IsFPPE (fun i j => π * v₁ i j) (fun i => π * b i) β₁ x₁)
    (h₀ : IsFPPE (fun i j => (1 - π) * v₀ i j) (fun i => (1 - π) * b i) β₀ x₀) :
    IsFPPE v₁ b β₁ x₁ ∧ IsFPPE v₀ b β₀ x₀ ∧
      auctionRevenue (fun i j => π * v₁ i j) β₁ / π -
          auctionRevenue (fun i j => (1 - π) * v₀ i j) β₀ / (1 - π) =
        auctionRevenue v₁ β₁ - auctionRevenue v₀ β₀ := by
  have hπ0' : 0 < 1 - π := sub_pos.mpr hπ1
  refine ⟨(isFPPE_scale_iff hπ0).mp h₁, (isFPPE_scale_iff hπ0').mp h₀, ?_⟩
  rw [auctionRevenue_scale hπ0.le, auctionRevenue_scale hπ0'.le,
    mul_div_cancel_left₀ _ hπ0.ne', mul_div_cancel_left₀ _ hπ0'.ne']

/-- **The rescaled estimator recovers the effect (proportional market).** Under the hypotheses of
`budgetSplit_estimator_eq`, with [nonnegative values](hyp:hv₁,hv₀), [positive budgets](hyp:hb)
and [an FPPE of each full market](hyp:g₁,g₀), [each arm runs at the global multipliers and the
rescaled estimator `REV₁/π − REV₀/(1 − π)` equals `REV(b, v₁) − REV(b, v₀)`](goal). -/
theorem budgetSplit_estimator_eq_global {v₁ v₀ : ι → J → ℝ} {β₁ β₀ γ₁ γ₀ : ι → ℝ}
    {x₁ x₀ y₁ y₀ : ι → J → ℝ} {π : ℝ} (hv₁ : ∀ i j, 0 ≤ v₁ i j) (hv₀ : ∀ i j, 0 ≤ v₀ i j)
    (hb : ∀ i, 0 < b i) (hπ0 : 0 < π) (hπ1 : π < 1)
    (h₁ : IsFPPE (fun i j => π * v₁ i j) (fun i => π * b i) β₁ x₁)
    (h₀ : IsFPPE (fun i j => (1 - π) * v₀ i j) (fun i => (1 - π) * b i) β₀ x₀)
    (g₁ : IsFPPE v₁ b γ₁ y₁) (g₀ : IsFPPE v₀ b γ₀ y₀) :
    β₁ = γ₁ ∧ β₀ = γ₀ ∧
      auctionRevenue (fun i j => π * v₁ i j) β₁ / π -
          auctionRevenue (fun i j => (1 - π) * v₀ i j) β₀ / (1 - π) =
        auctionRevenue v₁ γ₁ - auctionRevenue v₀ γ₀ := by
  obtain ⟨f₁, f₀, he⟩ := budgetSplit_estimator_eq hπ0 hπ1 h₁ h₀
  have e₁ := beta_unique hv₁ hb f₁ g₁
  have e₀ := beta_unique hv₀ hb f₀ g₀
  exact ⟨e₁, e₀, by rw [he, e₁, e₀]⟩

/-- **What the printed estimator equals (proportional market).** Under the hypotheses of
`budgetSplit_estimator_eq_global`, [the printed estimator `REV₁ − REV₀` equals
`π REV(b, v₁) − (1 − π) REV(b, v₀)`](goal), not the effect. -/
theorem budgetSplit_printed_estimator_eq {v₁ v₀ : ι → J → ℝ} {β₁ β₀ γ₁ γ₀ : ι → ℝ}
    {x₁ x₀ y₁ y₀ : ι → J → ℝ} {π : ℝ} (hv₁ : ∀ i j, 0 ≤ v₁ i j) (hv₀ : ∀ i j, 0 ≤ v₀ i j)
    (hb : ∀ i, 0 < b i) (hπ0 : 0 < π) (hπ1 : π < 1)
    (h₁ : IsFPPE (fun i j => π * v₁ i j) (fun i => π * b i) β₁ x₁)
    (h₀ : IsFPPE (fun i j => (1 - π) * v₀ i j) (fun i => (1 - π) * b i) β₀ x₀)
    (g₁ : IsFPPE v₁ b γ₁ y₁) (g₀ : IsFPPE v₀ b γ₀ y₀) :
    auctionRevenue (fun i j => π * v₁ i j) β₁ -
        auctionRevenue (fun i j => (1 - π) * v₀ i j) β₀ =
      π * auctionRevenue v₁ γ₁ - (1 - π) * auctionRevenue v₀ γ₀ := by
  obtain ⟨e₁, e₀, -⟩ := budgetSplit_estimator_eq_global hv₁ hv₀ hb hπ0 hπ1 h₁ h₀ g₁ g₀
  rw [auctionRevenue_scale hπ0.le, auctionRevenue_scale (sub_pos.mpr hπ1).le, e₁, e₀]

/-! ### One buyer: the unscaled estimator misses the effect -/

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

/-- **The unscaled estimator is not zero when there is no effect.** One buyer has budget
`1/2` and values every item at `1` in both arms. For [`π ∈ (0, 1)`](hyp:hπ0,hπ1),
[`π ≠ 1/2`](hyp:hπ) and [any numbers of items](hyp:ht₁,ht₀,hm), [the arms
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

/-- **At `π = 1/2` the unscaled estimator halves the effect.** One buyer has budget `1/2` and values
every item at `1` if treated and at `1/4` if not. For [any numbers of items](hyp:ht₁,ht₀,hm),
[the arms have revenue `1/4` and `1/8`, the full markets have revenue `1/2` and `1/4`, and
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

end ExperimentLib.Economics
