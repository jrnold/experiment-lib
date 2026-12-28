/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4): the remark after Theorem `thm:ga_cr_var` when the
model degree grows with the network degree.

The paper says that families of networks with `d = o(log n)` have vanishing variance. Its degree
`β` can be as large as `d`, and the printed bound then contains `Δ^{−2β}` with `Δ ≤ 1/β`, about
`d^{2d}`, which `d = o(log n)` does not control. For evenly spaced stages, `x_t = t δ`, the sum of
the weights is much smaller than the bound of Lemma `lem:bern_interp_bound`, and the claim holds.

* `prod_abs_sub`: `∏_{s ≤ T, s ≠ t} |t − s| = t! (T − t)!`.
* `sum_abs_wt_even_le`: on the nodes `x_t = t δ` with `T δ ≤ 1`,
  `Σ_t |w_t| ≤ 2 (2/δ)^T/T!`, and `sum_abs_wt_even_le_exp`: if also `T δ ≥ c > 0`, then
  `Σ_t |w_t| ≤ 2 (2e/c)^T`.
* `growth_tendsto`: `A^{2d} d²/n → 0` when `d = o(log n)`.
* `variance_tendsto_bernoulli_growing`, `variance_tendsto_crd_growing`: with evenly spaced stages
  that end at a treated fraction at least `c > 0`, `β ≤ T ≤ d`, degrees at most `d`, bounded `Y`
  and `σ²`, and `d = o(log n)`, the variance tends to zero under either design.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.CRDVariance
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

open scoped BigOperators Topology Nat
open Finset Filter MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

/-- [`∏_{s ≤ T, s ≠ t} |t − s| = t! (T − t)!`](goal), written with `T = t + m`. -/
lemma prod_abs_sub (t m : ℕ) :
    ∏ s ∈ (range (t + m + 1)).erase t, |(t : ℝ) - s| = (t ! : ℝ) * (m ! : ℝ) := by
  induction m with
  | zero =>
    have he : (range (t + 0 + 1)).erase t = range t := by
      ext s; simp only [Finset.mem_erase, Finset.mem_range]; omega
    rw [he, ← Finset.prod_range_reflect]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast
    refine Finset.prod_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have : (0 : ℝ) ≤ (s : ℝ) + 1 := by positivity
    rw [show (t : ℝ) - ((t : ℝ) - ((1 : ℕ) : ℝ) - (s : ℝ)) = s + 1 by push_cast; ring,
      abs_of_nonneg this]
  | succ m ih =>
    have he : (range (t + (m + 1) + 1)).erase t
        = insert (t + m + 1) ((range (t + m + 1)).erase t) := by
      ext s; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
    rw [he, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
    have : |(t : ℝ) - ((t + m + 1 : ℕ) : ℝ)| = (m : ℝ) + 1 := by
      rw [abs_sub_comm, abs_of_nonneg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])]
      push_cast; ring
    rw [this]
    push_cast
    ring

/-- On [evenly spaced nodes `x_t = t δ`](hyp:hx) with [`δ > 0` and `T δ ≤ 1`](hyp:hδ,hT), at [a
point of `[0, 1]`](hyp:hy0,hy1), [`|ℓ_t(y)| ≤ δ^{−T}/(t! (T − t)!)`](goal). -/
lemma abs_lag_even_le {x : ℕ → ℝ} {T : ℕ} {δ : ℝ} (hδ : 0 < δ) (hT : T * δ ≤ 1)
    (hx : ∀ t ≤ T, x t = t * δ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {t : ℕ} (ht : t ≤ T) :
    |lag x T t y| ≤ (1 / δ) ^ T / ((t ! : ℝ) * ((T - t)! : ℝ)) := by
  have hcard : #((range (T + 1)).erase t) = T := by
    rw [card_erase_of_mem (by simp; omega), card_range]; rfl
  have hprod := prod_abs_sub t (T - t)
  rw [Nat.add_sub_cancel' ht] at hprod
  unfold lag
  rw [Finset.abs_prod]
  calc ∏ s ∈ (range (T + 1)).erase t, |(y - x s) / (x t - x s)|
      ≤ ∏ s ∈ (range (T + 1)).erase t, 1 / δ * (|(t : ℝ) - s|)⁻¹ := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun s hs => ?_
        have hs' : s ≤ T := by simp at hs; omega
        have hne : s ≠ t := (Finset.mem_erase.mp hs).1
        have hpos : 0 < |(t : ℝ) - s| := by
          rw [abs_pos, sub_ne_zero]; exact_mod_cast hne.symm
        have hxs0 : 0 ≤ x s := by rw [hx s hs']; positivity
        have hxs1 : x s ≤ 1 := by
          rw [hx s hs']
          refine le_trans (mul_le_mul_of_nonneg_right ?_ hδ.le) hT
          exact_mod_cast hs'
        have hnum : |y - x s| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have hden : |x t - x s| = |(t : ℝ) - s| * δ := by
          rw [hx t ht, hx s hs', ← sub_mul, abs_mul, abs_of_pos hδ]
        rw [abs_div, hden]
        calc |y - x s| / (|(t : ℝ) - s| * δ) ≤ 1 / (|(t : ℝ) - s| * δ) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = 1 / δ * (|(t : ℝ) - s|)⁻¹ := by field_simp
    _ = (1 / δ) ^ T / ((t ! : ℝ) * ((T - t)! : ℝ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, Finset.prod_inv_distrib, hprod,
          ← div_eq_mul_inv]

/-- On [evenly spaced nodes](hyp:hx) with [`δ > 0` and `T δ ≤ 1`](hyp:hδ,hT), [`Σ_t |w_t| ≤
2 (2/δ)^T/T!`](goal). -/
theorem sum_abs_wt_even_le {x : ℕ → ℝ} {T : ℕ} {δ : ℝ} (hδ : 0 < δ) (hT : T * δ ≤ 1)
    (hx : ∀ t ≤ T, x t = t * δ) :
    ∑ t ∈ range (T + 1), |wt x T t| ≤ 2 * ((2 / δ) ^ T / (T ! : ℝ)) := by
  have hTf : (0 : ℝ) < (T ! : ℝ) := by exact_mod_cast T.factorial_pos
  have hterm : ∀ t ∈ range (T + 1),
      |wt x T t| ≤ 2 * (1 / δ) ^ T / (T ! : ℝ) * (T.choose t : ℝ) := by
    intro t ht
    have ht' : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have a := abs_lag_even_le hδ hT hx zero_le_one le_rfl ht'
    have b := abs_lag_even_le hδ hT hx le_rfl zero_le_one ht'
    have hc : (T.choose t : ℝ) = (T ! : ℝ) / ((t ! : ℝ) * ((T - t)! : ℝ)) :=
      Nat.cast_choose ℝ ht'
    have h1 : |wt x T t| ≤ |lag x T t 1| + |lag x T t 0| := abs_sub _ _
    have h2 : 2 * (1 / δ) ^ T / (T ! : ℝ) * (T.choose t : ℝ)
        = 2 * ((1 / δ) ^ T / ((t ! : ℝ) * ((T - t)! : ℝ))) := by
      rw [hc]; field_simp
    rw [h2]
    linarith
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  have hs : ∑ t ∈ range (T + 1), (T.choose t : ℝ) = 2 ^ T := by
    exact_mod_cast Nat.sum_range_choose T
  rw [← Finset.mul_sum, hs, div_pow, div_pow, one_pow]
  ring

/-- If moreover [the last node is at least `c > 0`](hyp:hc,hcT), [`Σ_t |w_t| ≤ 2 (2e/c)^T`](goal),
with no factor `T^T`. -/
theorem sum_abs_wt_even_le_exp {x : ℕ → ℝ} {T : ℕ} {δ c : ℝ} (hδ : 0 < δ) (hT : T * δ ≤ 1)
    (hx : ∀ t ≤ T, x t = t * δ) (hc : 0 < c) (hcT : c ≤ T * δ) :
    ∑ t ∈ range (T + 1), |wt x T t| ≤ 2 * (2 * Real.exp 1 / c) ^ T := by
  refine (sum_abs_wt_even_le hδ hT hx).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hTf : (0 : ℝ) < (T ! : ℝ) := by exact_mod_cast T.factorial_pos
  have h1 : (2 / δ) ^ T ≤ (2 / c * T) ^ T := by
    refine pow_le_pow_left₀ (by positivity) ?_ T
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hδ hc]
    linarith
  have h2 : (T : ℝ) ^ T / (T ! : ℝ) ≤ Real.exp 1 ^ T := by
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (T : ℝ) (Nat.cast_nonneg T) T
  calc (2 / δ) ^ T / (T ! : ℝ) ≤ (2 / c * T) ^ T / (T ! : ℝ) :=
        div_le_div_of_nonneg_right h1 hTf.le
    _ = (2 / c) ^ T * ((T : ℝ) ^ T / (T ! : ℝ)) := by rw [mul_pow]; ring
    _ ≤ (2 / c) ^ T * Real.exp 1 ^ T := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 * Real.exp 1 / c) ^ T := by rw [← mul_pow]; congr 1; ring

/-- **The rate.** For [`A > 0`](hyp:hA), if [`n → ∞`](hyp:hn) and [`d = o(log n)`](hyp:hd), then
[`A^{2d} d²/n → 0`](goal). -/
lemma growth_tendsto {n : ℕ → ℝ} {d : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun k => (d k : ℝ) / Real.log (n k)) atTop (𝓝 0)) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun k => A ^ (2 * d k) * (d k : ℝ) ^ 2 / n k) atTop (𝓝 0) := by
  set B : ℝ := 2 * |Real.log A| + 2 with hB
  have hBpos : 0 < B := by positivity
  have hlog : Tendsto (fun k => Real.log (n k)) atTop atTop := Real.tendsto_log_atTop.comp hn
  have hev : ∀ᶠ k in atTop, A ^ (2 * d k) * (d k : ℝ) ^ 2 / n k
      ≤ Real.exp (-(1 / 2) * Real.log (n k)) := by
    filter_upwards [hd.eventually_lt_const (show (0 : ℝ) < 1 / (2 * B) by positivity),
      hlog.eventually_gt_atTop 0, hn.eventually_gt_atTop 0] with k h1 h2 h3
    have hdB : (d k : ℝ) * B ≤ 1 / 2 * Real.log (n k) := by
      rw [div_lt_div_iff₀ h2 (by positivity)] at h1
      linarith
    have e1 : A ^ (2 * d k) ≤ Real.exp ((d k : ℝ) * (2 * |Real.log A|)) := by
      calc A ^ (2 * d k) = Real.exp (Real.log A) ^ (2 * d k) := by rw [Real.exp_log hA]
        _ = Real.exp (((2 * d k : ℕ) : ℝ) * Real.log A) := by rw [← Real.exp_natCast_mul]
        _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          push_cast
          have := mul_le_mul_of_nonneg_left (le_abs_self (Real.log A))
            (by positivity : (0 : ℝ) ≤ 2 * d k)
          linarith
    have e2 : (d k : ℝ) ^ 2 ≤ Real.exp ((d k : ℝ) * 2) := by
      have h : (d k : ℝ) ≤ Real.exp (d k) := by linarith [Real.add_one_le_exp (d k : ℝ)]
      calc (d k : ℝ) ^ 2 ≤ Real.exp (d k) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
        _ = Real.exp ((d k : ℝ) * 2) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    calc A ^ (2 * d k) * (d k : ℝ) ^ 2 / n k
        ≤ Real.exp ((d k : ℝ) * (2 * |Real.log A|)) * Real.exp ((d k : ℝ) * 2) / n k :=
          div_le_div_of_nonneg_right (mul_le_mul e1 e2 (sq_nonneg _) (Real.exp_pos _).le) h3.le
      _ = Real.exp ((d k : ℝ) * B - Real.log (n k)) := by
          rw [Real.exp_sub, Real.exp_log h3, ← Real.exp_add]
          congr 2
          rw [hB]; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hlim : Tendsto (fun k => Real.exp (-(1 / 2) * Real.log (n k))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hlog.const_mul_atTop_of_neg (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ hev
  filter_upwards [hn.eventually_gt_atTop 0] with k hk
  positivity

/-- `Σ w² ≤ (Σ |w|)²`. -/
lemma sum_sq_le_sq_sum_abs (w : ℕ → ℝ) (s : Finset ℕ) :
    ∑ t ∈ s, w t ^ 2 ≤ (∑ t ∈ s, |w t|) ^ 2 := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := s) (f := fun t => |w t|)
    (fun _ _ => abs_nonneg _)
  simpa only [sq_abs] using h

section Sequences

variable {U E : ℕ → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] [∀ k, Nonempty (U k)]
  [∀ k, MeasurableSpace (E k)]

/-- The common step of the two designs: [a noiseless variance bound with constant `B ≤ d²/n` on
disjoint sets](hyp:hvar) and [`Σ|w| ≤ 2 A^d`](hyp:hw) give [a vanishing variance](goal). -/
lemma variance_tendsto_growing {T : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, Fintype (Ω k)]
    [∀ k, MeasurableSpace (Ω k)] [∀ k, MeasurableSingletonClass (Ω k)]
    (D : ∀ k, FiniteDesign (Ω k)) (Z : ∀ k, ℕ → Ω k → U k → Bool)
    (ν : ∀ k, Noise (U k × Fin (T k + 1)) (E k)) {σ2 : ℝ} (hσ : ∀ k, (ν k).σ2 ≤ σ2)
    (M : ∀ k, Model (U k)) (x : ℕ → ℕ → ℝ) {d : ℕ → ℕ} (hd1 : ∀ k, 1 ≤ d k) {Y A : ℝ}
    (hA : 0 < A)
    (hvar : ∀ k, (D k).Var (fun ω => est (M k) (x k) (T k) (fun t => Z k t ω))
      ≤ (∑ t ∈ range (T k + 1), |wt (x k) (T k) t|) ^ 2 * Y ^ 2 *
        (((d k : ℝ) * d k) / Fintype.card (U k) + (d k : ℝ) ^ 2 / Fintype.card (U k)))
    (hw : ∀ k, ∑ t ∈ range (T k + 1), |wt (x k) (T k) t| ≤ 2 * A ^ d k)
    (hn : Tendsto (fun k => (Fintype.card (U k) : ℝ)) atTop atTop)
    (hd : Tendsto (fun k => (d k : ℝ) / Real.log (Fintype.card (U k))) atTop (𝓝 0)) :
    Tendsto (fun k => Var[fun p => estObs (M k) (x k) (T k) (fun t => Z k t p.1)
        (fun l => (ν k).ε l p.2); joint (D k) (ν k)]) atTop (𝓝 0) := by
  have hlim := (growth_tendsto hn hd hA).const_mul (8 * Y ^ 2 + 4 * σ2)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k => variance_nonneg _ _) (fun k => ?_)
  have hpos : (0 : ℝ) < Fintype.card (U k) := by exact_mod_cast Fintype.card_pos
  have hσ0 : 0 ≤ σ2 := (ν k).σ2_nonneg.trans (hσ k)
  have hd1' : (1 : ℝ) ≤ (d k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hd1 k)
  set W := ∑ t ∈ range (T k + 1), |wt (x k) (T k) t| with hWdef
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hW2 : W ^ 2 ≤ 4 * A ^ (2 * d k) := by
    calc W ^ 2 ≤ (2 * A ^ d k) ^ 2 := pow_le_pow_left₀ hW0 (hw k) 2
      _ = 4 * A ^ (2 * d k) := by rw [mul_pow, ← pow_mul, mul_comm (d k) 2]; norm_num
  have hP : 0 ≤ A ^ (2 * d k) := by positivity
  rw [var_estObs (D k) (Z k) (M k) (x k) (T k) (ν k)]
  have h1 : (D k).Var (fun ω => est (M k) (x k) (T k) (fun t => Z k t ω))
      ≤ 8 * Y ^ 2 * (A ^ (2 * d k) * (d k : ℝ) ^ 2 / Fintype.card (U k)) := by
    refine (hvar k).trans ?_
    calc W ^ 2 * Y ^ 2 *
          (((d k : ℝ) * d k) / Fintype.card (U k) + (d k : ℝ) ^ 2 / Fintype.card (U k))
        = W ^ 2 * (2 * Y ^ 2 * (d k : ℝ) ^ 2 / Fintype.card (U k)) := by ring
      _ ≤ 4 * A ^ (2 * d k) * (2 * Y ^ 2 * (d k : ℝ) ^ 2 / Fintype.card (U k)) :=
          mul_le_mul_of_nonneg_right hW2 (by positivity)
      _ = _ := by ring
  have h2 : (ν k).σ2 / (Fintype.card (U k) : ℝ) * ∑ t ∈ range (T k + 1), wt (x k) (T k) t ^ 2
      ≤ 4 * σ2 * (A ^ (2 * d k) * (d k : ℝ) ^ 2 / Fintype.card (U k)) := by
    calc (ν k).σ2 / (Fintype.card (U k) : ℝ) * ∑ t ∈ range (T k + 1), wt (x k) (T k) t ^ 2
        ≤ σ2 / (Fintype.card (U k) : ℝ) * (4 * A ^ (2 * d k)) :=
          mul_le_mul (div_le_div_of_nonneg_right (hσ k) hpos.le)
            ((sum_sq_le_sq_sum_abs _ _).trans hW2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (by positivity)
      _ = 4 * σ2 * (A ^ (2 * d k) / Fintype.card (U k)) * 1 := by ring
      _ ≤ 4 * σ2 * (A ^ (2 * d k) / Fintype.card (U k)) * (d k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hd1' (by positivity)
      _ = _ := by ring
  linarith

/-- `Σ|w| ≤ 2 (2e/c)^d` on evenly spaced nodes with `T ≤ d`. -/
lemma sum_abs_wt_growing_le {x : ℕ → ℝ} {T d : ℕ} {δ c : ℝ} (hT : T * δ ≤ 1)
    (hx : ∀ t ≤ T, x t = t * δ) (hc : 0 < c) (hcT : c ≤ T * δ) (hTd : T ≤ d) :
    1 ≤ T ∧ ∑ t ∈ range (T + 1), |wt x T t| ≤ 2 * (2 * Real.exp 1 / c) ^ d := by
  have hT0 : 1 ≤ T := by
    by_contra h
    have : T = 0 := by omega
    subst this
    simp at hcT
    linarith
  have hδ : 0 < δ := by
    by_contra h
    have : (T : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg T) (not_lt.mp h)
    linarith
  refine ⟨hT0, (sum_abs_wt_even_le_exp hδ hT hx hc hcT).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_ hTd) (by norm_num)
  rw [le_div_iff₀ hc]
  have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  linarith

/-- **`d = o(log n)` with a growing degree, staggered Bernoulli.** Along [populations with
`n → ∞`](hyp:hn), with [evenly spaced probabilities `p_t = t δ_k`](hyp:hp) that [end at least at
`c > 0`](hyp:hc,hcT), [models](hyp:hN) on [networks of in- and out-degree at most
`d k`](hyp:hin,hout), [at most `d k` rollout stages](hyp:hTd), [a common outcome bound
`Y`](hyp:hY) and [noise variances at most `σ²`](hyp:hσ), if [`d = o(log n)`](hyp:hd) then [the
variance of the estimator tends to zero](goal). -/
theorem variance_tendsto_bernoulli_growing {T : ℕ → ℕ}
    (ν : ∀ k, Noise (U k × Fin (T k + 1)) (E k)) {σ2 : ℝ} (hσ : ∀ k, (ν k).σ2 ≤ σ2)
    (P : ∀ k, Schedule (T k)) {δ : ℕ → ℝ} (hp : ∀ k, ∀ t ≤ T k, (P k).p t = t * δ k)
    {c : ℝ} (hc : 0 < c) (hcT : ∀ k, c ≤ (P k).p (T k)) (M : ∀ k, Model (U k)) {d : ℕ → ℕ}
    (hTd : ∀ k, T k ≤ d k) (N : ∀ k, U k → Finset (U k)) (hN : ∀ k, (M k).Supported (N k))
    (hin : ∀ k i, (N k i).card ≤ d k)
    (hout : ∀ k j, (univ.filter fun i => j ∈ N k i).card ≤ d k) {Y : ℝ}
    (hY : ∀ k i, (M k).absSum i ≤ Y)
    (hn : Tendsto (fun k => (Fintype.card (U k) : ℝ)) atTop atTop)
    (hd : Tendsto (fun k => (d k : ℝ) / Real.log (Fintype.card (U k))) atTop (𝓝 0)) :
    Tendsto (fun k => Var[fun p => estObs (M k) (P k).p (T k) (fun t => treat t p.1)
        (fun l => (ν k).ε l p.2); joint ((P k).design (U k)) (ν k)]) atTop (𝓝 0) := by
  have hw := fun k => sum_abs_wt_growing_le (x := (P k).p)
    (by rw [← hp k _ le_rfl]; exact (P k).pT) (hp k) hc (by rw [← hp k _ le_rfl]; exact hcT k)
    (hTd k)
  refine variance_tendsto_growing (fun k => (P k).design (U k)) (fun k t s => treat t s) ν hσ M
    (fun k => (P k).p) (fun k => (hw k).1.trans (hTd k)) (Y := Y)
    (A := 2 * Real.exp 1 / c) (by positivity) (fun k => ?_) (fun k => (hw k).2) hn hd
  refine (var_est_le_deg ((P k).design (U k)) (fun t s => treat t s) (M k) (P k).p (T k) (hN k)
    (fun t ht t' ht' S S' h => (P k).cov_mono_disjoint h ht ht') (hin k) (hout k) (hY k)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- **`d = o(log n)` with a growing degree, staggered complete randomization.** As
`variance_tendsto_bernoulli_growing`, for [evenly spaced counts `k_t = t m_k`](hyp:hκm) whose last
is [at least `c n`](hyp:hc,hcT) and [models of degree at most `d k`](hyp:hβ): if
[`d = o(log n)`](hyp:hd) then [the variance of the estimator tends to zero](goal). -/
theorem variance_tendsto_crd_growing {T : ℕ → ℕ}
    (ν : ∀ k, Noise (U k × Fin (T k + 1)) (E k)) {σ2 : ℝ} (hσ : ∀ k, (ν k).σ2 ≤ σ2)
    (κ : ∀ k, Counts (T k)) (hκ : ∀ k, (κ k).k (T k) ≤ Fintype.card (U k)) {m : ℕ → ℕ}
    (hκm : ∀ k, ∀ t ≤ T k, (κ k).k t = t * m k) {c : ℝ} (hc : 0 < c)
    (hcT : ∀ k, c * Fintype.card (U k) ≤ (κ k).k (T k)) (M : ∀ k, Model (U k)) {d : ℕ → ℕ}
    (hTd : ∀ k, T k ≤ d k) (hβ : ∀ k, (M k).HasDegree (d k)) (N : ∀ k, U k → Finset (U k))
    (hN : ∀ k, (M k).Supported (N k)) (hin : ∀ k i, (N k i).card ≤ d k)
    (hout : ∀ k j, (univ.filter fun i => j ∈ N k i).card ≤ d k) {Y : ℝ}
    (hY : ∀ k i, (M k).absSum i ≤ Y)
    (hn : Tendsto (fun k => (Fintype.card (U k) : ℝ)) atTop atTop)
    (hd : Tendsto (fun k => (d k : ℝ) / Real.log (Fintype.card (U k))) atTop (𝓝 0)) :
    Tendsto (fun k => Var[fun p => estObs (M k)
        (fun t => ((κ k).k t : ℝ) / Fintype.card (U k)) (T k) (fun t => treat t p.1)
        (fun l => (ν k).ε l p.2); joint ((κ k).design (U k) (hκ k)) (ν k)]) atTop (𝓝 0) := by
  have hpos : ∀ k, (0 : ℝ) < Fintype.card (U k) := fun k => by exact_mod_cast Fintype.card_pos
  have hx : ∀ k, ∀ t ≤ T k, ((κ k).k t : ℝ) / Fintype.card (U k)
      = t * ((m k : ℝ) / Fintype.card (U k)) := by
    intro k t ht
    rw [hκm k t ht]; push_cast; ring
  have hw := fun k => sum_abs_wt_growing_le (x := fun t => ((κ k).k t : ℝ) / Fintype.card (U k))
    (by rw [← hx k _ le_rfl, div_le_one (hpos k)]; exact_mod_cast hκ k) (hx k) hc
    (by rw [← hx k _ le_rfl, le_div_iff₀ (hpos k)]; exact hcT k) (hTd k)
  refine variance_tendsto_growing (fun k => (κ k).design (U k) (hκ k)) (fun k t s => treat t s) ν
    hσ M (fun k t => ((κ k).k t : ℝ) / Fintype.card (U k)) (fun k => (hw k).1.trans (hTd k))
    (Y := Y) (A := 2 * Real.exp 1 / c) (by positivity) (fun k => ?_) (fun k => (hw k).2) hn hd
  exact var_est_le_cov_deg ((κ k).design (U k) (hκ k)) (fun t s => treat t s) (M k) _ (T k) (hN k)
    (hβ k) (by positivity)
    (fun t ht t' ht' S S' hSS' hS hS' => (κ k).abs_cov_mono_disjoint_le (hκ k) hSS' hS hS' ht ht')
    (hin k) (hout k) (hY k)

end Sequences

end CortezEichhornYu
