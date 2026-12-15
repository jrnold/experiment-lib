/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4), §3: Lagrange interpolation weights and
Lemma `lem:bern_interp_bound`.

* `lag x T t y = ∏_{s ≤ T, s ≠ t} (y − x_s)/(x_t − x_s)` (Definition "Lagrange
  Interpolation"), `lag_eq_eval` (Mathlib's `Lagrange.basis`).
* `wt x T t = ℓ_t(1) − ℓ_t(0)`, the polynomial-interpolation estimator's weight.
* `sum_lag_eval`, `sum_wt_eval`: for [distinct nodes](hyp) and a polynomial `f` of degree at
  most `T`, `Σ_t ℓ_t(y) f(x_t) = f(y)` and `Σ_t w_t f(x_t) = f(1) − f(0)`.
* `abs_wt_le` (Lemma `lem:bern_interp_bound`, with its constant): for nodes in `[0, 1]` with
  consecutive gaps at least `Δ > 0`, `|w_t| ≤ 2 Δ^{−T}`.
* `wt_two_nodes`: with two nodes `(x₀, x₁)`, `w₀ = −1/(x₁ − x₀)` and `w₁ = 1/(x₁ − x₀)`
  (the β = 1 weights in the proof of Corollary `cor:lin_bounds`).
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators
open Finset Polynomial

namespace CortezEichhornYu

/-- The [Lagrange basis value](goal) `ℓ_{t,x}(y) = ∏_{s ≤ T, s ≠ t} (y − x_s)/(x_t − x_s)`
for [nodes `x_0, …, x_T`](hyp:x,T), [an index](hyp:t) and [a point](hyp:y). -/
noncomputable def lag (x : ℕ → ℝ) (T t : ℕ) (y : ℝ) : ℝ :=
  ∏ s ∈ (range (T + 1)).erase t, (y - x s) / (x t - x s)

/-- The [interpolation weight](goal) `w_t = ℓ_{t,x}(1) − ℓ_{t,x}(0)` of [stage `t`](hyp:t)
for [nodes `x_0, …, x_T`](hyp:x,T). -/
noncomputable def wt (x : ℕ → ℝ) (T t : ℕ) : ℝ := lag x T t 1 - lag x T t 0

/-- [Distinct nodes](goal): [the nodes `x_0, …, x_T`](hyp:x,T) are pairwise distinct. -/
def Distinct (x : ℕ → ℝ) (T : ℕ) : Prop := Set.InjOn x (range (T + 1) : Set ℕ)

lemma lag_eq_eval (x : ℕ → ℝ) (T t : ℕ) (y : ℝ) :
    lag x T t y = (Lagrange.basis (range (T + 1)) x t).eval y := by
  unfold lag Lagrange.basis
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  rw [div_eq_inv_mul]

/-- **Lagrange interpolation.** For [distinct nodes](hyp:hx) and [a polynomial of degree at
most `T`](hyp:hf), [`Σ_t ℓ_t(y) f(x_t) = f(y)`](goal). -/
theorem sum_lag_eval {x : ℕ → ℝ} {T : ℕ} (hx : Distinct x T) (f : ℝ[X]) (hf : f.natDegree ≤ T)
    (y : ℝ) : ∑ t ∈ range (T + 1), lag x T t y * f.eval (x t) = f.eval y := by
  have hdeg : f.degree < (#(range (T + 1)) : WithBot ℕ) := by
    rw [card_range]
    refine lt_of_le_of_lt (Polynomial.degree_le_natDegree) ?_
    exact_mod_cast Nat.lt_succ_of_le hf
  conv_rhs => rw [Lagrange.eq_interpolate hx hdeg]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [eval_mul, eval_C, lag_eq_eval, mul_comm]

/-- [`Σ_t w_t f(x_t) = f(1) − f(0)`](goal) for [distinct nodes](hyp:hx) and [a polynomial of
degree at most `T`](hyp:hf). -/
theorem sum_wt_eval {x : ℕ → ℝ} {T : ℕ} (hx : Distinct x T) (f : ℝ[X]) (hf : f.natDegree ≤ T) :
    ∑ t ∈ range (T + 1), wt x T t * f.eval (x t) = f.eval 1 - f.eval 0 := by
  simp only [wt, sub_mul, Finset.sum_sub_distrib, sum_lag_eval hx f hf]

/-- [`Σ_t w_t x_t^k = 1 − 0^k`](goal) for [`k ≤ T`](hyp:hk) and [distinct nodes](hyp:hx). -/
theorem sum_wt_pow {x : ℕ → ℝ} {T : ℕ} (hx : Distinct x T) {k : ℕ} (hk : k ≤ T) :
    ∑ t ∈ range (T + 1), wt x T t * x t ^ k = 1 - (0 : ℝ) ^ k := by
  have h := sum_wt_eval hx (X ^ k) (by simpa using hk)
  simpa using h

/-- The weights sum to zero: [`Σ_t w_t = 0`](goal) for [distinct nodes](hyp:hx). -/
theorem sum_wt {x : ℕ → ℝ} {T : ℕ} (hx : Distinct x T) : ∑ t ∈ range (T + 1), wt x T t = 0 := by
  simpa using sum_wt_pow hx (Nat.zero_le T)

/-- Increasing nodes with gaps at least `Δ` are spread out: `x_t − x_s ≥ (t − s)Δ`. -/
lemma gap_mul {x : ℕ → ℝ} {T : ℕ} {Δ : ℝ} (hgap : ∀ t < T, x t + Δ ≤ x (t + 1)) {s : ℕ} :
    ∀ k, s + k ≤ T → x s + k * Δ ≤ x (s + k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := hgap (s + k) (by omega)
    rw [← add_assoc]
    push_cast
    linarith

/-- [`|x_t − x_s| ≥ Δ`](goal) for [distinct indices `s, t ≤ T`](hyp:hs,ht,hst) when [the
consecutive gaps are at least `Δ ≥ 0`](hyp:hΔ,hgap). -/
lemma abs_sub_ge {x : ℕ → ℝ} {T : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hgap : ∀ t < T, x t + Δ ≤ x (t + 1))
    {s t : ℕ} (hs : s ≤ T) (ht : t ≤ T) (hst : s ≠ t) : Δ ≤ |x t - x s| := by
  rcases lt_or_gt_of_ne hst with h | h
  · have := gap_mul hgap (s := s) (t - s) (by omega)
    rw [Nat.add_sub_cancel' h.le] at this
    have hk : (1 : ℝ) ≤ ((t - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - s)
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  · have := gap_mul hgap (s := t) (s - t) (by omega)
    rw [Nat.add_sub_cancel' h.le] at this
    have hk : (1 : ℝ) ≤ ((s - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s - t)
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    nlinarith

/-- `|ℓ_t(y)| ≤ Δ^{−T}` for [`y` and the nodes in `[0, 1]`](hyp:hy0,hy1,h0,h1) with [gaps at
least `Δ > 0`](hyp:hΔ,hgap). -/
theorem abs_lag_le {x : ℕ → ℝ} {T : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ t < T, x t + Δ ≤ x (t + 1))
    (h0 : ∀ t ≤ T, 0 ≤ x t) (h1 : ∀ t ≤ T, x t ≤ 1) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    {t : ℕ} (ht : t ≤ T) : |lag x T t y| ≤ 1 / Δ ^ T := by
  unfold lag
  rw [Finset.abs_prod]
  have hcard : #((range (T + 1)).erase t) = T := by
    rw [card_erase_of_mem (by simp; omega), card_range]; rfl
  calc ∏ s ∈ (range (T + 1)).erase t, |(y - x s) / (x t - x s)|
      ≤ ∏ _s ∈ (range (T + 1)).erase t, 1 / Δ := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun s hs => ?_
        have hs' : s ≤ T := by simp at hs; omega
        have hne : s ≠ t := (Finset.mem_erase.mp hs).1
        have hd := abs_sub_ge hΔ.le hgap hs' ht hne
        have hnum : |y - x s| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [h0 s hs', h1 s hs']
        rw [abs_div, div_le_div_iff₀ (by linarith) hΔ]
        nlinarith [abs_nonneg (y - x s)]
    _ = 1 / Δ ^ T := by rw [Finset.prod_const, hcard, one_div_pow]

/-- **Lemma `lem:bern_interp_bound`.** For [nodes in `[0, 1]`](hyp:h0,h1) with [consecutive gaps
at least `Δ > 0`](hyp:hΔ,hgap), [`|ℓ_t(1) − ℓ_t(0)| ≤ 2 Δ^{−T}`](goal) for [every
stage `t ≤ T`](hyp:ht). -/
theorem abs_wt_le {x : ℕ → ℝ} {T : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ t < T, x t + Δ ≤ x (t + 1))
    (h0 : ∀ t ≤ T, 0 ≤ x t) (h1 : ∀ t ≤ T, x t ≤ 1) {t : ℕ} (ht : t ≤ T) :
    |wt x T t| ≤ 2 / Δ ^ T := by
  unfold wt
  have a := abs_lag_le hΔ hgap h0 h1 zero_le_one le_rfl ht
  have b := abs_lag_le hΔ hgap h0 h1 le_rfl zero_le_one ht
  calc |lag x T t 1 - lag x T t 0| ≤ |lag x T t 1| + |lag x T t 0| := abs_sub _ _
    _ ≤ 1 / Δ ^ T + 1 / Δ ^ T := add_le_add a b
    _ = 2 / Δ ^ T := by ring

/-- [`Σ_t |w_t| ≤ 2(T + 1) Δ^{−T}`](goal) under [the hypotheses of `abs_wt_le`](hyp). -/
theorem sum_abs_wt_le {x : ℕ → ℝ} {T : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ t < T, x t + Δ ≤ x (t + 1)) (h0 : ∀ t ≤ T, 0 ≤ x t) (h1 : ∀ t ≤ T, x t ≤ 1) :
    ∑ t ∈ range (T + 1), |wt x T t| ≤ 2 * (T + 1) / Δ ^ T := by
  calc ∑ t ∈ range (T + 1), |wt x T t| ≤ ∑ _t ∈ range (T + 1), 2 / Δ ^ T :=
        Finset.sum_le_sum fun t ht =>
          abs_wt_le hΔ hgap h0 h1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    _ = 2 * (T + 1) / Δ ^ T := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **Two nodes (β = 1).** With [nodes `x₀ ≠ x₁`](hyp:h), [`w₀ = −1/(x₁ − x₀)` and
`w₁ = 1/(x₁ − x₀)`](goal). -/
theorem wt_two_nodes {x : ℕ → ℝ} (h : x 0 ≠ x 1) :
    wt x 1 0 = -(1 / (x 1 - x 0)) ∧ wt x 1 1 = 1 / (x 1 - x 0) := by
  have h1 : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have h2 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr h
  have e0 : (range 2).erase 0 = {1} := by decide
  have e1 : (range 2).erase 1 = {0} := by decide
  constructor
  · simp only [wt, lag, e0, Finset.prod_singleton]
    field_simp
    ring
  · simp only [wt, lag, e1, Finset.prod_singleton]
    field_simp
    ring

end CortezEichhornYu
