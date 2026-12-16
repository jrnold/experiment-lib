/-
# Ghost Ads: Footnote 7 and Appendix A

Two exact claims of Johnson, Lewis and Nubbemeyer (2017) that are pure arithmetic.

Footnote 7: doubling the treatment effect leaves the t-statistic of a 30/70 split unchanged
when the treated share `p` solves `2 / √(p (1 - p)) = 1 / √(0.3 · 0.7)`, that is
`4 p (1 - p) = 0.21`; the root below one half is `p = (1 - √0.79)/2 ≈ 5.56%`.

Appendix A: for any outcomes `y₁, …, y_N`, `N · Var(y) = Σ yᵢ² - (Σ yᵢ)²/N ≤ Σ yᵢ²`, and the sum
of squares only involves the nonzero outcomes (which are the ones the advertiser observes).

## Main results

* `footnote7_iff`: the t-statistic equation is equivalent to `4 p (1 - p) = 0.21`.
* `footnote7_root`, `footnote7_root_bounds`: its root below one half, and
  `0.0555 < p < 0.0556`.
* `appendixA_identity`, `appendixA_le`, `appendixA_sum_sq_nonzero`: Appendix A.

## References

* [johnson2017ghost] Johnson, Lewis and Nubbemeyer, "Ghost Ads: Improving the Economics of
  Measuring Online Ad Effectiveness", SSRN 2620078, January 12, 2017, footnote 7 and
  Appendix A.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open Finset Real

namespace ExperimentLib.JohnsonLewisNubbemeyer

/-! ### Footnote 7 -/

/-- **Footnote 7.** For `0 < p < 1`, `δ ≠ 0`, `σ > 0` and `N > 0`, the t-statistic of twice the
effect at treated share `p` equals that of the effect at share `0.3`,
`2δ / (σ / √(N p (1 - p))) = δ / (σ / √(N · 0.3 · 0.7))`, if and only if
`4 p (1 - p) = 0.21`. -/
theorem footnote7_iff {p δ σ N : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ : δ ≠ 0) (hσ : 0 < σ)
    (hN : 0 < N) :
    2 * δ / (σ / √(N * p * (1 - p))) = δ / (σ / √(N * 0.3 * 0.7)) ↔
      4 * p * (1 - p) = 0.21 := by
  have h1p : 0 < 1 - p := by linarith
  have hA : 0 < N * p * (1 - p) := by positivity
  have hB : (0 : ℝ) < N * 0.3 * 0.7 := by positivity
  have sA := Real.sqrt_pos.2 hA
  have sB := Real.sqrt_pos.2 hB
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_eq_div_iff hσ.ne' hσ.ne']
  constructor
  · intro h
    have h2 : 2 * √(N * p * (1 - p)) = √(N * 0.3 * 0.7) := by
      have := mul_right_cancel₀ hσ.ne' h
      have h' : δ * (2 * √(N * p * (1 - p))) = δ * √(N * 0.3 * 0.7) := by linarith
      exact mul_left_cancel₀ hδ h'
    have hsq := congrArg (· ^ 2) h2
    simp only [mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le] at hsq
    have : N * (4 * p * (1 - p)) = N * 0.21 := by linarith
    exact mul_left_cancel₀ hN.ne' this
  · intro h
    have h2 : 2 * √(N * p * (1 - p)) = √(N * 0.3 * 0.7) := by
      rw [show (2 : ℝ) = √4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      congr 1
      linear_combination N * h
    rw [← h2]; ring

/-- The root of `4 p (1 - p) = 0.21` below one half: `p = (1 - √0.79)/2`. -/
theorem footnote7_root : 4 * ((1 - √0.79) / 2) * (1 - (1 - √0.79) / 2) = (0.21 : ℝ) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 0.79 by norm_num)
  linear_combination -h

/-- **Footnote 7, the value.** The root below one half lies in `(0.0555, 0.0556)`, so the paper's
`5.6%` is the correctly rounded value. -/
theorem footnote7_root_bounds : 0.0555 < (1 - √0.79) / 2 ∧ (1 - √0.79) / 2 < (0.0556 : ℝ) := by
  have hlo : (0.8888 : ℝ) < √0.79 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : √0.79 < (0.889 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- The other root, `(1 + √0.79)/2`, is above one half: footnote 7's equation has exactly the
two symmetric solutions `p` and `1 - p`. -/
theorem footnote7_iff_root {p : ℝ} :
    4 * p * (1 - p) = 0.21 ↔ p = (1 - √0.79) / 2 ∨ p = (1 + √0.79) / 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 0.79 by norm_num)
  constructor
  · intro hp
    have : (p - (1 - √0.79) / 2) * (p - (1 + √0.79) / 2) = 0 := by
      linear_combination -hp / 4 - h / 4
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> linear_combination -h

/-! ### Appendix A -/

/-- **Appendix A, the identity.** `N · Var(y) = Σ yᵢ² - (Σ yᵢ)²/N`, where
`Var(y) = (1/N) Σ yᵢ² - ((1/N) Σ yᵢ)²` is the population variance. -/
theorem appendixA_identity {ι : Type*} (s : Finset ι) (y : ι → ℝ) (hs : s.Nonempty) :
    (s.card : ℝ) * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, y i ^ 2 - ((s.card : ℝ)⁻¹ * ∑ i ∈ s, y i) ^ 2) =
      ∑ i ∈ s, y i ^ 2 - (∑ i ∈ s, y i) ^ 2 / s.card := by
  have hN : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  field_simp

/-- **Appendix A, the bound.** `Σ yᵢ² - (Σ yᵢ)²/N ≤ Σ yᵢ²`. -/
theorem appendixA_le {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    ∑ i ∈ s, y i ^ 2 - (∑ i ∈ s, y i) ^ 2 / s.card ≤ ∑ i ∈ s, y i ^ 2 := by
  have : 0 ≤ (∑ i ∈ s, y i) ^ 2 / s.card := by positivity
  linarith

/-- **Appendix A, the nonzero outcomes.** The sum of squares equals the sum over the nonzero
outcomes only. -/
theorem appendixA_sum_sq_nonzero {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    ∑ i ∈ s, y i ^ 2 = ∑ i ∈ s with y i ≠ 0, y i ^ 2 := by
  rw [Finset.sum_filter_of_ne]
  intro i _ h hy
  simp [hy] at h

end ExperimentLib.JohnsonLewisNubbemeyer
