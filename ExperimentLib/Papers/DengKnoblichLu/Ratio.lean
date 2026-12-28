/-
Exact algebra behind the ratio and percent-change metrics of Deng, Knoblich & Lu, "Applying the
Delta Method in Metric Analytics" (arXiv:1803.06336v4), Section 2.

* `ratioW`: the linearized ratio `W = (y − R x)/μx` with `R = μy/μx`; eq. (3)'s right side is
  `W` at the sample means (`linearized_ratio_eq_ratioW`), and a sample mean of `W`s is `W` at
  the sample means (`ratioW_mean`).
* `ratio_sub_eq`: the exact form of the Delta method for a ratio,
  `ȳ/x̄ − μy/μx = (μx/x̄) W(x̄, ȳ)`; `ratio_sub_second_order` is the exact second-order
  expansion behind the bias correction.
* Fieller's interval, eq. (2): `fieller_mem_iff` solves Fieller's quadratic for the ratio
  `ρ = μy/μx`. The printed interval for the percent change `ρ − 1` subtracts `1/(1 − g)` instead
  of `1` (`printed_center_sub`), and the printed `g` carries `n` instead of `1/n`
  (`printed_g_eq`).
* Algorithm 1 and eq. (4) agree (`vestAlg_eq_ratio_variance`); the in-text bias correction
  divides by `(n x̄)²` where Algorithm 1 divides by `n x̄²` (`bias_text_eq`). Both are added
  where they should be subtracted: `pestAlg_bias_example` and `pestText_bias_example` compute the
  bias exactly for two draws of a two-point law.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Finset

namespace ExperimentLib
namespace DengKnoblichLu

/-! ### The linearized ratio -/

/-- The linearized ratio `W(x, y) = (y − R x)/μx` with `R = μy/μx` (the `Wᵢ` of Section 2.2). -/
noncomputable def ratioW (μx μy x y : ℝ) : ℝ := (y - μy / μx * x) / μx

/-- Eq. (3): the first-order term `(ȳ − μy)/μx − μy(x̄ − μx)/μx²` is `W(x̄, ȳ)`. -/
theorem linearized_ratio_eq_ratioW (μx μy x y : ℝ) (hμ : μx ≠ 0) :
    (y - μy) / μx - μy / μx ^ 2 * (x - μx) = ratioW μx μy x y := by
  unfold ratioW
  field_simp
  ring

/-- `W` is affine, so `W` at the sample means is the sample mean of the `Wᵢ`. -/
theorem ratioW_mean (μx μy : ℝ) (s : Finset ℕ) (x y : ℕ → ℝ) :
    ratioW μx μy ((∑ k ∈ s, x k) / s.card) ((∑ k ∈ s, y k) / s.card) =
      (∑ k ∈ s, ratioW μx μy (x k) (y k)) / s.card := by
  unfold ratioW
  have h : ∑ k ∈ s, (y k - μy / μx * x k) / μx =
      ((∑ k ∈ s, y k) - μy / μx * ∑ k ∈ s, x k) / μx := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h]
  ring

/-- The exact Delta method for a ratio: `ȳ/x̄ − μy/μx = (μx/x̄) W(x̄, ȳ)` whenever `x̄ ≠ 0`. -/
theorem ratio_sub_eq (μx μy x y : ℝ) (hμ : μx ≠ 0) (hx : x ≠ 0) :
    y / x - μy / μx = μx / x * ratioW μx μy x y := by
  unfold ratioW
  field_simp

/-- The exact second-order expansion:
`ȳ/x̄ − R = W − W (x̄ − μx)/μx + W (x̄ − μx)²/(μx x̄)` with `W = W(x̄, ȳ)`. The middle term has
mean `(R σx² − σxy)/(n μx²)` (`E_second_order_term`), Algorithm 1's bias correction. -/
theorem ratio_sub_second_order (μx μy x y : ℝ) (hμ : μx ≠ 0) (hx : x ≠ 0) :
    y / x - μy / μx = ratioW μx μy x y - ratioW μx μy x y * (x - μx) / μx
      + ratioW μx μy x y * (x - μx) ^ 2 / (μx * x) := by
  unfold ratioW
  field_simp
  ring

/-- The percent change `(ȳ − x̄)/x̄` is the ratio minus one. -/
theorem pct_change_eq (x y : ℝ) (hx : x ≠ 0) : (y - x) / x = y / x - 1 := by
  field_simp

/-- The percent-change error equals the ratio error. -/
theorem pct_change_sub (μx μy x y : ℝ) (hμ : μx ≠ 0) (hx : x ≠ 0) :
    (y - x) / x - (μy - μx) / μx = y / x - μy / μx := by
  rw [pct_change_eq x y hx, pct_change_eq μx μy hμ]
  ring

/-! ### Algorithm 1 -/

/-- Algorithm 1's `vest = s_y²/x̄² − 2 ȳ s_xy/x̄³ + ȳ² s_x²/x̄⁴` is eq. (4)'s
`(s_y² − 2 (ȳ/x̄) s_xy + (ȳ/x̄)² s_x²)/x̄²`. -/
theorem vestAlg_eq_ratio_variance (x y sx2 sxy sy2 : ℝ) (hx : x ≠ 0) :
    sy2 / x ^ 2 - 2 * (y / x ^ 3) * sxy + y ^ 2 / x ^ 4 * sx2 =
      (sy2 - 2 * (y / x) * sxy + (y / x) ^ 2 * sx2) / x ^ 2 := by
  field_simp

/-- Algorithm 1's bias correction `ȳ s_x²/(n x̄³) − s_xy/(n x̄²)`. -/
noncomputable def biasAlg (n x y sx2 sxy : ℝ) : ℝ := y / x ^ 3 * sx2 / n - 1 / x ^ 2 * sxy / n

/-- The bias correction printed in Section 2.2, `(ȳ s_x²/x̄ − s_xy)/(n x̄)²`. -/
noncomputable def biasText (n x y sx2 sxy : ℝ) : ℝ := (y * sx2 / x - sxy) / (n * x) ^ 2

/-- The text's bias correction is Algorithm 1's divided by `n` (a typo for `n x̄²`). -/
theorem bias_text_eq (n x y sx2 sxy : ℝ) (hn : n ≠ 0) (hx : x ≠ 0) :
    biasText n x y sx2 sxy = biasAlg n x y sx2 sxy / n := by
  unfold biasText biasAlg
  field_simp

/-- With `n = 2`, `x̄ = ȳ = s_x² = 1` and `s_xy = 0` the two corrections differ (`1/4 ≠ 1/2`). -/
theorem bias_text_ne_alg : biasText 2 1 1 1 0 ≠ biasAlg 2 1 1 1 0 := by
  unfold biasText biasAlg
  norm_num

/-! ### The sign of the bias correction -/

/-- The sample covariance with divisor `n − 1`. -/
noncomputable def sampleCov {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (∑ i, (x i - (∑ j, x j) / n) * (y i - (∑ j, y j) / n)) / (n - 1)

/-- The estimate `ȳ/x̄ − 1 + s · bias` of the percent change, where `bias` is a bias correction
evaluated at the sample means, `s_x²` and `s_xy`. `s = 1` with `biasAlg` is Algorithm 1's `pest`,
`s = 0` is eq. (4)'s point estimate, and `s = −1` subtracts the correction. -/
noncomputable def pestWith (bias : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (s : ℝ) {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (∑ i, y i) / n / ((∑ i, x i) / n) - 1 +
    s * bias n ((∑ i, x i) / n) ((∑ i, y i) / n) (sampleCov x x) (sampleCov x y)

/-- The bias `E(estimate) − Δ%` of an estimate `f` from `n = 2` independent pairs with `X` uniform
on `{1, 2}` and `Y = 1`, so that `Δ% = (1 − 3/2)/(3/2)`. -/
noncomputable def twoPointBias (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) : ℝ :=
  (∑ a : Fin 2, ∑ b : Fin 2, f ![![1, 2] a, ![1, 2] b] ![1, 1]) / 4 - (1 - 3 / 2) / (3 / 2)

/-- **Algorithm 1 increases the bias it means to correct.** In the two-point example eq. (4)'s
estimate has bias `1/24`, Algorithm 1's `pest = ȳ/x̄ − 1 + bc` has bias `17/216`, and `bc`
subtracted leaves `1/216`. -/
theorem pestAlg_bias_example :
    twoPointBias (pestWith biasAlg 0) = 1 / 24 ∧
      twoPointBias (pestWith biasAlg 1) = 17 / 216 ∧
      twoPointBias (pestWith biasAlg (-1)) = 1 / 216 := by
  simp only [twoPointBias, pestWith, biasAlg, sampleCov, Fin.sum_univ_two]
  norm_num

/-- **The correction in the text of Section 2.2 also has the wrong sign**: added as printed it
raises the bias of the two-point example from `1/24` to `13/216`. -/
theorem pestText_bias_example :
    twoPointBias (pestWith biasText 0) = 1 / 24 ∧
      twoPointBias (pestWith biasText 1) = 13 / 216 := by
  simp only [twoPointBias, pestWith, biasText, sampleCov, Fin.sum_univ_two]
  norm_num

/-! ### Fieller's interval, eq. (2) -/

section Fieller

variable (x y v11 v12 v22 t : ℝ)

/-- Fieller's quadratic: `ρ` lies in Fieller's set iff
`(ȳ − ρ x̄)² − t² (v₂₂ − 2ρ v₁₂ + ρ² v₁₁) ≤ 0`, where `v₁₁ = V̂ar x̄`, `v₁₂ = Ĉov(x̄, ȳ)`,
`v₂₂ = V̂ar ȳ`. -/
def fiellerQuad (ρ : ℝ) : ℝ := (y - ρ * x) ^ 2 - t ^ 2 * (v22 - 2 * ρ * v12 + ρ ^ 2 * v11)

/-- Fieller's `g = t² v₁₁/x̄²` (with `v₁₁ = s_x²/n`). -/
noncomputable def fiellerG : ℝ := t ^ 2 * v11 / x ^ 2

/-- The radicand of eq. (2), `v₂₂ − 2R v₁₂ + R² v₁₁ − g (v₂₂ − v₁₂²/v₁₁)` with `R = ȳ/x̄`. -/
noncomputable def fiellerQ : ℝ :=
  v22 - 2 * (y / x) * v12 + (y / x) ^ 2 * v11 - fiellerG x v11 t * (v22 - v12 ^ 2 / v11)

/-- The centre of Fieller's interval for the ratio, `(R − g v₁₂/v₁₁)/(1 − g)`. -/
noncomputable def fiellerCenter : ℝ :=
  (y / x - fiellerG x v11 t * v12 / v11) / (1 - fiellerG x v11 t)

/-- The half-width of Fieller's interval for the ratio, `(t/|x̄|) √Q/(1 − g)`. -/
noncomputable def fiellerHalf : ℝ :=
  t / |x| * Real.sqrt (fiellerQ x y v11 v12 v22 t) / (1 - fiellerG x v11 t)

/-- Completing the square: `fiellerQuad ρ = x̄² (1 − g) ((ρ − c)² − t² Q/(x̄² (1 − g)²))`. -/
theorem fiellerQuad_eq (ρ : ℝ) (hx : x ≠ 0) (hv : v11 ≠ 0) (hg : fiellerG x v11 t ≠ 1) :
    fiellerQuad x y v11 v12 v22 t ρ = x ^ 2 * (1 - fiellerG x v11 t) *
      ((ρ - fiellerCenter x y v11 v12 t) ^ 2 -
        t ^ 2 * fiellerQ x y v11 v12 v22 t / (x ^ 2 * (1 - fiellerG x v11 t) ^ 2)) := by
  have h1 : 1 - fiellerG x v11 t ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  unfold fiellerQuad fiellerCenter fiellerQ
  generalize hG : fiellerG x v11 t = G at h1 ⊢
  have hG' : t ^ 2 * v11 = G * x ^ 2 := by
    rw [← hG]; unfold fiellerG; field_simp
  field_simp
  linear_combination (G * ρ ^ 2 * v11 ^ 2 * x ^ 2 - 2 * G * ρ * v11 * v12 * x ^ 2
    + G * v12 ^ 2 * x ^ 2 - ρ ^ 2 * v11 ^ 2 * x ^ 2 + 2 * ρ * v11 * v12 * x ^ 2
    + v11 ^ 2 * y ^ 2 - 2 * v11 * v12 * x * y) * hG'

/-- `Q = (1 − g)(v₂₂ − v₁₂²/v₁₁) + (v₁₂ − R v₁₁)²/v₁₁`, so `Q ≥ 0` for a positive semidefinite
covariance estimate and `g ≤ 1`. -/
theorem fiellerQ_nonneg (hx : x ≠ 0) (hv : 0 < v11) (hg : fiellerG x v11 t ≤ 1)
    (hpsd : v12 ^ 2 ≤ v11 * v22) : 0 ≤ fiellerQ x y v11 v12 v22 t := by
  have key : fiellerQ x y v11 v12 v22 t =
      (1 - fiellerG x v11 t) * (v22 - v12 ^ 2 / v11) + (v12 - y / x * v11) ^ 2 / v11 := by
    unfold fiellerQ
    field_simp
    ring
  rw [key]
  have h2 : 0 ≤ v22 - v12 ^ 2 / v11 := by
    rw [sub_nonneg, div_le_iff₀ hv]; linarith
  have h3 : 0 ≤ 1 - fiellerG x v11 t := by linarith
  positivity

/-- **Fieller's interval for the ratio** (eq. (2) without the `− 1`): when `g < 1`,
`ρ` is in Fieller's set iff `|ρ − c| ≤ (t/|x̄|) √Q/(1 − g)`. -/
theorem fieller_mem_iff (ρ : ℝ) (hx : x ≠ 0) (hv : 0 < v11) (ht : 0 ≤ t)
    (hg : fiellerG x v11 t < 1) (hpsd : v12 ^ 2 ≤ v11 * v22) :
    fiellerQuad x y v11 v12 v22 t ρ ≤ 0 ↔
      |ρ - fiellerCenter x y v11 v12 t| ≤ fiellerHalf x y v11 v12 v22 t := by
  have hQ := fiellerQ_nonneg x y v11 v12 v22 t hx hv hg.le hpsd
  have h1 : 0 < 1 - fiellerG x v11 t := by linarith
  have hx2 : 0 < x ^ 2 := by positivity
  rw [fiellerQuad_eq x y v11 v12 v22 t ρ hx hv.ne' hg.ne]
  have hhalf : 0 ≤ fiellerHalf x y v11 v12 v22 t := by unfold fiellerHalf; positivity
  have hsq : fiellerHalf x y v11 v12 v22 t ^ 2 =
      t ^ 2 * fiellerQ x y v11 v12 v22 t / (x ^ 2 * (1 - fiellerG x v11 t) ^ 2) := by
    unfold fiellerHalf
    rw [div_pow, mul_pow, Real.sq_sqrt hQ, div_pow, sq_abs]
    field_simp
  have hpos : 0 < x ^ 2 * (1 - fiellerG x v11 t) := by positivity
  rw [← hsq]
  constructor
  · intro h
    have hA : (ρ - fiellerCenter x y v11 v12 t) ^ 2 - fiellerHalf x y v11 v12 v22 t ^ 2 ≤ 0 := by
      by_contra hc
      have := mul_pos hpos (lt_of_not_ge hc)
      linarith
    rw [sub_nonpos, sq_le_sq, abs_of_nonneg hhalf] at hA
    exact hA
  · intro h
    have hA : (ρ - fiellerCenter x y v11 v12 t) ^ 2 - fiellerHalf x y v11 v12 v22 t ^ 2 ≤ 0 := by
      rw [sub_nonpos, sq_le_sq, abs_of_nonneg hhalf]
      exact h
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le hA

/-- The centre of the interval printed in eq. (2) for the percent change,
`(R − 1 − g v₁₂/v₁₁)/(1 − g)`. -/
noncomputable def printedCenter : ℝ :=
  (y / x - 1 - fiellerG x v11 t * v12 / v11) / (1 - fiellerG x v11 t)

/-- Eq. (2) as printed is Fieller's ratio interval shifted by `1/(1 − g)`, not by `1`: its centre
is `(c − 1) − g/(1 − g)`. -/
theorem printed_center_sub (hg : fiellerG x v11 t ≠ 1) :
    printedCenter x y v11 v12 t =
      (fiellerCenter x y v11 v12 t - 1) - fiellerG x v11 t / (1 - fiellerG x v11 t) := by
  have h1 : 1 - fiellerG x v11 t ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  unfold printedCenter fiellerCenter
  field_simp
  ring

/-- So the centre printed for `ρ − 1` is wrong whenever `g` is neither `0` nor `1`. -/
theorem printed_center_ne (hg : fiellerG x v11 t ≠ 1) (hg0 : fiellerG x v11 t ≠ 0) :
    printedCenter x y v11 v12 t ≠ fiellerCenter x y v11 v12 t - 1 := by
  rw [printed_center_sub x y v11 v12 t hg]
  have h1 : 1 - fiellerG x v11 t ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  intro h
  have : fiellerG x v11 t / (1 - fiellerG x v11 t) = 0 := by linarith
  rcases div_eq_zero_iff.mp this with h' | h'
  · exact hg0 h'
  · exact h1 h'

end Fieller

/-- The printed `g = n s_x² t²/x̄²` is `n²` times Fieller's `g = t² (s_x²/n)/x̄²`. -/
theorem printed_g_eq (n x sx2 t : ℝ) (hn : n ≠ 0) :
    n * sx2 * t ^ 2 / x ^ 2 = n ^ 2 * fiellerG x (sx2 / n) t := by
  unfold fiellerG
  field_simp

end DengKnoblichLu
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.DengKnoblichLu

@[deprecated (since := "2026-12-13")] alias eq3_rhs_eq_ratioW := linearized_ratio_eq_ratioW
@[deprecated (since := "2026-12-13")] alias alg1_vest_eq := vestAlg_eq_ratio_variance

end ExperimentLib.DengKnoblichLu
