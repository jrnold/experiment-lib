/-
Wong, Lewis & Wardrop (arXiv:1910.01305v2), Section 2.1, the Claim: simple OLS on a binary
treatment indicator is the two-sample t-test.

Treatment is `z : ι → Bool` and `xind z i` is the indicator `xᵢ`. The two arms are the two groups
of the compression `grp = z` of `YocoCompression`, so `gcount z true = n_T`, `gcount z false = n_C`
and `gmean z y b` is the arm mean.

* `slopeOLS_eq_diffMeans`: the printed slope `Cov(x, y)/Var(x)` is the difference in means, when
  both arms are nonempty. This is the part the paper proves.
* `olsCoef_twoSample`: `(MᵀM)⁻¹Mᵀy = (ȳ_C, ȳ_T − ȳ_C)` for `M = [1 x]`; `score_diff_twoSample`:
  the difference of the two counterfactual scores is the slope, for any coefficients.
* `rss_twoSample`: the residual sum of squares is the within-arm sum of squares.
* `covHomo_twoSample`, `tStat_twoSample`: the homoskedastic variance of `β̂₁` is
  `s_p²(1/n_T + 1/n_C)` with the pooled variance `s_p² = (SS_T + SS_C)/(n − 2)`, so the OLS
  t-statistic is Student's pooled two-sample t-statistic. The paper asserts this part without
  proof.
* `covEHW_twoSample`: with the heteroskedasticity-robust (HC0) covariance of §3.2 the variance is
  `SS_T/n_T² + SS_C/n_C²`, the unequal-variance (Welch) form with divisors `n_g` instead of
  `n_g − 1`. So which two-sample t-test the regression reproduces depends on the covariance type.
* `hc_changes_covariance`: six units on which the point estimate is `1`, the homoskedastic
  variance of `β̂₁` is `3/8` and the HC0 variance is `1/2`.
-/
module

public import ExperimentLib.Papers.WongLewisWardrop.YocoCompression
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators
open Finset Matrix

namespace ExperimentLib
namespace WongLewisWardrop

noncomputable section

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Sums over the two arms -/

/-- The treatment indicator `xᵢ ∈ {0, 1}`. -/
def xind (z : ι → Bool) (i : ι) : ℝ := if z i then 1 else 0

/-- A total is the sum of the two arm totals. -/
theorem sum_eq_gsum_add (z : ι → Bool) (a : ι → ℝ) :
    ∑ i, a i = gsum z a true + gsum z a false := by
  have h := sum_mul_comp z a (fun _ => 1)
  simpa [Fintype.sum_bool] using h

/-- `∑ xᵢ aᵢ` is the treated total of `a`. -/
theorem sum_xind_mul (z : ι → Bool) (a : ι → ℝ) : ∑ i, xind z i * a i = gsum z a true := by
  calc ∑ i, xind z i * a i
      = ∑ i, a i * (fun b : Bool => if b then (1 : ℝ) else 0) (z i) :=
        Finset.sum_congr rfl fun i _ => by simp only [xind]; ring
    _ = ∑ b, gsum z a b * (fun b : Bool => if b then (1 : ℝ) else 0) b :=
        sum_mul_comp z a (fun b : Bool => if b then (1 : ℝ) else 0)
    _ = gsum z a true := by simp

/-- `n = n_T + n_C`. -/
theorem card_eq_arms (z : ι → Bool) :
    (Fintype.card ι : ℝ) = gcount z true + gcount z false := by
  rw [card_eq_sum_count z, Fintype.sum_bool]

/-- Per-group sums only see the values inside the group. -/
theorem gsum_congr_fibre {γ : Type*} [DecidableEq γ] (grp : ι → γ) {a a' : ι → ℝ} {g : γ}
    (h : ∀ i, grp i = g → a i = a' i) : gsum grp a g = gsum grp a' g :=
  Finset.sum_congr rfl fun i hi => h i (Finset.mem_filter.1 hi).2

/-- The difference in arm means `ȳ_T − ȳ_C`. -/
def diffMeans (z : ι → Bool) (y : ι → ℝ) : ℝ := gmean z y true - gmean z y false

/-! ### The printed slope -/

/-- The simple-OLS slope as the paper writes it:
`(n⁻¹∑xᵢyᵢ − x̄ȳ)/(n⁻¹∑xᵢ² − x̄²)`. -/
def slopeOLS (x y : ι → ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ) * ∑ i, x i * y i
      - (1 / (Fintype.card ι : ℝ) * ∑ i, x i) * (1 / (Fintype.card ι : ℝ) * ∑ i, y i)) /
    (1 / (Fintype.card ι : ℝ) * ∑ i, x i ^ 2 - (1 / (Fintype.card ι : ℝ) * ∑ i, x i) ^ 2)

/-- **§2.1, Claim (point estimate).** With a binary regressor and both arms nonempty, the
simple-OLS slope is the difference in means. -/
theorem slopeOLS_eq_diffMeans (z : ι → Bool) (y : ι → ℝ) (hT : 0 < gcount z true)
    (hC : 0 < gcount z false) : slopeOLS (xind z) y = diffMeans z y := by
  have hxy : ∑ i, xind z i * y i = gsum z y true := sum_xind_mul z y
  have hx : ∑ i, xind z i = gcount z true := by
    have := sum_xind_mul z (fun _ => 1)
    simpa [gcount] using this
  have hx2 : ∑ i, xind z i ^ 2 = gcount z true := by
    rw [← hx]
    exact Finset.sum_congr rfl fun i _ => by unfold xind; split_ifs <;> norm_num
  have hy : ∑ i, y i = gsum z y true + gsum z y false := sum_eq_gsum_add z y
  have hn : (Fintype.card ι : ℝ) = gcount z true + gcount z false := card_eq_arms z
  have hn0 : gcount z true + gcount z false ≠ 0 := by linarith
  unfold slopeOLS diffMeans gmean
  rw [hxy, hx, hx2, hy, hn]
  have hT' := hT.ne'
  have hC' := hC.ne'
  have hden : 1 / (gcount z true + gcount z false) * gcount z true
      - (1 / (gcount z true + gcount z false) * gcount z true) ^ 2
      = gcount z true * gcount z false / (gcount z true + gcount z false) ^ 2 := by
    field_simp
    ring
  rw [hden]
  field_simp
  ring

/-! ### The regression `y = α + xβ₁` in matrix form -/

/-- The model matrix `[1 x]`. -/
def M2 (z : ι → Bool) : Matrix ι (Fin 2) ℝ := Matrix.of fun i => ![1, xind z i]

/-- The two distinct rows of `[1 x]`: `(1, 0)` for control and `(1, 1)` for treatment. -/
def Mt2 : Matrix Bool (Fin 2) ℝ := Matrix.of fun b => ![1, if b then 1 else 0]

/-- The entries of the two-row matrix. -/
theorem Mt2_apply (b : Bool) (k : Fin 2) : Mt2 b k = ![1, if b then 1 else 0] k := rfl

/-- The arms compress `[1 x]` to two records. -/
theorem isCompression_M2 (z : ι → Bool) : IsCompression (M2 z) z Mt2 := fun i => by
  funext k
  fin_cases k <;> simp [M2, Mt2_apply, xind]

/-- For the two-row matrix, `M̃ᵀ diag(d) M̃` has entries `d_T + d_C`, `d_T`, `d_T`, `d_T`. -/
theorem sat_gram (d : Bool → ℝ) :
    Mt2ᵀ * diagonal d * Mt2 = !![d true + d false, d true; d true, d true] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Mt2_apply, Matrix.diagonal_apply]

/-- `MᵀM = [[n, n_T], [n_T, n_T]]`. -/
theorem gram_M2 (z : ι → Bool) :
    (M2 z)ᵀ * M2 z
      = !![gcount z true + gcount z false, gcount z true; gcount z true, gcount z true] := by
  rw [bread_compress (isCompression_M2 z), sat_gram]

/-- `Mᵀy = (∑y, ∑_T y)`. -/
theorem moment_M2 (z : ι → Bool) (y : ι → ℝ) :
    (M2 z)ᵀ *ᵥ y = ![gsum z y true + gsum z y false, gsum z y true] := by
  rw [moment_compress (isCompression_M2 z)]
  funext k
  fin_cases k <;> simp [mulVec, dotProduct, Matrix.transpose_apply, Mt2_apply]

/-- The inverse of `[[a + c, a], [a, a]]` is `(ac)⁻¹ [[a, −a], [−a, a + c]]`. -/
theorem inv_sat (a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    (!![a + c, a; a, a] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
      = !![1 / c, -(1 / c); -(1 / c), 1 / a + 1 / c] := by
  apply Matrix.inv_eq_right_inv
  ext j k
  fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- The fitted coefficients of the two-sample regression: `(ȳ_C, ȳ_T − ȳ_C)`. -/
def coefTwoSample (z : ι → Bool) (y : ι → ℝ) : Fin 2 → ℝ := ![gmean z y false, diffMeans z y]

/-- **§2.1, Claim.** `(MᵀM)⁻¹Mᵀy = (ȳ_C, ȳ_T − ȳ_C)`: the intercept is the control mean and the
slope is the difference in means. -/
theorem olsCoef_twoSample (z : ι → Bool) (y : ι → ℝ) (hT : 0 < gcount z true)
    (hC : 0 < gcount z false) : olsCoef (M2 z) y = coefTwoSample z y := by
  have hT' := hT.ne'
  have hC' := hC.ne'
  unfold olsCoef ProbabilityTheory.multipleOlsEstimate ProbabilityTheory.gramMatrix coefTwoSample
    diffMeans gmean
  rw [gram_M2, inv_sat _ _ hT' hC', moment_M2]
  funext k
  fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

/-- **§2.1, Claim.** The difference of the two counterfactual scores is `β₁`, for any
coefficients. -/
theorem score_diff_twoSample (β : Fin 2 → ℝ) :
    (Mt2 *ᵥ β) true - (Mt2 *ᵥ β) false = β 1 := by
  simp [Mt2_apply, mulVec, dotProduct, Fin.sum_univ_two]

/-- The fitted value of an arm is its mean. -/
theorem fitted_twoSample (z : ι → Bool) (y : ι → ℝ) (b : Bool) :
    (Mt2 *ᵥ coefTwoSample z y) b = gmean z y b := by
  cases b <;> simp [Mt2_apply, mulVec, dotProduct, Fin.sum_univ_two, coefTwoSample, diffMeans]

/-! ### Residuals and the two covariance estimates -/

/-- The within-arm sum of squares `SS_b = ∑_{i∈b} (yᵢ − ȳ_b)²`. -/
def withinSS (z : ι → Bool) (y : ι → ℝ) (b : Bool) : ℝ :=
  gsum z (fun i => (y i - gmean z y b) ^ 2) b

/-- The squared residuals of an arm sum to its within sum of squares. -/
theorem gsum_resid_sq_twoSample (z : ι → Bool) (y : ι → ℝ) (b : Bool) :
    gsum z (fun i => resid (M2 z) y (coefTwoSample z y) i ^ 2) b = withinSS z y b :=
  gsum_congr_fibre z fun i hi => by
    simp only [resid, fitted_comp (isCompression_M2 z), fitted_twoSample, hi]

/-- **§2.1, Claim.** The residual sum of squares is the pooled within-arm sum of squares. -/
theorem rss_twoSample (z : ι → Bool) (y : ι → ℝ) :
    rss (M2 z) y (coefTwoSample z y) = withinSS z y true + withinSS z y false := by
  unfold rss
  rw [sum_eq_gsum_add z, gsum_resid_sq_twoSample, gsum_resid_sq_twoSample]

/-- The pooled variance `s_p² = (SS_T + SS_C)/(n_T + n_C − 2)`. -/
def pooledVar (z : ι → Bool) (y : ι → ℝ) : ℝ :=
  (withinSS z y true + withinSS z y false) / (gcount z true + gcount z false - 2)

/-- **§2.1, Claim (inference).** The homoskedastic OLS variance of `β̂₁` is
`s_p²(1/n_T + 1/n_C)`, the squared standard error of Student's pooled two-sample t-test. -/
theorem covHomo_twoSample (z : ι → Bool) (y : ι → ℝ) (hT : 0 < gcount z true)
    (hC : 0 < gcount z false) :
    covHomo (M2 z) y (coefTwoSample z y) 1 1
      = pooledVar z y * (1 / gcount z true + 1 / gcount z false) := by
  unfold covHomo pooledVar
  rw [rss_twoSample, card_eq_arms z, gram_M2, inv_sat _ _ hT.ne' hC.ne']
  simp

/-- The OLS t-statistic for `H₀ : β₁ = 0` with the homoskedastic covariance. -/
def tStatOLS (z : ι → Bool) (y : ι → ℝ) : ℝ :=
  olsCoef (M2 z) y 1 / Real.sqrt (covHomo (M2 z) y (olsCoef (M2 z) y) 1 1)

/-- Student's pooled two-sample t-statistic. -/
def tStatPooled (z : ι → Bool) (y : ι → ℝ) : ℝ :=
  diffMeans z y / Real.sqrt (pooledVar z y * (1 / gcount z true + 1 / gcount z false))

/-- **§2.1, Claim (inference).** The OLS t-statistic equals the pooled two-sample t-statistic. -/
theorem tStat_twoSample (z : ι → Bool) (y : ι → ℝ) (hT : 0 < gcount z true)
    (hC : 0 < gcount z false) : tStatOLS z y = tStatPooled z y := by
  unfold tStatOLS tStatPooled
  rw [olsCoef_twoSample z y hT hC, covHomo_twoSample z y hT hC]
  simp [coefTwoSample]

/-- The EHW meat of the two-sample regression. -/
theorem meatEHW_twoSample (z : ι → Bool) (y : ι → ℝ) :
    meatEHW (M2 z) y (coefTwoSample z y)
      = !![withinSS z y true + withinSS z y false, withinSS z y true;
           withinSS z y true, withinSS z y true] := by
  have hd : gsum z (fun i => resid (M2 z) y (coefTwoSample z y) i ^ 2) = withinSS z y :=
    funext (gsum_resid_sq_twoSample z y)
  unfold meatEHW
  rw [gram_compress (isCompression_M2 z), hd, sat_gram]

/-- **§3.2 applied to the Claim.** With the heteroskedasticity-robust (HC0) covariance the
variance of `β̂₁` is `SS_T/n_T² + SS_C/n_C²`: the unequal-variance form, with divisors `n_g`
where Welch's test has `n_g − 1`. -/
theorem covEHW_twoSample (z : ι → Bool) (y : ι → ℝ) (hT : 0 < gcount z true)
    (hC : 0 < gcount z false) :
    covEHW (M2 z) y (coefTwoSample z y) 1 1
      = withinSS z y true / gcount z true ^ 2 + withinSS z y false / gcount z false ^ 2 := by
  have hT' := hT.ne'
  have hC' := hC.ne'
  unfold covEHW
  rw [meatEHW_twoSample, gram_M2, inv_sat _ _ hT' hC']
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

/-! ### §3.2: data on which the robust and homoskedastic variances differ -/

/-- Six units, the first two treated. -/
def zSix (i : Fin 6) : Bool := decide (i.val < 2)

/-- Outcomes `0, 2` in the treated arm and `0` for the four controls. -/
def ySix (i : Fin 6) : ℝ := if i = 1 then 2 else 0

/-- **§3.2.** The HC-robust covariance changes `Cov(β̂)` and not the estimate: on `zSix`, `ySix`
the one estimate is `β̂ = (0, 1)`, and at it the homoskedastic variance of `β̂₁` is `3/8` and the
HC0 variance is `1/2`. -/
theorem hc_changes_covariance :
    olsCoef (M2 zSix) ySix = ![0, 1] ∧
      covHomo (M2 zSix) ySix (olsCoef (M2 zSix) ySix) 1 1 = 3 / 8 ∧
      covEHW (M2 zSix) ySix (olsCoef (M2 zSix) ySix) 1 1 = 1 / 2 := by
  have fT : ∀ a : Fin 6 → ℝ, gsum zSix a true = a 0 + a 1 := fun a => by
    rw [gsum, show (Finset.univ.filter fun i => zSix i = true) = {0, 1} by decide,
      Finset.sum_pair (by decide)]
  have fC : ∀ a : Fin 6 → ℝ, gsum zSix a false = a 2 + (a 3 + (a 4 + a 5)) := fun a => by
    rw [gsum, show (Finset.univ.filter fun i => zSix i = false) = {2, 3, 4, 5} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have y0 : ySix 0 = 0 := ite_eq_right (by decide)
  have y1 : ySix 1 = 2 := ite_eq_left rfl
  have y2 : ySix 2 = 0 := ite_eq_right (by decide)
  have y3 : ySix 3 = 0 := ite_eq_right (by decide)
  have y4 : ySix 4 = 0 := ite_eq_right (by decide)
  have y5 : ySix 5 = 0 := ite_eq_right (by decide)
  have hT : gcount zSix true = 2 := by rw [gcount, fT]; norm_num
  have hC : gcount zSix false = 4 := by rw [gcount, fC]; norm_num
  have mT : gmean zSix ySix true = 1 := by rw [gmean, hT, fT, y0, y1]; norm_num
  have mC : gmean zSix ySix false = 0 := by rw [gmean, hC, fC, y2, y3, y4, y5]; norm_num
  have sT : withinSS zSix ySix true = 2 := by rw [withinSS, mT, fT, y0, y1]; norm_num
  have sC : withinSS zSix ySix false = 0 := by
    rw [withinSS, mC, fC, y2, y3, y4, y5]; norm_num
  have pT : 0 < gcount zSix true := by rw [hT]; norm_num
  have pC : 0 < gcount zSix false := by rw [hC]; norm_num
  rw [olsCoef_twoSample zSix ySix pT pC, covHomo_twoSample zSix ySix pT pC,
    covEHW_twoSample zSix ySix pT pC, pooledVar, hT, hC, sT, sC]
  refine ⟨?_, by norm_num, by norm_num⟩
  simp [coefTwoSample, diffMeans, mT, mC]

end

end WongLewisWardrop
end ExperimentLib
