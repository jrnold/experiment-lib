module

public import PaperLib.Statistics.LinearModel.RobustVariance

/-!
# Least squares under an invertible change of regressors

Replacing the design matrix `X` by `X * S` with `S` invertible changes the coefficients to
`S⁻¹ *ᵥ β̂`, leaves the residuals and the leverages alone, and changes every
heteroskedasticity-consistent covariance matrix to `S⁻¹ * V * S⁻¹ᵀ`.

## Main results

* `multipleOlsEstimate_mul_right`, `multipleOlsResidual_mul_right`, `hcCovMatrix_mul_right`.

## References

* [lin2013]
-/

@[expose] public section

open ProbabilityTheory
open scoped Matrix

namespace ExperimentLib.Statistics.Regression

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
lemma gramMatrix_mul_right [Fintype κ'] (X : Matrix ι κ ℝ) (S : Matrix κ κ' ℝ) :
    gramMatrix (X * S) = Sᵀ * gramMatrix X * S := by
  rw [gramMatrix_def, gramMatrix_def, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

lemma gramMatrix_mul_right_inv (X : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) :
    (gramMatrix (X * S))⁻¹ = S⁻¹ * (gramMatrix X)⁻¹ * S⁻¹ᵀ := by
  rw [gramMatrix_mul_right, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv,
    Matrix.mul_assoc]

/-- The Gram determinant stays invertible under an invertible change of regressors. -/
lemma isUnit_det_gramMatrix_mul_right_iff (X : Matrix ι κ ℝ) {S : Matrix κ κ ℝ}
    (hS : IsUnit S.det) :
    IsUnit (gramMatrix (X * S)).det ↔ IsUnit (gramMatrix X).det := by
  rw [gramMatrix_mul_right, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  simp only [isUnit_iff_ne_zero, ne_eq, mul_eq_zero, not_or] at hS ⊢
  tauto

/-- The coefficients under an invertible change of regressors. -/
theorem multipleOlsEstimate_mul_right (X : Matrix ι κ ℝ) {S : Matrix κ κ ℝ} (hS : IsUnit S.det)
    (y : ι → ℝ) :
    multipleOlsEstimate (X * S) y = S⁻¹ *ᵥ multipleOlsEstimate X y := by
  have h : S⁻¹ᵀ * Sᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hS, Matrix.transpose_one]
  rw [multipleOlsEstimate_def, multipleOlsEstimate_def, gramMatrix_mul_right_inv,
    Matrix.transpose_mul]
  simp only [Matrix.mulVec_mulVec]
  rw [show S⁻¹ * (gramMatrix X)⁻¹ * S⁻¹ᵀ * (Sᵀ * Xᵀ) =
    S⁻¹ * (gramMatrix X)⁻¹ * (S⁻¹ᵀ * Sᵀ) * Xᵀ by simp only [Matrix.mul_assoc], h,
    Matrix.mul_one, Matrix.mul_assoc]

/-- The fitted values do not depend on the parametrization. -/
theorem mulVec_multipleOlsEstimate_mul_right (X : Matrix ι κ ℝ) {S : Matrix κ κ ℝ}
    (hS : IsUnit S.det) (y : ι → ℝ) :
    (X * S) *ᵥ multipleOlsEstimate (X * S) y = X *ᵥ multipleOlsEstimate X y := by
  rw [multipleOlsEstimate_mul_right X hS, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hS, Matrix.mul_one]

/-- The residuals do not depend on the parametrization. -/
theorem multipleOlsResidual_mul_right (X : Matrix ι κ ℝ) {S : Matrix κ κ ℝ} (hS : IsUnit S.det)
    (y : ι → ℝ) : multipleOlsResidual (X * S) y = multipleOlsResidual X y := by
  ext i
  rw [multipleOlsResidual_apply, multipleOlsResidual_apply,
    mulVec_multipleOlsEstimate_mul_right X hS]

/-- The leverages do not depend on the parametrization. -/
theorem olsLeverage_mul_right (X : Matrix ι κ ℝ) {S : Matrix κ κ ℝ} (hS : IsUnit S.det) :
    olsLeverage (X * S) = olsLeverage X := by
  have h : S⁻¹ᵀ * Sᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hS, Matrix.transpose_one]
  have hat : olsHatMatrix (X * S) = olsHatMatrix X := by
    rw [olsHatMatrix_def, olsHatMatrix_def, gramMatrix_mul_right_inv, Matrix.transpose_mul]
    calc X * S * (S⁻¹ * (gramMatrix X)⁻¹ * S⁻¹ᵀ) * (Sᵀ * Xᵀ)
        = X * (S * S⁻¹) * (gramMatrix X)⁻¹ * (S⁻¹ᵀ * Sᵀ) * Xᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv _ hS, h, Matrix.mul_one, Matrix.mul_one]
  ext i
  rw [olsLeverage_apply, olsLeverage_apply, hat]

/-- **The sandwich covariance under an invertible change of regressors**, for every
leverage correction `m` (`m = 0` is Eicker-Huber-White, `m = 1` is HC2). -/
theorem hcCovMatrix_mul_right (m : ℕ) (X : Matrix ι κ ℝ) {S : Matrix κ κ ℝ} (hS : IsUnit S.det)
    (y : ι → ℝ) :
    hcCovMatrix m (X * S) y = S⁻¹ * hcCovMatrix m X y * S⁻¹ᵀ := by
  have h : S⁻¹ᵀ * Sᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hS, Matrix.transpose_one]
  have hmeat : hcMeatMatrix m (X * S) y y = Sᵀ * hcMeatMatrix m X y y * S := by
    ext a b
    simp only [hcMeatMatrix_apply, multipleOlsResidual_mul_right X hS, hcWeight_apply,
      olsLeverage_mul_right X hS, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hcCovMatrix_def, hcCovMatrix_def, hcCrossCovMatrix_def, hcCrossCovMatrix_def, hmeat,
    gramMatrix_mul_right_inv]
  calc S⁻¹ * (gramMatrix X)⁻¹ * S⁻¹ᵀ * (Sᵀ * hcMeatMatrix m X y y * S) *
        (S⁻¹ * (gramMatrix X)⁻¹ * S⁻¹ᵀ)
      = S⁻¹ * (gramMatrix X)⁻¹ * (S⁻¹ᵀ * Sᵀ) * hcMeatMatrix m X y y * (S * S⁻¹) *
          (gramMatrix X)⁻¹ * S⁻¹ᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h, Matrix.mul_nonsing_inv _ hS, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

end ExperimentLib.Statistics.Regression
