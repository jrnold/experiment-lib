module

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Probability.Moments.Covariance

/-!
# Covariance of the OLS estimator under a general error covariance

For a fixed design `X` and a response `Y = X β + u` whose errors have covariance matrix `Σ`, the
ordinary least squares estimator `β̂ = (XᵀX)⁻¹ Xᵀ Y` has covariance matrix

`Cov(β̂) = A Σ Aᵀ`, where `A = (XᵀX)⁻¹ Xᵀ`,

and, when `XᵀX` is invertible, `A Aᵀ = (XᵀX)⁻¹`. With `Σ = σ² I` this is the classical
`σ² (XᵀX)⁻¹`; for other `Σ` it is the sandwich `(XᵀX)⁻¹ XᵀΣX (XᵀX)⁻¹`.

## Main results

* `cov_multipleOlsEstimate`: `Cov(β̂_j, β̂_k) = (A Σ Aᵀ)_{jk}`.
* `olsMap_mul_transpose`: `A Aᵀ = (XᵀX)⁻¹` when `XᵀX` is invertible.

## Implementation notes

PaperLib's `cov_glsEstimator` (`Statistics/LinearModel/GeneralizedLeastSquares.lean`) proves the
covariance of the GLS estimator when the weighting matrix equals the error covariance; the proof
here follows it, with OLS weights and an arbitrary `Σ`.

## References

* [freedman1981]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace ExperimentLib.Statistics.Regression

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]

/-- The linear map `A = (XᵀX)⁻¹ Xᵀ` with `β̂ = A Y`. -/
noncomputable def olsMap (X : Matrix n p ℝ) : Matrix p n ℝ := (gramMatrix X)⁻¹ * Xᵀ

theorem multipleOlsEstimate_eq_olsMap_mulVec (X : Matrix n p ℝ) (y : n → ℝ) :
    multipleOlsEstimate X y = olsMap X *ᵥ y := by
  rw [multipleOlsEstimate_def, olsMap, Matrix.mulVec_mulVec]

/-- `A Aᵀ = (XᵀX)⁻¹` when `XᵀX` is invertible. -/
theorem olsMap_mul_transpose (X : Matrix n p ℝ) (hX : IsUnit (gramMatrix X).det) :
    olsMap X * (olsMap X)ᵀ = (gramMatrix X)⁻¹ := by
  have hsymm : (gramMatrix X)ᵀ = gramMatrix X := by
    rw [gramMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [olsMap, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    hsymm, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, ← gramMatrix_def,
    Matrix.mul_nonsing_inv _ hX, Matrix.mul_one]

/-- **Covariance of the OLS estimator.** If `Y = X β + u` with square-integrable errors of
covariance `Σ`, then `Cov(β̂_j, β̂_k) = (A Σ Aᵀ)_{jk}` with `A = (XᵀX)⁻¹ Xᵀ`. -/
theorem cov_multipleOlsEstimate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : Matrix n p ℝ) (β : p → ℝ) (S : Matrix n n ℝ)
    (Y u : Ω → n → ℝ) (hY : ∀ ω i, Y ω i = (X *ᵥ β) i + u ω i)
    (hu_mem : ∀ i, MemLp (fun ω ↦ u ω i) 2 μ)
    (hu_cov : ∀ i i', cov[fun ω ↦ u ω i, fun ω ↦ u ω i'; μ] = S i i') (j k : p) :
    cov[fun ω ↦ multipleOlsEstimate X (Y ω) j, fun ω ↦ multipleOlsEstimate X (Y ω) k; μ] =
      (olsMap X * S * (olsMap X)ᵀ) j k := by
  set A := olsMap X
  have hY_eq : ∀ i, (fun ω ↦ Y ω i) = fun ω ↦ u ω i + (X *ᵥ β) i :=
    fun i ↦ funext fun ω ↦ by rw [hY ω i, add_comm]
  have hY_mem : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ := fun i ↦ by
    rw [hY_eq i]
    exact (hu_mem i).add (memLp_const ((X *ᵥ β) i))
  have hY_cov : ∀ i i', cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i'; μ] = S i i' := fun i i' ↦ by
    rw [hY_eq i, hY_eq i',
      covariance_add_const_left ((hu_mem i).integrable one_le_two) ((X *ᵥ β) i),
      covariance_add_const_right ((hu_mem i').integrable one_le_two) ((X *ᵥ β) i'),
      hu_cov i i']
  have hsum : ∀ r : p, (fun ω ↦ multipleOlsEstimate X (Y ω) r) =
      fun ω ↦ ∑ i : n, A r i * Y ω i := by
    intro r
    funext ω
    rw [multipleOlsEstimate_eq_olsMap_mulVec]
    simp [A, Matrix.mulVec, dotProduct]
  rw [hsum j, hsum k,
    covariance_fun_sum_fun_sum (fun i ↦ (hY_mem i).const_mul (A j i))
      (fun i' ↦ (hY_mem i').const_mul (A k i'))]
  have hterm : ∀ i i' : n,
      cov[fun ω ↦ A j i * Y ω i, fun ω ↦ A k i' * Y ω i'; μ] = A j i * S i i' * A k i' := by
    intro i i'
    rw [covariance_const_mul_left, covariance_const_mul_right, hY_cov i i']
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp [Matrix.mul_apply, Finset.sum_mul]

end ExperimentLib.Statistics.Regression
