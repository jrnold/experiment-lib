/-
Wong, Lewis & Wardrop (arXiv:1910.01305v2), Section 5.1: multiresponse regression, and the
compressed version of Section 5.3 for several outcomes (Wong et al., arXiv:2102.11297v3, §7.1).

`Y : Matrix ι o ℝ` stacks `m` outcome vectors as columns.

* `olsCoefMulti_col`: column `j` of `(MᵀM)⁻¹(MᵀY)` is the OLS coefficient vector of outcome `j`.
* `residMulti_col`: column `j` of `Y − MB` is the residual vector of outcome `j`.
* `covHomo_col`: every outcome's homoskedastic covariance is a scalar multiple of the one matrix
  `(MᵀM)⁻¹`, which is computed once.
* `olsCoefMulti_compress`: with compressed records the coefficient matrix is
  `(M̃ᵀ diag(ñ) M̃)⁻¹ M̃ᵀ Ỹ'`, where column `j` of `Ỹ'` holds the group sums of outcome `j`.
-/
module

public import ExperimentLib.Papers.WongLewisWardrop.YocoCompression

@[expose] public section

open scoped BigOperators
open Finset Matrix

namespace ExperimentLib
namespace WongLewisWardrop

noncomputable section

set_option linter.unusedSectionVars false

variable {ι γ κ o : Type*} [Fintype ι] [Fintype γ] [Fintype κ] [DecidableEq ι] [DecidableEq γ]
  [DecidableEq κ]

/-- §5.1: the coefficient matrix `(MᵀM)⁻¹(MᵀY)`, one column per outcome. -/
def olsCoefMulti (M : Matrix ι κ ℝ) (Y : Matrix ι o ℝ) : Matrix κ o ℝ := (Mᵀ * M)⁻¹ * (Mᵀ * Y)

/-- **§5.1.** Column `j` of the multiresponse coefficient matrix is the OLS fit of outcome `j`. -/
theorem olsCoefMulti_col (M : Matrix ι κ ℝ) (Y : Matrix ι o ℝ) (j : o) :
    (fun k => olsCoefMulti M Y k j) = olsCoef M fun i => Y i j := by
  funext k
  simp only [olsCoefMulti, olsCoef, ProbabilityTheory.multipleOlsEstimate,
    ProbabilityTheory.gramMatrix, Matrix.mul_apply, mulVec, dotProduct]

/-- **§5.1.** The residual matrix `Y − MB`, column by column. -/
theorem residMulti_col (M : Matrix ι κ ℝ) (Y : Matrix ι o ℝ) (B : Matrix κ o ℝ) (j : o) :
    (fun i => (Y - M * B) i j) = resid M (fun i => Y i j) fun k => B k j := by
  funext i
  simp only [resid, Matrix.sub_apply, Matrix.mul_apply, mulVec, dotProduct]

/-- **§5.1.** Each outcome's homoskedastic covariance is its `σ̂²` times the shared `(MᵀM)⁻¹`. -/
theorem covHomo_col (M : Matrix ι κ ℝ) (Y : Matrix ι o ℝ) (B : Matrix κ o ℝ) (j : o) :
    covHomo M (fun i => Y i j) (fun k => B k j)
      = (rss M (fun i => Y i j) (fun k => B k j) / ((Fintype.card ι : ℝ) - Fintype.card κ)) •
        (Mᵀ * M)⁻¹ :=
  rfl

/-- **§5.3 with several outcomes.** The coefficient matrix from compressed records:
`(M̃ᵀ diag(ñ) M̃)⁻¹ M̃ᵀ Ỹ'`. -/
theorem olsCoefMulti_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (Y : Matrix ι o ℝ) :
    olsCoefMulti M Y = (Mtᵀ * diagonal (gcount grp) * Mt)⁻¹ *
      (Mtᵀ * Matrix.of fun g j => gsum grp (fun i => Y i j) g) := by
  have hY : Mᵀ * Y = Mtᵀ * Matrix.of fun g j => gsum grp (fun i => Y i j) g := by
    ext k j
    have := congrFun (moment_compress h fun i => Y i j) k
    simpa only [mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply] using this
  unfold olsCoefMulti
  rw [bread_compress h, hY]

end

end WongLewisWardrop
end ExperimentLib
