/-
The quadratic form of a real matrix and the positive part of a symmetric real matrix
(paper-independent; first used for Wang & Jetsupphasuk's HAC estimator,
`Papers/WangJetsupphasuk/WangJetsupphasukHAC`, and by Wang, Samii, Chang & Aronow's variance
estimator).

* `quadForm M v = v'Mv`; `quadForm_nonneg` for positive semidefinite `M`.
* `posPart hK = Q max(Λ, 0) Q'` for a symmetric `K = QΛQ'` (`spectral_real`); it is positive
  semidefinite (`posPart_posSemidef`) and dominates `K` (`posPart_sub_posSemidef`).
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib

variable {ι : Type*} [Fintype ι]

/-- The [quadratic form](goal) `v'Mv` of [a matrix](hyp:M) at [a vector](hyp:v). -/
def quadForm (M : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := ∑ i, ∑ j, M i j * v i * v j

/-- [A positive semidefinite matrix has a nonnegative quadratic form](goal). -/
theorem quadForm_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v : ι → ℝ) :
    0 ≤ quadForm M v := by
  have h := hM.dotProduct_mulVec_nonneg v
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  ring

variable [DecidableEq ι]

/-- The [positive part](goal) `K⁺ = Q max(Λ, 0) Q'` of [a symmetric matrix](hyp:hK), the
paper's `K − K⁻`. -/
noncomputable def posPart {K : Matrix ι ι ℝ} (hK : K.IsHermitian) : Matrix ι ι ℝ :=
  (hK.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal (fun i => max (hK.eigenvalues i) 0)
    * star (hK.eigenvectorUnitary : Matrix ι ι ℝ)

lemma spectral_real {K : Matrix ι ι ℝ} (hK : K.IsHermitian) :
    K = (hK.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal hK.eigenvalues
      * star (hK.eigenvectorUnitary : Matrix ι ι ℝ) := by
  conv_lhs => rw [hK.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

/-- [`K⁺` is positive semidefinite](goal). -/
theorem posPart_posSemidef {K : Matrix ι ι ℝ} (hK : K.IsHermitian) :
    (posPart hK).PosSemidef := by
  unfold posPart
  rw [Matrix.star_eq_conjTranspose]
  exact (Matrix.posSemidef_diagonal_iff.mpr fun i => le_max_right _ _).mul_mul_conjTranspose_same _

/-- [`K⁺ − K = −K⁻` is positive semidefinite](goal) for [a symmetric matrix](hyp:hK). -/
theorem posPart_sub_posSemidef {K : Matrix ι ι ℝ} (hK : K.IsHermitian) :
    (posPart hK - K).PosSemidef := by
  have h : posPart hK - K = (hK.eigenvectorUnitary : Matrix ι ι ℝ)
      * Matrix.diagonal (fun i => max (hK.eigenvalues i) 0 - hK.eigenvalues i)
      * star (hK.eigenvectorUnitary : Matrix ι ι ℝ) := by
    conv_lhs => rw [posPart]; arg 2; rw [spectral_real hK]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rw [h, Matrix.star_eq_conjTranspose]
  exact (Matrix.posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (le_max_left _ _)
    ).mul_mul_conjTranspose_same _

end ExperimentLib
