/-
The point null `Eδ = e₀` for contrasts, Section 4 of Lindon, Ham, Tingley & Bojinov
(arXiv:2210.08589v5).

The paper asks only that the `k × d` contrast matrix `E` have full row rank and reduces
`Eδ = e₀` to `Eδ = 0` by replacing `Y` with `Y - Z E' e₀`. That replaces `δ` with `δ - E' e₀`, so
the shifted contrast is `e₀ - E E' e₀`.

* `shift_eq_iff`: the shifted contrast vanishes exactly when `E E' e₀ = e₀`.
* `printed_shift_counterexample`: with `E = (2)`, `e₀ = 1`, `δ = 1/2` the null is true and the
  shifted contrast is `-3`, the shifted coefficient `-3/2`.
* `corrected_shift`: for every `E` of full row rank, `Y - Z E'(E E')⁻¹ e₀` works.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

open Matrix

namespace ExperimentLib
namespace LindonHamTingley

variable {k d N : Type*} [Fintype k] [DecidableEq k] [Fintype d]

omit [DecidableEq k] in
/-- Under the null `Eδ = e₀`, the printed shift leaves a true null exactly when `E E' e₀ = e₀`. -/
theorem shift_eq_iff (E : Matrix k d ℝ) {δ : d → ℝ} {e₀ : k → ℝ} (hδ : E *ᵥ δ = e₀) :
    E *ᵥ (δ - Eᵀ *ᵥ e₀) = 0 ↔ (E * Eᵀ) *ᵥ e₀ = e₀ := by
  rw [mulVec_sub, hδ, mulVec_mulVec, sub_eq_zero, eq_comm]

/-- **The printed reduction of the point null fails.** `E = (2)` has full row rank and
`δ = 1/2` satisfies `Eδ = 1`, but the outcomes `Y - Z E' e₀` have coefficient `-3/2` and contrast
`-3`, not `0`. -/
theorem printed_shift_counterexample :
    LinearIndependent ℝ (!![2] : Matrix (Fin 1) (Fin 1) ℝ).row ∧
      !![2] *ᵥ ![(1 / 2 : ℝ)] = ![1] ∧
      (![(1 / 2 : ℝ)] - !![(2 : ℝ)]ᵀ *ᵥ ![1]) = ![-3 / 2] ∧
      !![2] *ᵥ (![(1 / 2 : ℝ)] - !![(2 : ℝ)]ᵀ *ᵥ ![1]) = ![-3] := by
  have h : (![(1 / 2 : ℝ)] - !![(2 : ℝ)]ᵀ *ᵥ ![1]) = ![-3 / 2] := by
    ext i
    fin_cases i
    simp
    norm_num
  refine ⟨?_, ?_, h, ?_⟩
  · rw [linearIndependent_unique_iff]
    intro h0
    have := congrFun h0 0
    simp [Matrix.row] at this
  · ext i
    fin_cases i
    simp [mulVec, dotProduct]
  · rw [h]
    ext i
    fin_cases i
    simp [mulVec, dotProduct]
    norm_num

/-- `E E'` is invertible when `E` has full row rank. -/
lemma isUnit_mul_transpose {E : Matrix k d ℝ} (hE : LinearIndependent ℝ E.row) :
    IsUnit (E * Eᵀ).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : (Eᵀ *ᵥ v) ⬝ᵥ (Eᵀ *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hv0, zero_dotProduct]
  have h2 := dotProduct_self_eq_zero.1 h1
  rw [mulVec_transpose] at h2
  refine hv (Matrix.vecMul_injective_iff.2 hE ?_)
  simp only [h2, zero_vecMul]

/-- **The point null, corrected.** For every `E` of full row rank and every `δ`, the outcomes
`Y - Z E'(E E')⁻¹ e₀` follow the model with coefficient `δ - E'(E E')⁻¹ e₀`, and `Eδ = e₀` holds
if and only if the shifted contrast is zero. -/
theorem corrected_shift [Fintype N] {E : Matrix k d ℝ} (hE : LinearIndependent ℝ E.row)
    (Z : Matrix N d ℝ) (δ : d → ℝ) (e₀ : k → ℝ) (w : N → ℝ) :
    (w + Z *ᵥ δ) - Z *ᵥ (Eᵀ *ᵥ ((E * Eᵀ)⁻¹ *ᵥ e₀)) =
        w + Z *ᵥ (δ - Eᵀ *ᵥ ((E * Eᵀ)⁻¹ *ᵥ e₀)) ∧
      (E *ᵥ δ = e₀ ↔ E *ᵥ (δ - Eᵀ *ᵥ ((E * Eᵀ)⁻¹ *ᵥ e₀)) = 0) := by
  refine ⟨by rw [mulVec_sub, add_sub_assoc], ?_⟩
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_mul_transpose hE),
    one_mulVec, sub_eq_zero]

end LindonHamTingley
end ExperimentLib
