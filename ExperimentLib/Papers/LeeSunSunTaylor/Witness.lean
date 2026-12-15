module

public import ExperimentLib.Papers.LeeSunSunTaylor.Counterexamples

/-!
# Non-vacuity witnesses for Lee, Sun, Sun & Taylor (2016)

The hypotheses of the main theorems can all be met at once:

* `witness_gaussian`: `y ~ N(0, I₂)` (the identity on `(ℝ², N(0, I₂))`), `S = I₂` positive
  semidefinite and `η = e₀` with `ηᵀSη = 1 > 0`, as `polyhedral_pivot_uniform`,
  `union_pivot_uniform` and `union_selectiveCI_coverage` require.
* `witness_lasso`: for `X = I₂`, `λ = 1`, `E = {0}`, `s = +1`, the Gram matrix is invertible, every
  row `a` of `A₀` has `aᵀ I₂ a > 0` (the hypothesis of `lasso_signs_pivot_uniform` and
  `lasso_model_coverage`), and the lasso selects `(E, s)` at `y = (1, 0)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace ExperimentLib
namespace LeeSunSunTaylor

open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.Selective

/-- The Gaussian hypotheses of the polyhedral lemma are satisfiable. -/
theorem witness_gaussian :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      0 < (Pi.single 0 1 : Fin 2 → ℝ) ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ Pi.single 0 1 ∧
      Measurable (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
      HasLaw id (multivariateGaussian 0 1)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨PosSemidef.one, by simp, measurable_id, HasLaw.id⟩

private theorem exX_apply (a b : Fin 2) : exX a b = if a = b then 1 else 0 := Matrix.one_apply

private theorem lassoA0_apply_one (k) : |lassoA0 exX exE 1 k 1| = 1 := by
  have hP : ∀ a b : Fin 2, activeProj exX exE a b = if a = 0 ∧ b = 0 then 1 else 0 := by
    intro a b
    unfold activeProj activePinvT
    rw [exGram, inv_one, Matrix.mul_one, Matrix.mul_apply,
      Finset.sum_eq_single ⟨0, by simp [exE]⟩ (fun i _ hi ↦ absurd
        (Subtype.ext (exE_val i)) hi) (by simp)]
    simp only [transpose_apply, activeCols, exX_apply]
    fin_cases a <;> fin_cases b <;> simp
  have hk : ∀ k : {i // i ∉ exE},
      ((inactiveCols exX exE)ᵀ * (1 - activeProj exX exE) : Matrix _ (Fin 2) ℝ) k 1 = 1 := by
    intro k
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [transpose_apply, inactiveCols, exX_apply, exN_val k]
    simp [hP]
  rcases k with k | k
  · simp [lassoA0, hk]
  · simp [lassoA0, hk]

/-- The lasso hypotheses are satisfiable, and the selection event is nonempty. -/
theorem witness_lasso :
    IsUnit (activeGram exX exE).det ∧
      (∀ k, 0 < lassoA0 exX exE 1 k ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ lassoA0 exX exE 1 k) ∧
      LassoSelects exX 1 ![1, 0] exE exS := by
  refine ⟨exGram_det, fun k ↦ ?_, ?_⟩
  · have h1 := lassoA0_apply_one k
    rw [one_mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [mul_self_nonneg (lassoA0 exX exE 1 k 0), abs_mul_abs_self (lassoA0 exX exE 1 k 1)]
  · rw [lassoSelects_iff exX exE one_pos exGram_det abs_exS]
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩ <;> simp [exW, exU, exS]

end LeeSunSunTaylor
end ExperimentLib
