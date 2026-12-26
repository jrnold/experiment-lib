module

public import ExperimentLib.Papers.AtheyEcklesImbens.Statistics
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Athey, Eckles, and Imbens (2015): the score of the endogenous peer effects model

Appendix B and Remark 3 of arXiv:1506.02084. In the linear-in-means model with endogenous peer
effects the expected outcomes are `α (I - τ Ḡ)⁻¹ 1 + τ_d (I - τ Ḡ)⁻¹ w`.

## Main results

* `hasDerivAt_expected`: the derivative of the expected outcomes at `τ = 0`.
* `averageScore_eq`: the average score is `Ȳ_{F,1} - Ȳ_{F,0}` times the score statistic of
  Section 5.3.2, when every focal unit has a neighbor.

## References

* [athey2018exact]
-/

@[expose] public section

open Finset Matrix

namespace ExperimentLib.AtheyEcklesImbens

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row-normalized adjacency matrix `Ḡ`, with zero rows for units without neighbors. -/
noncomputable def normAdj (G : Graph ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if j ∈ G.N i then 1 / (#(G.N i) : ℝ) else 0

/-- The expected outcomes in the model with endogenous peer effects `τ`. -/
noncomputable def expected (A : Matrix ι ι ℝ) (α τd : ℝ) (w : ι → ℝ) (τ : ℝ) : ι → ℝ :=
  α • ((1 - τ • A)⁻¹ *ᵥ 1) + τd • ((1 - τ • A)⁻¹ *ᵥ w)

/-- The expected outcomes solve the structural equation. -/
theorem expected_eq (A : Matrix ι ι ℝ) (α τd : ℝ) (w : ι → ℝ) (τ : ℝ)
    (h : IsUnit (1 - τ • A).det) :
    expected A α τd w τ = α • 1 + τd • w + τ • (A *ᵥ expected A α τd w τ) := by
  have h1 : (1 - τ • A) *ᵥ expected A α τd w τ = α • 1 + τd • w := by
    rw [expected, mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ h, one_mulVec, one_mulVec]
  rw [← h1, sub_mulVec, one_mulVec, smul_mulVec]
  abel

open scoped Matrix.Norms.Operator in
/-- The derivative of `(I - τ A)⁻¹ v` at `τ = 0` is `A v`. -/
lemma hasDerivAt_inv_mulVec (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (1 - τ • A)⁻¹ *ᵥ v) (A *ᵥ v) 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const A).const_sub 1
  have h3 := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (Matrix ι ι ℝ)ˣ)
  have h4 : ((1 : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) = 1 - id (0 : ℝ) • A := by simp
  rw [h4] at h3
  let L : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) := LinearMap.mkContinuous
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M M' ↦ add_mulVec M M' v
      map_smul' := fun c M ↦ smul_mulVec c M v } ‖v‖
    fun M ↦ (linfty_opNorm_mulVec M v).trans_eq (mul_comm _ _)
  have h5 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h3.comp_hasDerivAt (0 : ℝ) h1)
  refine (h5.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
  · simp [L]
  · change (1 - τ • A)⁻¹ *ᵥ v = Ring.inverse (1 - τ • A) *ᵥ v
    rw [nonsing_inv_eq_ringInverse]

/-- **Appendix B**: the derivative of the expected outcomes with respect to `τ_endog` at zero, in
the two forms printed. -/
theorem hasDerivAt_expected (A : Matrix ι ι ℝ) (α τd : ℝ) (w : ι → ℝ) :
    HasDerivAt (expected A α τd w) (α • (A *ᵥ 1) + τd • (A *ᵥ w)) 0 ∧
      α • (A *ᵥ 1) + τd • (A *ᵥ w) = α • (A *ᵥ (1 - w)) + (τd + α) • (A *ᵥ w) := by
  refine ⟨((hasDerivAt_inv_mulVec A 1).const_smul α).add
    ((hasDerivAt_inv_mulVec A w).const_smul τd), ?_⟩
  rw [mulVec_sub, smul_sub, add_smul]
  abel

/-- The rows of `Ḡ` sum to one for units with neighbors. -/
lemma normAdj_mulVec_one {G : Graph ι} {i : ι} (h : (G.N i).Nonempty) :
    (normAdj G *ᵥ 1) i = 1 := by
  have : (#(G.N i) : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  simp [normAdj, mulVec, dotProduct, this]

/-- `Ḡ w` is the fraction of treated neighbors. -/
lemma normAdj_mulVec_ind (G : Graph ι) (w : ι → Bool) (i : ι) :
    (normAdj G *ᵥ fun j ↦ ind (w j)) i = treatedFrac G w i := by
  simp [normAdj, mulVec, dotProduct, treatedFrac, div_eq_inv_mul, mul_sum]

/-- The average score of Appendix B. -/
noncomputable def averageScore (G : Graph ι) (F : Finset ι) (w : ι → Bool) (y : ι → ℝ) : ℝ :=
  1 / #F * ∑ i ∈ F, resid F w y i * ∑ j, normAdj G i j *
    ((1 - ind (w j)) * armMean F w y false + ind (w j) * armMean F w y true)

/-- **Appendix B**: with a neighbor for every focal unit, the average score is the difference
between the two arm means times the score statistic of Section 5.3.2. -/
theorem averageScore_eq {G : Graph ι} {F : Finset ι} (h : ∀ i ∈ F, (G.N i).Nonempty)
    (w : ι → Bool) (y : ι → ℝ) :
    averageScore G F w y =
      (armMean F w y true - armMean F w y false) * score G F w y := by
  have hF : {i ∈ F | (G.N i).Nonempty} = F := filter_true_of_mem h
  have h1 : ∀ i ∈ F, ∑ j, normAdj G i j *
      ((1 - ind (w j)) * armMean F w y false + ind (w j) * armMean F w y true) =
      armMean F w y false +
        (armMean F w y true - armMean F w y false) * treatedFrac G w i := by
    intro i hi
    have e1 := normAdj_mulVec_one (h i hi)
    have e2 := normAdj_mulVec_ind G w i
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one] at e1 e2
    have e3 : armMean F w y false = ∑ j, normAdj G i j * armMean F w y false := by
      rw [← sum_mul, e1, one_mul]
    conv_rhs => rw [← e2, e3, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← e3]
    ring
  rw [averageScore, score, hF, cov_eq_of_sum_eq_zero (sum_resid F w y), mean,
    sum_congr rfl fun i hi ↦ by rw [h1 i hi]]
  simp only [mul_add, sum_add_distrib, ← sum_mul, sum_resid, zero_mul, zero_add]
  rw [one_div, inv_mul_eq_div, mul_div_assoc', mul_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦ by ring

end ExperimentLib.AtheyEcklesImbens
