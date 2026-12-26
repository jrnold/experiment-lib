module

public import ExperimentLib.Papers.AtheyEcklesImbens.Focal
public import ExperimentLib.Papers.AtheyEcklesImbens.LinearInMeans
public import PaperLib.Statistics.Multivariate.MatrixNormalMLE
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Athey, Eckles, and Imbens (2015): the likelihood score of the endogenous peer effects model

Section 5.3.2, Remark 3, of arXiv:1506.02084 says that the score statistic of the model with
endogenous peer effects is that of the model with exogenous ones. In the first model the covariance
matrix of the outcomes depends on `τ_endog` too, and this adds a term to the score if two focal
units are neighbors.

## Main results

* `hasDerivAt_endogLogLikelihood`: the score at `τ_endog = 0`.
* `endogScore_eq`: at the estimates, with focal units that are not neighbors and that have
  neighbors, the score is a multiple of the statistic of Section 5.3.2.
* `endogScore_ne`: without the first condition it need not be.

## References

* [athey2018exact]
-/

@[expose] public section

open Finset Matrix

namespace ExperimentLib.AtheyEcklesImbens

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The covariance matrix of the focal outcomes, `v (I - τ A)⁻¹ (I - τ A)⁻ᵀ` restricted to the
focal units. -/
noncomputable def endogCov (A : Matrix ι ι ℝ) (F : Finset ι) (v τ : ℝ) : Matrix F F ℝ :=
  (v • ((1 - τ • A)⁻¹ * ((1 - τ • A)⁻¹)ᵀ)).submatrix (↑) (↑)

/-- The log-likelihood of the focal outcomes in the model `Y = α + τ_d w + τ A Y + ε` with
independent `N(0, v)` errors: the logarithm of the normal density with mean `expected A α τ_d w τ`
and covariance matrix `endogCov A F v τ`. -/
noncomputable def endogLogLikelihood (A : Matrix ι ι ℝ) (F : Finset ι) (v α τd : ℝ)
    (w y : ι → ℝ) (τ : ℝ) : ℝ :=
  -(#F / 2 * Real.log (2 * Real.pi)) - 1 / 2 * Real.log (endogCov A F v τ).det -
    1 / 2 * ∑ i : F, ∑ j : F, (y i - expected A α τd w τ i) * (endogCov A F v τ)⁻¹ i j *
      (y j - expected A α τd w τ j)

open scoped Matrix.Norms.Operator

lemma hasDerivAt_entry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {x : ℝ} (h : HasDerivAt f f' x) (i : m) (j : n) :
    HasDerivAt (fun t ↦ f t i j) (f' i j) x :=
  ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h)

lemma hasDerivAt_of_entry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {x : ℝ}
    (h : ∀ i j, HasDerivAt (fun t ↦ f t i j) (f' i j) x) : HasDerivAt f f' x := by
  have e : ∀ M : Matrix m n ℝ, M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ) := fun M ↦ by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp [smul_single]
  rw [e f', funext fun t ↦ e (f t)]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const _

lemma hasDerivAt_endogCov (A : Matrix ι ι ℝ) (F : Finset ι) (v : ℝ) :
    HasDerivAt (endogCov A F v) ((v • (A + Aᵀ)).submatrix (↑) (↑)) 0 := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ (1 - τ • A)⁻¹) A 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const A).const_sub 1
    have h3 := ProbabilityTheory.hasFDerivAt_matrix_inv (A := (1 : Matrix ι ι ℝ)) (by simp)
    rw [show (1 : Matrix ι ι ℝ) = 1 - id (0 : ℝ) • A by simp] at h3
    exact (h3.comp_hasDerivAt (0 : ℝ) h).congr_deriv (by simp)
  refine hasDerivAt_of_entry fun i j ↦ ?_
  have h := (HasDerivAt.fun_sum fun k (_ : k ∈ univ) ↦
    (hasDerivAt_entry h1 i.1 k).mul (hasDerivAt_entry h1 j.1 k)).const_mul v
  refine h.congr_deriv ?_
  change v * ∑ k, (A i k * ((1 - (0 : ℝ) • A)⁻¹) j k + ((1 - (0 : ℝ) • A)⁻¹) i k * A j k) =
    v * (A i j + A j i)
  simp [Matrix.one_apply, sum_add_distrib]

/-- The derivative of the log-likelihood at `τ_endog = 0`: the residuals times the derivative of the
expected outcomes, and a quadratic form of the residuals in the links between focal units. -/
theorem hasDerivAt_endogLogLikelihood {A : Matrix ι ι ℝ} (hA : ∀ i, A i i = 0) (F : Finset ι)
    {v : ℝ} (hv : 0 < v) (α τd : ℝ) (w y : ι → ℝ) :
    HasDerivAt (endogLogLikelihood A F v α τd w y)
      (1 / v * (∑ i ∈ F, (y i - α - τd * w i) * (α * (A *ᵥ 1) i + τd * (A *ᵥ w) i) +
        ∑ i ∈ F, ∑ j ∈ F, (y i - α - τd * w i) * A i j * (y j - α - τd * w j))) 0 := by
  have hC := hasDerivAt_endogCov A F v
  have hC0 : endogCov A F v 0 = v • 1 := by
    rw [endogCov, zero_smul, sub_zero, inv_one, transpose_one, mul_one]
    ext i j
    simp only [submatrix_apply, Matrix.smul_apply, Matrix.one_apply, Subtype.ext_iff]
  have hu : IsUnit (v • (1 : Matrix F F ℝ)).det := by
    rw [det_smul, det_one, mul_one]
    exact (pow_pos hv _).ne'.isUnit
  have hinv : (v • (1 : Matrix F F ℝ))⁻¹ = v⁻¹ • 1 := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hv.ne', one_smul, one_mul]
  have hpos : (v • (1 : Matrix F F ℝ)).PosDef := PosDef.one.smul hv
  have hdet : HasDerivAt (fun τ ↦ Real.log (endogCov A F v τ).det) 0 0 := by
    have h := ProbabilityTheory.hasFDerivAt_log_det_posDef hpos
    rw [← hC0] at h
    refine (h.comp_hasDerivAt (0 : ℝ) hC).congr_deriv ?_
    change ((endogCov A F v 0)⁻¹ * (v • (A + Aᵀ)).submatrix Subtype.val Subtype.val).trace = 0
    rw [hC0, hinv, smul_mul_assoc, one_mul, trace_smul]
    simp [trace, hA]
  have hCi : HasDerivAt (fun τ ↦ (endogCov A F v τ)⁻¹)
      (-(v⁻¹ • ((A + Aᵀ).submatrix (↑) (↑)))) 0 := by
    have h := ProbabilityTheory.hasFDerivAt_matrix_inv hu
    rw [← hC0] at h
    refine (h.comp_hasDerivAt (0 : ℝ) hC).congr_deriv ?_
    rw [hC0, hinv]
    ext i j
    have := hv.ne'
    simp
    exact Or.inl (by field_simp)
  have hm : ∀ i : ι, HasDerivAt (fun τ ↦ y i - expected A α τd w τ i)
      (-(α * (A *ᵥ 1) i + τd * (A *ᵥ w) i)) 0 := fun i ↦ by
    simpa using ((hasDerivAt_pi.1 (hasDerivAt_expected A α τd w).1) i).const_sub (y i)
  have hm0 : ∀ i : ι, y i - expected A α τd w 0 i = y i - α - τd * w i := fun i ↦ by
    simp [expected, sub_sub]
  set r : ι → ℝ := fun i ↦ y i - α - τd * w i with hr
  set d : ι → ℝ := fun i ↦ α * (A *ᵥ 1) i + τd * (A *ᵥ w) i with hd
  have hq : HasDerivAt (fun τ ↦ ∑ i : F, ∑ j : F, (y i - expected A α τd w τ i) *
      (endogCov A F v τ)⁻¹ i j * (y j - expected A α τd w τ j))
      (∑ i : F, ∑ j : F, v⁻¹ * (-(if i = j then d i * r j else 0) -
        (if i = j then r i * d j else 0) - r i * A i j * r j - r i * A j i * r j)) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    refine (((hm i).fun_mul (hasDerivAt_entry hCi i j)).fun_mul (hm j)).congr_deriv ?_
    simp only [hm0, hC0, hinv, Matrix.smul_apply, Matrix.neg_apply, submatrix_apply,
      Matrix.add_apply, transpose_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp only [hr, hd] <;> ring
  have e2 : ∑ i : F, ∑ j : F, r i * A j i * r j = ∑ i : F, ∑ j : F, r i * A i j * r j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have e3 : ∑ i ∈ F, r i * d i = ∑ i : F, r i * d i := (sum_coe_sort F fun i ↦ r i * d i).symm
  have e4 : ∑ i ∈ F, ∑ j ∈ F, r i * A i j * r j = ∑ i : F, ∑ j : F, r i * A i j * r j := by
    rw [← sum_coe_sort F fun i ↦ ∑ j ∈ F, r i * A i j * r j]
    exact sum_congr rfl fun i _ ↦ (sum_coe_sort F fun j ↦ r i * A i j * r j).symm
  have e5 : ∑ i : F, d i * r i = ∑ i : F, r i * d i := sum_congr rfl fun i _ ↦ mul_comm _ _
  refine (((hasDerivAt_const (0 : ℝ) _).sub (hdet.const_mul (1 / 2))).sub
    (hq.const_mul (1 / 2))).congr_deriv ?_
  change _ = 1 / v * (∑ i ∈ F, r i * d i + ∑ i ∈ F, ∑ j ∈ F, r i * A i j * r j)
  rw [e3, e4]
  simp only [← mul_sum, sum_sub_distrib, sum_neg_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [e2, e5]
  ring

/-- The score of the endogenous model at zero and at the estimates of the other parameters. -/
noncomputable def endogScore (G : Graph ι) (F : Finset ι) (v : ℝ) (w : ι → Bool) (y : ι → ℝ) : ℝ :=
  deriv (endogLogLikelihood (normAdj G) F v (armMean F w y false)
    (armMean F w y true - armMean F w y false) (fun i ↦ ind (w i)) y) 0

/-- The score is the average score of Appendix B, up to the factor `N_F / v`, plus a term for the
links between focal units. -/
theorem endogScore_eq_add (G : Graph ι) (F : Finset ι) {v : ℝ} (hv : 0 < v) (w : ι → Bool)
    (y : ι → ℝ) : endogScore G F v w y = 1 / v * (#F * averageScore G F w y +
      ∑ i ∈ F, ∑ j ∈ F, resid F w y i * normAdj G i j * resid F w y j) := by
  have hr : ∀ i, y i - armMean F w y false -
      (armMean F w y true - armMean F w y false) * ind (w i) = resid F w y i := fun i ↦ by
    rw [resid]; ring
  rw [endogScore, (hasDerivAt_endogLogLikelihood (fun i ↦ by simp [normAdj, G.irrefl]) F hv _ _ _
    y).deriv]
  simp only [hr]
  congr 2
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · have : (#F : ℝ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
    rw [averageScore, ← mul_assoc, mul_one_div_cancel this, one_mul]
    refine sum_congr rfl fun i _ ↦ congrArg _ ?_
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one, mul_sum]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring

/-- **Section 5.3.2, Remark 3**, for focal units that are not neighbors and have neighbors: the
score is a multiple of the statistic of Section 5.3.2. -/
theorem endogScore_eq {G : Graph ι} {F : Finset ι} (hF : Indep G (F : Set ι))
    (hN : ∀ i ∈ F, (G.N i).Nonempty) {v : ℝ} (hv : 0 < v) (w : ι → Bool) (y : ι → ℝ) :
    endogScore G F v w y =
      #F / v * (armMean F w y true - armMean F w y false) * score G F w y := by
  have h : ∑ i ∈ F, ∑ j ∈ F, resid F w y i * normAdj G i j * resid F w y j = 0 :=
    sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ by
      have : j ∉ G.N i := hF i (mem_coe.2 hi) j (mem_coe.2 hj)
      simp [normAdj, this]
  rw [endogScore_eq_add G F hv, h, averageScore_eq hN]
  ring

/-- Four units in two dyads. -/
def dyads4 : Graph (Fin 4) where
  N := ![{1}, {0}, {3}, {2}]
  symm := by decide
  irrefl := by decide

/-- Remark 3 fails if focal units are neighbors: with two dyads and all units focal, the statistic
of Section 5.3.2 can be zero while the score is not. -/
theorem endogScore_ne : ∃ (w : Fin 4 → Bool) (y : Fin 4 → ℝ),
    (∀ i ∈ (univ : Finset (Fin 4)), (dyads4.N i).Nonempty) ∧ score dyads4 univ w y = 0 ∧
      ∀ v : ℝ, 0 < v → endogScore dyads4 univ v w y = -2 / v := by
  let w : Fin 4 → Bool := ![true, true, false, false]
  let y : Fin 4 → ℝ := ![2, 0, 0, 0]
  have hN : ∀ i ∈ (univ : Finset (Fin 4)), (dyads4.N i).Nonempty := by decide
  have f1 : ({i ∈ (univ : Finset (Fin 4)) | w i = true}) = {0, 1} := by decide
  have f0 : ({i ∈ (univ : Finset (Fin 4)) | w i = false}) = {2, 3} := by decide
  have a1 : armMean univ w y true = 1 := by
    rw [armMean, f1, mean, sum_pair (by decide), card_pair (by decide)]; norm_num [y]
  have a0 : armMean univ w y false = 0 := by
    rw [armMean, f0, mean, sum_pair (by decide), card_pair (by decide)]; norm_num [y]
  have hr : resid univ w y = ![1, -1, 0, 0] := by
    funext i
    fin_cases i <;> norm_num [resid, a1, a0, w, y]
  have hs : score dyads4 univ w y = 0 := by
    rw [score, filter_true_of_mem hN, cov_eq_of_sum_eq_zero (sum_resid univ w y), mean, hr]
    simp [Fin.sum_univ_four, treatedFrac, dyads4, w]
  refine ⟨w, y, hN, hs, fun v hv ↦ ?_⟩
  rw [endogScore_eq_add _ _ hv, averageScore_eq hN, hs, hr]
  simp [Fin.sum_univ_four, normAdj, dyads4]
  ring

end ExperimentLib.AtheyEcklesImbens
