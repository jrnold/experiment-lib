module

public import ExperimentLib.Papers.Lin2013.Setup

/-!
# Lin (2013): the regressions on group dummies and centered covariates

The supplement writes the adjusted estimators as contrasts of the coefficients on `T` and `1 - T`
in regressions without an intercept on `T`, `1 - T`, `z - z̄` (and `T (z - z̄)`).

## Main definitions

* `betaAdj`, `betaInteract`: the estimators of the mean potential outcomes.
* `centeredDesign`: the regressors `(T, 1 - T, z - z̄)` of the supplement's Lemma 8.

## Main results

* `betaAdj_eq` (Lemma 2), `betaInteract_eq` (Lemma 3), `vAdj_eq` (Lemma 8).

## References

* [lin2013]
-/

@[expose] public section

open Finset ProbabilityTheory ExperimentLib.Statistics.Regression
open scoped Matrix

namespace ExperimentLib.Lin2013

section Change

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The change of regressors from `(1, T, x)` to `(T, 1 - T, x - m)`. -/
def toDummies (m : J → ℝ) : Matrix (Fin 2 ⊕ J) (Fin 2 ⊕ J) ℝ :=
  Matrix.of (Sum.elim ![Sum.elim ![0, 1] (-m), Sum.elim ![1, -1] 0]
    fun k ↦ Sum.elim 0 (Pi.single k 1))

/-- The change of regressors from `(T, 1 - T, x - m)` to `(1, T, x)`. -/
def ofDummies (m : J → ℝ) : Matrix (Fin 2 ⊕ J) (Fin 2 ⊕ J) ℝ :=
  Matrix.of (Sum.elim ![Sum.elim ![1, 1] m, Sum.elim ![1, 0] m]
    fun k ↦ Sum.elim 0 (Pi.single k 1))

lemma toDummies_mul (m : J → ℝ) : toDummies m * ofDummies m = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases a with a | a
  · rcases b with b | b
    · fin_cases a <;> fin_cases b <;> simp [toDummies, ofDummies]
    · fin_cases a <;> simp [toDummies, ofDummies, Pi.single_apply]
  · rcases b with b | b
    · fin_cases b <;> simp [toDummies, ofDummies]
    · simp [toDummies, ofDummies, Pi.single_apply, Matrix.one_apply, eq_comm]

lemma isUnit_det_toDummies (m : J → ℝ) : IsUnit (toDummies m).det :=
  Matrix.isUnit_det_of_right_inverse (toDummies_mul m)

lemma ofDummies_mulVec (m : J → ℝ) (v : Fin 2 ⊕ J → ℝ) :
    ofDummies m *ᵥ v = Sum.elim
      ![v (Sum.inl 0) + v (Sum.inl 1) + m ⬝ᵥ (fun j ↦ v (Sum.inr j)),
        v (Sum.inl 0) + m ⬝ᵥ fun j ↦ v (Sum.inr j)] fun j ↦ v (Sum.inr j) := by
  ext a
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases a with a | a
  · fin_cases a <;> simp [ofDummies, dotProduct]
  · simp [ofDummies, Pi.single_apply]

end Change

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The regressors `T i`, `1 - T i`, `z i - z̄`. -/
noncomputable def centeredDesign (T : ι → Bool) (z : ι → κ → ℝ) : Matrix ι (Fin 2 ⊕ κ) ℝ :=
  Matrix.of fun i ↦ Sum.elim ![if T i then 1 else 0, if T i then 0 else 1] (z i - zbar z)

/-- The regressors `T i`, `1 - T i`, `z i - z̄`, `T i * (z i - z̄)`. -/
noncomputable def centeredInteractDesign (T : ι → Bool) (z : ι → κ → ℝ) :
    Matrix ι (Fin 2 ⊕ (κ ⊕ κ)) ℝ :=
  Matrix.of fun i ↦ Sum.elim ![if T i then 1 else 0, if T i then 0 else 1]
    (Sum.elim (z i - zbar z) fun k ↦ if T i then z i k - zbar z k else 0)

lemma centeredDesign_eq (T : ι → Bool) (z : ι → κ → ℝ) :
    centeredDesign T z = adjDesign T z * toDummies (zbar z) := by
  ext i d
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases d with d | k
  · fin_cases d <;> cases h : T i <;> simp [centeredDesign, adjDesign, toDummies, h]
  · simp [centeredDesign, adjDesign, toDummies, Pi.single_apply]
    ring

lemma centeredInteractDesign_eq (T : ι → Bool) (z : ι → κ → ℝ) :
    centeredInteractDesign T z = interactDesign T z * toDummies (Sum.elim (zbar z) 0) := by
  ext i d
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases d with d | k | k
  · fin_cases d <;> cases h : T i <;>
      simp [centeredInteractDesign, interactDesign, toDummies, h]
  · simp [centeredInteractDesign, interactDesign, toDummies, Pi.single_apply]
    ring
  · simp [centeredInteractDesign, interactDesign, toDummies, Pi.single_apply]

lemma multipleOlsEstimate_eq_zero {D : Type*} [Fintype D] [DecidableEq D] {X : Matrix ι D ℝ}
    (hX : ¬ IsUnit (gramMatrix X).det) (Y : ι → ℝ) : multipleOlsEstimate X Y = 0 := by
  rw [multipleOlsEstimate_def, Matrix.nonsing_inv_apply_not_isUnit _ hX]
  simp

lemma isUnit_centered_iff (T : ι → Bool) (z : ι → κ → ℝ) :
    IsUnit (gramMatrix (centeredDesign T z)).det ↔ IsUnit (gramMatrix (adjDesign T z)).det := by
  rw [centeredDesign_eq, isUnit_det_gramMatrix_mul_right_iff _ (isUnit_det_toDummies _)]

lemma isUnit_centeredInteract_iff (T : ι → Bool) (z : ι → κ → ℝ) :
    IsUnit (gramMatrix (centeredInteractDesign T z)).det ↔
      IsUnit (gramMatrix (interactDesign T z)).det := by
  rw [centeredInteractDesign_eq, isUnit_det_gramMatrix_mul_right_iff _ (isUnit_det_toDummies _)]

lemma coef_centered (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) :
    multipleOlsEstimate (centeredDesign T z) Y =
      ofDummies (zbar z) *ᵥ multipleOlsEstimate (adjDesign T z) Y := by
  rw [centeredDesign_eq, multipleOlsEstimate_mul_right _ (isUnit_det_toDummies _),
    Matrix.inv_eq_right_inv (toDummies_mul _)]

lemma coef_centeredInteract (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) :
    multipleOlsEstimate (centeredInteractDesign T z) Y =
      ofDummies (Sum.elim (zbar z) 0) *ᵥ multipleOlsEstimate (interactDesign T z) Y := by
  rw [centeredInteractDesign_eq, multipleOlsEstimate_mul_right _ (isUnit_det_toDummies _),
    Matrix.inv_eq_right_inv (toDummies_mul _)]

open Classical in
/-- The pooled-slopes estimator of the mean potential outcomes: the coefficients on `T` and `1 - T`
in the regression of `Y` on `T`, `1 - T`, `z - z̄`, or the arm means if these are collinear. -/
noncomputable def betaAdj (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (if IsUnit (gramMatrix (centeredDesign T z)).det then
    fun j ↦ multipleOlsEstimate (centeredDesign T z) Y (Sum.inl j)
    else ![armMean T Y true, armMean T Y false])

open Classical in
/-- The separate-slopes estimator of the mean potential outcomes: the coefficients on `T` and
`1 - T` in the regression of `Y` on `T`, `1 - T`, `z - z̄`, `T (z - z̄)`, or the arm means if these
are collinear. -/
noncomputable def betaInteract (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (if IsUnit (gramMatrix (centeredInteractDesign T z)).det then
    fun j ↦ multipleOlsEstimate (centeredInteractDesign T z) Y (Sum.inl j)
    else ![armMean T Y true, armMean T Y false])

/-- The coefficients on `z - z̄` are the pooled slope. -/
lemma coef_centered_inr (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) (k : κ) :
    multipleOlsEstimate (centeredDesign T z) Y (Sum.inr k) = slopeAdj T Y z k := by
  rw [coef_centered, ofDummies_mulVec]
  rfl

/-- **Lemma 2**: the pooled-slopes estimator is the vector of arm means adjusted with the pooled
slope. -/
theorem betaAdj_eq (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) :
    betaAdj T Y z = WithLp.toLp 2 ![armMean T Y true - (zbarArm T z true - zbar z) ⬝ᵥ
        (fun k ↦ multipleOlsEstimate (centeredDesign T z) Y (Sum.inr k)),
      armMean T Y false - (zbarArm T z false - zbar z) ⬝ᵥ
        fun k ↦ multipleOlsEstimate (centeredDesign T z) Y (Sum.inr k)] := by
  rw [betaAdj]
  congr 1
  by_cases hX : IsUnit (gramMatrix (centeredDesign T z)).det
  · rw [ite_eq_left hX]
    have hX' := (isUnit_centered_iff T z).1 hX
    have h := (scaledCoef_treatment (c := fun _ ↦ 1) (fun _ ↦ one_ne_zero) (T := T) (z := z)
      (by rwa [scaledDesign_one]) Y).1
    rw [scaledCoef_one] at h
    have ht := h true
    have hf := h false
    simp only [adjMean, ite_true, Bool.false_eq_true, ite_false, add_zero] at ht hf
    simp only [coef_centered, ofDummies_mulVec, Sum.elim_inr, Sum.elim_inl]
    ext j
    fin_cases j
    · exact ht
    · exact hf
  · rw [ite_eq_right hX, multipleOlsEstimate_eq_zero hX]
    have h0 : (fun k ↦ (0 : Fin 2 ⊕ κ → ℝ) (Sum.inr k)) = 0 := rfl
    rw [h0, dotProduct_zero, dotProduct_zero, sub_zero, sub_zero]

/-- `ATÊ_adj` is the difference between the two elements of `β̂_adj`. -/
theorem ateAdj_eq_betaAdj (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) :
    ateAdj T Y z = betaAdj T Y z 0 - betaAdj T Y z 1 := by
  rw [ateAdj, betaAdj]
  by_cases hX : IsUnit (gramMatrix (adjDesign T z)).det
  · rw [ite_eq_left hX, ite_eq_left ((isUnit_centered_iff T z).2 hX)]
    simp only [coef_centered, ofDummies_mulVec, Sum.elim_inl, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  · rw [ite_eq_right hX, ite_eq_right fun h ↦ hX ((isUnit_centered_iff T z).1 h)]
    simp [ateUnadj]

/-- **Lemma 3**: the separate-slopes estimator is the vector of arm means, each adjusted with the
slope of the regression in its group. -/
theorem betaInteract_eq {T : ι → Bool} {z : ι → κ → ℝ}
    (hX : IsUnit (gramMatrix (centeredInteractDesign T z)).det) (Y : ι → ℝ) :
    betaInteract T Y z = WithLp.toLp 2
      ![armMean T Y true - (zbarArm T z true - zbar z) ⬝ᵥ slopeArm T Y z true,
        armMean T Y false - (zbarArm T z false - zbar z) ⬝ᵥ slopeArm T Y z false] := by
  have hX' := (isUnit_centeredInteract_iff T z).1 hX
  have ht := interact_group_eq hX' Y true
  have hf := interact_group_eq hX' Y false
  rw [slopeInteract_eq hX'] at ht hf
  simp only [adjMean, ite_true, Bool.false_eq_true, ite_false, add_zero] at ht hf
  have hdot : ∀ v : κ ⊕ κ → ℝ, (Sum.elim (zbar z) 0 : κ ⊕ κ → ℝ) ⬝ᵥ v =
      zbar z ⬝ᵥ fun k ↦ v (Sum.inl k) := fun v ↦ by simp [dotProduct, Fintype.sum_sum_type]
  rw [betaInteract, ite_eq_left hX]
  congr 1
  ext j
  simp only [coef_centeredInteract, ofDummies_mulVec, Sum.elim_inl, hdot]
  fin_cases j
  · exact ht
  · exact hf

/-- When the regressors are collinear, the separate-slopes estimator is the vector of arm means. -/
theorem betaInteract_of_collinear {T : ι → Bool} {z : ι → κ → ℝ}
    (hX : ¬ IsUnit (gramMatrix (centeredInteractDesign T z)).det) (Y : ι → ℝ) :
    betaInteract T Y z = WithLp.toLp 2 ![armMean T Y true, armMean T Y false] := by
  rw [betaInteract, ite_eq_right hX]

/-- `ATÊ_interact` is the difference between the two elements of `β̂_interact`. -/
theorem ateInteract_eq_betaInteract (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) :
    ateInteract T Y z = betaInteract T Y z 0 - betaInteract T Y z 1 := by
  rw [ateInteract, betaInteract]
  by_cases hX : IsUnit (gramMatrix (interactDesign T z)).det
  · rw [ite_eq_left hX, ite_eq_left ((isUnit_centeredInteract_iff T z).2 hX)]
    simp only [coef_centeredInteract, ofDummies_mulVec, Sum.elim_inl, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  · rw [ite_eq_right hX, ite_eq_right fun h ↦ hX ((isUnit_centeredInteract_iff T z).1 h)]
    simp [ateUnadj]

/-- **Lemma 8**: the sandwich variance estimator of `ATÊ_adj` from the regression on `T`, `1 - T`,
`z - z̄`. -/
theorem vAdj_eq (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) :
    vAdj T Y z = hcCovMatrix 0 (centeredDesign T z) Y (Sum.inl 0) (Sum.inl 0) +
      hcCovMatrix 0 (centeredDesign T z) Y (Sum.inl 1) (Sum.inl 1) -
      2 * hcCovMatrix 0 (centeredDesign T z) Y (Sum.inl 0) (Sum.inl 1) := by
  set S := toDummies (zbar z) with hS
  set W := hcCovMatrix 0 (centeredDesign T z) Y with hW
  have hu : IsUnit S.det := isUnit_det_toDummies _
  have h1 : hcCovMatrix 0 (adjDesign T z) Y = S * W * Sᵀ := by
    have h := hcCovMatrix_mul_right 0 (adjDesign T z) hu Y
    rw [hW, centeredDesign_eq, h]
    have ht : S⁻¹ᵀ * Sᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.transpose_one]
    calc _ = (S * S⁻¹) * hcCovMatrix 0 (adjDesign T z) Y * (S⁻¹ᵀ * Sᵀ) := by
          rw [Matrix.mul_nonsing_inv _ hu, ht, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hsymm : W (Sum.inl 1) (Sum.inl 0) = W (Sum.inl 0) (Sum.inl 1) := by
    simp only [hW, hcCovMatrix_def, hcCrossCovMatrix_def]
    rw [← Matrix.transpose_apply (M := (gramMatrix (centeredDesign T z))⁻¹ * _ * _)]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    have hg : (gramMatrix (centeredDesign T z))ᵀ = gramMatrix (centeredDesign T z) := by
      rw [gramMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hm : (hcMeatMatrix 0 (centeredDesign T z) Y Y)ᵀ =
        hcMeatMatrix 0 (centeredDesign T z) Y Y := by
      ext a b
      simp only [Matrix.transpose_apply, hcMeatMatrix_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hg, hm, Matrix.mul_assoc]
  rw [vAdj, h1]
  have hrow : ∀ d, S (Sum.inl 1) d = Sum.elim ![1, -1] 0 d := fun d ↦ rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hrow, Fintype.sum_sum_type,
    Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, hsymm]
  ring

end ExperimentLib.Lin2013
