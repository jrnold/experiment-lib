module

public import ExperimentLib.Statistics.Regression.RandomizedOLSCovariates
public import ExperimentLib.Statistics.Regression.Reparameterization
public import ExperimentLib.Statistics.DesignBased.CompleteRandomizationLimits

/-!
# Lin (2013): the model, the estimators, and their finite-sample form

Lin, "Agnostic Notes on Regression Adjustments to Experimental Data: Reexamining Freedman's
Critique" (arXiv:1208.2301), Section 2, and Lemmas 2 and 3 of the supplement.

`n` subjects have fixed potential outcomes `a i`, `b i` and covariate rows `z i`. A simple random
sample `T` of `nA` subjects gets treatment `A` (`T i = true`), the rest `B`.

## Main definitions

* `observed`, `ate`, `ateUnadj`, `ateAdj`, `ateInteract`: the outcome, the estimand, and the three
  estimators. As in the supplement, an adjusted estimator that cannot be computed because of
  collinearity equals the difference in means.
* `adjDesign`, `interactDesign`: the regressors `(1, T, z)` and `(1, T, z, T (z - z̄))`.
* `vAdj`, `vInteract`: the sandwich variance estimators.

## Main results

* `ateAdj_eq`, `ateInteract_eq`: the adjusted estimators as differences of regression-adjusted
  arm means.

## References

* [lin2013]
-/

@[expose] public section

open Finset ProbabilityTheory ExperimentLib.Statistics.Regression
open scoped Matrix

namespace ExperimentLib.Lin2013

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The observed outcome `Y i = a i * T i + b i * (1 - T i)`. -/
def observed (T : ι → Bool) (a b : ι → ℝ) : ι → ℝ := fun i ↦ if T i then a i else b i

/-- The average treatment effect `ā - b̄`. -/
noncomputable def ate (a b : ι → ℝ) : ℝ := fpMean a - fpMean b

/-- The population mean of the covariates. -/
noncomputable def zbar (z : ι → κ → ℝ) : κ → ℝ := fun k ↦ fpMean fun i ↦ z i k

/-- The mean of the covariates in group `A` (`g = true`) or `B` (`g = false`). -/
noncomputable def zbarArm (T : ι → Bool) (z : ι → κ → ℝ) (g : Bool) : κ → ℝ :=
  fun k ↦ armMean T (fun i ↦ z i k) g

/-- The regressors `1`, `T i`, `z i` of the usual adjustment. -/
def adjDesign (T : ι → Bool) (z : ι → κ → ℝ) : Matrix ι (Fin 2 ⊕ κ) ℝ :=
  Matrix.of fun i ↦ Sum.elim ![1, if T i then 1 else 0] (z i)

/-- The regressors `1`, `T i`, `z i`, `T i * (z i - z̄)` of the interacted adjustment. -/
noncomputable def interactDesign (T : ι → Bool) (z : ι → κ → ℝ) :
    Matrix ι (Fin 2 ⊕ (κ ⊕ κ)) ℝ :=
  Matrix.of fun i ↦ Sum.elim ![1, if T i then 1 else 0]
    (Sum.elim (z i) fun k ↦ if T i then z i k - zbar z k else 0)

/-- The unadjusted estimator, the difference in mean outcomes. -/
noncomputable def ateUnadj (T : ι → Bool) (Y : ι → ℝ) : ℝ := armMean T Y true - armMean T Y false

open Classical in
/-- The usual OLS-adjusted estimator: the coefficient on `T` in the regression of `Y` on `T` and
`z`, or the difference in means if the regressors are collinear. -/
noncomputable def ateAdj (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) : ℝ :=
  if IsUnit (gramMatrix (adjDesign T z)).det then
    multipleOlsEstimate (adjDesign T z) Y (Sum.inl 1) else ateUnadj T Y

open Classical in
/-- The interacted estimator: the coefficient on `T` in the regression of `Y` on `T`, `z`, and
`T (z - z̄)`, or the difference in means if the regressors are collinear. -/
noncomputable def ateInteract (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) : ℝ :=
  if IsUnit (gramMatrix (interactDesign T z)).det then
    multipleOlsEstimate (interactDesign T z) Y (Sum.inl 1) else ateUnadj T Y

/-- The pooled slope vector `Q̂`: the coefficients on `z` in the regression of `Y` on `T` and `z`
(zero if the regressors are collinear). -/
noncomputable def slopeAdj (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) : κ → ℝ :=
  fun k ↦ multipleOlsEstimate (adjDesign T z) Y (Sum.inr k)

/-- The slope vector `Q̂_a` (`g = true`) or `Q̂_b` (`g = false`): the coefficients on `z` in the
regression of `Y` on `z` within the group. -/
noncomputable def slopeArm (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) (g : Bool) : κ → ℝ :=
  armOlsSlope T (fun i ↦ WithLp.toLp 2 (z i)) Y g

/-- The sandwich variance estimator of `ateAdj`. -/
noncomputable def vAdj (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) : ℝ :=
  hcCovMatrix 0 (adjDesign T z) Y (Sum.inl 1) (Sum.inl 1)

/-- The sandwich variance estimator of `ateInteract`. -/
noncomputable def vInteract (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) : ℝ :=
  hcCovMatrix 0 (interactDesign T z) Y (Sum.inl 1) (Sum.inl 1)

section ArmMeans

lemma armMean_congr {T : ι → Bool} {g : Bool} {q r : ι → ℝ} (h : ∀ i, T i = g → q i = r i) :
    armMean T q g = armMean T r g := by
  rw [armMean_def, armMean_def]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ h i (mem_armSet.1 hi)

/-- The unadjusted estimator is `ā_A - b̄_B`. -/
lemma ateUnadj_observed (T : ι → Bool) (a b : ι → ℝ) :
    ateUnadj T (observed T a b) = fpDiffInMeans T a b := by
  rw [ateUnadj, fpDiffInMeans_def]
  congr 1
  · exact armMean_congr fun i hi ↦ by simp [observed, hi]
  · exact armMean_congr fun i hi ↦ by simp [observed, hi]

omit [DecidableEq κ] in
lemma armMean_add_dotProduct {T : ι → Bool} {g : Bool} (hT : (armSet T g).Nonempty) (c : ℝ)
    (z : ι → κ → ℝ) (q : κ → ℝ) :
    armMean T (fun i ↦ c + z i ⬝ᵥ q) g = c + zbarArm T z g ⬝ᵥ q := by
  have hc : ((armSet T g).card : ℝ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
  simp only [armMean_def, zbarArm, dotProduct, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hc]
  congr 1
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

omit [DecidableEq κ] in
/-- If residuals sum to zero over a group, the fitted line passes through the group means. -/
lemma armMean_eq_of_sum_residual {T : ι → Bool} {g : Bool} (hT : (armSet T g).Nonempty)
    {Y : ι → ℝ} {z : ι → κ → ℝ} {c : ℝ} {q : κ → ℝ}
    (h : ∑ i ∈ armSet T g, (Y i - (c + z i ⬝ᵥ q)) = 0) :
    armMean T Y g = c + zbarArm T z g ⬝ᵥ q := by
  rw [← armMean_add_dotProduct hT, armMean_def, armMean_def]
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h
  rw [h]

end ArmMeans

section NormalEquations

lemma sum_mul_residual {D : Type*} [Fintype D] [DecidableEq D] {X : Matrix ι D ℝ}
    (hX : IsUnit (gramMatrix X).det) (Y : ι → ℝ) (d : D) :
    ∑ i, X i d * (Y i - X i ⬝ᵥ multipleOlsEstimate X Y) = 0 := by
  have := congrFun (transpose_mulVec_multipleOlsResidual hX Y) d
  simpa [Matrix.mulVec, dotProduct, multipleOlsResidual_apply] using this

/-- If a column dummy for a group belongs to the span of the regressors through `v`, the group is
nonempty whenever the regressors are not collinear. -/
lemma armSet_nonempty_of_isUnit {D : Type*} [Fintype D] [DecidableEq D] {X : Matrix ι D ℝ}
    (hX : IsUnit (gramMatrix X).det) {T : ι → Bool} {g : Bool} {v : D → ℝ} (hv : v ≠ 0)
    (h : ∀ i, X i ⬝ᵥ v = if T i = g then 1 else 0) : (armSet T g).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hinj := (isUnit_det_gramMatrix_iff_injective X).1 hX
  refine hv (hinj ?_)
  ext i
  rw [Matrix.mulVec_zero]
  have hi : T i ≠ g := fun hi ↦ by
    have : i ∈ armSet T g := mem_armSet.2 hi
    simp [hne] at this
  change X i ⬝ᵥ v = 0
  rw [h, ite_eq_right hi]

lemma sum_armSet_eq_ite (T : ι → Bool) (g : Bool) (r : ι → ℝ) :
    ∑ i ∈ armSet T g, r i = ∑ i, if T i = g then r i else 0 := by
  rw [armSet_def, Finset.sum_filter]

/-- The residuals sum to zero over a group whose dummy is a combination of the regressors. -/
lemma sum_armSet_residual {D : Type*} [Fintype D] [DecidableEq D] {X : Matrix ι D ℝ}
    (hX : IsUnit (gramMatrix X).det) (Y : ι → ℝ) {T : ι → Bool} {g : Bool} {v : D → ℝ}
    (h : ∀ i, X i ⬝ᵥ v = if T i = g then 1 else 0) :
    ∑ i ∈ armSet T g, (Y i - X i ⬝ᵥ multipleOlsEstimate X Y) = 0 := by
  have h1 : ∑ d, v d * ∑ i, X i d * (Y i - X i ⬝ᵥ multipleOlsEstimate X Y) = 0 :=
    Finset.sum_eq_zero fun d _ ↦ by rw [sum_mul_residual hX, mul_zero]
  refine Eq.trans ?_ h1
  rw [sum_armSet_eq_ite]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : (if T i = g then Y i - X i ⬝ᵥ multipleOlsEstimate X Y else 0) =
      (X i ⬝ᵥ v) * (Y i - X i ⬝ᵥ multipleOlsEstimate X Y) := by
    rw [h]; split_ifs <;> simp
  rw [h2]
  simp only [dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

end NormalEquations

/-- Coefficients that pick out the dummy of group `A` or `B` from the regressors `1`, `T`. -/
def dummyCoef (g : Bool) : Fin 2 → ℝ := if g then ![0, 1] else ![1, -1]

lemma dummyCoef_ne_zero (g : Bool) : dummyCoef g ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  cases g <;> simp [dummyCoef] at h1

omit [Fintype ι] [DecidableEq κ] in
lemma adjDesign_dotProduct (T : ι → Bool) (z : ι → κ → ℝ) (i : ι) (c : Fin 2 → ℝ) (q : κ → ℝ) :
    adjDesign T z i ⬝ᵥ Sum.elim c q = (c 0 + if T i then c 1 else 0) + z i ⬝ᵥ q := by
  simp only [adjDesign, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  split_ifs <;> simp

omit [DecidableEq κ] in
lemma interactDesign_dotProduct (T : ι → Bool) (z : ι → κ → ℝ) (i : ι) (c : Fin 2 → ℝ)
    (q r : κ → ℝ) :
    interactDesign T z i ⬝ᵥ Sum.elim c (Sum.elim q r) =
      (c 0 + if T i then c 1 - zbar z ⬝ᵥ r else 0) + z i ⬝ᵥ (q + if T i then r else 0) := by
  simp only [interactDesign, dotProduct, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  split_ifs
  · simp only [Pi.add_apply, mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  · simp

lemma sum_elim_coef {D : Type*} (β : Fin 2 ⊕ D → ℝ) :
    β = Sum.elim (fun j ↦ β (Sum.inl j)) fun d ↦ β (Sum.inr d) := by
  ext (j | d) <;> rfl

/-- The mean of `Y` over a group, adjusted with the slope `q` for the difference between the group's
and the population's covariate means. -/
noncomputable def adjMean (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) (g : Bool) (q : κ → ℝ) : ℝ :=
  armMean T Y g - (zbarArm T z g - zbar z) ⬝ᵥ q

section Weighted

/-- The regressors `(1, T, z)` with the rows of group `g` multiplied by `c g`. Least squares on the
scaled rows is weighted least squares with weights `c g ^ 2`. -/
def scaledDesign (c : Bool → ℝ) (T : ι → Bool) (z : ι → κ → ℝ) : Matrix ι (Fin 2 ⊕ κ) ℝ :=
  Matrix.of fun i d ↦ c (T i) * adjDesign T z i d

/-- The outcomes with those of group `g` multiplied by `c g`. -/
def scaledOutcome (c : Bool → ℝ) (T : ι → Bool) (Y : ι → ℝ) : ι → ℝ := fun i ↦ c (T i) * Y i

/-- The coefficients in the regression of `Y` on `T` and `z` with weights `c g ^ 2`. -/
noncomputable def scaledCoef (c : Bool → ℝ) (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) :
    Fin 2 ⊕ κ → ℝ :=
  multipleOlsEstimate (scaledDesign c T z) (scaledOutcome c T Y)

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
lemma scaledDesign_one (T : ι → Bool) (z : ι → κ → ℝ) :
    scaledDesign (fun _ ↦ 1) T z = adjDesign T z := by
  ext i d; simp [scaledDesign]

lemma scaledCoef_one (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) :
    scaledCoef (fun _ ↦ 1) T Y z = multipleOlsEstimate (adjDesign T z) Y := by
  have : scaledOutcome (fun _ ↦ 1) T Y = Y := by ext i; simp [scaledOutcome]
  rw [scaledCoef, scaledDesign_one, this]

/-- The coefficient on `T` in the weighted regression of `Y` on `T` and `z` is a difference of arm
means adjusted with the pooled slope. -/
theorem scaledCoef_treatment {c : Bool → ℝ} (hc : ∀ g, c g ≠ 0) {T : ι → Bool} {z : ι → κ → ℝ}
    (hX : IsUnit (gramMatrix (scaledDesign c T z)).det) (Y : ι → ℝ) :
    (∀ g, scaledCoef c T Y z (Sum.inl 0) + (if g then scaledCoef c T Y z (Sum.inl 1) else 0) +
        zbar z ⬝ᵥ (fun k ↦ scaledCoef c T Y z (Sum.inr k)) =
      adjMean T Y z g fun k ↦ scaledCoef c T Y z (Sum.inr k)) ∧
    scaledCoef c T Y z (Sum.inl 1) =
      (adjMean T Y z true fun k ↦ scaledCoef c T Y z (Sum.inr k)) -
        adjMean T Y z false fun k ↦ scaledCoef c T Y z (Sum.inr k) := by
  set β := scaledCoef c T Y z with hβ
  have hdot : ∀ i v, scaledDesign c T z i ⬝ᵥ v = c (T i) * (adjDesign T z i ⬝ᵥ v) := fun i v ↦ by
    simp only [scaledDesign, dotProduct, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  have hrow : ∀ i, adjDesign T z i ⬝ᵥ β = (β (Sum.inl 0) + if T i then β (Sum.inl 1) else 0) +
      z i ⬝ᵥ fun k ↦ β (Sum.inr k) := fun i ↦ by
    conv_lhs => rw [sum_elim_coef β]
    exact adjDesign_dotProduct T z i _ _
  have hd : ∀ g i, scaledDesign c T z i ⬝ᵥ ((c g)⁻¹ • Sum.elim (dummyCoef g) 0) =
      if T i = g then 1 else 0 := fun g i ↦ by
    rw [dotProduct_smul, hdot, adjDesign_dotProduct]
    have h1 := hc true
    have h2 := hc false
    cases g <;> cases T i <;> simp [dummyCoef, h1, h2]
  have hmean : ∀ g : Bool, armMean T Y g = (β (Sum.inl 0) + if g then β (Sum.inl 1) else 0) +
      zbarArm T z g ⬝ᵥ fun k ↦ β (Sum.inr k) := by
    intro g
    have hne : (armSet T g).Nonempty := armSet_nonempty_of_isUnit hX
      (v := (c g)⁻¹ • Sum.elim (dummyCoef g) 0)
      (smul_ne_zero (inv_ne_zero (hc g)) fun h ↦
        dummyCoef_ne_zero g (funext fun j ↦ congrFun h (Sum.inl j))) (hd g)
    refine armMean_eq_of_sum_residual hne ?_
    have h1 := sum_armSet_residual hX (scaledOutcome c T Y) (hd g)
    have h2 : ∑ i ∈ armSet T g, (scaledOutcome c T Y i - scaledDesign c T z i ⬝ᵥ
        multipleOlsEstimate (scaledDesign c T z) (scaledOutcome c T Y)) =
        c g * ∑ i ∈ armSet T g, (Y i - ((β (Sum.inl 0) + if g then β (Sum.inl 1) else 0) +
          z i ⬝ᵥ fun k ↦ β (Sum.inr k))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have h3 := hrow i
      rw [mem_armSet.1 hi] at h3
      change scaledOutcome c T Y i - scaledDesign c T z i ⬝ᵥ β = _
      rw [hdot, h3, scaledOutcome, mem_armSet.1 hi]
      ring
    rw [h2] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hc g)
  have hgrp : ∀ g : Bool, β (Sum.inl 0) + (if g then β (Sum.inl 1) else 0) +
      zbar z ⬝ᵥ (fun k ↦ β (Sum.inr k)) = adjMean T Y z g fun k ↦ β (Sum.inr k) := fun g ↦ by
    rw [adjMean, hmean g, sub_dotProduct]
    ring
  refine ⟨hgrp, ?_⟩
  rw [← hgrp true, ← hgrp false]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

end Weighted

/-- The usual adjusted estimator, when it can be computed, is a difference of arm means adjusted
with the pooled slope (supplement, Lemma 2). -/
theorem ateAdj_eq {T : ι → Bool} {z : ι → κ → ℝ} (hX : IsUnit (gramMatrix (adjDesign T z)).det)
    (Y : ι → ℝ) :
    ateAdj T Y z = adjMean T Y z true (slopeAdj T Y z) - adjMean T Y z false (slopeAdj T Y z) := by
  have h := (scaledCoef_treatment (c := fun _ ↦ 1) (fun _ ↦ one_ne_zero) (T := T) (z := z)
    (by rwa [scaledDesign_one]) Y).2
  rw [scaledCoef_one] at h
  rw [ateAdj, ite_eq_left hX, h]
  rfl

/-- The slopes within the groups, read off the coefficients of the interacted regression. -/
noncomputable def slopeInteract (T : ι → Bool) (Y : ι → ℝ) (z : ι → κ → ℝ) (g : Bool) : κ → ℝ :=
  fun k ↦ multipleOlsEstimate (interactDesign T z) Y (Sum.inr (Sum.inl k)) +
    if g then multipleOlsEstimate (interactDesign T z) Y (Sum.inr (Sum.inr k)) else 0

/-- The arm means adjusted with the slope of each group, in terms of the coefficients of the
interacted regression. -/
theorem interact_group_eq {T : ι → Bool} {z : ι → κ → ℝ}
    (hX : IsUnit (gramMatrix (interactDesign T z)).det) (Y : ι → ℝ) (g : Bool) :
    multipleOlsEstimate (interactDesign T z) Y (Sum.inl 0) +
        (if g then multipleOlsEstimate (interactDesign T z) Y (Sum.inl 1) else 0) +
        zbar z ⬝ᵥ (fun k ↦ multipleOlsEstimate (interactDesign T z) Y (Sum.inr (Sum.inl k))) =
      adjMean T Y z g (slopeInteract T Y z g) := by
  set β := multipleOlsEstimate (interactDesign T z) Y with hβ
  set r : κ → ℝ := fun k ↦ β (Sum.inr (Sum.inr k)) with hr
  have hsl : ∀ g k, slopeInteract T Y z g k = β (Sum.inr (Sum.inl k)) + if g then r k else 0 :=
    fun _ _ ↦ rfl
  have hrow : ∀ i, interactDesign T z i ⬝ᵥ β =
      (β (Sum.inl 0) + if T i then β (Sum.inl 1) - zbar z ⬝ᵥ r else 0) +
        z i ⬝ᵥ slopeInteract T Y z (T i) := fun i ↦ by
    have hsplit : β = Sum.elim (fun j ↦ β (Sum.inl j))
        (Sum.elim (fun k ↦ β (Sum.inr (Sum.inl k))) r) := by
      ext (j | k | k) <;> rfl
    conv_lhs => rw [hsplit]
    rw [interactDesign_dotProduct]
    congr 2
    ext k
    rw [hsl]
    cases T i <;> simp
  have hd : ∀ g i, interactDesign T z i ⬝ᵥ Sum.elim (dummyCoef g) (Sum.elim 0 0) =
      if T i = g then 1 else 0 := fun g i ↦ by
    rw [interactDesign_dotProduct]
    cases g <;> cases T i <;> simp [dummyCoef]
  have hmean : ∀ g : Bool, armMean T Y g =
      (β (Sum.inl 0) + if g then β (Sum.inl 1) - zbar z ⬝ᵥ r else 0) +
        zbarArm T z g ⬝ᵥ slopeInteract T Y z g := by
    intro g
    have hne : (armSet T g).Nonempty := armSet_nonempty_of_isUnit hX
      (v := Sum.elim (dummyCoef g) (Sum.elim 0 0))
      (fun h ↦ dummyCoef_ne_zero g (funext fun j ↦ congrFun h (Sum.inl j))) (hd g)
    refine armMean_eq_of_sum_residual hne ?_
    refine Eq.trans ?_ (sum_armSet_residual hX Y (hd g))
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← hβ, hrow, mem_armSet.1 hi]
  have hq : slopeInteract T Y z g =
      (fun k ↦ β (Sum.inr (Sum.inl k))) + if g then r else 0 := by
    ext k; cases g <;> simp [hsl]
  rw [adjMean, hmean g, sub_dotProduct, hq, dotProduct_add]
  cases g <;> simp <;> ring

/-- The interacted estimator, when it can be computed, is a difference of arm means adjusted with
the slope of each group. -/
theorem ateInteract_eq' {T : ι → Bool} {z : ι → κ → ℝ}
    (hX : IsUnit (gramMatrix (interactDesign T z)).det) (Y : ι → ℝ) :
    ateInteract T Y z =
      adjMean T Y z true (slopeInteract T Y z true) -
        adjMean T Y z false (slopeInteract T Y z false) := by
  rw [ateInteract, ite_eq_left hX, ← interact_group_eq hX, ← interact_group_eq hX]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

section Reparameterization

/-- The change of regressors from `(1, T, z, T z)` to `(1, T, z, T (z - z̄))`. -/
noncomputable def centering (z : ι → κ → ℝ) : Matrix (Fin 2 ⊕ (κ ⊕ κ)) (Fin 2 ⊕ (κ ⊕ κ)) ℝ :=
  1 - Matrix.vecMulVec (Pi.single (Sum.inl 1) 1) (Sum.elim 0 (Sum.elim 0 (zbar z)))

lemma centering_mul (z : ι → κ → ℝ) : centering z *
    (1 + Matrix.vecMulVec (Pi.single (Sum.inl 1) 1) (Sum.elim 0 (Sum.elim 0 (zbar z)))) = 1 := by
  rw [centering, sub_mul, one_mul, mul_add, mul_one, Matrix.vecMulVec_mul_vecMulVec]
  simp

lemma isUnit_det_centering (z : ι → κ → ℝ) : IsUnit (centering z).det :=
  Matrix.isUnit_det_of_right_inverse (centering_mul z)

lemma interactDesign_eq (T : ι → Bool) (z : ι → κ → ℝ) :
    interactDesign T z = interactionDesign T (fun i ↦ WithLp.toLp 2 (z i)) * centering z := by
  ext i d
  rw [centering, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.sub_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec_single_one]
  rcases d with d | k | k
  · fin_cases d <;> simp [interactDesign]
  · simp [interactDesign]
  · simp only [interactDesign, Matrix.of_apply, Sum.elim_inr, interactionDesign_apply_inr_inr,
      Matrix.col_apply, interactionDesign_apply_inl_one]
    split_ifs <;> simp

/-- The coefficients of the interacted regression are the slopes of the separate regressions. -/
theorem slopeInteract_eq {T : ι → Bool} {z : ι → κ → ℝ}
    (hX : IsUnit (gramMatrix (interactDesign T z)).det) (Y : ι → ℝ) (g : Bool) :
    slopeInteract T Y z g = slopeArm T Y z g := by
  have hX' : IsUnit (gramMatrix (interactionDesign T fun i ↦ WithLp.toLp 2 (z i))).det := by
    rwa [interactDesign_eq, isUnit_det_gramMatrix_mul_right_iff _ (isUnit_det_centering z)] at hX
  have hcoef : ∀ k, multipleOlsEstimate (interactDesign T z) Y (Sum.inr k) =
      multipleOlsEstimate (interactionDesign T fun i ↦ WithLp.toLp 2 (z i)) Y (Sum.inr k) := by
    intro k
    rw [interactDesign_eq, multipleOlsEstimate_mul_right _ (isUnit_det_centering z),
      Matrix.inv_eq_right_inv (centering_mul z), Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec]
    simp
  ext k
  rw [slopeInteract, hcoef, hcoef, multipleOlsEstimate_interactionDesign_inr_inl hX',
    multipleOlsEstimate_interactionDesign_inr_inr hX']
  cases g <;> simp [slopeArm]

/-- The interacted estimator, when it can be computed, is a difference of arm means, each adjusted
with the slope of a separate regression in its group (supplement, Lemma 3). -/
theorem ateInteract_eq {T : ι → Bool} {z : ι → κ → ℝ}
    (hX : IsUnit (gramMatrix (interactDesign T z)).det) (Y : ι → ℝ) :
    ateInteract T Y z =
      adjMean T Y z true (slopeArm T Y z true) - adjMean T Y z false (slopeArm T Y z false) := by
  rw [ateInteract_eq' hX, slopeInteract_eq hX, slopeInteract_eq hX]

end Reparameterization

end ExperimentLib.Lin2013
