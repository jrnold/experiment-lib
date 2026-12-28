module

public import ExperimentLib.Papers.Lin2013.Examples

/-!
# Lin (2013): the bias of the adjusted estimators can diverge

Section 6 of Lin (arXiv:1208.2301) says that the biases of `ATÊ_adj` and `ATÊ_interact` are of order
`1 / n`. Under Conditions 1-3 this fails: in the populations `biasS` one assignment out of
`n.choose nA` leaves almost no variation of the covariate within either group. The slope is then so
large that this single assignment pushes both biases to `-∞`.

## Main definitions

* `sumSq`, `sumProd`: within-group sums of squares and of products.
* `biasS`: the counterexample.

## Main results

* `slopeAdj_mul`, `slopeInteract_mul`: the normal equations for a single covariate.
* `biasS_conditions`, `tendsto_bias_adj`, `tendsto_bias_interact`.

## References

* [lin2013]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.DesignBased
open scoped Matrix Topology Matrix.Norms.Elementwise

namespace ExperimentLib.Lin2013

section OneCovariate

variable {ι : Type*} [Fintype ι]

/-- The sum of squared deviations of `w` from its mean in group `g`. -/
noncomputable def sumSq (T : ι → Bool) (w : ι → ℝ) (g : Bool) : ℝ :=
  ∑ i ∈ armSet T g, (w i - armMean T w g) ^ 2

/-- The sum of products of `Y` and the deviations of `w` from its mean in group `g`. -/
noncomputable def sumProd (T : ι → Bool) (w Y : ι → ℝ) (g : Bool) : ℝ :=
  ∑ i ∈ armSet T g, (w i - armMean T w g) * Y i

lemma sum_dev (T : ι → Bool) (w : ι → ℝ) (g : Bool) :
    ∑ i ∈ armSet T g, (w i - armMean T w g) = 0 := by
  rcases (armSet T g).eq_empty_or_nonempty with h | h
  · simp [h]
  · have hc : ((armSet T g).card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, armMean_def,
      mul_div_cancel₀ _ hc, sub_self]

lemma sum_dev_mul_residual (T : ι → Bool) (w Y : ι → ℝ) (g : Bool) (c q : ℝ) :
    ∑ i ∈ armSet T g, (w i - armMean T w g) * (Y i - (c + w i * q)) =
      sumProd T w Y g - q * sumSq T w g := by
  have h : ∀ i, (w i - armMean T w g) * (Y i - (c + w i * q)) =
      (w i - armMean T w g) * Y i - q * (w i - armMean T w g) ^ 2 -
        (c + armMean T w g * q) * (w i - armMean T w g) := fun i ↦ by ring
  simp only [h]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_dev,
    mul_zero, sub_zero]
  rfl

lemma sum_dev_mul_eq (T : ι → Bool) (w r : ι → ℝ) (g : Bool) (h : ∑ i ∈ armSet T g, r i = 0) :
    ∑ i ∈ armSet T g, (w i - armMean T w g) * r i = ∑ i ∈ armSet T g, w i * r i := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero, sub_zero]

lemma sum_eq_arms (T : ι → Bool) (q : ι → ℝ) :
    ∑ i, q i = ∑ i ∈ armSet T true, q i + ∑ i ∈ armSet T false, q i := by
  rw [sum_armSet_eq_ite, sum_armSet_eq_ite, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by cases T i <;> simp

variable {T : ι → Bool} {z : ι → Unit → ℝ}

/-- The normal equation for the pooled slope with one covariate. -/
theorem slopeAdj_mul (hX : IsUnit (gramMatrix (adjDesign T z)).det) (Y : ι → ℝ) :
    slopeAdj T Y z () * (sumSq T (fun i ↦ z i ()) true + sumSq T (fun i ↦ z i ()) false) =
      sumProd T (fun i ↦ z i ()) Y true + sumProd T (fun i ↦ z i ()) Y false := by
  set β := multipleOlsEstimate (adjDesign T z) Y with hβ
  have hrow : ∀ g, ∀ i ∈ armSet T g, Y i - adjDesign T z i ⬝ᵥ β =
      Y i - ((β (Sum.inl 0) + if g then β (Sum.inl 1) else 0) + z i () * slopeAdj T Y z ()) := by
    intro g i hi
    conv_lhs => rw [sum_elim_coef β]
    rw [adjDesign_dotProduct, mem_armSet.1 hi]
    simp [dotProduct, slopeAdj, hβ]
  have hd : ∀ g, ∑ i ∈ armSet T g, (Y i - adjDesign T z i ⬝ᵥ β) = 0 := fun g ↦
    sum_armSet_residual hX Y (v := Sum.elim (dummyCoef g) 0) fun i ↦ by
      rw [adjDesign_dotProduct]
      cases g <;> cases T i <;> simp [dummyCoef]
  have h1 := sum_mul_residual hX Y (Sum.inr ())
  have h2 : ∀ i, adjDesign T z i (Sum.inr ()) = z i () := fun i ↦ rfl
  simp only [h2] at h1
  rw [sum_eq_arms T, ← sum_dev_mul_eq _ _ _ _ (hd true), ← sum_dev_mul_eq _ _ _ _ (hd false),
    Finset.sum_congr rfl fun i hi ↦ by rw [hrow true i hi],
    Finset.sum_congr (s₁ := armSet T false) rfl fun i hi ↦ by rw [hrow false i hi],
    sum_dev_mul_residual, sum_dev_mul_residual] at h1
  linarith

/-- The normal equation for the slope in group `A` with one covariate. -/
theorem slopeInteract_mul (hX : IsUnit (gramMatrix (interactDesign T z)).det) (Y : ι → ℝ) :
    slopeInteract T Y z true () * sumSq T (fun i ↦ z i ()) true =
      sumProd T (fun i ↦ z i ()) Y true := by
  set β := multipleOlsEstimate (interactDesign T z) Y with hβ
  have hcoef : β = Sum.elim (fun j ↦ β (Sum.inl j)) (Sum.elim (fun k ↦ β (Sum.inr (Sum.inl k)))
      fun k ↦ β (Sum.inr (Sum.inr k))) := by
    ext (j | k | k) <;> rfl
  have hrow : ∀ i ∈ armSet T true, Y i - interactDesign T z i ⬝ᵥ β =
      Y i - ((β (Sum.inl 0) + (β (Sum.inl 1) - zbar z ⬝ᵥ fun k ↦ β (Sum.inr (Sum.inr k)))) +
        z i () * slopeInteract T Y z true ()) := by
    intro i hi
    conv_lhs => rw [hcoef]
    rw [interactDesign_dotProduct, mem_armSet.1 hi]
    simp [dotProduct, slopeInteract, hβ]
  have hd : ∑ i ∈ armSet T true, (Y i - interactDesign T z i ⬝ᵥ β) = 0 :=
    sum_armSet_residual hX Y (v := Sum.elim (dummyCoef true) (Sum.elim 0 0)) fun i ↦ by
      rw [interactDesign_dotProduct]
      cases T i <;> simp [dummyCoef]
  have h1 := sum_mul_residual hX Y (Sum.inr (Sum.inr ()))
  have h2 : ∀ i, interactDesign T z i (Sum.inr (Sum.inr ())) * (Y i - interactDesign T z i ⬝ᵥ β) =
      if T i = true then (z i () - zbar z ()) * (Y i - interactDesign T z i ⬝ᵥ β) else 0 := by
    intro i
    simp only [interactDesign, Matrix.of_apply, Sum.elim_inr, ite_mul, zero_mul]
  rw [← hβ] at h1
  simp only [h2] at h1
  rw [← sum_armSet_eq_ite T true
    fun i ↦ (z i () - zbar z ()) * (Y i - interactDesign T z i ⬝ᵥ β)] at h1
  have h3 : ∑ i ∈ armSet T true, z i () * (Y i - interactDesign T z i ⬝ᵥ β) = 0 := by
    simp only [sub_mul _ (zbar z ()), Finset.sum_sub_distrib, ← Finset.mul_sum, hd, mul_zero,
      sub_zero] at h1
    exact h1
  rw [← sum_dev_mul_eq _ _ _ _ hd, Finset.sum_congr rfl fun i hi ↦ by rw [hrow i hi],
    sum_dev_mul_residual] at h3
  linarith

/-- If the outcomes of a group are zero, so is its slope. -/
lemma slopeInteract_false_eq_zero (hX : IsUnit (gramMatrix (interactDesign T z)).det)
    {Y : ι → ℝ} (hY : ∀ i, T i = false → Y i = 0) : slopeInteract T Y z false = 0 := by
  rw [slopeInteract_eq hX, slopeArm, armOlsSlope_def]
  have : (fun j : {i // T i = false} ↦ Y j.val) = 0 := funext fun j ↦ hY j j.2
  ext k
  rw [this, multipleOlsEstimate_def]
  simp

/-- The regressors are not collinear if the covariate varies within group `A` and group `B` is
not empty. -/
lemma isUnit_adj_of_varies {i j k : ι} (hi : T i = true) (hj : T j = true) (hk : T k = false)
    (hij : z i () ≠ z j ()) : IsUnit (gramMatrix (adjDesign T z)).det := by
  rw [isUnit_det_gramMatrix_iff_injective, ← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  intro v hv
  have hrow : ∀ m, (v (Sum.inl 0) + if T m then v (Sum.inl 1) else 0) +
      z m () * v (Sum.inr ()) = 0 := fun m ↦ by
    have h : adjDesign T z m ⬝ᵥ v = 0 := congrFun hv m
    rw [sum_elim_coef v, adjDesign_dotProduct] at h
    simpa [dotProduct] using h
  have h1 := hrow i
  have h2 := hrow j
  have h3 := hrow k
  simp only [hi, hj, hk, ite_true, Bool.false_eq_true, ite_false, add_zero] at h1 h2 h3
  have h4 : v (Sum.inr ()) = 0 := by
    have : (z i () - z j ()) * v (Sum.inr ()) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hij)
  rw [h4] at h1 h3
  ext (m | m)
  · fin_cases m
    · simpa using h3
    · have : v (Sum.inl 0) = 0 := by simpa using h3
      simpa [this] using h1
  · exact h4

/-- The regressors of the interacted regression are not collinear if the covariate varies within
both groups. -/
lemma isUnit_interact_of_varies {i j k l : ι} (hi : T i = true) (hj : T j = true)
    (hk : T k = false) (hl : T l = false) (hij : z i () ≠ z j ()) (hkl : z k () ≠ z l ()) :
    IsUnit (gramMatrix (interactDesign T z)).det := by
  rw [isUnit_det_gramMatrix_iff_injective, ← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  intro v hv
  have hcoef : v = Sum.elim (fun j ↦ v (Sum.inl j)) (Sum.elim (fun k ↦ v (Sum.inr (Sum.inl k)))
      fun k ↦ v (Sum.inr (Sum.inr k))) := by
    ext (j | k | k) <;> rfl
  have hrow : ∀ m, (v (Sum.inl 0) +
      if T m then v (Sum.inl 1) - zbar z () * v (Sum.inr (Sum.inr ())) else 0) +
      z m () * (v (Sum.inr (Sum.inl ())) + if T m then v (Sum.inr (Sum.inr ())) else 0) = 0 := by
    intro m
    have h : interactDesign T z m ⬝ᵥ v = 0 := congrFun hv m
    rw [hcoef, interactDesign_dotProduct] at h
    cases hm : T m <;> simpa [dotProduct, hm] using h
  have h1 := hrow i
  have h2 := hrow j
  have h3 := hrow k
  have h4 := hrow l
  simp only [hi, hj, hk, hl, ite_true, Bool.false_eq_true, ite_false, add_zero] at h1 h2 h3 h4
  have h5 : v (Sum.inr (Sum.inl ())) = 0 := by
    have : (z k () - z l ()) * v (Sum.inr (Sum.inl ())) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hkl)
  have h6 : v (Sum.inr (Sum.inr ())) = 0 := by
    rw [h5] at h1 h2
    have : (z i () - z j ()) * v (Sum.inr (Sum.inr ())) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hij)
  have h7 : v (Sum.inl 0) = 0 := by rw [h5] at h3; linarith
  have h8 : v (Sum.inl 1) = 0 := by rw [h5, h6, h7] at h1; linarith
  ext (m | m | m)
  · fin_cases m
    · exact h7
    · exact h8
  · exact h5
  · exact h6

end OneCovariate

section Estimators

variable {ι : Type*} [Fintype ι] {T : ι → Bool} {z : ι → Unit → ℝ} {Y : ι → ℝ}

lemma abs_armMean_le {q : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |q i| ≤ B) (g : Bool) :
    |armMean T q g| ≤ B := by
  rw [armMean_def, abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ (by positivity) hB ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma abs_fpMean_le {q : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |q i| ≤ B) : |fpMean q| ≤ B := by
  rw [fpMean_def, abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ (by positivity) hB ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.card_univ]

lemma adjMean_unit (g : Bool) (q : Unit → ℝ) : adjMean T Y z g q =
    armMean T Y g - (armMean T (fun i ↦ z i ()) g - fpMean fun i ↦ z i ()) * q () := by
  simp [adjMean, dotProduct, zbarArm, zbar]

/-- Both adjusted estimators are bounded when the slopes are. The outcomes of group `B` are
zero. -/
lemma abs_estimators_le (hY : ∀ i, T i = false → Y i = 0) (hY1 : ∀ i, |Y i| ≤ 1)
    (hz : ∀ i, |z i ()| ≤ 2) (hS : 1 ≤ sumSq T (fun i ↦ z i ()) true)
    (hP : |sumProd T (fun i ↦ z i ()) Y true| ≤ 4) :
    ateAdj T Y z ≤ 17 ∧ ateInteract T Y z ≤ 17 := by
  have hA := abs_le.1 (abs_armMean_le (T := T) zero_le_one hY1 true)
  have hB : armMean T Y false = 0 := by
    rw [armMean_def, Finset.sum_eq_zero fun i hi ↦ hY i (mem_armSet.1 hi), zero_div]
  have hzA := abs_le.1 (abs_armMean_le (T := T) zero_le_two hz true)
  have hzB := abs_le.1 (abs_armMean_le (T := T) zero_le_two hz false)
  have hzm := abs_le.1 (abs_fpMean_le zero_le_two hz)
  have hun : ateUnadj T Y ≤ 17 := by rw [ateUnadj, hB]; linarith
  have hslope : ∀ q s : ℝ, 1 ≤ s → q * s = sumProd T (fun i ↦ z i ()) Y true → |q| ≤ 4 := by
    intro q s hs hq
    rw [← hq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ s)] at hP
    nlinarith [abs_nonneg q]
  have hprod : ∀ d q : ℝ, |d| ≤ 4 → |q| ≤ 4 → |d * q| ≤ 16 := fun d q hd hq ↦ by
    rw [abs_mul]; nlinarith [abs_nonneg d, abs_nonneg q]
  constructor
  · by_cases hX : IsUnit (gramMatrix (adjDesign T z)).det
    · have hq := slopeAdj_mul hX Y
      have hP0 : sumProd T (fun i ↦ z i ()) Y false = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hY i (mem_armSet.1 hi), mul_zero]
      have hS0 : 0 ≤ sumSq T (fun i ↦ z i ()) false := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      rw [hP0, add_zero] at hq
      have h1 := hslope _ _ (by linarith) hq
      rw [ateAdj_eq hX, adjMean_unit, adjMean_unit, hB]
      have h2 := abs_le.1 (hprod (armMean T (fun i ↦ z i ()) true -
        armMean T (fun i ↦ z i ()) false) _ (abs_le.2 ⟨by linarith, by linarith⟩) h1)
      linarith
    · rwa [ateAdj, ite_eq_right hX]
  · by_cases hX : IsUnit (gramMatrix (interactDesign T z)).det
    · have h1 := hslope _ _ hS (slopeInteract_mul hX Y)
      rw [ateInteract_eq' hX, slopeInteract_false_eq_zero hX hY, adjMean_unit, adjMean_unit, hB]
      have h2 := abs_le.1 (hprod (armMean T (fun i ↦ z i ()) true - fpMean fun i ↦ z i ()) _
        (abs_le.2 ⟨by linarith, by linarith⟩) h1)
      simp only [Pi.zero_apply, mul_zero, sub_zero]
      linarith
    · rwa [ateInteract, ite_eq_right hX]

/-- If all outcomes are zero, so are the estimators. -/
lemma estimators_zero (T : ι → Bool) (z : ι → Unit → ℝ) :
    ateAdj T 0 z = 0 ∧ ateInteract T 0 z = 0 := by
  have h : ateUnadj T (0 : ι → ℝ) = 0 := by simp [ateUnadj, armMean_def]
  constructor
  · rw [ateAdj, h]; split_ifs <;> simp
  · rw [ateInteract, h]; split_ifs <;> simp

/-- When the covariate hardly varies within the groups, the adjusted estimators are large and
negative. -/
lemma estimators_le_of_clustered {ε : ℝ} (hε : 0 < ε) (hY : ∀ i, T i = false → Y i = 0)
    (hY1 : ∀ i, |Y i| ≤ 1) (hXa : IsUnit (gramMatrix (adjDesign T z)).det)
    (hXi : IsUnit (gramMatrix (interactDesign T z)).det)
    (hSA : sumSq T (fun i ↦ z i ()) true ≤ ε ^ 2) (hSB : sumSq T (fun i ↦ z i ()) false ≤ ε ^ 2)
    (hP : ε / 2 ≤ sumProd T (fun i ↦ z i ()) Y true)
    (hzA : 1 ≤ armMean T (fun i ↦ z i ()) true) (hzB : armMean T (fun i ↦ z i ()) false ≤ -1)
    (hzm : fpMean (fun i ↦ z i ()) ≤ 0) :
    ateAdj T Y z ≤ 1 - 1 / (2 * ε) ∧ ateInteract T Y z ≤ 1 - 1 / (2 * ε) := by
  have hA := abs_le.1 (abs_armMean_le (T := T) zero_le_one hY1 true)
  have hB : armMean T Y false = 0 := by
    rw [armMean_def, Finset.sum_eq_zero fun i hi ↦ hY i (mem_armSet.1 hi), zero_div]
  have hP0 : sumProd T (fun i ↦ z i ()) Y false = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hY i (mem_armSet.1 hi), mul_zero]
  have hS0 : ∀ g, 0 ≤ sumSq T (fun i ↦ z i ()) g := fun g ↦
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  -- A lower bound for a slope from its normal equation.
  have hslope : ∀ q s c : ℝ, 0 < c → 0 ≤ s → s ≤ c * ε ^ 2 → ε / 2 ≤ q * s →
      1 / (2 * c * ε) ≤ q := by
    intro q s c hc hs hs2 hq
    have hq0 : 0 < q := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hs
      linarith
    have h1 : ε / 2 ≤ q * (c * ε ^ 2) := hq.trans (by gcongr)
    rw [div_le_iff₀ (by positivity)]
    have h2 : ε * (1 / 2) ≤ ε * (q * c * ε) := by linarith
    have := le_of_mul_le_mul_left h2 hε
    linarith
  constructor
  · have hq := slopeAdj_mul hXa Y
    rw [hP0, add_zero] at hq
    have h1 := hslope (slopeAdj T Y z ()) _ 2 two_pos (add_nonneg (hS0 true) (hS0 false))
      (by linarith) (by rw [hq]; exact hP)
    have h0 : 0 < 1 / (2 * 2 * ε) := by positivity
    have h2 : 2 * (1 / (2 * 2 * ε)) ≤ (armMean T (fun i ↦ z i ()) true -
        armMean T (fun i ↦ z i ()) false) * slopeAdj T Y z () := by
      refine mul_le_mul (by linarith) h1 h0.le (by linarith)
    have h3 : 2 * (1 / (2 * 2 * ε)) = 1 / (2 * ε) := by field_simp
    rw [ateAdj_eq hXa, adjMean_unit, adjMean_unit, hB]
    linarith
  · have hq := slopeInteract_mul hXi Y
    have h1 := hslope (slopeInteract T Y z true ()) _ 1 one_pos (hS0 true) (by linarith)
      (by rw [hq]; exact hP)
    rw [mul_one] at h1
    have h0 : 0 < 1 / (2 * ε) := by positivity
    have h2 : 1 * (1 / (2 * ε)) ≤ (armMean T (fun i ↦ z i ()) true - fpMean fun i ↦ z i ()) *
        slopeInteract T Y z true () := mul_le_mul (by linarith) h1 h0.le (by linarith)
    rw [ateInteract_eq' hXi, slopeInteract_false_eq_zero hXi hY, adjMean_unit, adjMean_unit, hB]
    simp only [Pi.zero_apply, mul_zero, sub_zero]
    linarith

end Estimators

section Counterexample

/-- The size of the perturbation: `1 / (n * n.choose (n / 2))`. -/
noncomputable def biasEps (n : ℕ) : ℝ := 1 / ((n : ℝ) * (n.choose (n / 2) : ℝ))

/-- The covariate: `1` for the first `n / 2` subjects and `-1` for the others, except that the
first and the last subject are moved outward by `biasEps n`. -/
noncomputable def biasZ (n : ℕ) (i : Fin n) : ℝ :=
  (if (i : ℕ) < n / 2 then 1 else -1) +
    biasEps n * ((if (i : ℕ) = 0 then 1 else 0) - if (i : ℕ) = n - 1 then 1 else 0)

/-- The counterexample: `a` is `1` for the first subject and `0` for the others, `b` is `0`, and
half of the subjects are assigned to group `A`. -/
noncomputable def biasS : Populations Unit where
  a _ i := if (i : ℕ) = 0 then 1 else 0
  b _ _ := 0
  z n i _ := biasZ n i
  nA n := n / 2
  nA_le n := Nat.div_le_self n 2

lemma biasEps_nonneg (n : ℕ) : 0 ≤ biasEps n := by unfold biasEps; positivity

lemma choose_half_pos (n : ℕ) : (1 : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
  exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)

lemma biasEps_le (n : ℕ) : biasEps n ≤ 1 / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [biasEps]
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    unfold biasEps
    gcongr
    nlinarith [choose_half_pos n]

lemma biasEps_le_one (n : ℕ) : biasEps n ≤ 1 := by
  refine (biasEps_le n).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (div_le_one (by linarith)).2 this

lemma abs_biasZ_le (n : ℕ) (i : Fin n) : |biasZ n i| ≤ 2 := by
  have h0 := biasEps_nonneg n
  have h1 := biasEps_le_one n
  rw [abs_le]
  unfold biasZ
  constructor <;> split_ifs <;> linarith

lemma sum_ite_first {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, (if (i : ℕ) = 0 then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro i _ hi
    exact ite_eq_right fun h ↦ hi (Fin.ext h)
  · simp

lemma sum_ite_last {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, (if (i : ℕ) = n - 1 then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · simp
  · intro i _ hi
    exact ite_eq_right fun h ↦ hi (Fin.ext h)
  · simp

lemma card_lt_half (n : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < n / 2).card = n / 2 := by
  rw [Fin.card_filter_val_lt, min_eq_right (Nat.div_le_self n 2)]

lemma sum_biasZ {n : ℕ} (hn : 0 < n) :
    ∑ i, biasZ n i = 2 * ((n / 2 : ℕ) : ℝ) - n := by
  have h1 : ∑ i : Fin n, (if (i : ℕ) < n / 2 then (1 : ℝ) else -1) =
      2 * ((n / 2 : ℕ) : ℝ) - n := by
    have h : ∀ i : Fin n, (if (i : ℕ) < n / 2 then (1 : ℝ) else -1) =
        2 * (if (i : ℕ) < n / 2 then 1 else 0) - 1 := fun i ↦ by split_ifs <;> norm_num
    simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, card_lt_half]
    simp
  simp only [biasZ, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_ite_first hn, sum_ite_last hn, h1]
  ring

lemma half_bounds (n : ℕ) : 2 * ((n / 2 : ℕ) : ℝ) ≤ n ∧ (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
  have h1 : 2 * (n / 2) ≤ n := by omega
  have h2 : n ≤ 2 * (n / 2) + 1 := by omega
  have h1' : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
  exact ⟨h1', by linarith⟩

/-- The counterexample satisfies Conditions 1-3 with `p = 1 / 2`. -/
theorem biasS_conditions : Conditions biasS (1 / 2) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hmean : Tendsto (fun n ↦ fpMean (biasS.a n)) atTop (𝓝 0) := by
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [biasS, fpMean_def, sum_ite_first hn, Fintype.card_fin]
  refine conditions_of_bounded (B := 2) (mz := 0) (mzz := 1) (fun n i ↦ ?_) (fun n i ↦ ?_)
    abs_biasZ_le ?_ ?_ (by norm_num) ⟨0, hmean⟩ ⟨0, ?_⟩ ⟨0, ?_⟩ ⟨0, ?_⟩ ⟨0, ?_⟩ ⟨0, ?_⟩ ⟨0, ?_⟩ ?_
    (by norm_num) (by norm_num)
  · simp only [biasS]; split_ifs <;> norm_num
  · simp [biasS]
  · refine squeeze_zero_norm' ?_ hinv
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := half_bounds n
    simp only [biasS]
    rw [fpMean_def, sum_biasZ hn, Fintype.card_fin, Real.norm_eq_abs, abs_div, Nat.abs_cast]
    gcongr
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h3 : Tendsto (fun n : ℕ ↦ 3 * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using hinv.const_mul 3
    have h4 : Tendsto (fun n ↦ (fpMean fun i ↦ biasZ n i ^ 2) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [eventually_gt_atTop 1] with n hn
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have h1 : (fpMean fun i ↦ biasZ n i ^ 2) - 1 = fpMean fun i ↦ (biasZ n i ^ 2 - 1) := by
        rw [fpMean_sub, fpMean_const]
      rw [h1, Real.norm_eq_abs]
      refine abs_fpMean_le (by positivity) fun i ↦ ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (biasEps_le n) (by norm_num))
      have h0 := biasEps_nonneg n
      have h1 := biasEps_le_one n
      rw [abs_le]
      unfold biasZ
      constructor <;> split_ifs <;> nlinarith
    have h5 := h4.add_const 1
    simp only [sub_add_cancel, zero_add] at h5
    exact h5
  · simp [biasS, fpMean_def]
  · refine hmean.congr fun n ↦ congrArg fpMean (funext fun i ↦ ?_)
    simp only [biasS]; split_ifs <;> norm_num
  · simp [biasS, fpMean_def]
  · simp [biasS, fpMean_def]
  · have h2 : Tendsto (fun n ↦ 2 * fpMean (biasS.a n)) atTop (𝓝 0) := by
      simpa using hmean.const_mul 2
    refine squeeze_zero_norm (fun n ↦ ?_) h2
    rw [← fpMean_const_mul, Real.norm_eq_abs, fpMean_def, fpMean_def, abs_div, Nat.abs_cast]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have := abs_biasZ_le n i
    simp only [biasS]
    split_ifs
    · rw [one_mul]; linarith
    · simp
  · simp [biasS, fpMean_def]
  · have h : Tendsto (fun n : ℕ ↦ 1 / 2 - 1 / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h := half_bounds n
      simp only [biasS]
      rw [le_div_iff₀ hn', sub_mul, one_div_mul_cancel hn'.ne']
      linarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h := half_bounds n
      simp only [biasS]
      rw [div_le_iff₀ hn']
      linarith

/-- The assignment that puts the first `n / 2` subjects in group `A`. -/
def badAssignment (n : ℕ) : Fin n → Bool := fun i ↦ decide ((i : ℕ) < n / 2)

lemma card_badAssignment (n : ℕ) : (armSet (badAssignment n) true).card = n / 2 := by
  rw [armSet_def]
  simpa [badAssignment] using card_lt_half n

/-- Bounds on both estimators for each assignment of the counterexample. -/
lemma biasS_bound {n : ℕ} (hn : 4 ≤ n) {T : Fin n → Bool} (hT : (armSet T true).card = n / 2) :
    (T ≠ badAssignment n → ateAdj T (biasS.Y n T) (biasS.z n) ≤ 17 ∧
      ateInteract T (biasS.Y n T) (biasS.z n) ≤ 17) ∧
    (T = badAssignment n → ateAdj T (biasS.Y n T) (biasS.z n) ≤ 1 - 1 / (2 * biasEps n) ∧
      ateInteract T (biasS.Y n T) (biasS.z n) ≤ 1 - 1 / (2 * biasEps n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hε : 0 < biasEps n := by
    have := choose_half_pos n
    unfold biasEps; positivity
  let i₀ : Fin n := ⟨0, by omega⟩
  have hY : ∀ i, T i = false → biasS.Y n T i = 0 := fun i hi ↦ by
    simp [Populations.Y, observed, hi, biasS]
  have hY1 : ∀ i, |biasS.Y n T i| ≤ 1 := fun i ↦ by
    simp only [Populations.Y, observed, biasS]; split_ifs <;> simp
  have hYi : ∀ i, i ≠ i₀ → biasS.Y n T i = 0 := fun i hi ↦ by
    have : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [Populations.Y, observed, biasS, this]
  have hP : T i₀ = true → sumProd T (fun i ↦ biasS.z n i ()) (biasS.Y n T) true =
      biasZ n i₀ - armMean T (biasZ n) true := fun h0 ↦ by
    rw [sumProd, Finset.sum_eq_single_of_mem i₀ (mem_armSet.2 h0)
      fun i _ hi ↦ by rw [hYi i hi, mul_zero]]
    have : biasS.Y n T i₀ = 1 := by simp [Populations.Y, observed, h0, biasS, i₀]
    rw [this, mul_one]
    rfl
  have hz0 : biasZ n i₀ = 1 + biasEps n := by
    have h1 : 0 < n / 2 := by omega
    have h2 : 0 ≠ n - 1 := by omega
    simp [biasZ, i₀, h1, h2]
  constructor
  · intro hne
    by_cases h0 : T i₀ = true
    · -- Some member of group `A` comes from the other cluster.
      obtain ⟨j, hj, hj2⟩ : ∃ j, T j = true ∧ n / 2 ≤ (j : ℕ) := by
        by_contra hcon
        push Not at hcon
        have hsub : armSet T true ⊆ armSet (badAssignment n) true := fun i hi ↦
          mem_armSet.2 (by simpa [badAssignment] using hcon i (mem_armSet.1 hi))
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hT, card_badAssignment])
        refine hne (funext fun i ↦ ?_)
        have h1 : T i = true ↔ badAssignment n i = true := by
          rw [← mem_armSet, ← mem_armSet, heq]
        exact Bool.eq_iff_iff.2 h1
      have hzj : biasZ n j ≤ -1 := by
        have h1 : ¬ (j : ℕ) < n / 2 := by omega
        have h2 : (j : ℕ) ≠ 0 := by omega
        simp only [biasZ, h1, h2, ite_false]
        split_ifs <;> linarith
      have hij : i₀ ≠ j := fun h ↦ by rw [← h, hz0] at hzj; linarith
      refine abs_estimators_le hY hY1 (abs_biasZ_le n) ?_ ?_
      · have hsub : ({i₀, j} : Finset (Fin n)) ⊆ armSet T true := by
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact mem_armSet.2 h0
          · rw [Finset.mem_singleton.1 hi]; exact mem_armSet.2 hj
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i ↦ (biasZ n i - armMean T (biasZ n) true) ^ 2) hsub
          fun i _ _ ↦ sq_nonneg _
        rw [Finset.sum_pair hij] at h1
        change 1 ≤ ∑ i ∈ armSet T true, (biasZ n i - armMean T (biasZ n) true) ^ 2
        refine le_trans ?_ h1
        set m := armMean T (biasZ n) true
        nlinarith [sq_nonneg (biasZ n i₀ - m + (biasZ n j - m)), hz0]
      · rw [hP h0]
        have h1 := abs_le.1 (abs_armMean_le (T := T) zero_le_two (abs_biasZ_le n) true)
        have h2 := abs_le.1 (abs_biasZ_le n i₀)
        exact abs_le.2 ⟨by linarith, by linarith⟩
    · have hY0 : biasS.Y n T = 0 := funext fun i ↦ by
        by_cases hi : i = i₀
        · rw [hi]; exact hY i₀ (by simpa using h0)
        · exact hYi i hi
      rw [hY0]
      obtain ⟨h1, h2⟩ := estimators_zero T (biasS.z n)
      rw [h1, h2]
      norm_num
  · intro hbad
    have hTi : ∀ i : Fin n, T i = decide ((i : ℕ) < n / 2) := fun i ↦ by rw [hbad]; rfl
    have h0 : T i₀ = true := by
      rw [hTi]; exact decide_eq_true (by change 0 < n / 2; omega)
    have hzT : ∀ i, T i = true → biasZ n i = 1 + biasEps n * if (i : ℕ) = 0 then 1 else 0 := by
      intro i hi
      have h1 : (i : ℕ) < n / 2 := by simpa [hTi] using hi
      have h2 : (i : ℕ) ≠ n - 1 := by omega
      simp [biasZ, h1, h2]
    have hzF : ∀ i, T i = false →
        biasZ n i = -1 - biasEps n * if (i : ℕ) = n - 1 then 1 else 0 := by
      intro i hi
      have h1 : ¬ (i : ℕ) < n / 2 := by simpa [hTi] using hi
      have h2 : (i : ℕ) ≠ 0 := by omega
      simp only [biasZ, h1, h2, ite_false]
      ring
    have hcF : (armSet T false).card = n - n / 2 := by
      have := card_armSet_false_of_mem_creAssignmentSet (mem_creAssignmentSet.2 hT)
      simpa using this
    -- The mean minimizes the sum of squares.
    have hmin : ∀ (g : Bool) (c : ℝ), sumSq T (biasZ n) g ≤
        ∑ i ∈ armSet T g, (biasZ n i - c) ^ 2 := by
      intro g c
      have h : ∑ i ∈ armSet T g, (biasZ n i - c) ^ 2 = sumSq T (biasZ n) g +
          (armSet T g).card * (armMean T (biasZ n) g - c) ^ 2 := by
        have h1 : ∀ i, (biasZ n i - c) ^ 2 = (biasZ n i - armMean T (biasZ n) g) ^ 2 +
            2 * (armMean T (biasZ n) g - c) * (biasZ n i - armMean T (biasZ n) g) +
            (armMean T (biasZ n) g - c) ^ 2 := fun i ↦ by ring
        simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_dev, mul_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        rfl
      rw [h]
      have : (0 : ℝ) ≤ (armSet T g).card * (armMean T (biasZ n) g - c) ^ 2 := by positivity
      linarith
    have hindA : ∑ i ∈ armSet T true, (if (i : ℕ) = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single_of_mem i₀ (mem_armSet.2 h0)
        fun i _ hi ↦ ite_eq_right fun h ↦ hi (Fin.ext h)]
      simp [i₀]
    have hindB : ∑ i ∈ armSet T false, (if (i : ℕ) = n - 1 then (1 : ℝ) else 0) ≤ 1 := by
      refine le_of_le_of_eq (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ ↦ ?_) (sum_ite_last (by omega : 0 < n))
      split_ifs <;> norm_num
    have hindB0 : 0 ≤ ∑ i ∈ armSet T false, (if (i : ℕ) = n - 1 then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
    have hcA0 : (2 : ℝ) ≤ (armSet T true).card := by
      rw [hT]; exact_mod_cast (by omega : 2 ≤ n / 2)
    have hcB0 : (0 : ℝ) < (armSet T false).card := by
      rw [hcF]; exact_mod_cast (by omega : 0 < n - n / 2)
    have hmA : armMean T (biasZ n) true = 1 + biasEps n / (armSet T true).card := by
      rw [armMean_def, Finset.sum_congr rfl fun i hi ↦ hzT i (mem_armSet.1 hi),
        Finset.sum_add_distrib, ← Finset.mul_sum, hindA, Finset.sum_const, nsmul_eq_mul]
      field_simp
    have hmB : armMean T (biasZ n) false ≤ -1 := by
      rw [armMean_def, Finset.sum_congr rfl fun i hi ↦ hzF i (mem_armSet.1 hi),
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        div_le_iff₀ hcB0]
      nlinarith
    have hv1 : biasZ n i₀ ≠ biasZ n ⟨1, by omega⟩ := by
      rw [hz0, hzT _ (by rw [hTi]; exact decide_eq_true (by change 1 < n / 2; omega))]
      simp [hε.ne']
    have hTm : T ⟨n / 2, by omega⟩ = false := by rw [hTi]; simp
    have hTl : T ⟨n - 1, by omega⟩ = false := by
      rw [hTi]; exact decide_eq_false (by change ¬ (n - 1 < n / 2); omega)
    have hv2 : biasZ n ⟨n / 2, by omega⟩ ≠ biasZ n ⟨n - 1, by omega⟩ := by
      rw [hzF _ hTm, hzF _ hTl]
      have : n / 2 ≠ n - 1 := by omega
      simp only [this, ite_false, ite_true]
      intro h
      linarith
    have hT1 : T ⟨1, by omega⟩ = true := by
      rw [hTi]; exact decide_eq_true (by change 1 < n / 2; omega)
    refine estimators_le_of_clustered hε hY hY1
      (isUnit_adj_of_varies h0 hT1 hTm hv1)
      (isUnit_interact_of_varies h0 hT1 hTm hTl hv1 hv2) ?_ ?_ ?_ ?_ hmB ?_
    · refine (hmin true 1).trans (le_of_eq ?_)
      rw [Finset.sum_congr rfl fun i hi ↦ show (biasZ n i - 1) ^ 2 =
        biasEps n ^ 2 * (if (i : ℕ) = 0 then (1 : ℝ) else 0) by
          rw [hzT i (mem_armSet.1 hi)]; split_ifs <;> ring, ← Finset.mul_sum, hindA, mul_one]
    · refine (hmin false (-1)).trans ?_
      rw [Finset.sum_congr rfl fun i hi ↦ show (biasZ n i - -1) ^ 2 =
        biasEps n ^ 2 * (if (i : ℕ) = n - 1 then (1 : ℝ) else 0) by
          rw [hzF i (mem_armSet.1 hi)]; split_ifs <;> ring, ← Finset.mul_sum]
      nlinarith [sq_nonneg (biasEps n)]
    · rw [hP h0, hz0, hmA]
      have : biasEps n / (armSet T true).card ≤ biasEps n / 2 := by gcongr
      linarith
    · change 1 ≤ armMean T (biasZ n) true
      rw [hmA]
      have : 0 ≤ biasEps n / (armSet T true).card := by positivity
      linarith
    · change fpMean (biasZ n) ≤ 0
      rw [fpMean_def, sum_biasZ (by omega)]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [(half_bounds n).1]) (by positivity)

/-- An estimator with the bounds of `biasS_bound` has expectation at most `17 - n / 2`. -/
lemma integral_le_of_bound {n : ℕ} (hn : 4 ≤ n) (E : (Fin n → Bool) → ℝ)
    (h1 : ∀ T, (armSet T true).card = n / 2 → T ≠ badAssignment n → E T ≤ 17)
    (h2 : E (badAssignment n) ≤ 1 - 1 / (2 * biasEps n)) :
    ∫ T, E T ∂biasS.law n - biasS.ATE n ≤ 17 - n / 2 := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hC := choose_half_pos n
  have hATE : 0 ≤ biasS.ATE n := by
    simp only [Populations.ATE, ate, biasS, fpMean_def (fun _ : Fin n ↦ (0 : ℝ)),
      Finset.sum_const_zero, zero_div, sub_zero]
    exact fpMean_nonneg fun i ↦ by split_ifs <;> norm_num
  have hε : 1 / (2 * biasEps n) = n * (n.choose (n / 2) : ℝ) / 2 := by
    unfold biasEps; field_simp
  have hmem : badAssignment n ∈ creFinset (Fin n) (n / 2) := by
    rw [← Finset.mem_coe, coe_creFinset]
    exact mem_creAssignmentSet.2 (card_badAssignment n)
  have hbound : ∀ T ∈ creFinset (Fin n) (n / 2), E T ≤ 17 -
      if T = badAssignment n then n * (n.choose (n / 2) : ℝ) / 2 else 0 := by
    intro T hT
    have hT' : (armSet T true).card = n / 2 := by
      rw [← Finset.mem_coe, coe_creFinset] at hT
      exact mem_creAssignmentSet.1 hT
    split_ifs with h
    · rw [h, ← hε]; linarith
    · rw [sub_zero]; exact h1 T hT' h
  have hcard : ((creFinset (Fin n) (n / 2)).card : ℝ) = n.choose (n / 2) := by
    have : (creFinset (Fin n) (n / 2)).card = (Fintype.card (Fin n)).choose (n / 2) :=
      card_creFinset _ _
    rw [this, Fintype.card_fin]
  have hint : ∫ T, E T ∂biasS.law n ≤ 17 - n / 2 := by
    change ∫ T, E T ∂creSubsetMeasure (Fin n) (n / 2) ≤ _
    rw [integral_creSubsetMeasure, Fintype.card_fin, div_le_iff₀ (by linarith)]
    refine (Finset.sum_le_sum hbound).trans (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq' _ _ _,
      ite_eq_left hmem, hcard]
    ring
  linarith

lemma tendsto_bound : Tendsto (fun n : ℕ ↦ 17 - (n : ℝ) / 2) atTop atBot := by
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const two_pos
  exact (tendsto_atBot_add_const_left atTop (17 : ℝ) (tendsto_neg_atTop_atBot.comp h)).congr
    fun n ↦ (sub_eq_add_neg _ _).symm

/-- **Section 6**: under Conditions 1-3 the bias of the usual adjusted estimator can diverge. -/
theorem tendsto_bias_adj :
    Tendsto (fun n ↦ ∫ T, ateAdj T (biasS.Y n T) (biasS.z n) ∂biasS.law n - biasS.ATE n)
      atTop atBot := by
  refine tendsto_atBot_mono' _ ?_ tendsto_bound
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact integral_le_of_bound hn _ (fun T hT hne ↦ ((biasS_bound hn hT).1 hne).1)
    ((biasS_bound hn (card_badAssignment n)).2 rfl).1

/-- **Section 6**: under Conditions 1-3 the bias of the interacted estimator can diverge. -/
theorem tendsto_bias_interact :
    Tendsto (fun n ↦ ∫ T, ateInteract T (biasS.Y n T) (biasS.z n) ∂biasS.law n - biasS.ATE n)
      atTop atBot := by
  refine tendsto_atBot_mono' _ ?_ tendsto_bound
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact integral_le_of_bound hn _ (fun T hT hne ↦ ((biasS_bound hn hT).1 hne).2)
    ((biasS_bound hn (card_badAssignment n)).2 rfl).2

end Counterexample

end ExperimentLib.Lin2013
