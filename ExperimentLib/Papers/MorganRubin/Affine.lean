module

public import ExperimentLib.Papers.MorganRubin.Finite
public import ExperimentLib.Probability.SphericalMoments
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Integration

/-!
# Morgan and Rubin (2012), Section 4: affinely invariant criteria

The rows of the covariate matrix are `X i = c + L (Z i)`, with `L` invertible and the law of `Z`
unchanged when all its rows are rotated together. The assignment `W` is independent of `Z` and both
its groups are nonempty.

## Main definitions

* `meanDiff`: the difference in means of vectors.
* `AffineInvariant`: a criterion that a nonsingular affine transformation does not change.
* `corr`: the correlation.
* `RotationInvariant`: the law of the rows does not change when they are rotated together.

## Main results

* `spherical_meanDiff`: given acceptance, the difference in means of `Z` is spherically symmetric.
* `mean_affine`, `cov_affine`: **Theorem 4.1**, with **Corollary 4.2**.
* `corr_affine`: **Corollary 4.3**.
* `percent_affine`: **Corollary 4.4**.
* `mahalanobis_affineInvariant`: the criterion of Section 3 is affinely invariant.
* `rotationInvariant_pi`: independent rows with a spherically symmetric law are a special case.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace

namespace ExperimentLib.MorganRubin

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The difference in means of the vectors `x i`. -/
noncomputable def meanDiff (x : ι → E) (w : ι → Bool) : E :=
  ((armSet w true).card : ℝ)⁻¹ • ∑ i ∈ armSet w true, x i -
    ((armSet w false).card : ℝ)⁻¹ • ∑ i ∈ armSet w false, x i

/-- Both groups have at least one unit. -/
def BothArms (w : ι → Bool) : Prop := ∀ b, (armSet w b).Nonempty

/-- **Section 4**: a criterion is affinely invariant when no nonsingular affine transformation of
the covariates changes it. -/
def AffineInvariant (φ : (ι → E) → (ι → Bool) → Prop) : Prop :=
  ∀ (c : E) (L : E ≃ₗ[ℝ] E) (x : ι → E) (w : ι → Bool), BothArms w →
    (φ (fun i ↦ c + L (x i)) w ↔ φ x w)

lemma meanDiff_affine (c : E) (L : E →ₗ[ℝ] E) (x : ι → E) {w : ι → Bool} (hw : BothArms w) :
    meanDiff (fun i ↦ c + L (x i)) w = L (meanDiff x w) := by
  have h : ∀ b, ((armSet w b).card : ℝ)⁻¹ • ∑ i ∈ armSet w b, (c + L (x i)) =
      c + L (((armSet w b).card : ℝ)⁻¹ • ∑ i ∈ armSet w b, x i) := fun b ↦ by
    have h0 : ((armSet w b).card : ℝ) ≠ 0 := by exact_mod_cast (hw b).card_pos.ne'
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_add, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ h0, one_smul, map_smul, map_sum]
  rw [meanDiff, meanDiff, h, h, map_sub]
  abel

lemma meanDiff_map (L : E →ₗ[ℝ] E) (x : ι → E) (w : ι → Bool) :
    meanDiff (fun i ↦ L (x i)) w = L (meanDiff x w) := by
  simp only [meanDiff, map_sub, map_smul, map_sum]

lemma norm_meanDiff_le (x : ι → E) (w : ι → Bool) : ‖meanDiff x w‖ ≤ 2 * ∑ i, ‖x i‖ := by
  have h : ∀ b, ‖((armSet w b).card : ℝ)⁻¹ • ∑ i ∈ armSet w b, x i‖ ≤ ∑ i, ‖x i‖ := fun b ↦ by
    have h1 : ‖∑ i ∈ armSet w b, x i‖ ≤ ∑ i, ‖x i‖ :=
      (norm_sum_le _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ norm_nonneg _)
    rw [norm_smul, norm_inv, Real.norm_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans h1
    exact Nat.cast_inv_le_one _
  calc ‖meanDiff x w‖ ≤ _ := norm_sub_le _ _
    _ ≤ _ := by linarith [h true, h false]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma measurable_meanDiff :
    Measurable fun p : (ι → E) × (ι → Bool) ↦ meanDiff p.1 p.2 := by
  refine measurable_from_prod_countable_left fun w ↦ ?_
  simp only [meanDiff]
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma measurable_meanDiff_comp {Z : Ω → ι → E} {W : Ω → ι → Bool} (hZ : Measurable Z)
    (hW : Measurable W) : Measurable fun ω ↦ meanDiff (Z ω) (W ω) := by
  have h := measurable_meanDiff.comp (hZ.prodMk hW)
  simpa only [Function.comp_def] using h

/-- The correlation of `f` and `g`. -/
noncomputable def corr (Q : Measure Ω) (f g : Ω → ℝ) : ℝ := cov[f, g; Q] / (√Var[f; Q] * √Var[g; Q])

/-- The law of the rows `Z` does not change when all of them are rotated together. -/
def RotationInvariant (P : Measure Ω) (Z : Ω → ι → E) : Prop :=
  ∀ U : E ≃ₗᵢ[ℝ] E, P.map (fun ω i ↦ U (Z ω i)) = P.map Z

omit [IsProbabilityMeasure P] in
/-- Independent rows, each with a spherically symmetric law, are rotation invariant. -/
theorem rotationInvariant_pi {ν : ι → Measure E} [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i, IsSphericallySymmetric (ν i)) {Z : Ω → ι → E} (hZ : Measurable Z)
    (hlaw : P.map Z = Measure.pi ν) : RotationInvariant P Z := by
  intro U
  have h1 : P.map (fun ω i ↦ U (Z ω i)) = (P.map Z).map fun z i ↦ U (z i) := by
    have hr : Measurable fun (z : ι → E) i ↦ U (z i) :=
      Measurable.of_eval fun i ↦ U.continuous.measurable.comp (measurable_pi_apply i)
    exact (Measure.map_map hr hZ).symm
  have h2 : ∀ i, IsProbabilityMeasure ((ν i).map U) := fun i ↦ by rw [hν i U]; infer_instance
  rw [h1, hlaw, Measure.pi_map_pi fun i ↦ U.continuous.measurable.aemeasurable]
  congr 1
  funext i
  exact hν i U

variable {Z : Ω → ι → E} {W : Ω → ι → Bool} {φ : (ι → E) → (ι → Bool) → Prop}

/-- **The proof of Theorem 4.1**: given acceptance, the difference in means of `Z` keeps a
spherically symmetric distribution. -/
theorem spherical_meanDiff (hZ : Measurable Z) (hW : Measurable W) (hind : IndepFun Z W P)
    (hrot : RotationInvariant P Z) (hφ : AffineInvariant φ)
    (hm : ∀ w, MeasurableSet {x | φ x w}) (hne : ∀ᵐ ω ∂P, BothArms (W ω)) :
    IsSphericallySymmetric
      (P[|{ω | φ (Z ω) (W ω)}].map fun ω ↦ meanDiff (Z ω) (W ω)) := by
  classical
  set ν := (P.map Z).prod (P.map W) with hν
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have hjoint : P.map (fun ω ↦ (Z ω, W ω)) = ν :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).1 hind
  have hZW : Measurable fun ω ↦ (Z ω, W ω) := hZ.prodMk hW
  let S : Set ((ι → E) × (ι → Bool)) := {p | φ p.1 p.2 ∧ BothArms p.2}
  have hS : MeasurableSet S := by
    refine measurableSet_setOfPred.2 (measurable_from_prod_countable_left fun w ↦ ?_)
    exact measurableSet_setOfPred.1 ((hm w).inter (MeasurableSet.const (BothArms w)))
  have hres : P.restrict {ω | φ (Z ω) (W ω)} =
      P.restrict ((fun ω ↦ (Z ω, W ω)) ⁻¹' S) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [hne] with ω hω
    exact ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
  have hlaw : (P.restrict {ω | φ (Z ω) (W ω)}).map (fun ω ↦ meanDiff (Z ω) (W ω)) =
      (ν.restrict S).map fun p ↦ meanDiff p.1 p.2 := by
    rw [hres, ← hjoint, Measure.restrict_map hZW hS, Measure.map_map measurable_meanDiff hZW]
    rfl
  intro U
  rw [ProbabilityTheory.cond, Measure.map_smul, Measure.map_smul, hlaw]
  swap
  · exact U.continuous.measurable.aemeasurable
  swap
  · exact (measurable_meanDiff.comp hZW).aemeasurable
  congr 1
  let T : (ι → E) × (ι → Bool) → (ι → E) × (ι → Bool) := Prod.map (fun z i ↦ U (z i)) id
  have hT : Measurable T := by
    refine Measurable.prodMap (Measurable.of_eval fun i ↦ ?_) measurable_id
    exact U.continuous.measurable.comp (measurable_pi_apply i)
  have hrotm : Measurable fun (z : ι → E) i ↦ U (z i) :=
    Measurable.of_eval fun i ↦ U.continuous.measurable.comp (measurable_pi_apply i)
  have hνT : ν.map T = ν := by
    rw [hν, ← Measure.map_prod_map _ _ hrotm measurable_id, Measure.map_id,
      Measure.map_map hrotm hZ]
    congr 1
    exact hrot U
  have hST : T ⁻¹' S = S := by
    ext p
    have h : BothArms p.2 → (φ (fun i ↦ U (p.1 i)) p.2 ↔ φ p.1 p.2) := fun hp ↦ by
      have := hφ 0 U.toLinearEquiv p.1 p.2 hp
      simpa using this
    exact ⟨fun hp ↦ ⟨(h hp.2).1 hp.1, hp.2⟩, fun hp ↦ ⟨(h hp.2).2 hp.1, hp.2⟩⟩
  have hSinv : (ν.restrict S).map T = ν.restrict S := by
    conv_lhs => rw [← hST]
    rw [← Measure.restrict_map hT hS, hνT]
  have hU : (ν.restrict S).map ((U : E → E) ∘ fun p ↦ meanDiff p.1 p.2) =
      (ν.restrict S).map ((fun p ↦ meanDiff p.1 p.2) ∘ T) := by
    refine Measure.map_congr ((ae_restrict_iff' hS).2 (ae_of_all _ fun p hp ↦ ?_))
    have := meanDiff_affine 0 U.toLinearEquiv.toLinearMap p.1 hp.2
    simp only [zero_add] at this
    exact this.symm
  rw [Measure.map_map U.continuous.measurable measurable_meanDiff, hU,
    ← Measure.map_map measurable_meanDiff hT, hSinv]

section Moments

variable {c : E} {L : E ≃ₗ[ℝ] E} {X : Ω → ι → E}

/-- The setting of Section 4. The rows `X i = c + L (Z i)` are ellipsoidally symmetric, the
assignment is independent of the covariates, no group is empty, the second moments are finite, and
the criterion is affinely invariant. -/
structure Ellipsoidal (P : Measure Ω) (Z : Ω → ι → E) (W : Ω → ι → Bool)
    (φ : (ι → E) → (ι → Bool) → Prop) (c : E) (L : E ≃ₗ[ℝ] E) (X : Ω → ι → E) : Prop where
  measurable_rows : Measurable Z
  measurable_assignment : Measurable W
  indep : IndepFun Z W P
  rotation : RotationInvariant P Z
  moments : ∀ i, MemLp (fun ω ↦ Z ω i) 2 P
  arms : ∀ᵐ ω ∂P, BothArms (W ω)
  rows : ∀ ω i, X ω i = c + L (Z ω i)
  invariant : AffineInvariant φ
  measurable_criterion : ∀ w, MeasurableSet {x | φ x w}

variable (h : Ellipsoidal P Z W φ c L X)

include h

omit [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure P] in
lemma Ellipsoidal.trivial : Ellipsoidal P Z W (fun _ _ ↦ True) c L X :=
  { h with
    invariant := fun _ _ _ _ _ ↦ Iff.rfl
    measurable_criterion := fun _ ↦ MeasurableSet.const _ }

omit [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure P] in
lemma Ellipsoidal.event : {ω | φ (X ω) (W ω)} =ᵐ[P] {ω | φ (Z ω) (W ω)} := by
  filter_upwards [h.arms] with ω hω
  have hX : X ω = fun i ↦ c + L (Z ω i) := funext (h.rows ω)
  change φ (X ω) (W ω) ↔ φ (Z ω) (W ω)
  rw [hX]
  exact h.invariant c L (Z ω) (W ω) hω

omit [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure P] in
lemma Ellipsoidal.cond_eq : P[|{ω | φ (X ω) (W ω)}] = P[|{ω | φ (Z ω) (W ω)}] := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.restrict_congr_set h.event,
    measure_congr h.event]

omit [IsProbabilityMeasure P] in
lemma Ellipsoidal.memLp_meanDiff : MemLp (fun ω ↦ meanDiff (Z ω) (W ω)) 2 P := by
  have h1 : MemLp (fun ω ↦ 2 * ∑ i, ‖Z ω i‖) 2 P :=
    (memLp_finsetSum _ fun i _ ↦ (h.moments i).norm).const_mul 2
  refine h1.mono' (measurable_meanDiff.comp
    (h.measurable_rows.prodMk h.measurable_assignment)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  exact norm_meanDiff_le _ _

omit [BorelSpace E] [IsProbabilityMeasure P] in
lemma Ellipsoidal.inner_eq (u : E) : ∀ᵐ ω ∂P, ⟪u, meanDiff (X ω) (W ω)⟫ =
    ⟪LinearMap.adjoint L.toLinearMap u, meanDiff (Z ω) (W ω)⟫ := by
  filter_upwards [h.arms] with ω hω
  have hX : X ω = fun i ↦ c + L.toLinearMap (Z ω i) := funext (h.rows ω)
  rw [hX, meanDiff_affine c L.toLinearMap (Z ω) hω, LinearMap.adjoint_inner_left]

/-- The mean squared length of the difference in means of `Z` given acceptance, per dimension. -/
noncomputable def meanSq (P : Measure Ω) (Z : Ω → ι → E) (W : Ω → ι → Bool)
    (φ : (ι → E) → (ι → Bool) → Prop) : ℝ :=
  (∫ ω, ‖meanDiff (Z ω) (W ω)‖ ^ 2 ∂P[|{ω | φ (Z ω) (W ω)}]) / finrank ℝ E

lemma Ellipsoidal.law : IsSphericallySymmetric
    (P[|{ω | φ (Z ω) (W ω)}].map fun ω ↦ meanDiff (Z ω) (W ω)) :=
  spherical_meanDiff h.measurable_rows h.measurable_assignment h.indep h.rotation h.invariant
    h.measurable_criterion h.arms

omit [IsProbabilityMeasure P] in
lemma Ellipsoidal.aemeasurable_meanDiff (Q : Measure Ω) :
    AEMeasurable (fun ω ↦ meanDiff (Z ω) (W ω)) Q :=
  (measurable_meanDiff.comp (h.measurable_rows.prodMk h.measurable_assignment)).aemeasurable

/-- **Theorem 4.1 and Corollary 4.2**: every linear function of the covariates has a difference in
means with mean zero, whatever the group sizes. With the criterion that accepts everything this
is the statement for the initial randomization. -/
theorem mean_affine (u : E) :
    ∫ ω, ⟪u, meanDiff (X ω) (W ω)⟫ ∂P[|{ω | φ (X ω) (W ω)}] = 0 := by
  rw [h.cond_eq, integral_congr_ae (cond_absolutelyContinuous.ae_le (h.inner_eq u))]
  have h1 := h.law.integral_inner (LinearMap.adjoint L.toLinearMap u)
  rwa [integral_map (h.aemeasurable_meanDiff _) (by fun_prop)] at h1

theorem second_affine (hacc : P {ω | φ (X ω) (W ω)} ≠ 0) (u v : E) :
    ∫ ω, ⟪u, meanDiff (X ω) (W ω)⟫ * ⟪v, meanDiff (X ω) (W ω)⟫ ∂P[|{ω | φ (X ω) (W ω)}] =
      ⟪LinearMap.adjoint L.toLinearMap u, LinearMap.adjoint L.toLinearMap v⟫ *
        meanSq P Z W φ := by
  have hint : Integrable (fun x : E ↦ ‖x‖ ^ 2)
      (P[|{ω | φ (Z ω) (W ω)}].map fun ω ↦ meanDiff (Z ω) (W ω)) := by
    rw [integrable_map_measure (by fun_prop) (h.aemeasurable_meanDiff _)]
    have h1 : MemLp (fun ω ↦ meanDiff (Z ω) (W ω)) 2 P[|{ω | φ (Z ω) (W ω)}] := by
      rw [← h.cond_eq]
      exact (h.memLp_meanDiff.restrict _).smul_measure (ENNReal.inv_ne_top.2 hacc)
    exact h1.integrable_norm_pow two_ne_zero
  have h2 := h.law.integral_inner_mul_inner hint (LinearMap.adjoint L.toLinearMap u)
    (LinearMap.adjoint L.toLinearMap v)
  rw [integral_map (h.aemeasurable_meanDiff _) (by fun_prop),
    integral_map (h.aemeasurable_meanDiff _) (by fun_prop)] at h2
  rw [h.cond_eq, meanSq, ← h2]
  refine integral_congr_ae ?_
  filter_upwards [cond_absolutelyContinuous.ae_le (h.inner_eq u),
    cond_absolutelyContinuous.ae_le (h.inner_eq v)] with ω h3 h4
  rw [h3, h4]

theorem cov_second (hacc : P {ω | φ (X ω) (W ω)} ≠ 0) (u v : E) :
    cov[fun ω ↦ ⟪u, meanDiff (X ω) (W ω)⟫, fun ω ↦ ⟪v, meanDiff (X ω) (W ω)⟫;
        P[|{ω | φ (X ω) (W ω)}]] =
      ⟪LinearMap.adjoint L.toLinearMap u, LinearMap.adjoint L.toLinearMap v⟫ *
        meanSq P Z W φ := by
  rw [covariance]
  simp only [mean_affine h, sub_zero]
  exact second_affine h hacc u v

omit h in
lemma cond_true (P : Measure Ω) [IsProbabilityMeasure P] : P[|{_ω : Ω | True}] = P := by
  rw [Set.ofPred_true, cond_univ]

/-- The means before rerandomization are zero. -/
theorem mean_initial (u : E) : ∫ ω, ⟪u, meanDiff (X ω) (W ω)⟫ ∂P = 0 := by
  have h1 := mean_affine h.trivial u
  rwa [cond_true] at h1

lemma cov_initial (u v : E) :
    cov[fun ω ↦ ⟪u, meanDiff (X ω) (W ω)⟫, fun ω ↦ ⟪v, meanDiff (X ω) (W ω)⟫; P] =
      ⟪LinearMap.adjoint L.toLinearMap u, LinearMap.adjoint L.toLinearMap v⟫ *
        meanSq P Z W fun _ _ ↦ True := by
  have h1 := cov_second h.trivial (by simp) u v
  rwa [cond_true] at h1

/-- **Theorem 4.1**: the covariance matrix after rerandomization is proportional to the one
before. One factor `r` serves for all pairs of linear functions of the covariates. -/
theorem cov_affine (hacc : P {ω | φ (X ω) (W ω)} ≠ 0) :
    ∃ r ≥ 0, ∀ u v : E,
      cov[fun ω ↦ ⟪u, meanDiff (X ω) (W ω)⟫, fun ω ↦ ⟪v, meanDiff (X ω) (W ω)⟫;
          P[|{ω | φ (X ω) (W ω)}]] =
        r * cov[fun ω ↦ ⟪u, meanDiff (X ω) (W ω)⟫, fun ω ↦ ⟪v, meanDiff (X ω) (W ω)⟫; P] := by
  have hnn : ∀ ψ, 0 ≤ meanSq P Z W ψ := fun ψ ↦
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  refine ⟨meanSq P Z W φ / meanSq P Z W fun _ _ ↦ True, div_nonneg (hnn _) (hnn _),
    fun u v ↦ ?_⟩
  rw [cov_second h hacc, cov_initial h]
  by_cases h0 : meanSq P Z W (fun _ _ ↦ True) = 0
  · have h1 : meanSq P Z W φ = 0 := by
      rw [meanSq, div_eq_zero_iff] at h0 ⊢
      rcases h0 with h0 | h0
      · left
        have hi : Integrable (fun ω ↦ ‖meanDiff (Z ω) (W ω)‖ ^ 2) P :=
          h.memLp_meanDiff.integrable_norm_pow two_ne_zero
        rw [cond_true, integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi] at h0
        exact integral_eq_zero_of_ae (cond_absolutelyContinuous.ae_le h0)
      · exact Or.inr h0
    rw [h1, h0, mul_zero, mul_zero]
  · field_simp

/-- **Corollary 4.3**: the correlations do not change. -/
theorem corr_affine (hacc : P {ω | φ (X ω) (W ω)} ≠ 0) {u v : E}
    (hu : 0 < Var[fun ω ↦ ⟪u, meanDiff (X ω) (W ω)⟫; P[|{ω | φ (X ω) (W ω)}]]) :
    corr P[|{ω | φ (X ω) (W ω)}] (fun ω ↦ ⟪u, meanDiff (X ω) (W ω)⟫)
        (fun ω ↦ ⟪v, meanDiff (X ω) (W ω)⟫) =
      corr P (fun ω ↦ ⟪u, meanDiff (X ω) (W ω)⟫) fun ω ↦ ⟪v, meanDiff (X ω) (W ω)⟫ := by
  rw [corr, corr]
  obtain ⟨r, hr, hcov⟩ := cov_affine h hacc
  have hm : ∀ u : E, AEMeasurable (fun ω ↦ ⟪u, meanDiff (X ω) (W ω)⟫) P := fun u ↦ by
    refine AEMeasurable.congr ?_ ((h.inner_eq u).mono fun _ hω ↦ hω.symm)
    exact (by fun_prop : Measurable fun x : E ↦ ⟪LinearMap.adjoint L.toLinearMap u, x⟫)
      |>.comp_aemeasurable (h.aemeasurable_meanDiff P)
  have hvar : ∀ u : E, Var[fun ω ↦ ⟪u, meanDiff (X ω) (W ω)⟫; P[|{ω | φ (X ω) (W ω)}]] =
      r * Var[fun ω ↦ ⟪u, meanDiff (X ω) (W ω)⟫; P] := fun u ↦ by
    rw [← covariance_self (hm u), ← hcov,
      covariance_self ((hm u).mono_ac cond_absolutelyContinuous)]
  have hr0 : 0 < r := by
    rcases hr.lt_or_eq with h1 | h1
    · exact h1
    · rw [hvar, ← h1, zero_mul] at hu
      exact absurd hu (lt_irrefl 0)
  rw [hcov, hvar, hvar, Real.sqrt_mul hr, Real.sqrt_mul hr, mul_mul_mul_comm, Real.mul_self_sqrt hr,
    mul_div_mul_left _ _ hr0.ne']

/-- **Corollary 4.4**: rerandomization is equal percent variance reducing. The percent reduction in
variance is the same for every linear function of the covariates with a positive variance. -/
theorem percent_affine (hacc : P {ω | φ (X ω) (W ω)} ≠ 0) :
    ∃ s : ℝ, ∀ u : E, 0 < Var[fun ω ↦ ⟪u, meanDiff (X ω) (W ω)⟫; P] →
      100 * (Var[fun ω ↦ ⟪u, meanDiff (X ω) (W ω)⟫; P] -
        Var[fun ω ↦ ⟪u, meanDiff (X ω) (W ω)⟫; P[|{ω | φ (X ω) (W ω)}]]) /
          Var[fun ω ↦ ⟪u, meanDiff (X ω) (W ω)⟫; P] = s := by
  obtain ⟨r, -, hcov⟩ := cov_affine h hacc
  refine ⟨100 * (1 - r), fun u hu ↦ ?_⟩
  have hm : AEMeasurable (fun ω ↦ ⟪u, meanDiff (X ω) (W ω)⟫) P := by
    refine AEMeasurable.congr ?_ ((h.inner_eq u).mono fun _ hω ↦ hω.symm)
    exact (by fun_prop : Measurable fun x : E ↦ ⟪LinearMap.adjoint L.toLinearMap u, x⟫)
      |>.comp_aemeasurable (h.aemeasurable_meanDiff P)
  have h1 := hcov u u
  rw [covariance_self hm, covariance_self (hm.mono_ac cond_absolutelyContinuous)] at h1
  rw [h1]
  field_simp

end Moments

section Mahalanobis

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- The two notations for the difference in means agree. -/
lemma meanDiff_eq_diffX (x : ι → EuclideanSpace ℝ κ) (w : ι → Bool) :
    meanDiff x w = diffX (fun j i ↦ x i j) w := by
  ext j
  simp [meanDiff, effectHat, armMean_def, div_eq_inv_mul]

/-- **Section 4**: the criterion `φ_M` of Section 3 is affinely invariant. -/
theorem mahalanobis_affineInvariant (a : ℝ) :
    AffineInvariant fun (x : ι → EuclideanSpace ℝ κ) w ↦
      mahalanobisForm (covX fun j i ↦ x i j) (diffX (fun j i ↦ x i j) w) ≤ a := by
  intro c L x w hw
  set A : Matrix κ κ ℝ := Matrix.toEuclideanLin.symm L.toLinearMap with hA
  have hAL : A.toEuclideanLin = L.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hdet : IsUnit A.det := by
    have h1 : LinearMap.det A.toEuclideanLin = A.det := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    rw [← h1, hAL]
    exact LinearEquiv.isUnit_det' L
  have hx : (fun (j : κ) (i : ι) ↦ (c + L (x i)) j) = affine c A fun j i ↦ x i j := by
    funext j i
    have h2 : L (x i) = A.toEuclideanLin (x i) := by rw [hAL]; rfl
    rw [h2, PiLp.add_apply, add_comm]
    rfl
  beta_reduce
  rw [hx, mahalanobis_affine c _ hdet (hw true) (hw false)]

end Mahalanobis

end ExperimentLib.MorganRubin
