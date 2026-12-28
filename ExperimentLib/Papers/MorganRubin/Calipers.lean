module

public import ExperimentLib.Papers.MorganRubin.Affine
public import ExperimentLib.Papers.MorganRubin.Balance
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Morgan and Rubin (2012), Section 4: separate bounds change the correlations

Two units, one of them treated, have independent bivariate normal covariates with correlation
`1 / √2`: the covariates are `(z₀ + z₁, z₀)` with `z₀` and `z₁` independent standard normal. The
acceptance rule bounds each of the two differences in means separately. For suitable bounds the
correlation of the two differences is no longer `1 / √2`, although the covariates are ellipsoidally
symmetric.

## Main results

* `separate_bounds`: there are bounds for which the correlation changes.
* `separate_bounds_model`: the hypotheses hold for a concrete pair of units.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace

namespace ExperimentLib.MorganRubin

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The difference of two rows. -/
noncomputable def rowDiff : (Fin 2 → Plane) →L[ℝ] Plane :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Plane) 0 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Plane) 1

/-- The law of the difference of two independent standard normal rows. -/
noncomputable def diffLaw : Measure Plane :=
  (Measure.pi fun _ : Fin 2 ↦ stdGaussian Plane).map rowDiff

instance : IsGaussian diffLaw := by
  rw [diffLaw]
  infer_instance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Fin 2 → Plane} {W : Ω → Fin 2 → Bool}

lemma diffLaw_spherical : IsSphericallySymmetric diffLaw := by
  intro U
  have h := rotationInvariant_pi (P := Measure.pi fun _ : Fin 2 ↦ stdGaussian Plane)
    (fun _ ↦ isSphericallySymmetric_stdGaussian (E := Plane)) (Z := id) measurable_id
    Measure.map_id U
  rw [Measure.map_id] at h
  have hr : Measurable fun (z : Fin 2 → Plane) i ↦ U (z i) :=
    Measurable.of_eval fun i ↦ U.continuous.measurable.comp (measurable_pi_apply i)
  rw [diffLaw, Measure.map_map U.continuous.measurable rowDiff.continuous.measurable]
  have e : (U : Plane → Plane) ∘ rowDiff = rowDiff ∘ fun z i ↦ U (z i) := by
    funext z
    simp [rowDiff]
  rw [e, ← Measure.map_map rowDiff.continuous.measurable hr]
  congr 1

lemma meanDiff_two {w : Fin 2 → Bool} (hw : BothArms w) :
    (∀ z : Fin 2 → Plane, meanDiff z w = rowDiff z) ∨
      ∀ z : Fin 2 → Plane, meanDiff z w = -rowDiff z := by
  obtain ⟨i, hi⟩ := hw true
  obtain ⟨j, hj⟩ := hw false
  have hi' := mem_armSet.1 hi
  have hj' := mem_armSet.1 hj
  have h : (w 0 = true ∧ w 1 = false) ∨ (w 0 = false ∧ w 1 = true) := by
    have e : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases e i with rfl | rfl <;> rcases e j with rfl | rfl
    · rw [hi'] at hj'; exact absurd hj' (by decide)
    · exact Or.inl ⟨hi', hj'⟩
    · exact Or.inr ⟨hj', hi'⟩
    · rw [hi'] at hj'; exact absurd hj' (by decide)
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    intro z
    simp [-Finset.sum_boole, meanDiff, rowDiff, armSet_def, Finset.sum_filter, Finset.card_filter,
      Fin.sum_univ_two, h0, h1]
  · right
    intro z
    simp [-Finset.sum_boole, meanDiff, rowDiff, armSet_def, Finset.sum_filter, Finset.card_filter,
      Fin.sum_univ_two, h0, h1]

/-- The difference in means has the law `diffLaw`, however the treated unit is chosen. -/
lemma map_meanDiff (hZ : Measurable Z) (hW : Measurable W) (hind : IndepFun Z W P)
    (hlaw : P.map Z = Measure.pi fun _ ↦ stdGaussian Plane) (harms : ∀ᵐ ω ∂P, BothArms (W ω)) :
    P.map (fun ω ↦ meanDiff (Z ω) (W ω)) = diffLaw := by
  have : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).1 hind
  have h1 : P.map (fun ω ↦ meanDiff (Z ω) (W ω)) =
      ((P.map Z).prod (P.map W)).map fun p ↦ meanDiff p.1 p.2 := by
    rw [← hjoint, Measure.map_map measurable_meanDiff (hZ.prodMk hW)]
    rfl
  rw [h1, hlaw]
  ext B hB
  rw [Measure.map_apply measurable_meanDiff hB,
    Measure.prod_apply_symm (measurable_meanDiff hB)]
  have h2 : ∀ᵐ w ∂P.map W, (Measure.pi fun _ : Fin 2 ↦ stdGaussian Plane)
      ((fun z ↦ (z, w)) ⁻¹' ((fun p : (Fin 2 → Plane) × (Fin 2 → Bool) ↦
        meanDiff p.1 p.2) ⁻¹' B)) = diffLaw B := by
    refine (ae_map_iff hW.aemeasurable (Set.toFinite _).measurableSet).2 ?_
    filter_upwards [harms] with ω hω
    have h3 := meanDiff_two hω
    rcases h3 with h3 | h3
    · rw [diffLaw, Measure.map_apply rowDiff.continuous.measurable hB]
      congr 1
      ext z
      simp [h3]
    · rw [← diffLaw_spherical (LinearIsometryEquiv.neg ℝ), diffLaw,
        Measure.map_map (LinearIsometryEquiv.neg ℝ).continuous.measurable
          rowDiff.continuous.measurable, Measure.map_apply
          ((LinearIsometryEquiv.neg ℝ).continuous.measurable.comp rowDiff.continuous.measurable) hB]
      congr 1
      ext z
      simp [h3]
  rw [lintegral_congr_ae h2, lintegral_const, measure_univ, mul_one]

/-- The common variance of the two coordinates of the difference. -/
noncomputable def coordVar : ℝ := (∫ x, ‖x‖ ^ 2 ∂diffLaw) / 2

lemma integral_coord (i j : Fin 2) :
    ∫ x, x i * x j ∂diffLaw = if i = j then coordVar else 0 := by
  have h2 : Integrable (fun x : Plane ↦ ‖x‖ ^ 2) diffLaw :=
    (IsGaussian.memLp_two_id (μ := diffLaw)).integrable_norm_pow two_ne_zero
  have h := diffLaw_spherical.integral_inner_mul_inner h2 (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)
  simp only [inner_single] at h
  rw [h, coordVar]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

lemma integral_coord_zero (i : Fin 2) : ∫ x, x i ∂diffLaw = 0 := by
  have h := diffLaw_spherical.integral_inner (EuclideanSpace.single i 1)
  simpa only [inner_single] using h

lemma coordVar_pos : 0 < coordVar := by
  let L : StrongDual ℝ Plane := EuclideanSpace.proj 0
  have hL : 0 < Var[L; stdGaussian Plane] := by
    rw [variance_dual_stdGaussian]
    have : L ≠ 0 := fun h ↦ by
      have h1 := congrArg (fun f : StrongDual ℝ Plane ↦ f (EuclideanSpace.single 0 1)) h
      simp [L] at h1
    positivity
  let π : Measure (Fin 2 → Plane) := Measure.pi fun _ ↦ stdGaussian Plane
  have hi : iIndepFun (fun (i : Fin 2) (z : Fin 2 → Plane) ↦ L (z i)) π :=
    iIndepFun_pi (X := fun _ ↦ L) fun _ ↦ L.continuous.measurable.aemeasurable
  have hmp : ∀ i : Fin 2, MeasurePreserving (fun z : Fin 2 → Plane ↦ z i) π (stdGaussian Plane) :=
    fun i ↦ measurePreserving_eval (fun _ ↦ stdGaussian Plane) i
  have hLm : MemLp L 2 (stdGaussian Plane) := IsGaussian.memLp_dual _ L 2 (by simp)
  have hmem : ∀ i : Fin 2, MemLp (fun z : Fin 2 → Plane ↦ L (z i)) 2 π := fun i ↦
    hLm.comp_measurePreserving (hmp i)
  have hvar : ∀ i : Fin 2, Var[fun z : Fin 2 → Plane ↦ L (z i); π] = Var[L; stdGaussian Plane] :=
    fun i ↦ by
      rw [← (hmp i).map_eq, variance_map L.continuous.aemeasurable (hmp i).aemeasurable]
      rfl
  have h1 : Var[fun z : Fin 2 → Plane ↦ L (z 0) - L (z 1); π] = 2 * Var[L; stdGaussian Plane] := by
    rw [variance_fun_sub (hmem 0) (hmem 1), hvar, hvar,
      (hi.indepFun (by decide : (0 : Fin 2) ≠ 1)).covariance_eq_zero (hmem 0) (hmem 1)]
    ring
  have h2 : Var[L; diffLaw] = Var[fun z : Fin 2 → Plane ↦ L (z 0) - L (z 1); π] := by
    rw [diffLaw, variance_map L.continuous.aemeasurable rowDiff.continuous.aemeasurable]
    congr 1
  have h3 : Var[L; diffLaw] = coordVar := by
    have h4 := integral_coord 0 0
    rw [variance_eq_integral L.continuous.aemeasurable]
    have h5 : ∫ x, L x ∂diffLaw = 0 := integral_coord_zero 0
    rw [h5]
    simp only [ite_true] at h4
    rw [← h4]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (x 0 - 0) ^ 2 = x 0 * x 0
    ring
  rw [← h3, h2, h1]
  positivity

lemma indep_coord : IndepFun (fun x : Plane ↦ x 0) (fun x ↦ x 1) diffLaw := by
  have h : HasGaussianLaw (fun x : Plane ↦ (x 0, x 1)) diffLaw :=
    (IsGaussian.hasGaussianLaw_id (μ := diffLaw)).map_fun
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod (EuclideanSpace.proj 1))
  refine h.indepFun_of_covariance_eq_zero ?_
  rw [covariance]
  simp only [integral_coord_zero, sub_zero, integral_coord]
  simp

/-- The bound on the first coordinate. -/
def strip (c : ℝ) : Set Plane := {x | |x 0| ≤ c}

lemma measurableSet_strip (c : ℝ) : MeasurableSet (strip c) :=
  measurableSet_le (by fun_prop) measurable_const

lemma law_coord : diffLaw.map (fun x : Plane ↦ x 0) = gaussianReal 0 coordVar.toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := diffLaw) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  have h5 : ∫ x : Plane, EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x ∂diffLaw = 0 :=
    integral_coord_zero 0
  have h6 : Var[EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2); diffLaw] = coordVar := by
    have h4 := integral_coord 0 0
    rw [variance_eq_integral (by fun_prop), h5]
    simp only [ite_true] at h4
    rw [← h4]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (x 0 - 0) ^ 2 = x 0 * x 0
    ring
  rw [h5, h6] at h
  exact h

lemma strip_pos {c : ℝ} (hc : 0 < c) : 0 < diffLaw ({x : Plane | x 0 ≠ 0} ∩ strip c) := by
  have hm : Measurable fun x : Plane ↦ x 0 := by fun_prop
  have hs : MeasurableSet (Set.Ioc (0 : ℝ) c) := measurableSet_Ioc
  have h1 : 0 < diffLaw.map (fun x : Plane ↦ x 0) (Set.Ioc 0 c) := by
    rw [law_coord]
    refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    have h2 := gaussianReal_absolutelyContinuous' 0
      (v := coordVar.toNNReal) (Real.toNNReal_pos.2 coordVar_pos).ne' h0
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_eq_zero] at h2
    linarith
  rw [Measure.map_apply hm hs] at h1
  refine h1.trans_le (measure_mono fun x hx ↦ ⟨hx.1.ne', ?_⟩)
  exact abs_le.2 ⟨by linarith [hx.1], hx.2⟩

/-- The region that both bounds leave. -/
def box (c b : ℝ) : Set Plane := {x | |x 0 + x 1| ≤ b ∧ |x 0| ≤ c}

lemma measurableSet_box (c b : ℝ) : MeasurableSet (box c b) :=
  (measurableSet_le (by fun_prop : Measurable fun x : Plane ↦ |x 0 + x 1|) measurable_const).inter
    (measurableSet_strip c)

lemma tendsto_box (c : ℝ) {f : Plane → ℝ} (hf : Integrable f diffLaw) :
    Tendsto (fun n : ℕ ↦ ∫ x in box c n, f x ∂diffLaw) atTop
      (𝓝 (∫ x in strip c, f x ∂diffLaw)) := by
  have hU : ⋃ n : ℕ, box c n = strip c := by
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨_, h⟩ ↦ h.2, fun h ↦ ⟨⌈|x 0 + x 1|⌉₊, Nat.le_ceil _, h⟩⟩
  have h := tendsto_setIntegral_of_monotone (μ := diffLaw) (f := f)
    (fun n : ℕ ↦ measurableSet_box c n)
    (fun m n hmn x hx ↦ ⟨hx.1.trans (by exact_mod_cast hmn), hx.2⟩) hf.integrableOn
  rwa [hU] at h

lemma integrable_coord (i j : Fin 2) : Integrable (fun x : Plane ↦ x i * x j) diffLaw := by
  have h : ∀ i : Fin 2, MemLp (fun x : Plane ↦ x i) 2 diffLaw := fun i ↦
    IsGaussian.memLp_dual _ (EuclideanSpace.proj (𝕜 := ℝ) i) 2 (by simp)
  exact (h i).integrable_mul (h j)

lemma strip_moments (c : ℝ) :
    ∫ x in strip c, x 0 * x 1 ∂diffLaw = 0 ∧
      ∫ x in strip c, x 1 * x 1 ∂diffLaw = diffLaw.real (strip c) * coordVar := by
  have hs := measurableSet_strip c
  have hI : MeasurableSet {t : ℝ | |t| ≤ c} := measurableSet_le (by fun_prop) measurable_const
  constructor
  · have h := (indep_coord.comp (φ := {t : ℝ | |t| ≤ c}.indicator id) (ψ := id)
      (measurable_id.indicator hI) measurable_id).integral_mul_eq_mul_integral
      ((measurable_id.indicator hI).comp (by fun_prop)).aestronglyMeasurable
      (by fun_prop)
    have e : ∫ x, (id ∘ fun x : Plane ↦ x 1) x ∂diffLaw = 0 := integral_coord_zero 1
    rw [e, mul_zero] at h
    rw [← integral_indicator hs, ← h]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : |x 0| ≤ c <;> simp [strip, Set.indicator, hx]
  · have h := (indep_coord.comp (φ := {t : ℝ | |t| ≤ c}.indicator fun _ ↦ 1) (ψ := fun t ↦ t * t)
      (measurable_const.indicator hI) (by fun_prop)).integral_mul_eq_mul_integral
      ((measurable_const.indicator hI).comp (by fun_prop)).aestronglyMeasurable
      (by fun_prop)
    have e : ∫ x, ((fun t : ℝ ↦ t * t) ∘ fun x : Plane ↦ x 1) x ∂diffLaw = coordVar := by
      have := integral_coord 1 1
      simpa using this
    have e2 : ∫ x, (({t : ℝ | |t| ≤ c}.indicator fun _ ↦ (1 : ℝ)) ∘ fun x : Plane ↦ x 0) x
        ∂diffLaw = diffLaw.real (strip c) := by
      rw [← integral_indicator_one hs]
      rfl
    rw [e, e2] at h
    rw [← integral_indicator hs, ← h]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : |x 0| ≤ c <;> simp [strip, Set.indicator, hx]

lemma box_mean (c b : ℝ) (i : Fin 2) : ∫ x in box c b, x i ∂diffLaw = 0 := by
  have h := diffLaw_spherical.integral_comp (LinearIsometryEquiv.neg ℝ)
    ((box c b).indicator fun x ↦ x i)
  have e : ∀ x : Plane, (box c b).indicator (fun x ↦ x i) (LinearIsometryEquiv.neg ℝ x) =
      -(box c b).indicator (fun x ↦ x i) x := fun x ↦ by
    have h1 : LinearIsometryEquiv.neg ℝ x ∈ box c b ↔ x ∈ box c b := by
      have h2 : |(-x) 0 + (-x) 1| = |x 0 + x 1| := by
        rw [← abs_neg]; congr 1; simp only [PiLp.neg_apply]; ring
      have h3 : |(-x) 0| = |x 0| := by simp
      change |(-x) 0 + (-x) 1| ≤ b ∧ |(-x) 0| ≤ c ↔ |x 0 + x 1| ≤ b ∧ |x 0| ≤ c
      rw [h2, h3]
    by_cases hx : x ∈ box c b
    · rw [Set.indicator_of_mem (h1.2 hx), Set.indicator_of_mem hx]
      simp
    · rw [Set.indicator_of_notMem (fun h ↦ hx (h1.1 h)), Set.indicator_of_notMem hx, neg_zero]
  simp only [e, integral_neg, integral_indicator (measurableSet_box c b)] at h
  linarith

/-- The linear map `z ↦ (z₀ + z₁, z₀)` that gives the covariates their correlation. -/
noncomputable def shear : Plane ≃ₗ[ℝ] Plane where
  toFun z := !₂[z 0 + z 1, z 0]
  invFun y := !₂[y 1, y 0 - y 1]
  map_add' z z' := by ext i; fin_cases i <;> simp; ring
  map_smul' t z := by ext i; fin_cases i <;> simp; ring
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp

lemma shear_zero (z : Plane) : shear z 0 = z 0 + z 1 := rfl

lemma shear_one (z : Plane) : shear z 1 = z 0 := rfl

lemma meanDiff_shear (z : Fin 2 → Plane) (w : Fin 2 → Bool) :
    meanDiff (fun i ↦ shear (z i)) w = shear (meanDiff z w) := by
  simp only [meanDiff, map_sub, map_smul, map_sum]

lemma corr_of_mean_zero {Q : Measure Ω} {f g : Ω → ℝ} (hf : AEMeasurable f Q)
    (hg : AEMeasurable g Q) (hf0 : ∫ ω, f ω ∂Q = 0) (hg0 : ∫ ω, g ω ∂Q = 0) :
    corr Q f g = (∫ ω, f ω * g ω ∂Q) / (√(∫ ω, f ω * f ω ∂Q) * √(∫ ω, g ω * g ω ∂Q)) := by
  rw [corr, covariance, variance_eq_integral hf, variance_eq_integral hg, hf0, hg0]
  simp only [sub_zero, sq]

lemma corr_sq {A B C p : ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) :
    (C / p / (√(A / p) * √(B / p))) ^ 2 = C ^ 2 / (A * B) := by
  rw [div_pow, mul_pow, Real.sq_sqrt (div_pos hA hp).le, Real.sq_sqrt (div_pos hB hp).le]
  field_simp

/-- For a small bound `c` and a large bound `n`, the squared correlation over the region is not
`1 / 2`. -/
lemma exists_region {m c : ℝ} (hm : m = coordVar) (hm0 : 0 < m) (hc0 : 0 < c)
    (hc2 : c ^ 2 = m / 4) : ∃ n : ℕ, 1 ≤ n ∧
      0 < ∫ x in box c n, (x 0 + x 1) * (x 0 + x 1) ∂diffLaw ∧
      0 < ∫ x in box c n, x 0 * x 0 ∂diffLaw ∧ 0 < diffLaw.real (box c n) ∧
      (∫ x in box c n, (x 0 + x 1) * x 0 ∂diffLaw) ^ 2 /
        ((∫ x in box c n, (x 0 + x 1) * (x 0 + x 1) ∂diffLaw) *
          ∫ x in box c n, x 0 * x 0 ∂diffLaw) ≠ 1 / 2 := by
  let A : ℕ → ℝ := fun n ↦ ∫ x in box c n, (x 0 + x 1) * (x 0 + x 1) ∂diffLaw
  let B : ℕ → ℝ := fun n ↦ ∫ x in box c n, x 0 * x 0 ∂diffLaw
  let C : ℕ → ℝ := fun n ↦ ∫ x in box c n, (x 0 + x 1) * x 0 ∂diffLaw
  let p : ℕ → ℝ := fun n ↦ diffLaw.real (box c n)
  obtain ⟨q, hq⟩ : ∃ q, q = ∫ x in strip c, x 0 * x 0 ∂diffLaw := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = diffLaw.real (strip c) := ⟨_, rfl⟩
  have hi := integrable_coord
  have hiA : Integrable (fun x : Plane ↦ (x 0 + x 1) * (x 0 + x 1)) diffLaw := by
    refine (((hi 0 0).add (hi 0 1)).add ((hi 0 1).add (hi 1 1))).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]; ring
  have hiC : Integrable (fun x : Plane ↦ (x 0 + x 1) * x 0) diffLaw := by
    refine ((hi 0 0).add (hi 0 1)).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]; ring
  obtain ⟨s1, s2⟩ := strip_moments c
  rw [← hr, ← hm] at s2
  have hsplitC : ∫ x in strip c, (x 0 + x 1) * x 0 ∂diffLaw = q := by
    have e : ∀ x : Plane, (x 0 + x 1) * x 0 = x 0 * x 0 + x 0 * x 1 := fun x ↦ by ring
    simp only [e]
    rw [integral_add (hi 0 0).integrableOn (hi 0 1).integrableOn, s1, add_zero, hq]
  have hsplitA : ∫ x in strip c, (x 0 + x 1) * (x 0 + x 1) ∂diffLaw = q + r * m := by
    have e : ∀ x : Plane, (x 0 + x 1) * (x 0 + x 1) =
        (x 0 * x 0 + x 1 * x 1) + 2 * (x 0 * x 1) := fun x ↦ by ring
    simp only [e]
    have h2 : Integrable (fun x : Plane ↦ x 0 * x 0 + x 1 * x 1) diffLaw := (hi 0 0).add (hi 1 1)
    rw [integral_add h2.integrableOn ((hi 0 1).const_mul 2).integrableOn,
      integral_add (hi 0 0).integrableOn (hi 1 1).integrableOn, integral_const_mul, s1, s2,
      mul_zero, add_zero, hq]
  have tA : Tendsto A atTop (𝓝 (q + r * m)) := hsplitA ▸ tendsto_box c hiA
  have tB : Tendsto B atTop (𝓝 q) := hq ▸ tendsto_box c (hi 0 0)
  have tC : Tendsto C atTop (𝓝 q) := hsplitC ▸ tendsto_box c hiC
  have tp : Tendsto p atTop (𝓝 r) := by
    have h := tendsto_box c (integrable_const (1 : ℝ) (μ := diffLaw))
    simp only [setIntegral_const, smul_eq_mul, mul_one] at h
    rw [hr]
    exact h
  have hpos := strip_pos hc0
  have hr0 : 0 < r := by
    rw [hr, measureReal_def]
    exact ENNReal.toReal_pos (hpos.trans_le (measure_mono Set.inter_subset_right)).ne'
      (measure_ne_top _ _)
  have hq0 : 0 < q := by
    rw [hq, setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun x ↦ mul_self_nonneg _)
      (hi 0 0).integrableOn]
    refine hpos.trans_le (measure_mono fun x hx ↦ ⟨?_, hx.2⟩)
    exact mul_self_ne_zero.2 hx.1
  have hqr : q ≤ r * (m / 4) := by
    rw [hq, ← hc2]
    have h1 : ∫ x in strip c, x 0 * x 0 ∂diffLaw ≤ ∫ _x in strip c, c ^ 2 ∂diffLaw := by
      refine setIntegral_mono_on (hi 0 0).integrableOn (integrable_const _).integrableOn
        (measurableSet_strip c) fun x hx ↦ ?_
      have h0 : |x 0| ≤ c := hx
      have h2 := sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2
      linarith [sq (x 0)]
    rwa [setIntegral_const, smul_eq_mul, ← hr] at h1
  have hlim : Tendsto (fun n ↦ C n ^ 2 / (A n * B n)) atTop
      (𝓝 (q ^ 2 / ((q + r * m) * q))) :=
    (tC.pow 2).div (tA.mul tB) (by positivity)
  have hne : q ^ 2 / ((q + r * m) * q) ≠ 1 / 2 := fun h ↦ by
    rw [div_eq_div_iff (by positivity) two_ne_zero] at h
    have h1 : q * (q - r * m) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hq0.ne' h2
    · nlinarith [mul_pos hr0 hm0]
  exact ((eventually_ge_atTop 1).and
    ((tA.eventually_const_lt (by positivity : 0 < q + r * m)).and
      ((tB.eventually_const_lt hq0).and ((tp.eventually_const_lt hr0).and
        (hlim.eventually_ne hne))))).exists

lemma full_moments :
    ∫ x : Plane, (x 0 + x 1) * x 0 ∂diffLaw = coordVar ∧
      ∫ x : Plane, (x 0 + x 1) * (x 0 + x 1) ∂diffLaw = 2 * coordVar ∧
      ∫ x : Plane, x 0 * x 0 ∂diffLaw = coordVar := by
  have hi := integrable_coord
  have h00 : ∫ x : Plane, x 0 * x 0 ∂diffLaw = coordVar := by rw [integral_coord]; simp
  have h11 : ∫ x : Plane, x 1 * x 1 ∂diffLaw = coordVar := by rw [integral_coord]; simp
  have h01 : ∫ x : Plane, x 0 * x 1 ∂diffLaw = 0 := by rw [integral_coord]; simp
  refine ⟨?_, ?_, h00⟩
  · have e : ∀ x : Plane, (x 0 + x 1) * x 0 = x 0 * x 0 + x 0 * x 1 := fun x ↦ by ring
    simp only [e]
    rw [integral_add (hi 0 0) (hi 0 1), h00, h01, add_zero]
  · have e : ∀ x : Plane, (x 0 + x 1) * (x 0 + x 1) =
        (x 0 * x 0 + x 1 * x 1) + 2 * (x 0 * x 1) := fun x ↦ by ring
    simp only [e]
    have h2 : Integrable (fun x : Plane ↦ x 0 * x 0 + x 1 * x 1) diffLaw := (hi 0 0).add (hi 1 1)
    rw [integral_add h2 ((hi 0 1).const_mul 2),
      integral_add (hi 0 0) (hi 1 1), integral_const_mul, h00, h11, h01]
    ring

omit [IsProbabilityMeasure P] in
/-- The correlation of the two differences given that `D` falls in `B`, for a symmetric law. -/
lemma corr_cond {D : Ω → Plane} (hDm : Measurable D) (hDlaw : P.map D = diffLaw) {B : Set Plane}
    (hB : MeasurableSet B) (h0 : ∀ i : Fin 2, ∫ x in B, x i ∂diffLaw = 0) :
    corr P[|D ⁻¹' B] (fun ω ↦ D ω 0 + D ω 1) (fun ω ↦ D ω 0) =
      (∫ x in B, (x 0 + x 1) * x 0 ∂diffLaw) / diffLaw.real B /
        (√((∫ x in B, (x 0 + x 1) * (x 0 + x 1) ∂diffLaw) / diffLaw.real B) *
          √((∫ x in B, x 0 * x 0 ∂diffLaw) / diffLaw.real B)) := by
  have hmom : ∀ {f : Plane → ℝ}, Measurable f →
      ∫ ω, f (D ω) ∂P[|D ⁻¹' B] = (∫ x in B, f x ∂diffLaw) / diffLaw.real B := fun hf ↦ by
    rw [integral_cond', ← hDlaw, map_measureReal_apply hDm hB,
      setIntegral_map hB hf.aestronglyMeasurable hDm.aemeasurable]
  have hL : ∀ i : Fin 2, Integrable (fun x : Plane ↦ x i) diffLaw := fun i ↦
    (IsGaussian.memLp_dual diffLaw (EuclideanSpace.proj (𝕜 := ℝ) i) 1 (by simp)).integrable le_rfl
  have e1 : ∫ ω, D ω 0 + D ω 1 ∂P[|D ⁻¹' B] = 0 := by
    rw [hmom (f := fun x ↦ x 0 + x 1) (by fun_prop), integral_add (hL 0).integrableOn
      (hL 1).integrableOn, h0, h0, add_zero, zero_div]
  have e2 : ∫ ω, D ω 0 ∂P[|D ⁻¹' B] = 0 := by
    rw [hmom (f := fun x ↦ x 0) (by fun_prop), h0, zero_div]
  have m1 : Measurable fun ω ↦ D ω 0 + D ω 1 :=
    (by fun_prop : Measurable fun x : Plane ↦ x 0 + x 1).comp hDm
  have m2 : Measurable fun ω ↦ D ω 0 := (by fun_prop : Measurable fun x : Plane ↦ x 0).comp hDm
  rw [corr_of_mean_zero m1.aemeasurable m2.aemeasurable e1 e2,
    hmom (f := fun x ↦ (x 0 + x 1) * x 0) (by fun_prop),
    hmom (f := fun x ↦ (x 0 + x 1) * (x 0 + x 1)) (by fun_prop),
    hmom (f := fun x ↦ x 0 * x 0) (by fun_prop)]

/-- `separate_bounds` for a difference in means with the law `diffLaw`. -/
lemma exists_corr_ne {D : Ω → Plane} (hDm : Measurable D) (hDlaw : P.map D = diffLaw) :
    ∃ b > 0, ∃ c > 0, P (D ⁻¹' box c b) ≠ 0 ∧
      corr P[|D ⁻¹' box c b] (fun ω ↦ D ω 0 + D ω 1) (fun ω ↦ D ω 0) ≠
        corr P (fun ω ↦ D ω 0 + D ω 1) fun ω ↦ D ω 0 := by
  have hm0 := coordVar_pos
  have hc0 : 0 < √coordVar / 2 := by positivity
  have hc2 : (√coordVar / 2) ^ 2 = coordVar / 4 := by
    rw [div_pow, Real.sq_sqrt hm0.le]; norm_num
  obtain ⟨n, hn1, hnA, hnB, hnp, hnC⟩ := exists_region rfl hm0 hc0 hc2
  generalize √coordVar / 2 = c at *
  have hP : P (D ⁻¹' box c n) ≠ 0 := fun h0 ↦ by
    rw [← hDlaw, map_measureReal_apply hDm (measurableSet_box c n), measureReal_def, h0,
      ENNReal.toReal_zero] at hnp
    exact lt_irrefl _ hnp
  refine ⟨n, by exact_mod_cast hn1, c, hc0, hP, ?_⟩
  have h1 := corr_cond hDm hDlaw (measurableSet_box c n) (box_mean c n)
  have h2 := corr_cond hDm hDlaw MeasurableSet.univ fun i ↦ by
    rw [setIntegral_univ, integral_coord_zero]
  obtain ⟨f1, f2, f3⟩ := full_moments
  simp only [setIntegral_univ, f1, f2, f3, Set.preimage_univ, cond_univ] at h2
  rw [h1, h2]
  intro h
  have h3 := congrArg (fun t : ℝ ↦ t ^ 2) h
  beta_reduce at h3
  have hu : 0 < diffLaw.real Set.univ := by rw [probReal_univ]; exact one_pos
  rw [corr_sq hnA hnB hnp, corr_sq (by positivity) hm0 hu] at h3
  refine hnC (h3.trans ?_)
  field_simp

/-- The difference in the means of covariate `j`, for the covariates `(z₀ + z₁, z₀)`. -/
noncomputable def covariateDiff (z : Fin 2 → Plane) (w : Fin 2 → Bool) (j : Fin 2) : ℝ :=
  meanDiff (fun i ↦ shear (z i)) w j

lemma covariateDiff_zero (z : Fin 2 → Plane) (w : Fin 2 → Bool) :
    covariateDiff z w 0 = meanDiff z w 0 + meanDiff z w 1 := by
  rw [covariateDiff, meanDiff_shear, shear_zero]

lemma covariateDiff_one (z : Fin 2 → Plane) (w : Fin 2 → Bool) :
    covariateDiff z w 1 = meanDiff z w 0 := by
  rw [covariateDiff, meanDiff_shear, shear_one]

/-- **Section 4**: the covariates `X i = (Z i 0 + Z i 1, Z i 0)`, with independent standard normal
rows `Z i`, are ellipsoidally symmetric, and the assignment is independent of them. There are
positive bounds `b` and `c` for the two differences in means such that the correlation of the two
differences given that both bounds hold differs from their correlation before. -/
theorem separate_bounds (hZ : Measurable Z) (hW : Measurable W) (hind : IndepFun Z W P)
    (hlaw : P.map Z = Measure.pi fun _ ↦ stdGaussian Plane) (harms : ∀ᵐ ω ∂P, BothArms (W ω)) :
    ∃ b > 0, ∃ c > 0,
      P {ω | |covariateDiff (Z ω) (W ω) 0| ≤ b ∧ |covariateDiff (Z ω) (W ω) 1| ≤ c} ≠ 0 ∧
      corr P[|{ω | |covariateDiff (Z ω) (W ω) 0| ≤ b ∧ |covariateDiff (Z ω) (W ω) 1| ≤ c}]
          (fun ω ↦ covariateDiff (Z ω) (W ω) 0) (fun ω ↦ covariateDiff (Z ω) (W ω) 1) ≠
        corr P (fun ω ↦ covariateDiff (Z ω) (W ω) 0) fun ω ↦ covariateDiff (Z ω) (W ω) 1 := by
  obtain ⟨b, hb, c, hc, hP, h⟩ :=
    exists_corr_ne (measurable_meanDiff_comp hZ hW) (map_meanDiff hZ hW hind hlaw harms)
  refine ⟨b, hb, c, hc, ?_⟩
  simp only [covariateDiff_zero, covariateDiff_one]
  exact ⟨hP, h⟩

/-- The hypotheses of `separate_bounds` hold for the standard normal rows themselves, with the first
unit treated, and the rows are rotation invariant. -/
theorem separate_bounds_model :
    RotationInvariant (Measure.pi fun _ : Fin 2 ↦ stdGaussian Plane) (id : (Fin 2 → Plane) → _) ∧
      ∃ b > 0, ∃ c > 0,
        corr (Measure.pi fun _ : Fin 2 ↦ stdGaussian Plane)[|
            {z | |covariateDiff z ![true, false] 0| ≤ b ∧
              |covariateDiff z ![true, false] 1| ≤ c}]
            (fun z ↦ covariateDiff z ![true, false] 0) (fun z ↦ covariateDiff z ![true, false] 1) ≠
          corr (Measure.pi fun _ : Fin 2 ↦ stdGaussian Plane)
            (fun z ↦ covariateDiff z ![true, false] 0)
            fun z ↦ covariateDiff z ![true, false] 1 := by
  refine ⟨rotationInvariant_pi (fun _ ↦ isSphericallySymmetric_stdGaussian (E := Plane))
    measurable_id Measure.map_id, ?_⟩
  have harms : BothArms (![true, false] : Fin 2 → Bool) := by
    intro b
    cases b
    · exact ⟨1, mem_armSet.2 rfl⟩
    · exact ⟨0, mem_armSet.2 rfl⟩
  obtain ⟨b, hb, c, hc, -, h⟩ := separate_bounds
    (P := Measure.pi fun _ : Fin 2 ↦ stdGaussian Plane) (Z := id) (W := fun _ ↦ ![true, false])
    measurable_id measurable_const (indepFun_const_right _ _) Measure.map_id
    (.of_forall fun _ ↦ harms)
  exact ⟨b, hb, c, hc, h⟩

end ExperimentLib.MorganRubin
