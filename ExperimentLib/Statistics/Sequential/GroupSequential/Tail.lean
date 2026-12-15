module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.Order.IntermediateValue
public import TauCeti.Probability.Cdf

/-!
# Upper tails of atomless statistics

The critical values of a group-sequential test solve `P(c ≤ M) = α` for a real statistic `M`,
such as the largest standardized statistic over the looks. This file gives the one-dimensional
facts behind every such equation: when `M` has no atoms, `c ↦ P(c ≤ M)` is continuous, tends to
`1` at `-∞` and to `0` at `+∞`, so every level in `(0, 1)` is attained; it is strictly
decreasing wherever `M` puts mass in every interval, so the solution is unique there. The same
holds for `c ↦ P(A ∩ {c ≤ M})` on any event `A`, which is the step function of the Lan–DeMets
recursion.

## Main definitions

* `upperTail P M c = P.real {c ≤ M}`.

## Main results

* `continuous_upperTail`, `tendsto_upperTail_atTop`, `tendsto_upperTail_atBot`.
* `exists_upperTail_eq`: every level in `(0, 1)` is attained.
* `upperTail_lt_upperTail`: strict decrease where `M` charges the interval between.
* `exists_measureReal_inter_le_eq`: every level in `(0, P(A))` is attained by
  `c ↦ P(A ∩ {c ≤ M})`.

## Implementation notes

Continuity comes from the continuity of the distribution function of an atomless law
(`continuous_cdf_of_noAtoms`, TauCeti), applied to the law of `M`, and for events `A` to the
conditional law `P[|A]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace ExperimentLib.Statistics.Sequential.GroupSequential

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The upper tail `c ↦ P(c ≤ M)` of a real statistic `M`. -/
noncomputable def upperTail (P : Measure Ω) (M : Ω → ℝ) (c : ℝ) : ℝ :=
  P.real {ω | c ≤ M ω}

/-- A statistic with no atoms has an atomless law. -/
theorem nullSingletonClass_map {P : Measure Ω} {M : Ω → ℝ} (hM : Measurable M)
    (hatom : ∀ c, P {ω | M ω = c} = 0) : NullSingletonClass (P.map M) :=
  ⟨fun c => by
    rw [Measure.map_apply hM (measurableSet_singleton c)]
    simpa [Set.preimage, Set.mem_singleton_iff] using hatom c⟩

/-- For an atomless statistic, the upper tail is one minus the distribution function. -/
theorem upperTail_eq_one_sub_cdf {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ}
    (hM : Measurable M) (hatom : ∀ c, P {ω | M ω = c} = 0) (c : ℝ) :
    upperTail P M c = 1 - cdf (P.map M) c := by
  have : NullSingletonClass (P.map M) := nullSingletonClass_map hM hatom
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, upperTail,
    measureReal_congr (Ioi_ae_eq_Ici (μ := P.map M) (a := c)),
    map_measureReal_apply hM measurableSet_Ici]
  rfl

/-- The upper tail of an atomless statistic is continuous. -/
theorem continuous_upperTail {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ}
    (hM : Measurable M) (hatom : ∀ c, P {ω | M ω = c} = 0) :
    Continuous (upperTail P M) := by
  have : NullSingletonClass (P.map M) := nullSingletonClass_map hM hatom
  have h : upperTail P M = fun c => 1 - cdf (P.map M) c :=
    funext (upperTail_eq_one_sub_cdf hM hatom)
  rw [h]
  exact continuous_const.sub (Measure.continuous_cdf_of_noAtoms _)

/-- The upper tail tends to `0` at `+∞`. -/
theorem tendsto_upperTail_atTop {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ}
    (hM : Measurable M) (hatom : ∀ c, P {ω | M ω = c} = 0) :
    Tendsto (upperTail P M) atTop (𝓝 0) := by
  have h : upperTail P M = fun c => 1 - cdf (P.map M) c :=
    funext (upperTail_eq_one_sub_cdf hM hatom)
  rw [h]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (P.map M))

/-- The upper tail tends to `1` at `-∞`. -/
theorem tendsto_upperTail_atBot {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ}
    (hM : Measurable M) (hatom : ∀ c, P {ω | M ω = c} = 0) :
    Tendsto (upperTail P M) atBot (𝓝 1) := by
  have h : upperTail P M = fun c => 1 - cdf (P.map M) c :=
    funext (upperTail_eq_one_sub_cdf hM hatom)
  rw [h]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atBot (P.map M))

/-- The upper tail is antitone. -/
theorem antitone_upperTail (P : Measure Ω) [IsFiniteMeasure P] (M : Ω → ℝ) :
    Antitone (upperTail P M) := fun _ _ h =>
  measureReal_mono (fun _ hω => le_trans h hω)

/-- **Every level is attained.** An atomless statistic has, for each `α ∈ (0, 1)`, a critical
value `c` with `P(c ≤ M) = α` (intermediate value theorem). -/
theorem exists_upperTail_eq {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ}
    (hM : Measurable M) (hatom : ∀ c, P {ω | M ω = c} = 0) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) : ∃ c, upperTail P M c = α := by
  obtain ⟨a, ha⟩ :=
    ((tendsto_upperTail_atBot hM hatom).eventually (lt_mem_nhds hα1)).exists_forall_of_atBot
  obtain ⟨b, hb⟩ :=
    ((tendsto_upperTail_atTop hM hatom).eventually (gt_mem_nhds hα0)).exists_forall_of_atTop
  set b' := max a b
  have hab : a ≤ b' := le_max_left _ _
  have hfa : α ≤ upperTail P M a := (ha a le_rfl).le
  have hfb : upperTail P M b' ≤ α := (hb b' (le_max_right _ _)).le
  obtain ⟨c, -, hc⟩ :=
    intermediate_value_Icc' hab (continuous_upperTail hM hatom).continuousOn ⟨hfb, hfa⟩
  exact ⟨c, hc⟩

/-- **Strict decrease.** If `M` charges the open interval `(c, c')`, the upper tail drops
strictly between `c` and `c'`. -/
theorem upperTail_lt_upperTail {P : Measure Ω} [IsFiniteMeasure P] {M : Ω → ℝ}
    (hM : Measurable M) {c c' : ℝ} (hcc : c < c')
    (hpos : 0 < P {ω | c < M ω ∧ M ω < c'}) : upperTail P M c' < upperTail P M c := by
  have hdisj : Disjoint {ω | c' ≤ M ω} {ω | c < M ω ∧ M ω < c'} :=
    Set.disjoint_left.2 fun _ h1 h2 => (not_lt.2 h1) h2.2
  have hsub : {ω | c' ≤ M ω} ∪ {ω | c < M ω ∧ M ω < c'} ⊆ {ω | c ≤ M ω} := by
    rintro ω (h | h)
    · exact hcc.le.trans h
    · exact h.1.le
  have hmeas : MeasurableSet {ω | c < M ω ∧ M ω < c'} :=
    (measurableSet_lt measurable_const hM).inter (measurableSet_lt hM measurable_const)
  have h1 := measureReal_mono (μ := P) hsub
  rw [measureReal_union hdisj hmeas] at h1
  have h2 : 0 < P.real {ω | c < M ω ∧ M ω < c'} :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  unfold upperTail
  linarith

/-- **Levels attained on an event.** For an event `A` and an atomless statistic `M`, every
level in `(0, P(A))` is `P(A ∩ {c ≤ M})` for some `c`. This is the existence step of the
Lan–DeMets recursion, with `A` the event of not having stopped yet. -/
theorem exists_measureReal_inter_le_eq {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ}
    (hM : Measurable M) (hatom : ∀ c, P {ω | M ω = c} = 0) {A : Set Ω} (hA : MeasurableSet A)
    {y : ℝ} (hy0 : 0 < y) (hyA : y < P.real A) :
    ∃ c, P.real (A ∩ {ω | c ≤ M ω}) = y := by
  have hPA : P A ≠ 0 := by
    intro h
    rw [measureReal_def, h, ENNReal.toReal_zero] at hyA
    linarith
  have : IsProbabilityMeasure P[|A] := cond_isProbabilityMeasure hPA
  have hPAr : 0 < P.real A := hy0.trans hyA
  have hatom' : ∀ c, P[|A] {ω | M ω = c} = 0 := fun c => by
    rw [cond_apply hA]
    exact mul_eq_zero_of_right _ (measure_mono_null Set.inter_subset_right (hatom c))
  have hcond : ∀ c, upperTail P[|A] M c = (P.real A)⁻¹ * P.real (A ∩ {ω | c ≤ M ω}) := by
    intro c
    rw [upperTail, measureReal_def, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def]
  obtain ⟨c, hc⟩ := exists_upperTail_eq hM hatom' (α := y / P.real A) (div_pos hy0 hPAr)
    ((div_lt_one hPAr).2 hyA)
  refine ⟨c, ?_⟩
  rw [hcond, inv_mul_eq_div] at hc
  field_simp at hc
  linarith

end ExperimentLib.Statistics.Sequential.GroupSequential
