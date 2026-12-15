module

public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Independence.Basic

/-!
# Conditional independence of a sigma-algebra inside the conditioning one

If `m₂ ≤ m'`, then every `m₁` is conditionally independent of `m₂` given `m'`: an event of `m₂`
is known once `m'` is.

## Main results

* `ProbabilityTheory.condIndep_of_le_right`: `m₂ ≤ m'` gives `CondIndep m' m₁ m₂`.
* `ProbabilityTheory.condIndep_of_le_left`: `m₁ ≤ m'` gives `CondIndep m' m₁ m₂`.
* `ProbabilityTheory.condIndep_comap_const_of_indep`: independence gives conditional independence
  given a constant random variable.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {m' m₁ m₂ mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ]

/-- If `m₂ ≤ m'`, then `m₁` and `m₂` are conditionally independent given `m'`. -/
theorem condIndep_of_le_right (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ m') :
    CondIndep m' m₁ m₂ hm' μ := by
  rw [condIndep_iff m' m₁ m₂ hm' hm₁ (h₂.trans hm') μ]
  intro t1 t2 ht1 ht2
  have ht2' : MeasurableSet[m'] t2 := h₂ t2 ht2
  have hint : Integrable (t1.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrable_const 1).indicator (hm₁ t1 ht1)
  have h12 : (t1 ∩ t2).indicator (fun _ ↦ (1 : ℝ)) =
      t2.indicator (t1.indicator fun _ ↦ (1 : ℝ)) := by
    rw [Set.indicator_indicator, Set.inter_comm]
  have hpull : μ[t2.indicator (t1.indicator fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ]
      t2.indicator (μ[t1.indicator fun _ ↦ (1 : ℝ) | m']) :=
    condExp_indicator hint ht2'
  have hself : μ[t2.indicator (fun _ ↦ (1 : ℝ)) | m'] = t2.indicator (fun _ ↦ (1 : ℝ)) :=
    condExp_of_stronglyMeasurable hm'
      ((measurable_const.indicator ht2').stronglyMeasurable)
      ((integrable_const 1).indicator (hm' t2 ht2'))
  rw [h12, hself]
  refine hpull.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases h : ω ∈ t2 <;> simp [h]

/-- If `m₁ ≤ m'`, then `m₁` and `m₂` are conditionally independent given `m'`. -/
theorem condIndep_of_le_left (hm' : m' ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (h₁ : m₁ ≤ m') :
    CondIndep m' m₁ m₂ hm' μ :=
  (condIndep_of_le_right hm' hm₂ h₁).symm

/-- Independence gives conditional independence given a constant random variable. -/
theorem condIndep_comap_const_of_indep {μ : Measure Ω} [IsProbabilityMeasure μ] {β : Type*}
    [MeasurableSpace β] (c : β) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (h : Indep m₁ m₂ μ) :
    CondIndep (MeasurableSpace.comap (fun _ : Ω ↦ c) inferInstance) m₁ m₂
      (measurable_const.comap_le) μ := by
  rw [condIndep_iff _ _ _ _ hm₁ hm₂]
  intro t1 t2 ht1 ht2
  simp only [MeasurableSpace.comap_const, condExp_bot]
  refine Filter.Eventually.of_forall fun _ ↦ ?_
  have hmeas := (Indep_iff m₁ m₂ μ).mp h t1 t2 ht1 ht2
  rw [integral_indicator_const _ ((hm₁ t1 ht1).inter (hm₂ t2 ht2)),
    integral_indicator_const _ (hm₁ t1 ht1), integral_indicator_const _ (hm₂ t2 ht2)]
  simp [measureReal_def, hmeas, ENNReal.toReal_mul]

end ProbabilityTheory
