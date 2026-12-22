module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Bonferroni's lower bound for a finite intersection

## Main results

* `MeasureTheory.one_sub_sum_le_measureReal_iInter`: `1 − ∑ᵢ (1 − μ(Aᵢ)) ≤ μ(⋂ᵢ Aᵢ)` for finitely
  many measurable events under a probability measure.

## Implementation notes

PaperLib had this bound as `measureReal_iInter_ge_max` until v4.36.0 and removed it in v4.37.0.
-/

public section

namespace MeasureTheory

/-- **Bonferroni's lower bound** (the Boole–Fréchet bound for an intersection): for finitely many
[measurable events](hyp:hA) under a probability measure,
[`1 − ∑ᵢ (1 − μ(Aᵢ)) ≤ μ(⋂ᵢ Aᵢ)`](goal). -/
theorem one_sub_sum_le_measureReal_iInter {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    1 - ∑ i, (1 - μ.real (A i)) ≤ μ.real (⋂ i, A i) := by
  have h : μ.real (⋂ i, A i)ᶜ ≤ ∑ i, μ.real (A i)ᶜ := by
    rw [Set.compl_iInter]
    exact measureReal_iUnion_fintype_le _
  rw [probReal_compl_eq_one_sub (MeasurableSet.iInter hA)] at h
  simp only [fun i => probReal_compl_eq_one_sub (μ := μ) (hA i)] at h
  linarith

end MeasureTheory
