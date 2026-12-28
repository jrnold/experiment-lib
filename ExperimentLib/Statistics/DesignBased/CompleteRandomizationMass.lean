module

public import ExperimentLib.Statistics.DesignBased.CompleteRandomization
public import Causalean.Stat.FiniteDesign.FiniteDesignMeasure
public import PaperLib.Probability.CentralLimitTheorem.FinitePopulationMoments

/-!
# The mass function of complete randomization

Causalean's `crdOn K hK` and PaperLib's `creSubsetMeasure ι K` are the same design on `ι → Bool`:
each assignment with `K` treated units has probability `1 / (N choose K)`. The second form is the
one that the finite-population central limit theorem uses.

## Main results

* `crdOn_p`: the mass function.
* `toMeasure_crdOn`: the measure of `crdOn` is `creSubsetMeasure`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased Causalean.Experimentation.TwoStageInterference

namespace ExperimentLib.Statistics.DesignBased

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under complete randomization each assignment with `K` treated units has probability
`1 / (N choose K)`, and the others have probability zero. -/
theorem crdOn_p (K : ℕ) (hK : K ≤ Fintype.card ι) (w : ι → Bool) :
    (crdOn K hK).p w =
      if #{i | w i = true} = K then 1 / ((Fintype.card ι).choose K : ℝ) else 0 := by
  classical
  have h := E_crdOn K hK fun w' ↦ if w' = w then 1 else 0
  have h1 : (crdOn K hK).E (fun w' ↦ if w' = w then 1 else 0) = (crdOn K hK).p w := by
    simp [FiniteDesign.E]
  rw [← h1, h]
  have hs : ∀ S : {S : Finset ι // #S = K},
      (fun i ↦ decide (i ∈ S.val)) = w ↔ S.val = ({i | w i = true} : Finset ι) := by
    intro S
    constructor
    · rintro rfl
      ext i
      simp
    · intro hS
      funext i
      rw [hS]
      cases hw : w i <;> simp [hw]
  simp only [FiniteDesign.E, hs, completeRandomization, completeRandomization_card, mul_ite,
    mul_one, mul_zero]
  split_ifs with hw
  · rw [sum_eq_single (⟨({i | w i = true} : Finset ι), hw⟩ : {S : Finset ι // #S = K})]
    · simp
    · exact fun S _ hS ↦ ite_eq_right fun h' ↦ hS (Subtype.ext h')
    · simp
  · exact sum_eq_zero fun S _ ↦ ite_eq_right fun h' ↦ hw (by rw [← h', S.2])

/-- Expectations under `crdOn` are integrals against `creSubsetMeasure`. -/
theorem E_crdOn_eq_integral_creSubsetMeasure (K : ℕ) (hK : K ≤ Fintype.card ι)
    (f : (ι → Bool) → ℝ) : (crdOn K hK).E f = ∫ w, f w ∂creSubsetMeasure ι K := by
  rw [integral_creSubsetMeasure, FiniteDesign.E, creFinset_def, sum_filter, sum_div]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [crdOn_p, armSet_def]
  split_ifs <;> ring

/-- The measure of `crdOn` is `creSubsetMeasure`. -/
theorem toMeasure_crdOn (K : ℕ) (hK : K ≤ Fintype.card ι) :
    (crdOn K hK).toMeasure = creSubsetMeasure ι K := by
  have := isProbabilityMeasure_creSubsetMeasure hK
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [← measureReal_eq_measureReal_iff]
  have hm : MeasurableSet ({w} : Set (ι → Bool)) := measurableSet_singleton w
  rw [← integral_indicator_one hm, ← integral_indicator_one hm, FiniteDesign.integral_toMeasure,
    E_crdOn_eq_integral_creSubsetMeasure]

end ExperimentLib.Statistics.DesignBased
