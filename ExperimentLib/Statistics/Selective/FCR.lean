module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Data.Fintype.Powerset

/-!
# Conditional coverage controls the false coverage rate

Let `M̂` be a random model (a finite set of parameters) and, for each parameter `j`, let `miss j`
be the event that its interval fails to cover. If every interval has conditional miss probability
at most `α` given each model that contains it, then the false coverage rate
`FCR = E[#{j ∈ M̂ : miss j} / #M̂ ; M̂ ≠ ∅]` is at most `α P(M̂ ≠ ∅)`, so both the FCR and the
positive FCR (`FCR / P(M̂ ≠ ∅)`) are at most `α` [leesunsuntaylor2016, Lemma 2.1]; the FCR is
due to [benjaminiyekutieli2005].

## Main definitions

* `falseCoverageRate P M̂ miss`: the FCR as a lower Lebesgue integral.

## Main results

* `falseCoverageRate_le`: `FCR ≤ α P(M̂ ≠ ∅)`.
* `falseCoverageRate_le_alpha`: `FCR ≤ α`.

## References

* [leesunsuntaylor2016], Lemma 2.1.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ExperimentLib
namespace Statistics
namespace Selective

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- The proportion of selected parameters whose intervals miss, `0` when nothing is selected. -/
noncomputable def missProportion (Mhat : Ω → Finset ι) (miss : ι → Set Ω) (ω : Ω) : ℝ≥0∞ :=
  if (Mhat ω).Nonempty then
    (∑ j ∈ Mhat ω, (miss j).indicator (1 : Ω → ℝ≥0∞) ω) / ((Mhat ω).card : ℝ≥0∞)
  else 0

/-- The false coverage rate `E[#{j ∈ M̂ : miss j} / #M̂ ; M̂ ≠ ∅]`. -/
noncomputable def falseCoverageRate (P : Measure Ω) (Mhat : Ω → Finset ι) (miss : ι → Set Ω) :
    ℝ≥0∞ :=
  ∫⁻ ω, missProportion Mhat miss ω ∂P

omit [MeasurableSpace Ω] [DecidableEq ι] in
private theorem missProportion_eq_sum (Mhat : Ω → Finset ι) (miss : ι → Set Ω) (ω : Ω) :
    missProportion Mhat miss ω =
      ∑ M : Finset ι, {ω' | Mhat ω' = M}.indicator
        (fun ω' ↦ if M.Nonempty then (∑ j ∈ M, (miss j).indicator (1 : Ω → ℝ≥0∞) ω') /
          (M.card : ℝ≥0∞) else 0) ω := by
  rw [Finset.sum_eq_single (Mhat ω)]
  · simp [missProportion]
  · intro M _ hM
    simp [Ne.symm hM]
  · simp

omit [DecidableEq ι] in
/-- **Lemma 2.1 of [leesunsuntaylor2016].** If `P(M̂ = M, miss j) ≤ α P(M̂ = M)` for every model
`M` and every `j ∈ M`, then `FCR ≤ α P(M̂ ≠ ∅)`. Dividing by `P(M̂ ≠ ∅)`, the positive FCR is at
most `α`. -/
theorem falseCoverageRate_le (P : Measure Ω) (Mhat : Ω → Finset ι) (miss : ι → Set Ω)
    (hM : ∀ M, MeasurableSet {ω | Mhat ω = M}) (hmiss : ∀ j, MeasurableSet (miss j))
    (α : ℝ≥0∞)
    (hcov : ∀ M j, j ∈ M → P ({ω | Mhat ω = M} ∩ miss j) ≤ α * P {ω | Mhat ω = M}) :
    falseCoverageRate P Mhat miss ≤ α * P {ω | (Mhat ω).Nonempty} := by
  have hterm : ∀ M : Finset ι, Measurable
      (fun ω' ↦ if M.Nonempty then (∑ j ∈ M, (miss j).indicator (1 : Ω → ℝ≥0∞) ω') /
        (M.card : ℝ≥0∞) else 0) := by
    intro M
    split_ifs
    · exact (Finset.measurable_sum _ fun j _ ↦ measurable_one.indicator (hmiss j)).div_const _
    · exact measurable_const
  rw [falseCoverageRate, funext (missProportion_eq_sum Mhat miss),
    lintegral_finsetSum _ fun M _ ↦ (hterm M).indicator (hM M)]
  -- Each model contributes at most `α P(M̂ = M)`.
  have hbound : ∀ M : Finset ι,
      ∫⁻ ω, {ω' | Mhat ω' = M}.indicator
        (fun ω' ↦ if M.Nonempty then (∑ j ∈ M, (miss j).indicator (1 : Ω → ℝ≥0∞) ω') /
          (M.card : ℝ≥0∞) else 0) ω ∂P ≤
      if M.Nonempty then α * P {ω | Mhat ω = M} else 0 := by
    intro M
    rw [lintegral_indicator (hM M)]
    split_ifs with hne
    · simp_rw [ENNReal.div_eq_inv_mul]
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ ↦
        measurable_one.indicator (hmiss j)), lintegral_finsetSum _ fun j _ ↦
        measurable_one.indicator (hmiss j)]
      have hj : ∀ j ∈ M, ∫⁻ ω in {ω | Mhat ω = M}, (miss j).indicator (1 : Ω → ℝ≥0∞) ω ∂P ≤
          α * P {ω | Mhat ω = M} := by
        intro j hjM
        rw [lintegral_indicator_one (hmiss j), Measure.restrict_apply (hmiss j), inter_comm]
        exact hcov M j hjM
      calc (M.card : ℝ≥0∞)⁻¹ *
            ∑ j ∈ M, ∫⁻ ω in {ω | Mhat ω = M}, (miss j).indicator (1 : Ω → ℝ≥0∞) ω ∂P
          ≤ (M.card : ℝ≥0∞)⁻¹ * ∑ _j ∈ M, α * P {ω | Mhat ω = M} := by
            gcongr with j hjM; exact hj j hjM
        _ = α * P {ω | Mhat ω = M} := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel
              (by simpa using hne.card_pos.ne') (ENNReal.natCast_ne_top _), one_mul]
    · simp
  calc ∑ M : Finset ι, ∫⁻ ω, {ω' | Mhat ω' = M}.indicator
        (fun ω' ↦ if M.Nonempty then (∑ j ∈ M, (miss j).indicator (1 : Ω → ℝ≥0∞) ω') /
          (M.card : ℝ≥0∞) else 0) ω ∂P
      ≤ ∑ M : Finset ι, if M.Nonempty then α * P {ω | Mhat ω = M} else 0 :=
        Finset.sum_le_sum fun M _ ↦ hbound M
    _ = α * ∑ M ∈ Finset.univ.filter Finset.Nonempty, P {ω | Mhat ω = M} := by
        rw [Finset.mul_sum, Finset.sum_filter]
    _ = α * P {ω | (Mhat ω).Nonempty} := by
        congr 1
        have hU : {ω | (Mhat ω).Nonempty} =
            ⋃ M ∈ Finset.univ.filter Finset.Nonempty, {ω | Mhat ω = M} := by
          ext ω; simp
        rw [hU, measure_biUnion_finset _ fun M _ ↦ hM M]
        intro M₁ _ M₂ _ hne
        exact Set.disjoint_left.2 fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)

omit [DecidableEq ι] in
/-- The false coverage rate is at most `α` (for a probability measure, or any `P` with
`P(M̂ ≠ ∅) ≤ 1`). -/
theorem falseCoverageRate_le_alpha (P : Measure Ω) [IsProbabilityMeasure P]
    (Mhat : Ω → Finset ι) (miss : ι → Set Ω) (hM : ∀ M, MeasurableSet {ω | Mhat ω = M})
    (hmiss : ∀ j, MeasurableSet (miss j)) (α : ℝ≥0∞)
    (hcov : ∀ M j, j ∈ M → P ({ω | Mhat ω = M} ∩ miss j) ≤ α * P {ω | Mhat ω = M}) :
    falseCoverageRate P Mhat miss ≤ α :=
  (falseCoverageRate_le P Mhat miss hM hmiss α hcov).trans
    (mul_le_of_le_one_right' prob_le_one)

end Selective
end Statistics
end ExperimentLib
