module

public import ExperimentLib.Papers.MorganRubin.Unbiased

/-!
# Morgan and Rubin (2012), Section 2.3: one half for each unit is not enough

Four units are assigned at random so that each is treated with probability `1 / 2`, no group is
empty, and all assignments are acceptable. The potential outcomes do not depend on the treatment.
The estimator is nevertheless biased, since `W` and `1 - W` have different distributions and the
group sizes vary.

## Main results

* `biased_of_half`: the counterexample.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Finset ProbabilityTheory
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.MorganRubin

/-- The seven assignments of the counterexample. -/
def halfAssignment : Fin 7 → Fin 4 → Bool :=
  ![![true, false, false, false], ![false, true, true, false], ![false, true, false, true],
    ![false, false, true, true], ![true, true, true, false], ![true, true, false, true],
    ![true, false, true, true]]

/-- Probability `1 / 4` for the first assignment of `halfAssignment`, `1 / 6` for each of the next
three, and `1 / 12` for each of the last three. -/
noncomputable def halfWeights : FiniteDesign (Fin 7) where
  p := ![1 / 4, 1 / 6, 1 / 6, 1 / 6, 1 / 12, 1 / 12, 1 / 12]
  p_nonneg z := by fin_cases z <;> norm_num
  p_sum := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num

/-- The initial randomization of the counterexample. -/
noncomputable def halfDesign : FiniteDesign (Fin 4 → Bool) := halfWeights.map halfAssignment

lemma halfDesign_expect (X : (Fin 4 → Bool) → ℝ) :
    halfDesign.E X = 1 / 4 * X (halfAssignment 0) + 1 / 6 * X (halfAssignment 1) +
      1 / 6 * X (halfAssignment 2) + 1 / 6 * X (halfAssignment 3) + 1 / 12 * X (halfAssignment 4) +
      1 / 12 * X (halfAssignment 5) + 1 / 12 * X (halfAssignment 6) := by
  rw [halfDesign, FiniteDesign.E_map, FiniteDesign.E, Fin.sum_univ_seven]
  rfl

/-- Each unit is treated with probability `1 / 2`, no group is empty, every assignment is
acceptable, and the treatment has no effect, yet the estimator has mean `1 / 12`. -/
theorem biased_of_half (h : 0 < halfDesign.Pr fun _ ↦ True) :
    (∀ i, halfDesign.E (fun w ↦ if w i then 1 else 0) = 1 / 2) ∧
      (∀ w, halfDesign.p w ≠ 0 → ∀ b, (armSet w b).Nonempty) ∧
      ate ![1, 0, 0, 0] ![1, 0, 0, 0] = 0 ∧
      (rerandomized halfDesign (fun _ ↦ True) h).E
        (effectHat ![1, 0, 0, 0] ![1, 0, 0, 0]) = 1 / 12 := by
  refine ⟨fun i ↦ ?_, fun w hw b ↦ ?_, sub_self _, ?_⟩
  · rw [halfDesign_expect]
    fin_cases i <;> simp [halfAssignment] <;> norm_num
  · have hne : ∀ z b, (armSet (halfAssignment z) b).Nonempty := by
      intro z b
      have h : ∀ z b, ∃ i, halfAssignment z i = b := by decide +kernel
      obtain ⟨i, hi⟩ := h z b
      exact ⟨i, mem_armSet.2 hi⟩
    by_contra hb
    refine hw ?_
    rw [halfDesign, FiniteDesign.map_p]
    refine sum_eq_zero fun z _ ↦ ite_eq_right fun hz ↦ hb ?_
    rw [← hz]
    exact hne z b
  · have hP : halfDesign.Pr (fun _ ↦ True) = 1 := by
      have h1 : FiniteDesign.ind (fun _ : Fin 4 → Bool ↦ True) = fun _ ↦ (1 : ℝ) := by
        funext w
        exact ite_eq_left trivial
      rw [FiniteDesign.Pr, h1]
      exact halfDesign.E_const 1
    rw [rerandomized, ExperimentLib.Statistics.DesignBased.E_condOnDesign, hP, div_one]
    simp only [FiniteDesign.ind, ite_true, mul_one]
    rw [halfDesign_expect]
    simp [-sum_boole, halfAssignment, effectHat, armMean_def, armSet_def, sum_filter, card_filter,
      Fin.sum_univ_four]
    norm_num

end ExperimentLib.MorganRubin
