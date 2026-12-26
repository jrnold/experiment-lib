module

public import ExperimentLib.Papers.AtheyEcklesImbens.Focal
public import ExperimentLib.Papers.AtheyEcklesImbens.JointLimit
public import ExperimentLib.Papers.AtheyEcklesImbens.Rejection

/-!
# Athey, Eckles, and Imbens (2015): the statements about sequences applied to examples

## References

* [athey2018exact]
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased
open scoped Topology

namespace ExperimentLib.AtheyEcklesImbens.Witness

/-- Two linked units. -/
def edge2 : Graph (Fin 2) where
  N := ![{1}, {0}]
  symm := by decide
  irrefl := by decide

/-- The focal units after `m` steps: none, then the first unit. -/
def run (m : ℕ) : Finset (Fin 2) := if m = 0 then ∅ else {0}

lemma relGain_empty (i : Fin 2) : relGain edge2 (run 0) i = 1 := by
  fin_cases i <;> simp [relGain, gain, run, edge2]

/-- The fractional greedy rule on two linked units. -/
theorem greedy : ∃ m ≤ 1, MaxIndep edge2 (run m) ∧ run m ⊆ run 1 := by
  refine greedy_prefix (by decide) rfl (fun m hm ↦ ⟨0, ?_, ?_⟩) fun i hi ↦ ?_
  · obtain rfl : m = 0 := by omega
    refine ⟨by simp [run], by decide, ?_, fun j _ _ ↦ ?_⟩
    · rw [relGain_empty]
      exact one_pos
    · rw [relGain_empty, relGain_empty]
  · obtain rfl : m = 0 := by omega
    simp [run]
  · obtain rfl : i = 1 := by
      fin_cases i
      · exact absurd (by simp [run]) hi
      · rfl
    norm_num [relGain, gain, run, edge2]

/-- The seed algorithm on two linked units. -/
theorem seeds : MaxIndep edge2 (run 1) := by
  refine maxIndep_of_seeds (n := 1) (F := run) rfl (fun m hm ↦ ⟨0, ?_, ?_⟩) fun i ↦ ?_
  · obtain rfl : m = 0 := by omega
    simp [run, Seed]
  · obtain rfl : m = 0 := by omega
    simp [run]
  · revert i
    unfold Seed run
    decide

/-- There is an independent assignment to which the joint limits apply. -/
theorem counts : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (Q : ℕ → Ω → Bool × Bool),
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ !₂[√(n : ℝ) * (count₀₀ Q n ω / n - 1 / 4),
        √(n : ℝ) * (count₀₁ Q n ω / n - 1 / 2), √(n : ℝ) * (count₁₁ Q n ω / n - 1 / 4)]) atTop
      (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (fun _ ↦ P)
      (multivariateGaussian 0 ((1 / 16 : ℝ) • !![3, -2, -1; -2, 4, -2; -1, -2, 3])) := by
  obtain ⟨Ω, m, P, hP, Q, h⟩ := exists_indepAssign
  exact ⟨Ω, m, P, hP, Q, tendstoInDistribution_counts h⟩

/-- The two limits of the statistic along one sequence of realized assignments, in which the second
unit of every pair is treated: the variances are `1` and `1 / 2`. -/
theorem two_limits : ∃ w : ∀ n, Fin n × Bool → Bool,
    TendstoInDistribution
      (fun (n : ℕ) w ↦ √(n : ℝ) * bond (pairGraph (Fin n)) w (exOutcome w)) atTop (id : ℝ → ℝ)
      (fun n ↦ (pairDesign (Fin n)).toMeasure) (gaussianReal 0 1) ∧
    TendstoInDistribution
      (fun (n : ℕ) w' ↦ √(n : ℝ) * bond (pairGraph (Fin n)) w' (exOutcome (w n))) atTop
      (id : ℝ → ℝ) (fun n ↦ (pairDesign (Fin n)).toMeasure) (gaussianReal 0 (1 / 2)) := by
  choose w hw using exists_half
  exact ⟨w, tendstoInDistribution_bond, tendstoInDistribution_perm w hw⟩

/-- At level `0.05` the test rejects with probability above `0.165` in large samples. -/
theorem rejection : ∀ᶠ n in atTop, 0.165 < (pairDesign (Fin n)).toMeasure.real
    {w | bondPval (Fin n) w (exOutcome w) ≤ 1 / 20} :=
  (tendsto_rejection (α := 1 / 20) ⟨by norm_num, by norm_num⟩).eventually_const_lt
    rejection_limit_bounds.1

/-- The number of pairs has a limit with a tail: `√n |M / n - 1 / 4| ≥ 1 / 4` has probability
tending to `P(|Z| > 1)`. -/
theorem both_tail : Tendsto (fun n ↦ (pairDesign (Fin n)).toMeasure.real
    {w | 1 / 4 ≤ |√(n : ℝ) * ((both w : ℝ) / n - 1 / 4)|}) atTop (𝓝 (twoTail 1)) := by
  have h := tendsto_tail_sub (v := 1 / 16) (by norm_num) tendstoInDistribution_both
    (t := fun _ ↦ 1 / 4) fun _ ↦ by norm_num
  have e : (1 / 4 : ℝ) / √((1 / 16 : NNReal) : ℝ) = 1 := by
    have : (((1 / 16 : NNReal) : NNReal) : ℝ) = (1 / 4) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
    norm_num
  have h' := h.add_const (twoTail 1)
  simp only [e, sub_add_cancel, zero_add] at h'
  exact h'

end ExperimentLib.AtheyEcklesImbens.Witness
