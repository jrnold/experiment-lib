/-
Satisfiability witness for Wang & Jetsupphasuk (arXiv:2106.15074v5) that applies Table 1 to a
concrete model: the two-period MSM with `β = (0, 0, 0, 1)` of `Witness.lean`, which fits the pure
interaction `μ(a¹, a²) = a¹a²`.
-/
module

public import ExperimentLib.Papers.WangJetsupphasuk.Estimation

@[expose] public section

namespace ExperimentLib
namespace WangJetsupphasuk
namespace WitnessApplied

/-- Table 1 evaluated at `β = (0, 0, 0, 1)`: the AMRs of the four histories are `0, 0, 0, 1`. -/
theorem msm2_values_model :
    msm2 ![0, 0, 0, 1] false false = 0 ∧ msm2 ![0, 0, 0, 1] false true = 0
      ∧ msm2 ![0, 0, 0, 1] true false = 0 ∧ msm2 ![0, 0, 0, 1] true true = 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := msm2_values ![0, 0, 0, 1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h00]; simp
  · rw [h01]; simp
  · rw [h10]; simp
  · rw [h11]; simp

end WitnessApplied
end WangJetsupphasuk
end ExperimentLib
