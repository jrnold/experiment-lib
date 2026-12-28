/-
Park & Wager (arXiv:2603.25032v2), Appendix D: two steps in the bound on `D₃` in Lemma
`coupling_lemma_Haj`: the factorization (`d3_eq`) and the bound on its coefficient factor
(`d3_bound`). The linear statistic `centeredLin` and its moments are
in `Statistics/DesignBased/AnonymousInterference/LinearStat.lean`.
-/
module

public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.Setting

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

namespace ParkWager

variable {U : Type*} [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
/-- **`D₃`, factorization.**
`(1/n) ∑ᵢ ((1/n) ∑ⱼ cⱼ)(Wᵢ − π) = ((1/n) ∑ⱼ cⱼ)((1/n) ∑ᵢ (Wᵢ − π))`. -/
theorem d3_eq (π : ℝ) (c : U → ℝ) (z : U → Bool) :
    (1 / (Fintype.card U : ℝ)) * ∑ i, ((1 / (Fintype.card U : ℝ)) * ∑ j, c j) * (treatInd i z - π)
      = ((1 / (Fintype.card U : ℝ)) * ∑ j, c j)
        * ((1 / (Fintype.card U : ℝ)) * ∑ i, (treatInd i z - π)) := by
  rw [← Finset.mul_sum]
  ring

omit [DecidableEq U] in
/-- **`D₃`, bound on the coefficient factor.** With `aⱼ = ℓ(j, 1, π) − v(j, 1, π)` and
`bⱼ = ℓ(j, 0, π) − v(j, 0, π)`,
`|(1/n) ∑ⱼ (aⱼ/π + bⱼ/(1 − π))| ≤ ‖a‖₁/π + ‖b‖₁/(1 − π)`, where `‖a‖₁ = (1/n) ∑ⱼ |aⱼ|` is the
`L¹` norm of the step function. -/
theorem d3_bound (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (a b : U → ℝ) :
    |(1 / (Fintype.card U : ℝ)) * ∑ j, (a j / π + b j / (1 - π))|
      ≤ ((1 / (Fintype.card U : ℝ)) * ∑ j, |a j|) / π
        + ((1 / (Fintype.card U : ℝ)) * ∑ j, |b j|) / (1 - π) := by
  have h1π : 0 < 1 - π := sub_pos.mpr hπ1
  have hn : 0 ≤ 1 / (Fintype.card U : ℝ) := by positivity
  rw [abs_mul, abs_of_nonneg hn, mul_div_assoc, mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hn
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_div, abs_div, abs_of_pos hπ0, abs_of_pos h1π]

end ParkWager

end ExperimentLib
