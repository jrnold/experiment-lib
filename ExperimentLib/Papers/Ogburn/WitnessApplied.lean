/-
Satisfiability witnesses for Ogburn et al. that apply each result to a concrete model.

* (A2b): on two signs (three units with no ties, errors `ε_S = ∏_{i ∈ S} ξᵢ`) the corrected
  pairwise (A2b) holds, and the pairwise counterexample family has no CLT.
* (A3b): on the five-unit path with the latent law, units `0` and `3` are more than two hops
  apart, so `latent_indep_of_far` applies to `I = {0}` and `J = {3}`.
-/
module

public import ExperimentLib.Papers.Ogburn.Assumptions
public import ExperimentLib.Papers.Ogburn.Dependence

@[expose] public section

open scoped BigOperators
open Filter Topology MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Ogburn
namespace WitnessApplied

/-- (A2b): the corrected pairwise form holds on two signs, and the pairwise family of
`farPairIndep_counterexample` has no CLT (`pairwise_not_clt`). -/
theorem a2b_pairwise_model :
    FarPairIndep (emptyGraph (SubUnit 2)) (signs 2) (subErr 2) ∧
      ¬ ∀ s : ℝ, Tendsto (fun k => (signs k).Pr (fun w => subSum k w
        / Real.sqrt ((signs k).E (fun w => subSum k w ^ 2)) ≤ s)) atTop
        (𝓝 ((gaussianReal 0 1).real (Set.Iic s))) :=
  ⟨(farPairIndep_counterexample 2).1, pairwise_not_clt⟩

/-- (A3b), joint form, for `I = {0}` and `J = {3}` on the five-unit path. -/
theorem latent_indep_of_far_model :
    IndepFun (fun w => fun k : ({0} : Finset (Fin 5)) => latentC k w)
      (fun w => fun k : ({3} : Finset (Fin 5)) => latentC k w) coins5.toMeasure :=
  latent_indep_of_far {0} {3} (by decide)

end WitnessApplied
end Ogburn
end ExperimentLib
