module

/-
Satisfiability witnesses for Johari, Li, Liskovich, and Weintraub that apply Theorems 3 and 4 to
the homogeneous market `wM` of `Witness.lean` (treated utility `ṽ = 2`, a positive
intervention), along the demand-constrained sequence `λₙ = 1, τₙ = n + 1` and the
supply-constrained sequence `λₙ = n + 1, τₙ = 1`, at `aC = aL = 1/2`.
-/
public import ExperimentLib.Papers.JohariLiLiskovichWeintraub.Witness

open Filter Topology

@[expose] public section

namespace ExperimentLib.JohariLiLiskovichWeintraub.WitnessApplied

open Market Witness

/-- Theorem 3 on `wM` in the demand limit: CR is unbiased and LR has a positive limiting bias. -/
theorem thm_3_model :
    Tendsto (fun n => wM.crEst (lamD n) (tauD n) (1 / 2) / lamD n -
        wM.gte (lamD n) (tauD n) / lamD n) atTop (𝓝 0)
    ∧ ∃ β > 0, Tendsto (fun n => wM.lrEst (lamD n) (tauD n) (1 / 2) / lamD n -
        wM.gte (lamD n) (tauD n) / lamD n) atTop (𝓝 β) :=
  ⟨cr_unbiased_demand wM_valid half_mem lamD_pos tauD_pos kappaD,
    lr_biased_demand wM_valid wM_positive half_mem lamD_pos tauD_pos kappaD⟩

/-- Theorem 4 on `wM` in the supply limit: LR is unbiased after scaling by `τ`, and CR has a
positive limiting bias. -/
theorem thm_4_model :
    Tendsto (fun n => wM.lrEst (lamS n) (tauS n) (1 / 2) / tauS n -
        wM.gte (lamS n) (tauS n) / tauS n) atTop (𝓝 0)
    ∧ ∃ β > 0, Tendsto (fun n => wM.crEst (lamS n) (tauS n) (1 / 2) / tauS n -
        wM.gte (lamS n) (tauS n) / tauS n) atTop (𝓝 β) :=
  ⟨lr_unbiased_supply wM_valid half_mem kappaS,
    cr_biased_supply wM_valid wM_positive half_mem kappaS⟩

end ExperimentLib.JohariLiLiskovichWeintraub.WitnessApplied
