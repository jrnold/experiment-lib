/-
Satisfiability witness for Aronow & Samii (2017), Proposition 3.1, that applies
`ae_tendsto_simSame_and_simCross` to a concrete model with every hypothesis discharged.

The design is two independent fair coins (`fair 2`), each unit's exposure its own coin. The
replicate draws are the coordinates of the infinite product `(fair 2)^ℕ`: measurable, pairwise
independent (`iIndepFun_infinitePi`), and each with the design's law
(`Measure.infinitePi_map_eval`).
-/
module

public import ExperimentLib.Papers.AronowSamii.AronowSamiiAsymptotic
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.ExposureMappingInterference
open ExperimentLib.Witness.Deps (fair)

namespace ExperimentLib
namespace AronowSamii
namespace WitnessApplied

/-- The replicate draws: the coordinates of `(fair 2)^ℕ`. -/
noncomputable abbrev Pm : Measure (ℕ → Fin 2 → Bool) :=
  Measure.infinitePi fun _ : ℕ => (fair 2).toMeasure

/-- **Proposition 3.1 on two fair coins.** With replicate draws the coordinates of
`(fair 2)^ℕ`, almost surely the simulated pair probabilities converge. -/
theorem prop_3_1_model :
    ∀ᵐ ω ∂Pm, ∀ (dk dl : Bool) (i j : Fin 2),
      Tendsto (fun R => simSame (fun z t => z t) id (fun r ω => ω r) dk i j R ω) atTop
          (𝓝 (propPairSame (fair 2) (fun z t => z t) id i j dk)) ∧
      Tendsto (fun R => simCross (fun z t => z t) id (fun r ω => ω r) dk dl i j R ω) atTop
        (𝓝 (propPairCross (fair 2) (fun z t => z t) id i j dk dl)) := by
  have hind : iIndepFun (fun (r : ℕ) (ω : ℕ → Fin 2 → Bool) => id (ω r)) Pm :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (fair 2).toMeasure) (X := fun _ => id)
      (fun _ => measurable_id)
  have hpair : Pairwise fun r s =>
      IndepFun (fun ω : ℕ → Fin 2 → Bool => ω r) (fun ω => ω s) Pm :=
    fun r s hrs => hind.indepFun hrs
  have hlaw : ∀ r, Pm.map (fun ω : ℕ → Fin 2 → Bool => ω r) = (fair 2).toMeasure :=
    fun r => Measure.infinitePi_map_eval (fun _ : ℕ => (fair 2).toMeasure) r
  exact ae_tendsto_simSame_and_simCross (Ω' := ℕ → Fin 2 → Bool) (P := Pm) (fair 2)
    (fun z t => z t) (id : Fin 2 → Fin 2) (fun r (ω : ℕ → Fin 2 → Bool) => ω r)
    (fun r => measurable_pi_apply r) hpair hlaw

end WitnessApplied
end AronowSamii
end ExperimentLib
