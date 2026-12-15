/-
M1: potential outcomes, the Horvitz–Thompson estimator under cluster randomization,
and the global average treatment effect (GATE).
-/
module

public import ExperimentLib.Core.Graph
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- For [a clustering](hyp:clus) and [a cluster assignment](hyp:z), the [unit-level
assignment](goal): each unit takes its cluster's treatment. -/
def lift (clus : U → C) (z : C → Bool) : U → Bool := fun i => z (clus i)

/-- The [cluster-randomization design](goal) with [a common treatment probability
`p` in `[0, 1]`](hyp:p,hp0,hp1). -/
noncomputable def design (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FiniteDesign (C → Bool) :=
  clusterDesign (fun _ => p) (fun _ => hp0) (fun _ => hp1)

/-- For [potential outcomes indexed by the full unit-level assignment](hyp:μ), the
[global average treatment effect](goal): treating everyone versus no one. -/
noncomputable def gate (μ : U → (U → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (μ i (fun _ => true) - μ i (fun _ => false))

/-- For [a treatment probability](hyp:p), [a clustering](hyp:clus), [potential
outcomes](hyp:μ) and [a cluster assignment](hyp:z), the [Horvitz–Thompson
estimate](goal) `(1/n) ∑ᵢ (Dᵢ/p − (1−Dᵢ)/(1−p)) Yᵢ`. At `p = 1/2` this is the paper's
`(2/n) ∑ᵢ (2Dᵢ − 1) Yᵢ` (eq. `eqn:estimatormain`). -/
noncomputable def tauHat (p : ℝ) (clus : U → C) (μ : U → (U → Bool) → ℝ)
    (z : C → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) *
    ∑ i, (unitTreatInd clus i z / p - (1 - unitTreatInd clus i z) / (1 - p)) *
      μ i (lift clus z)

end ExperimentLib
