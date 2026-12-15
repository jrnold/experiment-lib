/-
The unit-level law of cluster randomization (paper-independent; first used for Hu, Li & Wager's
bridge to the linear exposure model, `Papers/HuLiWager/HuLiWagerExamples`, and by Deng & Li's
cluster enrollment and the dyadic witnesses).

* `unitDesign clus p`: the pushforward of the cluster design `design p` along `lift clus`.
* `unitDesign_marg`: each unit is treated with probability `p`.
-/
module

public import ExperimentLib.Results.LinearExposure
@[expose] public section

open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- The [unit-level law of cluster randomization](goal): the pushforward of `design p` along
`lift clus`. -/
noncomputable def unitDesign (clus : U → C) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteDesign (U → Bool) :=
  (design (C := C) p hp0 hp1).map (lift clus)

/-- Under the unit design each unit is treated with probability `p`. -/
theorem unitDesign_marg (clus : U → C) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (k : U) :
    (unitDesign clus p hp0.le hp1.le).E (fun z => if z k then (1 : ℝ) else 0) = p := by
  rw [unitDesign, FiniteDesign.E_map]
  exact E_unitTreatInd_design clus p hp0 hp1 k

end ExperimentLib
