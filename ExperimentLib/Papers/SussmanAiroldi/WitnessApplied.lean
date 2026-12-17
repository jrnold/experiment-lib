module

public import ExperimentLib.Papers.SussmanAiroldi.SussmanAiroldiSANIA

/-!
# Sussman and Airoldi: applied witnesses

Proposition 6.5 (exactness) applied to a concrete balanced assignment: two units with no
interference edges (`InNbhd.empty`), unit `0` treated and unit `1` in control, so both sit at
treated degree `0`. The SANIA parameters are `α = 1`, `β = 2` and `Γ d = d`.

## Main results

* `witness_stratNaive_exact`: the stratified difference in means returns `β = 2`.
-/

@[expose] public section

open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Witness.SussmanAiroldi

/-- `![true, false]` is balanced on the empty network: treated degree `0` holds one treated
and one control unit. -/
theorem balanced_empty_two :
    Balanced (InNbhd.empty : InNbhd (Fin 2)) ![true, false] :=
  ⟨0, by decide, by decide⟩

/-- `stratNaive_exact` on two units of the empty network with `z = (1, 0)`, `α = 1`, `β = 2`
and `Γ d = d`. -/
theorem witness_stratNaive_exact :
    ∑ i, stratNaive (InNbhd.empty : InNbhd (Fin 2)) ![true, false] i *
        (1 + 2 * treatInd i ![true, false] +
          ((InNbhd.empty : InNbhd (Fin 2)).tdeg ![true, false] i : ℝ)) = 2 :=
  stratNaive_exact _ balanced_empty_two 1 2 (fun d => (d : ℝ))

end ExperimentLib.Witness.SussmanAiroldi
