module

public import ExperimentLib.Core.Graph

/-!
# Small example graphs

Graphs used as counterexamples and witnesses in several places.

## Main definitions

* `pairGraph`: two units joined by one edge.

## Implementation notes

`pairGraph` was defined in `Papers/Viviano/CrossCluster.lean`; `Results/Hajek/Witness.lean` and
`Papers/UganderKarrerBackstromKleinberg/Ugander.lean` imported that paper file only for it
(JRN-688). The name is unchanged.
-/

@[expose] public section

namespace ExperimentLib

/-- The [graph on two units joined by one edge](goal). -/
def pairGraph : Graph (Fin 2) where
  N i := if i = 0 then {1} else {0}
  symm := by decide
  irrefl := by decide

end ExperimentLib
