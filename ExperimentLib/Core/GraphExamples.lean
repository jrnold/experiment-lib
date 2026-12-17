module

public import ExperimentLib.Core.Graph

/-!
# Small example graphs

Graphs used as counterexamples and witnesses in several places.

## Main definitions

* `pairGraph`: two units joined by one edge.
* `Graph.complete`: the complete graph `Kₙ` on a finite type.

## Main results

* `Graph.card_N_complete`, `Graph.card_N_complete_fin`: every unit of `Kₙ` has `n − 1`
  neighbors.

## Implementation notes

`pairGraph` was defined in `Papers/Viviano/CrossCluster.lean`; `Results/Hajek/Witness.lean` and
`Papers/UganderKarrerBackstromKleinberg/Ugander.lean` imported that paper file only for it
(JRN-688). The name is unchanged. `Graph.complete` was `ParkWager.complete` in
`Papers/ParkWager/Gaps.lean`, used by the Park and Wager and the Li and Wager witnesses (JRN-755).
-/

@[expose] public section

namespace ExperimentLib

/-- The [graph on two units joined by one edge](goal). -/
def pairGraph : Graph (Fin 2) where
  N i := if i = 0 then {1} else {0}
  symm := by decide
  irrefl := by decide

/-- The [complete graph](goal) on [a finite set of units](hyp:U): every unit is linked to every
other unit. -/
def Graph.complete (U : Type*) [DecidableEq U] [Fintype U] : Graph U where
  N i := Finset.univ.erase i
  symm i j := by simp [eq_comm]
  irrefl i := by simp

/-- In [the complete graph](hyp:U) [every unit has `n − 1` neighbors](goal). -/
lemma Graph.card_N_complete {U : Type*} [DecidableEq U] [Fintype U] (i : U) :
    ((Graph.complete U).N i).card = Fintype.card U - 1 := by
  simp [Graph.complete, Finset.card_erase_of_mem]

/-- In [the complete graph on `n` units](hyp:n) [every unit has `n − 1` neighbors](goal). -/
lemma Graph.card_N_complete_fin (n : ℕ) (i : Fin n) :
    ((Graph.complete (Fin n)).N i).card = n - 1 := by
  rw [Graph.card_N_complete, Fintype.card_fin]

end ExperimentLib
