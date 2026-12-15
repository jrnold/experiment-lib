module

public import ExperimentLib.Core.GraphExamples
public import ExperimentLib.Core.GraphBall

/-!
# Balls and growth of the single edge

The single edge `pairGraph` is `1`-regular, every ball of radius at least one is the whole graph,
and so it has restricted growth `κ = 1`. Witnesses for 3-net and growth-bounded designs use it.

## Main results

* `deg_pairGraph`: every vertex has degree `1`.
* `ball_pairGraph`: every ball of radius `r ≥ 1` is the whole graph.
* `restrictedGrowth_pairGraph`: restricted growth with `κ = 1`.

## Implementation notes

These were `deg_pair`, `ball_pair` and `rg_pair` in
`Papers/UganderKarrerBackstromKleinberg/Witness.lean` (namespace `ExperimentLib.Witness.Ugander`),
which `Papers/UganderYin/Witness.lean` imported for them (JRN-696).
-/

@[expose] public section

open Finset

namespace ExperimentLib

/-- [Every vertex of the single edge has degree `1`](goal), for [any vertex](hyp:v). -/
lemma deg_pairGraph (v : Fin 2) : pairGraph.deg v = 1 := by fin_cases v <;> decide

/-- [Every ball of the single edge of radius `r ≥ 1` is the whole graph](goal), for
[`r ≥ 1`](hyp:hr) and [any center](hyp:v). -/
lemma ball_pairGraph (r : ℕ) (hr : 1 ≤ r) (v : Fin 2) : pairGraph.ball r v = univ := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; fin_cases v <;> decide
    · show (pairGraph.ball r v).biUnion pairGraph.cnbhd = univ
      rw [ih h]
      exact Finset.eq_univ_of_forall fun x =>
        Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, pairGraph.mem_cnbhd_self x⟩

/-- The single edge has [restricted growth `κ = 1`](goal). -/
lemma restrictedGrowth_pairGraph : pairGraph.RestrictedGrowth 1 := fun v r hr => by
  rw [ball_pairGraph (r + 1) (by omega), ball_pairGraph r hr, one_mul]

end ExperimentLib
