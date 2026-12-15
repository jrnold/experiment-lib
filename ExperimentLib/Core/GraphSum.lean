/-
Neighbor double sums on an undirected graph (paper-independent; first used for Li & Wager's
Assumption 1, `Papers/LiWager/Setting`, and by Park & Wager's linearization).

* `sum_nbr_swap`: `∑ᵢ ∑_{j ∈ Nᵢ} g i j = ∑ⱼ ∑_{i ∈ Nⱼ} g i j`.
-/
module

public import ExperimentLib.Core.Graph
@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib

variable {U : Type*} [DecidableEq U]

/-- **Swapping a neighbor double sum** (the graph is undirected). -/
lemma sum_nbr_swap [Fintype U] (G : Graph U) (g : U → U → ℝ) :
    ∑ i, ∑ j ∈ G.N i, g i j = ∑ j, ∑ i ∈ G.N j, g i j := by
  have h : ∀ i, ∑ j ∈ G.N i, g i j = ∑ j, if j ∈ G.N i then g i j else 0 := fun i => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h' : ∀ j, ∑ i ∈ G.N j, g i j = ∑ i, if i ∈ G.N j then g i j else 0 := fun j => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp only [h, h']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [if_congr (G.symm i j) rfl rfl]

end ExperimentLib
