/-
Copyright (c) 2026 ExperimentLib contributors. All rights reserved.
-/
module

public import ExperimentLib.Papers.LiuHuZhang.DependencyGraph

/-!
# The Figure 1 example

Liu, Hu and Zhang (2026, arXiv:2605.00534), Figure 1: fifteen units in four ego-clusters,
`E₁ = {1, 2, 3}`, `E₂ = {4, 5, 6, 7}`, `E₃ = {8, 9, 11, 12}`, `E₄ = {10, 13, 14, 15}`, with egos
`1, 5, 8, 10`. The edges were read from the figure image. Units and clusters are numbered from
`0` in Lean, so paper unit `u` is `u - 1` and paper cluster `E_k` is `k - 1`.

The paper says the dependence set of unit 1 is `N₁ = {2, 3, 4, 5, 6, 7, 8, 10}`. Since
`Λ₁₁ = 1` by the paper's own definition, `N₁` also contains unit 1 (`fig1_self_mem_depSet`);
the printed list is `N₁ \ {1}` (`fig1_depSet_erase`). The other claims of the example hold
(`fig1_Kset_seven`: `𝒦₇ = {2, 4}`).

## Main results

* `fig1_isEgoPartition`: the partition is an ego-cluster partition with egos `1, 5, 8, 10`.
* `fig1_Kset_seven`: `𝒦₇ = {2, 4}`.
* `fig1_depSet`: `N₁ = {1, …, 8, 10}`; `fig1_depSet_ne_printed`, `fig1_depSet_erase`.

## References

* [liu2026egocluster]
-/

@[expose] public section

open Finset

namespace ExperimentLib
namespace LiuHuZhang
namespace Fig1

/-- The edges of Figure 1, numbered from `0`. -/
def edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 2), (0, 3), (3, 4), (4, 5), (4, 6), (4, 7), (6, 9), (7, 8), (7, 10),
    (7, 11), (8, 11), (10, 11), (9, 12), (9, 13), (9, 14)]

/-- Adjacency in Figure 1. -/
def adj (i j : Fin 15) : Bool := edges.contains (i.val, j.val) || edges.contains (j.val, i.val)

/-- The [network of Figure 1](goal). -/
def G : Graph (Fin 15) where
  N i := univ.filter fun j => adj i j = true
  symm i j := by simp [adj, or_comm]
  irrefl := by decide

/-- The [ego-cluster map of Figure 1](goal), numbered from `0`. -/
def e : Fin 15 → Fin 4 := ![0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 2, 2, 3, 3, 3]

/-- The [egos of Figure 1](goal): units `1, 5, 8, 10`, numbered from `0`. -/
def ego : Fin 4 → Fin 15 := ![0, 4, 7, 9]

/-- Figure 1 is an ego-cluster partition: every alter is a neighbour of its cluster's ego. -/
theorem fig1_isEgoPartition : IsEgoPartition G e ego := by
  unfold IsEgoPartition Graph.cnbhd; decide

/-- Every unit of Figure 1 has a neighbour. -/
theorem fig1_nonempty : ∀ i, (G.N i).Nonempty := by
  intro i; rw [← Finset.card_pos]; revert i; decide

/-- `𝒦₇ = {2, 4}` (Lean: unit `6`, clusters `1` and `3`). -/
theorem fig1_Kset_seven : Kset G e 6 = {1, 3} := by
  unfold Kset Graph.cnbhd; decide

/-- The dependence set of unit 1 is `{1, 2, 3, 4, 5, 6, 7, 8, 10}` (Lean: unit `0`). -/
theorem fig1_depSet : depSet G e 0 = {0, 1, 2, 3, 4, 5, 6, 7, 9} := by
  unfold depSet Lam Kset Graph.cnbhd; decide

/-- Unit 1 belongs to its own dependence set, which the printed `N₁` omits. -/
theorem fig1_self_mem_depSet : (0 : Fin 15) ∈ depSet G e 0 := mem_depSet_self 0

/-- The printed `N₁ = {2, 3, 4, 5, 6, 7, 8, 10}` is not the dependence set as defined. -/
theorem fig1_depSet_ne_printed : depSet G e 0 ≠ {1, 2, 3, 4, 5, 6, 7, 9} := by
  rw [fig1_depSet]; decide

/-- The printed `N₁` is the dependence set with unit 1 removed. -/
theorem fig1_depSet_erase : (depSet G e 0).erase 0 = {1, 2, 3, 4, 5, 6, 7, 9} := by
  rw [fig1_depSet]; decide

end Fig1
end LiuHuZhang
end ExperimentLib
