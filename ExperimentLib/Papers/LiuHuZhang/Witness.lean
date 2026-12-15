/-
Copyright (c) 2026 ExperimentLib contributors. All rights reserved.
-/
module

public import ExperimentLib.Papers.LiuHuZhang.Example
public import ExperimentLib.Papers.LiuHuZhang.Moments

/-!
# Witnesses for the variance identities

Liu, Hu and Zhang (2026, arXiv:2605.00534). The variance identities `inv_momentMatrix_gamma` and
`inv_momentMatrix_tau` assume that every unit has a neighbour and that `b_n ≠ 0`. Both hold
whenever some unit has a neighbour in another cluster (`bN_pos_of_cut`), in particular on the
Figure 1 network with its ego-cluster partition (`fig1_variance`).

## Main results

* `bN_pos_of_cut`: `b_n > 0` as soon as one unit has a neighbour in another cluster.
* `fig1_variance`: the hypotheses of the variance identities hold on Figure 1.

## References

* [liu2026egocluster]
-/

@[expose] public section

set_option linter.unusedSectionVars false

open scoped BigOperators
open Finset

namespace ExperimentLib
namespace LiuHuZhang

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable {G : Graph U} {e : U → C}

/-- `b_n > 0` as soon as one unit `i` has a neighbour `j` in another cluster: the first term of
`b_n` is then at least `R_{i e(j)}² / n > 0`. -/
theorem bN_pos_of_cut {i j : U} (hj : j ∈ G.N i) (hij : e j ≠ e i) : 0 < bN G e := by
  have : Nonempty U := ⟨i⟩
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hR : 0 < R G e i (e j) := by
    have : 0 < (nbrIn G e i (e j)).card :=
      Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, rfl⟩⟩
    exact div_pos (by exact_mod_cast this) (G.degC_pos i)
  have hq : 0 < qOut G e i := by
    have hmem : e j ∈ univ.erase (e i) := Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩
    calc 0 < R G e i (e j) ^ 2 := by positivity
      _ ≤ qOut G e i := Finset.single_le_sum (f := fun k => R G e i k ^ 2)
          (fun k _ => sq_nonneg _) hmem
  have hsum : 0 < ∑ i, qOut G e i := by
    calc 0 < qOut G e i := hq
      _ ≤ ∑ i, qOut G e i := Finset.single_le_sum (f := fun k => qOut G e k)
          (fun k _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hv : 0 ≤ (1 / (Fintype.card U : ℝ)) * ∑ i, (lossRate G e i - rbar G e) ^ 2 := by
    positivity
  rw [bN]
  have : 0 < (1 / (Fintype.card U : ℝ)) * ∑ i, qOut G e i := by positivity
  linarith

/-- The Figure 1 network with its ego-cluster partition satisfies the hypotheses of the variance
identities, and they give `(M⁻¹)_{ρρ} = 4/b_n` and `(1,1) M⁻¹ (1,1)ᵀ = 4(r̄_n²/b_n + 1)` with
`b_n > 0`. -/
theorem fig1_variance :
    0 < bN Fig1.G Fig1.e ∧
      (momentMatrix Fig1.G Fig1.e)⁻¹ 1 1 = 4 / bN Fig1.G Fig1.e ∧
      (momentMatrix Fig1.G Fig1.e)⁻¹ 0 0 + (momentMatrix Fig1.G Fig1.e)⁻¹ 0 1 +
        (momentMatrix Fig1.G Fig1.e)⁻¹ 1 0 + (momentMatrix Fig1.G Fig1.e)⁻¹ 1 1 =
        4 * (rbar Fig1.G Fig1.e ^ 2 / bN Fig1.G Fig1.e + 1) := by
  have hb : 0 < bN Fig1.G Fig1.e :=
    bN_pos_of_cut (i := 0) (j := 3) (by decide) (by decide)
  exact ⟨hb, inv_momentMatrix_gamma Fig1.fig1_nonempty hb.ne',
    inv_momentMatrix_tau Fig1.fig1_nonempty hb.ne'⟩

end LiuHuZhang
end ExperimentLib
