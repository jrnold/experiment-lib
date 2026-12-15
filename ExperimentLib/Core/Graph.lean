/-
M1: interaction graphs and the cut share `b_n` of a clustering.

Conventions follow Viviano et al. (arXiv:2310.14983 v4, §2): neighborhoods are
symmetric and irreflexive, and the degree used as a denominator is clamped at one,
`|N_i| = max{1, deg_i}`, so units without neighbors are counted in the average and
contribute zero.
-/
module

public import Causalean.Experimentation.DesignBased.Designs.ClusterRandomization

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib

/-- For [a finite population of units](hyp:U), an [undirected interaction graph](goal)
given by each unit's neighborhood, which is symmetric and never contains the unit itself. -/
structure Graph (U : Type*) [DecidableEq U] where
  /-- The neighbors of each unit. -/
  N : U → Finset U
  /-- Neighborhoods are symmetric. -/
  symm : ∀ i j, j ∈ N i ↔ i ∈ N j
  /-- No unit is its own neighbor. -/
  irrefl : ∀ i, i ∉ N i

variable {U C : Type*} [Fintype U] [DecidableEq U] [DecidableEq C]

namespace Graph

variable (G : Graph U)

/-- For [a graph](hyp:G) and [a unit](hyp:i), the [clamped degree](goal)
`max 1 |N i|`, the denominator in the paper's spillover bound and in `b_n`. -/
noncomputable def degC (i : U) : ℝ := max 1 ((G.N i).card : ℝ)

/-- For [a graph](hyp:G), [a clustering](hyp:clus) and [a unit](hyp:i), the
[number of the unit's neighbors placed in a different cluster](goal). -/
def cut (clus : U → C) (i : U) : ℕ := ((G.N i).filter (fun j => clus j ≠ clus i)).card

/-- For [a graph](hyp:G) and [a clustering](hyp:clus), the [cut share
`b_n`](goal): the average over all units of the share of each unit's neighbors that lie
in other clusters (paper eq. `eq:bn`). -/
noncomputable def bn (clus : U → C) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (G.cut clus i : ℝ) / G.degC i

omit [Fintype U] in
lemma degC_pos (i : U) : 0 < G.degC i := lt_of_lt_of_le one_pos (le_max_left _ _)

/-- Putting every unit in one cluster cuts nothing: `b_n = 0`. -/
theorem bn_const (c : C) : G.bn (fun _ : U => c) = 0 := by
  simp [bn, cut]

/-- With every unit in its own cluster, `b_n` is the share of units that have at least
one neighbor. -/
theorem bn_injective (clus : U → C) (h : Function.Injective clus) :
    G.bn clus =
      ((univ.filter (fun i => (G.N i).Nonempty)).card : ℝ) / (Fintype.card U : ℝ) := by
  have hcut : ∀ i, G.cut clus i = (G.N i).card := by
    intro i
    unfold cut
    congr 1
    apply Finset.filter_true_of_mem
    intro j hj hji
    exact G.irrefl i (h hji ▸ hj)
  have hterm : ∀ i, ((G.cut clus i : ℝ) / G.degC i) =
      if (G.N i).Nonempty then 1 else 0 := by
    intro i
    rw [hcut i]
    split_ifs with hne
    · have h1 : (1 : ℝ) ≤ (G.N i).card := by exact_mod_cast hne.card_pos
      rw [degC, max_eq_right h1, div_self (by linarith)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  simp only [bn, hterm, Finset.sum_boole]
  ring

/-- `b_n` depends only on which units share a cluster, not on the cluster labels. -/
theorem bn_relabel {C' : Type*} [DecidableEq C'] (clus : U → C) (e : C → C')
    (he : Function.Injective e) : G.bn (e ∘ clus) = G.bn clus := by
  simp [bn, cut, he.ne_iff]

/-- `b_n` lies in `[0, 1]`. -/
theorem bn_mem_Icc (clus : U → C) : 0 ≤ G.bn clus ∧ G.bn clus ≤ 1 := by
  have hterm : ∀ i, 0 ≤ (G.cut clus i : ℝ) / G.degC i ∧
      (G.cut clus i : ℝ) / G.degC i ≤ 1 := by
    intro i
    refine ⟨div_nonneg (Nat.cast_nonneg _) (G.degC_pos i).le, ?_⟩
    rw [div_le_one (G.degC_pos i)]
    have : (G.cut clus i : ℝ) ≤ (G.N i).card := by
      exact_mod_cast Finset.card_filter_le _ _
    exact this.trans (le_max_right _ _)
  have hsum_nonneg : 0 ≤ ∑ i, (G.cut clus i : ℝ) / G.degC i :=
    Finset.sum_nonneg fun i _ => (hterm i).1
  have hsum_le : ∑ i, (G.cut clus i : ℝ) / G.degC i ≤ Fintype.card U := by
    calc ∑ i, (G.cut clus i : ℝ) / G.degC i ≤ ∑ _i : U, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => (hterm i).2
      _ = Fintype.card U := by simp
  refine ⟨mul_nonneg (by positivity) hsum_nonneg, ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card U) with h0 | hpos
  · simp [bn, h0]
  · have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hpos
    unfold bn
    rw [one_div, inv_mul_le_iff₀ hn, mul_one]
    exact hsum_le

end Graph

end ExperimentLib
