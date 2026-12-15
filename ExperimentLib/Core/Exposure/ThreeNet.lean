module

public import ExperimentLib.Core.Exposure.ExposureCluster
public import ExperimentLib.Core.GraphBall

/-!
# 3-net clusterings

A 3-net clustering of a graph: centers pairwise more than two hops apart whose 2-balls cover the
graph, each vertex assigned to a closest center (Ugander, Karrer, Backstrom and Kleinberg 2013,
§4.2). On a restricted-growth graph each
closed neighborhood meets few clusters, and few vertices share a cluster with a given one.

## Main definitions

* `ThreeNet G`: a 3-net clustering of `G`.

## Main results

* `ThreeNet.mem_ball_two_assign`, `ThreeNet.disjoint_cnbhd`, `ThreeNet.mem_ball_three`,
  `ThreeNet.sum_deg_le_card_ball_four`: the geometry of the clusters.
* `card_clusSet_le_pow_three`: on a `d`-regular graph with restricted growth `κ`, every closed
  neighborhood meets at most `κ³` clusters (`ThreeNet.card_clusSet_mul_le` without regularity);
  `card_clusSet_le_pow_six`: at most `κ⁶` for arbitrary degrees.
* `depSet_subset_ball_six`, `card_depSet_le`, `card_depSet_le_deg`: vertices sharing a cluster
  with `i` lie in `B₆(i)`, so there are at most `κ⁵(d + 1)` of them.
* `deg_add_one_le_of_mem_ball_three`: degrees within three hops differ by at most a factor `κ³`.
* `ThreeNet.exists_`: every finite graph has a 3-net clustering.

## Implementation notes

Moved from `Papers/UganderKarrerBackstromKleinberg/UganderGrowth.lean` (JRN-696), which keeps the
variance bounds (Proposition 4.4), so that `Papers/UganderYin` no longer imports that paper.
Names are unchanged.

## References

* Ugander, Karrer, Backstrom and Kleinberg, "Graph cluster randomization: network exposure to
  multiple universes", KDD 2013 (arXiv:1305.6979).
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib

variable {U : Type*} [DecidableEq U]

/-- A **3-net clustering** (§4.2) of [a graph](hyp:G) ([the structure](goal)). The paper builds
it greedily: repeatedly pick an unmarked vertex `v_j` and mark `B₂(v_j)`; then assign every
vertex to a closest `v_j`. Its output is exactly what is recorded here: centers pairwise
outside each other's 2-balls (each new center was unmarked), 2-balls covering the graph (the
loop stops when everything is marked), and a nearest-center assignment. Clusters are labeled by
their centers. -/
structure ThreeNet (G : Graph U) where
  /-- The cluster centers `S = {v₁, …, v_k}`. -/
  centers : Finset U
  /-- Each vertex's center. -/
  assign : U → U
  assign_mem : ∀ w, assign w ∈ centers
  /-- Distinct centers are more than two hops apart. -/
  sep : ∀ v ∈ centers, ∀ v' ∈ centers, v ≠ v' → v' ∉ G.ball 2 v
  /-- Every vertex is within two hops of some center. -/
  cover : ∀ w, ∃ v ∈ centers, w ∈ G.ball 2 v
  /-- Each vertex is assigned to a closest center. -/
  nearest : ∀ w, ∀ v ∈ centers, ∀ r, w ∈ G.ball r v → w ∈ G.ball r (assign w)

namespace ThreeNet

variable {G : Graph U} (N : ThreeNet G)

/-- "`C_j ⊆ B₂(v_j)`" (proof of Proposition 4.2). -/
theorem mem_ball_two_assign (w : U) : w ∈ G.ball 2 (N.assign w) := by
  obtain ⟨v, hv, hw⟩ := N.cover w
  exact N.nearest w v hv 2 hw

/-- "`B₁(v_i)` and `B₁(v_j)` are disjoint" for distinct centers (proof of Proposition 4.2). -/
theorem disjoint_cnbhd {v v' : U} (hv : v ∈ N.centers) (hv' : v' ∈ N.centers) (h : v ≠ v') :
    Disjoint (G.cnbhd v) (G.cnbhd v') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  apply N.sep v hv v' hv' h
  have h1 : x ∈ G.ball 1 v := by rw [G.ball_one]; exact hx
  have h2 : v' ∈ G.ball 1 x := by rw [G.ball_one]; exact G.mem_cnbhd_comm.mp hx'
  exact G.mem_ball_trans h1 h2

/-- Every cluster meeting `B₁(w)` has its center in `B₃(w)`. -/
theorem mem_ball_three {w c : U} (hc : c ∈ clusSet G N.assign w) : c ∈ G.ball 3 w := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
  have h1 : u ∈ G.ball 1 w := by rw [G.ball_one]; exact hu
  exact G.mem_ball_trans h1 (G.mem_ball_comm.mp (N.mem_ball_two_assign u))

/-- The closed neighborhoods of the centers of the clusters meeting `B₁(w)` are disjoint
subsets of `B₄(w)`, so their sizes add up to at most `|B₄(w)|`. -/
theorem sum_deg_le_card_ball_four (w : U) :
    ∑ c ∈ clusSet G N.assign w, (G.deg c + 1) ≤ (G.ball 4 w).card := by
  have hcen : ∀ c ∈ clusSet G N.assign w, c ∈ N.centers := by
    intro c hc
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hc
    exact N.assign_mem u
  calc ∑ c ∈ clusSet G N.assign w, (G.deg c + 1)
        = ∑ c ∈ clusSet G N.assign w, (G.cnbhd c).card :=
          Finset.sum_congr rfl fun c _ => (G.card_cnbhd c).symm
    _ = ((clusSet G N.assign w).biUnion G.cnbhd).card := by
          rw [Finset.card_biUnion]
          intro c hc c' hc' hne
          exact N.disjoint_cnbhd (hcen c hc) (hcen c' hc') hne
    _ ≤ (G.ball 4 w).card := by
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
          have h1 : x ∈ G.ball 1 c := by rw [G.ball_one]; exact hxc
          exact G.mem_ball_trans (N.mem_ball_three hc) h1

/-- **Proposition 4.2 without regularity.** If every vertex has degree at least `δ`, then for
[a restricted-growth graph](hyp:hG) the number of clusters meeting `B₁(w)` satisfies
[`|S_w|(δ + 1) ≤ κ³(d_w + 1)`](goal). -/
theorem card_clusSet_mul_le {κ : ℝ} (hG : G.RestrictedGrowth κ) (δ : ℕ)
    (hδ : ∀ v, δ ≤ G.deg v) (w : U) :
    ((clusSet G N.assign w).card : ℝ) * (δ + 1) ≤ κ ^ 3 * (G.deg w + 1) := by
  have h1 : (clusSet G N.assign w).card * (δ + 1)
      ≤ ∑ c ∈ clusSet G N.assign w, (G.deg c + 1) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun c _ => by have := hδ c; omega
  have h2 := N.sum_deg_le_card_ball_four w
  have h3 := G.card_ball_le_pow hG w 3
  rw [G.ball_one, G.card_cnbhd] at h3
  have h4 : ((clusSet G N.assign w).card : ℝ) * (δ + 1) ≤ (G.ball 4 w).card := by
    exact_mod_cast h1.trans h2
  push_cast at h3
  linarith

end ThreeNet

/-- **Proposition 4.2.** Consider [a 3-net clustering](hyp:N) of [a `d`-regular](hyp:hreg)
[restricted-growth graph](hyp:hG). [For every vertex `w`, `B₁(w)` meets at most `κ³` distinct
clusters](goal). -/
theorem card_clusSet_le_pow_three {G : Graph U} (N : ThreeNet G) {κ : ℝ} (hG : G.RestrictedGrowth κ)
    (d : ℕ) (hreg : ∀ v, G.deg v = d) (w : U) :
    ((clusSet G N.assign w).card : ℝ) ≤ κ ^ 3 := by
  have h := N.card_clusSet_mul_le hG d (fun v => (hreg v).ge) w
  rw [hreg w] at h
  have hd : (0 : ℝ) < d + 1 := by positivity
  exact le_of_mul_le_mul_right h hd

/-- **Dependence radius** (proof of Proposition 4.4): two vertices whose cluster sets meet are
within six hops. -/
theorem depSet_subset_ball_six {G : Graph U} (N : ThreeNet G) [Fintype U] (i : U) :
    depSet G N.assign i ⊆ G.ball 6 i := by
  intro j hj
  obtain ⟨c, hci, hcj⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hj).2
  have h1 := N.mem_ball_three hci
  have h2 := G.mem_ball_comm.mp (N.mem_ball_three hcj)
  exact G.mem_ball_trans h1 h2

/-- On a [`d`-regular](hyp:hreg) [restricted-growth graph](hyp:hG) with [a 3-net
clustering](hyp:N), [each vertex shares a cluster-set member with at most `κ⁵(d + 1)`
vertices](goal). -/
theorem card_depSet_le {G : Graph U} (N : ThreeNet G) [Fintype U] {κ : ℝ}
    (hG : G.RestrictedGrowth κ) (d : ℕ) (hreg : ∀ v, G.deg v = d) (i : U) :
    ((depSet G N.assign i).card : ℝ) ≤ κ ^ 5 * (d + 1) := by
  have h := G.card_ball_le_pow hG i 5
  rw [G.ball_one, G.card_cnbhd, hreg i] at h
  push_cast at h
  have hc : ((depSet G N.assign i).card : ℝ) ≤ (G.ball 6 i).card := by
    exact_mod_cast Finset.card_le_card (depSet_subset_ball_six N i)
  exact hc.trans h

/-! ### Arbitrary degrees -/

/-- **Bounded gradient** (§4.2, remark after Proposition 4.2): in [a restricted-growth
graph](hyp:hG), [a vertex `c` within three hops of `w`](hyp:hc) has
[`d_w + 1 ≤ κ³(d_c + 1)`](goal), since `B₁(w) ⊆ B₄(c)`. -/
theorem deg_add_one_le_of_mem_ball_three {G : Graph U} {κ : ℝ} (hG : G.RestrictedGrowth κ)
    {w c : U} (hc : c ∈ G.ball 3 w) : ((G.deg w : ℝ) + 1) ≤ κ ^ 3 * (G.deg c + 1) := by
  have hsub : G.ball 1 w ⊆ G.ball 4 c := fun x hx =>
    G.mem_ball_trans (G.mem_ball_comm.mp hc) hx
  have h := G.card_ball_le_pow hG c 3
  have hc' := Finset.card_le_card hsub
  rw [G.ball_one, G.card_cnbhd] at h hc'
  push_cast at h
  have : ((G.deg w : ℝ) + 1) ≤ (G.ball (3 + 1) c).card := by exact_mod_cast hc'
  linarith

/-- **Proposition 4.2 for arbitrary degrees** (the paper's remark: "a weaker bound of `κ⁶` can
be established … even for arbitrary restricted-growth graphs, without any requirement on the
degrees"). For [a 3-net clustering](hyp:N) of [a restricted-growth graph](hyp:hG), [`B₁(w)`
meets at most `κ⁶` clusters](goal). -/
theorem card_clusSet_le_pow_six {G : Graph U} (N : ThreeNet G) {κ : ℝ}
    (hG : G.RestrictedGrowth κ) (w : U) :
    ((clusSet G N.assign w).card : ℝ) ≤ κ ^ 6 := by
  have hκ := G.nonneg_of_restrictedGrowth hG w
  set S := clusSet G N.assign w
  have hsum : (∑ c ∈ S, ((G.deg c : ℝ) + 1)) ≤ κ ^ 3 * (G.deg w + 1) := by
    have h1 := N.sum_deg_le_card_ball_four w
    have h2 := G.card_ball_le_pow hG w 3
    rw [G.ball_one, G.card_cnbhd] at h2
    push_cast at h2
    have : (∑ c ∈ S, ((G.deg c : ℝ) + 1)) ≤ (G.ball (3 + 1) w).card := by exact_mod_cast h1
    linarith
  have hterm : (S.card : ℝ) * ((G.deg w : ℝ) + 1) ≤ κ ^ 3 * ∑ c ∈ S, ((G.deg c : ℝ) + 1) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
    exact Finset.sum_le_sum fun c hc =>
      deg_add_one_le_of_mem_ball_three hG (N.mem_ball_three hc)
  have hd : (0 : ℝ) < (G.deg w : ℝ) + 1 := by positivity
  have : (S.card : ℝ) * ((G.deg w : ℝ) + 1) ≤ κ ^ 6 * ((G.deg w : ℝ) + 1) := by
    calc (S.card : ℝ) * ((G.deg w : ℝ) + 1) ≤ κ ^ 3 * ∑ c ∈ S, ((G.deg c : ℝ) + 1) := hterm
      _ ≤ κ ^ 3 * (κ ^ 3 * (G.deg w + 1)) := mul_le_mul_of_nonneg_left hsum (pow_nonneg hκ 3)
      _ = κ ^ 6 * ((G.deg w : ℝ) + 1) := by ring
  exact le_of_mul_le_mul_right this hd

/-- Without regularity, [each vertex shares a cluster-set member with at most `κ⁵(dᵢ + 1)`
vertices](goal), for [a 3-net clustering](hyp:N) of [a restricted-growth graph](hyp:hG). -/
theorem card_depSet_le_deg {G : Graph U} (N : ThreeNet G) [Fintype U] {κ : ℝ}
    (hG : G.RestrictedGrowth κ) (i : U) :
    ((depSet G N.assign i).card : ℝ) ≤ κ ^ 5 * (G.deg i + 1) := by
  have h := G.card_ball_le_pow hG i 5
  rw [G.ball_one, G.card_cnbhd] at h
  push_cast at h
  have hc : ((depSet G N.assign i).card : ℝ) ≤ (G.ball 6 i).card := by
    exact_mod_cast Finset.card_le_card (depSet_subset_ball_six N i)
  exact hc.trans h

namespace ThreeNet

variable {G : Graph U}

omit [DecidableEq U] in
private lemma exists_max_sep [Fintype U] [DecidableEq U] (G : Graph U) :
    ∃ S : Finset U, (∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → v' ∉ G.ball 2 v) ∧
      ∀ w, ∃ v ∈ S, w ∈ G.ball 2 v := by
  classical
  let fam := (Finset.univ : Finset (Finset U)).filter
    fun S => ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → v' ∉ G.ball 2 v
  have hne : fam.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image fam Finset.card hne
  have hsep := (Finset.mem_filter.mp hS).2
  refine ⟨S, hsep, fun w => ?_⟩
  by_contra hw
  push Not at hw
  have hwS : w ∉ S := fun h => hw w h (G.mem_ball_self 2 w)
  have hins : insert w S ∈ fam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro v hv v' hv' hne'
    rcases Finset.mem_insert.mp hv with h1 | h1 <;>
      rcases Finset.mem_insert.mp hv' with h2 | h2
    · exact absurd (h1.trans h2.symm) hne'
    · rw [h1]; exact fun h => hw v' h2 (G.mem_ball_comm.mp h)
    · rw [h2]; exact hw v h1
    · exact hsep v h1 v' h2 hne'
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem hwS] at this
  omega

/-- **3-net clusterings exist** for every finite graph (`Nonempty (ThreeNet G)`), so the
hypotheses of Propositions 4.2 and 4.4 are satisfiable. -/
theorem exists_ [Fintype U] (G : Graph U) : Nonempty (ThreeNet G) := by
  classical
  obtain ⟨S, hsep, hcov⟩ := exists_max_sep G
  have hex : ∀ w, ∃ r, ∃ v ∈ S, w ∈ G.ball r v := fun w =>
    ⟨2, hcov w⟩
  let r₀ : U → ℕ := fun w => Nat.find (hex w)
  have hr₀ : ∀ w, ∃ v ∈ S, w ∈ G.ball (r₀ w) v := fun w => Nat.find_spec (hex w)
  let assign : U → U := fun w => (hr₀ w).choose
  refine ⟨{ centers := S, assign := assign
            assign_mem := fun w => (hr₀ w).choose_spec.1
            sep := hsep, cover := hcov
            nearest := fun w v hv r hw => ?_ }⟩
  have hle : r₀ w ≤ r := Nat.find_min' (hex w) ⟨v, hv, hw⟩
  exact G.ball_mono hle _ (hr₀ w).choose_spec.2

end ThreeNet

end ExperimentLib
