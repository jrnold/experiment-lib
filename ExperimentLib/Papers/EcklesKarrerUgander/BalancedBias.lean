/-
Balanced cluster randomization (Eckles, Karrer & Ugander 2017, Theorem A.1, appendix "Bias
reduction from design: balanced linear case").

Exactly `n₁` of the `K` clusters are treated (complete randomization of clusters). For a fixed
clustering the Horvitz–Thompson expectation is EKU's formula, with cross-cluster pairs weighted
`−1/(K−1)`, for every `0 < n₁ < K` (EKU take `n₁ = K/2`).

* `balanced_fixed_counterexample`: a fixed clustering can increase bias.
* `pr_same_cluster_uniform`, `balanced_uniform_eq_indep`: under the uniform distribution over
  equal-size clusterings two units share a cluster with probability `(N/K − 1)/(N − 1)`, and the
  average bias is exactly that of balanced independent assignment. EKU's proof uses
  `(N/K − 1)/N`; with the right probability the average shows equality, not a reduction.
* `exists_balanced_clustering_abs_bias_le`: hence some equal-size clustering does at least as well
  as balanced independent assignment, the comparator of EKU's proof.
* `balanced_gt_bernoulli_of_complete`: against independent coin flips, which is what the theorem
  prints, no equal-size clustering does as well when `B_ij = 1` off the diagonal.

See `docs/notes/eku-holtz-proof-check.md`.
-/
module

public import ExperimentLib.Papers.EcklesKarrerUgander.BiasReduction
public import ExperimentLib.Results.DiffInMeans
public import ExperimentLib.Statistics.DesignBased.Designs

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- **A fixed clustering can increase bias under the balanced design** (as EKU note).
On four units with spillovers only between the pairs {0,2} and {1,3}, clustering
{0,1},{2,3} and treating one of the two clusters gives absolute bias 2, while balanced
independent assignment (two of four units) gives 4/3. -/
theorem balanced_fixed_counterexample :
    let B : Fin 4 → Fin 4 → ℝ := ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]
    let clus : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    (balancedDesign (C := Fin 2) 1 (by simp)).E
        (tauHat ((1 : ℕ) / (Fintype.card (Fin 2) : ℝ)) clus (linB 0 B)) - gate (linB 0 B) = -2 ∧
    (balancedDesign (C := Fin 4) 2 (by simp)).E
        (tauHat ((2 : ℕ) / (Fintype.card (Fin 4) : ℝ)) id (linB 0 B)) - gate (linB 0 B)
      = -4 / 3 := by
  intro B clus
  rw [bias_balanced clus 0 B 1 (by simp) (by norm_num) (by simp),
    bias_balanced id 0 B 2 (by simp) (by norm_num) (by simp)]
  simp only [cutMass, Fin.sum_univ_four, B, clus]
  simp [Fin.ext_iff]
  norm_num

/-- **Averaging over a random clustering gives equality under the balanced design.** Let
[a random clustering](hyp:M,clusω) into `K` clusters put [every pair of distinct units
in the same cluster with probability `(N/K − 1)/(N − 1)`](hyp:hq), as a uniformly random
equal-size clustering does (`pr_same_cluster_uniform`). Then its expected
Horvitz–Thompson estimate under balanced cluster randomization equals that of balanced
independent assignment ([any number](hyp:h0',h1') `0 < n₁' < N` of treated units). EKU's
appendix uses `(N/K − 1)/N` instead. -/
theorem balanced_random_eq_indep {Ω : Type*} [Fintype Ω] (M : FiniteDesign Ω)
    (clusω : Ω → U → C) (a : U → ℝ) (B : U → U → ℝ) (n₁ : ℕ) (hn : n₁ ≤ Fintype.card C)
    (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C)
    (n₁' : ℕ) (hn' : n₁' ≤ Fintype.card U) (h0' : 0 < n₁') (h1' : n₁' < Fintype.card U)
    (hq : ∀ i j, i ≠ j → M.Pr (fun ω => clusω ω i = clusω ω j)
      = ((Fintype.card U : ℝ) / Fintype.card C - 1) / ((Fintype.card U : ℝ) - 1)) :
    M.E (fun ω => (balancedDesign (C := C) n₁ hn).E
        (tauHat ((n₁ : ℝ) / Fintype.card C) (clusω ω) (linB a B)))
      = (balancedDesign (C := U) n₁' hn').E
          (tauHat ((n₁' : ℝ) / Fintype.card U) id (linB a B)) := by
  have hK2 : (2 : ℝ) ≤ (Fintype.card C : ℝ) := by
    exact_mod_cast (show 2 ≤ Fintype.card C by omega)
  have hN2 : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by
    exact_mod_cast (show 2 ≤ Fintype.card U by omega)
  have hK1 : (Fintype.card C : ℝ) - 1 ≠ 0 := by linarith
  have hK0 : (Fintype.card C : ℝ) ≠ 0 := by linarith
  have hN1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  simp only [E_tauHat_balanced _ a B n₁ hn h0 h1, E_tauHat_balanced id a B n₁' hn' h0' h1']
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hq' := hq i j hij
    have hsplit : ∀ ω, (if clusω ω i = clusω ω j then B i j
          else -(B i j) / ((Fintype.card C : ℝ) - 1))
        = -(B i j) / ((Fintype.card C : ℝ) - 1)
          + (B i j * (Fintype.card C : ℝ) / ((Fintype.card C : ℝ) - 1))
            * FiniteDesign.ind (fun ω => clusω ω i = clusω ω j) ω :=
      fun ω => by
        simp only [FiniteDesign.ind]
        split_ifs
        · field_simp; ring
        · ring
    rw [M.E_congr hsplit, FiniteDesign.E_add, FiniteDesign.E_const, FiniteDesign.E_const_mul,
      FiniteDesign.E_ind, hq']
    simp only [id, hij, ite_false]
    field_simp
    ring

/-! ### Uniformly random equal-size clusterings -/

section Uniform

/-- The [clusterings of `U` into the clusters `C` that give every cluster exactly `m`
units](goal), for [a cluster size `m`](hyp:m). -/
abbrev EqualSizeClustering (U C : Type*) [Fintype U] [DecidableEq C] (m : ℕ) :=
  {clus : U → C // ∀ c, (univ.filter fun i => clus i = c).card = m}

omit [DecidableEq U] in
/-- When [`N = m K`](hyp:hsize), [an equal-size clustering exists](goal). -/
lemma nonempty_equalSizeClustering (m : ℕ) (hsize : Fintype.card U = m * Fintype.card C) :
    Nonempty (EqualSizeClustering U C m) := by
  let e : U ≃ Fin m × C := Fintype.equivOfCardEq (by simp [hsize])
  refine ⟨⟨fun i => (e i).2, fun c => ?_⟩⟩
  have h : (univ.filter fun i => (e i).2 = c).card
      = (univ.filter fun x : Fin m × C => x.2 = c).card := Finset.card_equiv e (by simp)
  rw [h, show (univ.filter fun x : Fin m × C => x.2 = c) = univ ×ˢ {c} by
    ext ⟨k, d⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton]]
  simp

/-- [Relabelling two units](hyp:j,k) is a [bijection of the equal-size clusterings](goal). -/
def swapUnits (m : ℕ) (j k : U) : EqualSizeClustering U C m ≃ EqualSizeClustering U C m :=
  (Equiv.arrowCongr (Equiv.swap j k) (Equiv.refl C)).subtypeEquiv fun clus => by
    refine forall_congr' fun c => ?_
    rw [Finset.card_equiv (t := univ.filter fun i =>
      (Equiv.arrowCongr (Equiv.swap j k) (Equiv.refl C)) clus i = c) (Equiv.swap j k) (by simp)]

/-- **The co-membership probability.** Under [the uniform distribution over the clusterings
of `N = m K` units into `K` clusters of `m`](hyp:hsize), [two distinct units](hyp:hij) share a
cluster with probability [`(N/K − 1)/(N − 1)`](goal). Eckles et al.'s appendix prints
`(N/K − 1)/N`. By relabelling, every other unit is equally likely to share unit `i`'s cluster,
and exactly `m − 1` of the `N − 1` others do. -/
theorem pr_same_cluster_uniform (m : ℕ) [Nonempty (EqualSizeClustering U C m)]
    (hsize : Fintype.card U = m * Fintype.card C) (i j : U) (hij : i ≠ j) :
    (Statistics.DesignBased.uniformDesign (EqualSizeClustering U C m)).Pr
        (fun ω => ω.1 i = ω.1 j)
      = ((Fintype.card U : ℝ) / Fintype.card C - 1) / ((Fintype.card U : ℝ) - 1) := by
  set D := Statistics.DesignBased.uniformDesign (EqualSizeClustering U C m)
  have hN : (1 : ℝ) < Fintype.card U := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  have hC : (Fintype.card C : ℝ) ≠ 0 := by
    intro h
    have h' : Fintype.card C = 0 := by exact_mod_cast h
    rw [hsize, h'] at hN
    norm_num at hN
  have hsym : ∀ k, k ≠ i → D.Pr (fun ω => ω.1 i = ω.1 k) = D.Pr (fun ω => ω.1 i = ω.1 j) := by
    intro k hk
    have h := Statistics.DesignBased.E_uniformDesign_comp (swapUnits (C := C) m j k)
      (FiniteDesign.ind fun ω : EqualSizeClustering U C m => ω.1 i = ω.1 k)
    rw [FiniteDesign.Pr, ← h, FiniteDesign.Pr]
    refine FiniteDesign.E_congr _ fun ω => ?_
    simp [FiniteDesign.ind, swapUnits, Equiv.subtypeEquiv, Equiv.arrowCongr,
      Equiv.swap_apply_of_ne_of_ne hij hk.symm]
  have hsum : ∑ k ∈ univ.erase i, D.Pr (fun ω => ω.1 i = ω.1 k) = (m : ℝ) - 1 := by
    simp only [FiniteDesign.Pr]
    rw [← FiniteDesign.E_sum, ← D.E_const ((m : ℝ) - 1)]
    refine D.E_congr fun ω => ?_
    have h1 : ∑ k, FiniteDesign.ind (fun ω : EqualSizeClustering U C m => ω.1 i = ω.1 k) ω
        = (m : ℝ) := by
      simp only [FiniteDesign.ind]
      rw [Finset.sum_boole]
      have h2 := ω.2 (ω.1 i)
      simp only [eq_comm (b := ω.1 i)] at h2
      exact_mod_cast h2
    rw [← h1, ← Finset.add_sum_erase univ _ (Finset.mem_univ i)]
    simp [FiniteDesign.ind]
  rw [Finset.sum_congr rfl fun k hk => hsym k (Finset.ne_of_mem_erase hk), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (by exact_mod_cast hN.le), Nat.cast_one] at hsum
  have hdiv : (Fintype.card U : ℝ) / Fintype.card C = m := by
    rw [hsize]; push_cast; field_simp
  rw [hdiv, ← hsum]
  field_simp [show (Fintype.card U : ℝ) - 1 ≠ 0 by linarith]

/-- **Averaging over equal-size clusterings gives equality.** For [`N = m K`](hyp:hsize), draw
the clustering uniformly from those with `K` clusters of `m` units, independently of `B`. Then
[the expected Horvitz–Thompson estimate under balanced cluster randomization is that of balanced
independent assignment](goal), for [any `0 < n₁ < K`](hyp:h0,h1) treated clusters and [any
`0 < n₁' < N`](hyp:h0',h1') treated units. This is the corrected averaging step of Eckles et
al.'s appendix proof. -/
theorem balanced_uniform_eq_indep (m : ℕ) [Nonempty (EqualSizeClustering U C m)]
    (hsize : Fintype.card U = m * Fintype.card C)
    (a : U → ℝ) (B : U → U → ℝ) (n₁ : ℕ) (hn : n₁ ≤ Fintype.card C)
    (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C)
    (n₁' : ℕ) (hn' : n₁' ≤ Fintype.card U) (h0' : 0 < n₁') (h1' : n₁' < Fintype.card U) :
    (Statistics.DesignBased.uniformDesign (EqualSizeClustering U C m)).E
        (fun ω => (balancedDesign (C := C) n₁ hn).E
          (tauHat ((n₁ : ℝ) / Fintype.card C) ω.1 (linB a B)))
      = (balancedDesign (C := U) n₁' hn').E
          (tauHat ((n₁' : ℝ) / Fintype.card U) id (linB a B)) :=
  balanced_random_eq_indep (Ω := EqualSizeClustering U C m)
    (Statistics.DesignBased.uniformDesign (EqualSizeClustering U C m)) Subtype.val a B n₁ hn h0 h1
    n₁' hn' h0' h1' fun i j hij => pr_same_cluster_uniform m hsize i j hij

omit [Fintype C] [DecidableEq U] in
/-- With [nonnegative spillovers](hyp:hB), [the cut mass of a clustering](goal) is nonnegative. -/
lemma cutMass_nonneg (B : U → U → ℝ) (hB : ∀ i j, i ≠ j → 0 ≤ B i j) (clus : U → C) :
    0 ≤ cutMass B clus := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs with h
  · exact le_rfl
  · exact hB i j fun e => h (e ▸ rfl)

omit [Fintype C] [DecidableEq U] in
/-- With [nonpositive spillovers](hyp:hB), [the cut mass of a clustering](goal) is nonpositive. -/
lemma cutMass_nonpos (B : U → U → ℝ) (hB : ∀ i j, i ≠ j → B i j ≤ 0) (clus : U → C) :
    cutMass B clus ≤ 0 := by
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
  split_ifs with h
  · exact le_rfl
  · exact hB i j fun e => h (e ▸ rfl)

/-- **The appendix theorem against balanced independent assignment.** Let [`N = m K`](hyp:hsize)
and let the [spillovers share a sign](hyp:hB). For [any `0 < n₁ < K`](hyp:h0,h1) treated clusters
and [any `0 < n₁' < N`](hyp:h0',h1') treated units, [some clustering into `K` clusters of `m`
units has no larger absolute bias under balanced cluster randomization than balanced independent
assignment](goal). The biases over equal-size clusterings share a sign and average to the
independent one (`balanced_uniform_eq_indep`), so one of them is no larger. -/
theorem exists_balanced_clustering_abs_bias_le (m : ℕ)
    (hsize : Fintype.card U = m * Fintype.card C)
    (a : U → ℝ) (B : U → U → ℝ) (hB : OneSignedSpillovers B)
    (n₁ : ℕ) (hn : n₁ ≤ Fintype.card C) (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C)
    (n₁' : ℕ) (hn' : n₁' ≤ Fintype.card U) (h0' : 0 < n₁') (h1' : n₁' < Fintype.card U) :
    ∃ clus : U → C, (∀ c, (univ.filter fun i => clus i = c).card = m) ∧
      |(balancedDesign (C := C) n₁ hn).E
          (tauHat ((n₁ : ℝ) / Fintype.card C) clus (linB a B)) - gate (linB a B)|
        ≤ |(balancedDesign (C := U) n₁' hn').E
          (tauHat ((n₁' : ℝ) / Fintype.card U) id (linB a B)) - gate (linB a B)| := by
  have := nonempty_equalSizeClustering (U := U) (C := C) m hsize
  set D := Statistics.DesignBased.uniformDesign (EqualSizeClustering U C m)
  set b : EqualSizeClustering U C m → ℝ := fun ω => (balancedDesign (C := C) n₁ hn).E
    (tauHat ((n₁ : ℝ) / Fintype.card C) ω.1 (linB a B)) - gate (linB a B) with hb
  set b₀ : ℝ := (balancedDesign (C := U) n₁' hn').E
    (tauHat ((n₁' : ℝ) / Fintype.card U) id (linB a B)) - gate (linB a B) with hb₀
  have havg : D.E b = b₀ := by
    rw [hb, FiniteDesign.E_sub, FiniteDesign.E_const,
      balanced_uniform_eq_indep m hsize a B n₁ hn h0 h1 n₁' hn' h0' h1']
  have hK : (1 : ℝ) < Fintype.card C := by exact_mod_cast (show 1 < Fintype.card C by omega)
  have hc : 0 ≤ (Fintype.card C : ℝ) / ((Fintype.card C : ℝ) - 1) * (1 / (Fintype.card U : ℝ)) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity)
  have hform : ∀ ω, b ω = -((Fintype.card C : ℝ) / ((Fintype.card C : ℝ) - 1)
      * (1 / (Fintype.card U : ℝ)) * cutMass B ω.1) := fun ω => by
    simp only [hb]
    rw [bias_balanced ω.1 a B n₁ hn h0 h1]
    ring
  rcases hB with hB | hB
  · have hle : ∀ ω, b ω ≤ 0 := fun ω => by
      rw [hform]
      exact neg_nonpos.mpr (mul_nonneg hc (cutMass_nonneg B hB ω.1))
    obtain ⟨ω, hω⟩ : ∃ ω, b₀ ≤ b ω := by
      by_contra hcon
      push Not at hcon
      obtain ⟨ω₀⟩ := ‹Nonempty (EqualSizeClustering U C m)›
      have : D.E b < D.E fun _ => b₀ := by
        refine Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hcon ω).le
          (D.p_nonneg ω)) ⟨ω₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hcon ω₀) ?_⟩
        exact one_div_pos.mpr (by exact_mod_cast Fintype.card_pos)
      rw [havg, FiniteDesign.E_const] at this
      exact lt_irrefl _ this
    refine ⟨ω.1, ω.2, ?_⟩
    change |b ω| ≤ |b₀|
    rw [abs_of_nonpos (hle ω), abs_of_nonpos (hω.trans (hle ω))]
    linarith
  · have hle : ∀ ω, 0 ≤ b ω := fun ω => by
      rw [hform]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hc (cutMass_nonpos B hB ω.1))
    obtain ⟨ω, hω⟩ : ∃ ω, b ω ≤ b₀ := by
      by_contra hcon
      push Not at hcon
      obtain ⟨ω₀⟩ := ‹Nonempty (EqualSizeClustering U C m)›
      have : (D.E fun _ => b₀) < D.E b := by
        refine Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hcon ω).le
          (D.p_nonneg ω)) ⟨ω₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hcon ω₀) ?_⟩
        exact one_div_pos.mpr (by exact_mod_cast Fintype.card_pos)
      rw [havg, FiniteDesign.E_const] at this
      exact lt_irrefl _ this
    refine ⟨ω.1, ω.2, ?_⟩
    change |b ω| ≤ |b₀|
    rw [abs_of_nonneg (hle ω), abs_of_nonneg ((hle ω).trans hω)]
    exact hω

end Uniform

/-! ### Against Bernoulli independent assignment -/

omit [Fintype C] in
/-- With every off-diagonal spillover equal to one, [the spillovers cut from unit `i`](goal) number
`N` minus the size of its cluster. -/
lemma sum_cut_complete (clus : U → C) (i : U) :
    ∑ j, (if clus i = clus j then 0 else if i = j then (0 : ℝ) else 1)
      = (Fintype.card U : ℝ) - (univ.filter fun j => clus j = clus i).card := by
  have h : ∀ j, (if clus i = clus j then 0 else if i = j then (0 : ℝ) else 1)
      = 1 - (if clus j = clus i then (1 : ℝ) else 0) := by
    intro j
    by_cases hc : clus i = clus j
    · simp [hc]
    · have hij : i ≠ j := fun e => hc (e ▸ rfl)
      simp [hc, Ne.symm hc, hij]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib, Finset.sum_boole]
  simp

/-- **Against independent coin flips the appendix theorem is false for every mapping.** Let every
unit spill over equally on every other unit (`B_ij = 1` for `i ≠ j`, zero diagonal), on [a
nonempty population](hyp:hU). For [every clustering into clusters of the same size
`m`](hyp:hsize), with [`0 < n₁ < K` clusters treated](hyp:h0,h1), the bias under balanced cluster
randomization is `−N`; under independent Bernoulli(`p`) assignment it is `−(N − 1)`, for [every
`p` strictly between zero and one](hyp:hp0,hp1). So [every equal-size clustering, singletons
included, has the strictly larger absolute bias](goal): `4` against `3` for four units. -/
theorem balanced_gt_bernoulli_of_complete (hU : 0 < Fintype.card U) (clus : U → C) (m : ℕ)
    (hsize : ∀ c, (univ.filter fun i => clus i = c).card = m)
    (n₁ : ℕ) (hn : n₁ ≤ Fintype.card C) (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    let B : U → U → ℝ := fun i j => if i = j then 0 else 1
    let bal := (balancedDesign (C := C) n₁ hn).E
      (tauHat ((n₁ : ℝ) / Fintype.card C) clus (linB 0 B)) - gate (linB 0 B)
    let ind := (design (C := U) p hp0.le hp1.le).E (tauHat p id (linB 0 B)) - gate (linB 0 B)
    (∀ i j, 0 ≤ B i j) ∧ bal = -(Fintype.card U : ℝ) ∧ ind = -((Fintype.card U : ℝ) - 1) ∧
      |ind| < |bal| := by
  intro B bal ind
  have hN : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast hU
  have hK : (1 : ℝ) < Fintype.card C := by exact_mod_cast (show 1 < Fintype.card C by omega)
  have hNmK : (Fintype.card U : ℝ) = m * Fintype.card C := card_eq_of_card clus m hsize
  have hbal : bal = -(Fintype.card U : ℝ) := by
    simp only [bal]
    rw [bias_balanced clus 0 B n₁ hn h0 h1, cutMass,
      Finset.sum_congr rfl fun i _ => sum_cut_complete clus i]
    simp only [hsize, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hK1 : (Fintype.card C : ℝ) - 1 ≠ 0 := by linarith
    have hN0 : (Fintype.card U : ℝ) ≠ 0 := by linarith
    field_simp
    rw [hNmK]
    ring
  have hind : ind = -((Fintype.card U : ℝ) - 1) := by
    simp only [ind]
    rw [bias_linB id 0 B p hp0 hp1, cutMass, Finset.sum_congr rfl fun i _ => sum_cut_complete id i]
    simp only [id, Finset.filter_eq', Finset.mem_univ, ite_true, Finset.card_singleton,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_one]
    have hN0 : (Fintype.card U : ℝ) ≠ 0 := by linarith
    field_simp
  refine ⟨fun i j => by simp only [B]; split_ifs <;> norm_num, hbal, hind, ?_⟩
  rw [hbal, hind, abs_neg, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

end ExperimentLib
