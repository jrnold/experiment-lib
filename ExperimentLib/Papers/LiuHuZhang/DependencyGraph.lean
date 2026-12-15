/-
Copyright (c) 2026 ExperimentLib contributors. All rights reserved.
-/
module

public import ExperimentLib.Papers.LiuHuZhang.Setting
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The dependency graph of an ego-cluster design

Liu, Hu and Zhang (2026, arXiv:2605.00534), §3.1 and the text after Assumptions 3, 5 and 6.
Units `i` and `j` are linked in the dependency graph `G_Λ` when their sets of relevant clusters
`𝒦_i` and `𝒦_j` meet; `depSet G e i` is the dependence set `N_i = {j : Λ_ij = 1}`.

## Main definitions

* `Lam G e i j`: `Λ_ij = 1`, i.e. `𝒦_i ∩ 𝒦_j ≠ ∅`; `depSet G e i` is `N_i`.
* `IsEgoPartition G e ego`: every cluster `k` contains its ego `ego k`, and every other member
  of `E_k` is a neighbour of `ego k`.
* `lamMat G e`: the 0/1 matrix `Λ`.

## Main results

* `lam_symm`, `mem_depSet_self` (`Λ` is symmetric with `Λ_ii = 1`).
* `lam_id_iff`: under complete randomization `Λ_ij = I(A_ij + max_k A_ik A_kj)` for `i ≠ j`.
* `depSet_subset_ball_four`, `card_depSet_le`: on an ego partition, `N_i ⊆ 𝒩(i;4)`.
* `ball_two_subset_depSet`: `𝒩(i;2) ⊆ N_i` for every partition.
* `sum_abs_cov_le`: with covariances bounded by `M`, `∑ᵢ ∑_{j ∈ 𝒩(i;2) \ {i}} |ν_ij| ≤
  M ∑ᵢ |N_i|`, so Assumption 6(c1) follows from Assumption 3.
* `sum_card_pow_le`, `sum_lamMat_cube_le`: the bounds after Assumption 5.
* `sq_avg_card_depSet_le`: `(n⁻¹ ∑ |N_i|)² ≤ n⁻¹ ∑ |N_i|²`, so Assumption 5 implies
  Assumption 3.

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
variable (G : Graph U) (e : U → C)

/-- The [dependency-graph relation](goal) `Λ_ij = 1`: the clusters relevant to `i` and to `j`
overlap, `𝒦_i ∩ 𝒦_j ≠ ∅`. -/
def Lam (i j : U) : Prop := (Kset G e i ∩ Kset G e j).Nonempty

instance (i j : U) : Decidable (Lam G e i j) := by unfold Lam; infer_instance

/-- The [dependence set](goal) `N_i = {j : Λ_ij = 1}`. -/
def depSet (i : U) : Finset U := univ.filter (fun j => Lam G e i j)

/-- An [ego-cluster partition](goal): [each cluster `k` contains its ego](hyp:ego) `ego k`, and
every other member of the cluster is a neighbour of the ego. -/
def IsEgoPartition (ego : C → U) : Prop :=
  (∀ k, e (ego k) = k) ∧ ∀ a, a ∈ G.cnbhd (ego (e a))

variable {G e}

lemma mem_depSet {i j : U} : j ∈ depSet G e i ↔ Lam G e i j := by
  rw [depSet, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma lam_iff {i j : U} :
    Lam G e i j ↔ ∃ a ∈ G.cnbhd i, ∃ b ∈ G.cnbhd j, e a = e b := by
  simp only [Lam, Finset.Nonempty, Finset.mem_inter, Kset, Finset.mem_image]
  constructor
  · rintro ⟨k, ⟨a, ha, rfl⟩, ⟨b, hb, hbk⟩⟩; exact ⟨a, ha, b, hb, hbk.symm⟩
  · rintro ⟨a, ha, b, hb, hab⟩; exact ⟨e a, ⟨a, ha, rfl⟩, ⟨b, hb, hab.symm⟩⟩

/-- §3.1: `Λ` is symmetric. -/
theorem lam_symm {i j : U} : Lam G e i j ↔ Lam G e j i := by
  simp only [Lam, Finset.inter_comm]

/-- §3.1: `Λ_ii = 1`, so `i ∈ N_i`. -/
theorem mem_depSet_self (i : U) : i ∈ depSet G e i := by
  rw [mem_depSet, Lam, Finset.inter_self]
  exact ⟨e i, mem_Kset_self i⟩

/-- §3.1, complete randomization (`e = id`): for `i ≠ j`, `Λ_ij = 1` iff `A_ij = 1` or `i` and
`j` have a common neighbour, i.e. `Λ_ij = I(A_ij + max_k A_ik A_kj)`. -/
theorem lam_id_iff {i j : U} (hij : i ≠ j) :
    Lam G id i j ↔ j ∈ G.N i ∨ ∃ k, k ∈ G.N i ∧ j ∈ G.N k := by
  rw [lam_iff]
  simp only [id, Graph.mem_cnbhd]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact absurd rfl hij
      · exact Or.inl ((G.symm _ _).1 hb)
    · rcases hb with rfl | hb
      · exact Or.inl ha
      · exact Or.inr ⟨a, ha, (G.symm _ _).1 hb⟩
  · rintro (h | ⟨k, hk, hjk⟩)
    · exact ⟨j, Or.inr h, j, Or.inl rfl, rfl⟩
    · exact ⟨k, Or.inr hk, k, Or.inr ((G.symm _ _).1 hjk), rfl⟩

/-- The text after Assumption 3: on an ego-cluster partition, every `j ∈ N_i` is within graph
distance 4 of `i` (`i – a – ego – b – j`), so `N_i ⊆ 𝒩(i;4)`. -/
theorem depSet_subset_ball_four {ego : C → U} (hego : IsEgoPartition G e ego) (i : U) :
    depSet G e i ⊆ G.ball 4 i := by
  intro j hj
  rw [mem_depSet, lam_iff] at hj
  obtain ⟨a, ha, b, hb, hab⟩ := hj
  have h1 : a ∈ G.ball 1 i := by rw [G.ball_one]; exact ha
  have h2 : ego (e a) ∈ G.ball 2 i :=
    G.mem_ball_succ.2 ⟨a, h1, G.mem_cnbhd_comm.1 (hego.2 a)⟩
  have h3 : b ∈ G.ball 3 i :=
    G.mem_ball_succ.2 ⟨ego (e a), h2, by rw [hab]; exact hego.2 b⟩
  exact G.mem_ball_succ.2 ⟨b, h3, G.mem_cnbhd_comm.1 hb⟩

/-- The text after Assumption 3: `|N_i| ≤ |𝒩(i;4)|`. -/
theorem card_depSet_le {ego : C → U} (hego : IsEgoPartition G e ego) (i : U) :
    (depSet G e i).card ≤ (G.ball 4 i).card :=
  Finset.card_le_card (depSet_subset_ball_four hego i)

/-- For every partition, units within graph distance 2 are dependent: `𝒩(i;2) ⊆ N_i`. -/
theorem ball_two_subset_depSet (i : U) : G.ball 2 i ⊆ depSet G e i := by
  intro j hj
  obtain ⟨u, hu, hj⟩ := G.mem_ball_succ.1 hj
  rw [G.ball_one] at hu
  rw [mem_depSet, lam_iff]
  exact ⟨u, hu, u, G.mem_cnbhd_comm.1 hj, rfl⟩

/-- Assumption 6(c1) is implied by Assumption 3: if every error covariance satisfies
`|ν_ij| ≤ M` (which uniformly bounded variances give, `|ν_ij| ≤ ν_i ν_j`), then
`∑ᵢ ∑_{j ∈ 𝒩(i;2) \ {i}} |ν_ij| ≤ M ∑ᵢ |N_i|`. -/
theorem sum_abs_cov_le (ν : U → U → ℝ) {M : ℝ} (hM : ∀ i j, |ν i j| ≤ M) :
    ∑ i, ∑ j ∈ (G.ball 2 i).erase i, |ν i j| ≤ M * ∑ i, ((depSet G e i).card : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i i)
  calc ∑ j ∈ (G.ball 2 i).erase i, |ν i j| ≤ ∑ _j ∈ (G.ball 2 i).erase i, M :=
        Finset.sum_le_sum fun j _ => hM i j
    _ = M * ((G.ball 2 i).erase i).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ M * (depSet G e i).card := by
        refine mul_le_mul_of_nonneg_left ?_ hM0
        exact_mod_cast Finset.card_le_card
          ((Finset.erase_subset _ _).trans (ball_two_subset_depSet i))

variable (G e) in
/-- The [largest dependence set](goal), `max_i |N_i|`. -/
def maxDep : ℕ := univ.sup fun i => (depSet G e i).card

lemma card_depSet_le_maxDep (i : U) : (depSet G e i).card ≤ maxDep G e :=
  Finset.le_sup (f := fun i => (depSet G e i).card) (Finset.mem_univ i)

/-- The text after Assumption 5: `∑ᵢ |N_i|^p ≤ n (max_i |N_i|)^p`, for `p = 2, 3`. -/
theorem sum_card_pow_le (p : ℕ) :
    ∑ i, ((depSet G e i).card : ℝ) ^ p ≤ Fintype.card U * (maxDep G e : ℝ) ^ p := by
  calc ∑ i, ((depSet G e i).card : ℝ) ^ p ≤ ∑ _i : U, (maxDep G e : ℝ) ^ p :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast card_depSet_le_maxDep i) p
    _ = _ := by simp

variable (G e) in
/-- The [0/1 adjacency matrix `Λ` of the dependency graph](goal). -/
def lamMat : Matrix U U ℝ := Matrix.of fun i j => if Lam G e i j then 1 else 0

lemma sum_lamMat_row (i : U) : ∑ j, lamMat G e i j = (depSet G e i).card := by
  simp [lamMat, depSet, Finset.sum_boole]

/-- Multiplying by `Λ` multiplies row-sum bounds by `max_i |N_i|`. -/
lemma lamMat_mul_row_le {B : Matrix U U ℝ} {s : ℝ} (hB0 : ∀ i j, 0 ≤ B i j)
    (hB : ∀ i, ∑ j, B i j ≤ s) (i : U) :
    ∑ j, (lamMat G e * B) i j ≤ maxDep G e * s := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hs : 0 ≤ s := (Finset.sum_nonneg fun j _ => hB0 i j).trans (hB i)
  calc ∑ k, lamMat G e i k * ∑ j, B k j ≤ ∑ k, lamMat G e i k * s :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB k)
          (by simp only [lamMat, Matrix.of_apply]; split_ifs <;> norm_num)
    _ = (depSet G e i).card * s := by rw [← Finset.sum_mul, sum_lamMat_row]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_depSet_le_maxDep i) hs

lemma lamMat_nonneg (i j : U) : 0 ≤ lamMat G e i j := by
  simp only [lamMat, Matrix.of_apply]; split_ifs <;> norm_num

lemma lamMat_mul_nonneg {B : Matrix U U ℝ} (hB0 : ∀ i j, 0 ≤ B i j) (i j : U) :
    0 ≤ (lamMat G e * B) i j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (lamMat_nonneg i k) (hB0 k j)

/-- The text after Assumption 5: `∑_{i,j} (Λ³)_ij ≤ n (max_i |N_i|)³`. -/
theorem sum_lamMat_cube_le :
    ∑ i, ∑ j, (lamMat G e ^ 3) i j ≤ Fintype.card U * (maxDep G e : ℝ) ^ 3 := by
  have h1 : ∀ i, ∑ j, lamMat G e i j ≤ ((maxDep G e : ℕ) : ℝ) := fun i => by
    rw [sum_lamMat_row]; exact_mod_cast card_depSet_le_maxDep i
  have h2 := lamMat_mul_row_le (G := G) (e := e) (fun i j => lamMat_nonneg i j) h1
  have h3 := lamMat_mul_row_le (G := G) (e := e) (lamMat_mul_nonneg fun i j => lamMat_nonneg i j)
    h2
  have hpow : lamMat G e ^ 3 = lamMat G e * (lamMat G e * lamMat G e) := by
    rw [pow_succ', pow_two]
  calc ∑ i, ∑ j, (lamMat G e ^ 3) i j ≤
        ∑ _i : U, (maxDep G e : ℝ) * ((maxDep G e : ℝ) * (maxDep G e : ℝ)) := by
        rw [hpow]; exact Finset.sum_le_sum fun i _ => h3 i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Assumption 5 implies Assumption 3: `(n⁻¹ ∑ |N_i|)² ≤ n⁻¹ ∑ |N_i|²`, so
`n⁻¹ ∑ |N_i|² = o(√n)` gives `n⁻¹ ∑ |N_i| = o(n^{1/4}) = o(n)`. Theorems 2, 3 and 5 omit
Assumption 3 from their hypotheses but need it; this is why they may. -/
theorem sq_avg_card_depSet_le :
    ((1 / (Fintype.card U : ℝ)) * ∑ i, ((depSet G e i).card : ℝ)) ^ 2 ≤
      (1 / (Fintype.card U : ℝ)) * ∑ i, ((depSet G e i).card : ℝ) ^ 2 := by
  rcases isEmpty_or_nonempty U with hU | hU
  · simp [Fintype.card_eq_zero]
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset U))
    (f := fun i => ((depSet G e i).card : ℝ))
  rw [Finset.card_univ] at hcs
  rw [mul_pow, div_pow, one_pow]
  rw [show (1 : ℝ) / (Fintype.card U) ^ 2 * (∑ i, ((depSet G e i).card : ℝ)) ^ 2 =
      ((∑ i, ((depSet G e i).card : ℝ)) ^ 2 / Fintype.card U) / Fintype.card U by
    field_simp]
  rw [one_div_mul_eq_div]
  gcongr
  rw [div_le_iff₀ hn]; linarith

end LiuHuZhang
end ExperimentLib
