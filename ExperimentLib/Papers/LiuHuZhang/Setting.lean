/-
Copyright (c) 2026 ExperimentLib contributors. All rights reserved.
-/
module

public import ExperimentLib.Core.GraphBall
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The ego-cluster setting of Liu, Hu and Zhang

The setting of Liu, Hu and Zhang (2026, arXiv:2605.00534), "Estimating Treatment and Spillover
Effects with the Ego-Cluster Experimental Design", §2: a graph on the units, a partition of the
units into clusters given by a cluster map `e : U → C`, and the quantities the paper builds from
them.

The graph is the repo's `ExperimentLib.Graph`, whose degree `degC` is clamped at one. The paper
divides by the degree `D_i` throughout and never treats isolated units; for a unit with a
neighbour the two degrees agree, and the results that need it assume `(G.N i).Nonempty`.

## Main definitions

* `nbrIn G e i k`: the neighbours of `i` in cluster `k`, `𝒩_i ∩ E_k`.
* `R G e i k`: the interference matrix `R_ik = |𝒩_i ∩ E_k| / D_i`.
* `lossRate G e i`: the loss rate `r_i = 1 − R_{i e(i)}`; `rbar G e` its average `r̄_n`.
* `qOut G e i`: `∑_{k ≠ e(i)} R_ik²`; `bN G e`: the paper's `b_n` (Theorem 2).
* `rho G e z i`: the fraction of treated neighbours `ρ_i = ∑_j A_ij T_{e(j)} / D_i`.
* `Kset G e i`: the clusters `𝒦_i` that meet the closed neighbourhood of `i`.
* `po`, `tauGTE`, `tauSE`: the potential outcomes of model (2) and the two estimands.

## Main results

* `rho_eq_sum_R` (§2.2, `ρ_i = ∑_k R_ik T^E_k`), `R_eq_matrix` (`R = diag(D)⁻¹ A C`).
* `rho_eq_decomp`, `rho_eq_treat_of_lossRate_eq_zero` (§2.3).
* `sq_lossRate_le_qOut_mul` (the Cauchy–Schwarz bound after Assumption 4), `qOut_le_sq_lossRate`,
  `bN_le_mean_sq_add_var`, `bN_le_rbar_mul` (the bound after Theorem 2).
* Complete randomization (`e = id`): `lossRate_id`, `qOut_id`, `bN_id`, `Kset_id`.
* `rbar_eq_bn`: the average loss rate is Viviano et al.'s cut share `Graph.bn`.
* `tauGTE_eq`, `tauSE_eq` (§2.1).

## References

* [liu2026egocluster] X. Liu, F. Hu, J. Zhang, Estimating Treatment and Spillover Effects with
  the Ego-Cluster Experimental Design, arXiv:2605.00534.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace LiuHuZhang

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable (G : Graph U) (e : U → C)

/-- The [neighbours of unit `i` in cluster `k`](goal), `𝒩_i ∩ E_k`, for [a graph](hyp:G) and
[a cluster map](hyp:e). -/
def nbrIn (i : U) (k : C) : Finset U := (G.N i).filter (fun j => e j = k)

/-- The [interference matrix](goal) `R_ik = |𝒩_i ∩ E_k| / D_i`: the share of unit `i`'s
neighbours that lie in cluster `k`, for [a graph](hyp:G) and [a cluster map](hyp:e). -/
noncomputable def R (i : U) (k : C) : ℝ := ((nbrIn G e i k).card : ℝ) / G.degC i

/-- The [loss rate](goal) `r_i = 1 − R_{i e(i)}`: the share of unit `i`'s neighbours outside its
own cluster. -/
noncomputable def lossRate (i : U) : ℝ := 1 - R G e i (e i)

/-- The [average loss rate](goal) `r̄_n`. -/
noncomputable def rbar : ℝ := (1 / (Fintype.card U : ℝ)) * ∑ i, lossRate G e i

/-- The [sum of squared interference shares outside the own cluster](goal),
`∑_{k ≠ e(i)} R_ik²`. -/
noncomputable def qOut (i : U) : ℝ := ∑ k ∈ univ.erase (e i), R G e i k ^ 2

/-- The paper's [`b_n`](goal) (Theorem 2):
`b_n = n⁻¹ ∑ᵢ ∑_{k ≠ e(i)} R_ik² + n⁻¹ ∑ᵢ (rᵢ − r̄_n)²`. -/
noncomputable def bN : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, qOut G e i +
    (1 / (Fintype.card U : ℝ)) * ∑ i, (lossRate G e i - rbar G e) ^ 2

/-- The [fraction of treated neighbours](goal) `ρ_i = ∑_j A_ij T_{e(j)} / D_i` under [an ego
assignment `z`](hyp:z), with every unit taking its cluster's treatment. -/
noncomputable def rho (z : C → Bool) (i : U) : ℝ :=
  (∑ j ∈ G.N i, treatInd (e j) z) / G.degC i

/-- The [clusters `𝒦_i` that meet the closed neighbourhood `𝒩(i;1)`](goal): the egos whose
treatment `(T_i, ρ_i)` depends on. -/
def Kset (i : U) : Finset C := (G.cnbhd i).image e

variable {G e}

lemma degC_eq_card {i : U} (hi : (G.N i).Nonempty) : G.degC i = (G.N i).card := by
  have : (1 : ℝ) ≤ (G.N i).card := by exact_mod_cast hi.card_pos
  simp [Graph.degC, this]

lemma R_nonneg (i : U) (k : C) : 0 ≤ R G e i k :=
  div_nonneg (Nat.cast_nonneg _) (G.degC_pos i).le

/-- The rows of `R` sum to one for a unit with a neighbour. -/
lemma sum_R_eq_one {i : U} (hi : (G.N i).Nonempty) : ∑ k, R G e i k = 1 := by
  have hcard : ∑ k, ((nbrIn G e i k).card : ℝ) = (G.N i).card := by
    have := (Finset.card_eq_sum_card_fiberwise (s := G.N i) (t := univ) (f := e)
      (fun _ _ => Finset.mem_univ _))
    exact_mod_cast this.symm
  simp only [R, ← Finset.sum_div, hcard, degC_eq_card hi]
  exact div_self (by exact_mod_cast hi.card_pos.ne')

/-- §2.2: `R = diag(D)⁻¹ A C`, with `A` the adjacency matrix and `C` the membership matrix. -/
theorem R_eq_matrix (i : U) (k : C) :
    R G e i k = (1 / G.degC i) *
      ∑ j, (if j ∈ G.N i then (1 : ℝ) else 0) * (if e j = k then (1 : ℝ) else 0) := by
  have : ∑ j, (if j ∈ G.N i then (1 : ℝ) else 0) * (if e j = k then (1 : ℝ) else 0) =
      ((nbrIn G e i k).card : ℝ) := by
    rw [nbrIn, Finset.natCast_card_filter]
    simp only [boole_mul]
    rw [← Finset.sum_filter]
    simp
  rw [this, R]; ring

/-- §2.2: `ρ_i = ∑_k R_ik T^E_k`. -/
theorem rho_eq_sum_R (z : C → Bool) (i : U) :
    rho G e z i = ∑ k, R G e i k * treatInd k z := by
  have h : ∑ j ∈ G.N i, treatInd (e j) z = ∑ k, ((nbrIn G e i k).card : ℝ) * treatInd k z := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := G.N i) (t := univ) (g := e)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [nbrIn, Finset.sum_congr rfl (g := fun _ => treatInd k z)
      (fun j hj => by rw [(Finset.mem_filter.1 hj).2]), Finset.sum_const, nsmul_eq_mul]
  rw [rho, h, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [R]; ring

/-- The own-cluster share is `1 − r_i`. -/
lemma R_self_eq (i : U) : R G e i (e i) = 1 - lossRate G e i := by
  simp [lossRate]

/-- §2.3: `ρ_i = (1 − r_i) T^E_{e(i)} + ∑_{k ≠ e(i)} R_ik T^E_k`. -/
theorem rho_eq_decomp (z : C → Bool) (i : U) :
    rho G e z i = (1 - lossRate G e i) * treatInd (e i) z +
      ∑ k ∈ univ.erase (e i), R G e i k * treatInd k z := by
  rw [rho_eq_sum_R, ← Finset.add_sum_erase _ _ (Finset.mem_univ (e i)), R_self_eq]

/-- For a unit with a neighbour, the loss rate is the out-of-cluster share
`r_i = ∑_{k ≠ e(i)} R_ik`. -/
lemma lossRate_eq_sum {i : U} (hi : (G.N i).Nonempty) :
    lossRate G e i = ∑ k ∈ univ.erase (e i), R G e i k := by
  have h := sum_R_eq_one (e := e) hi
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e i))] at h
  rw [lossRate]; linarith

lemma lossRate_nonneg {i : U} (hi : (G.N i).Nonempty) : 0 ≤ lossRate G e i := by
  rw [lossRate_eq_sum hi]; exact Finset.sum_nonneg fun k _ => R_nonneg i k

lemma lossRate_le_one (i : U) : lossRate G e i ≤ 1 := by
  have := R_nonneg (G := G) (e := e) i (e i); rw [lossRate]; linarith

/-- §2.3: a unit with loss rate zero sees only its own cluster: `ρ_i = T_i`. -/
theorem rho_eq_treat_of_lossRate_eq_zero {i : U} (hi : (G.N i).Nonempty)
    (h0 : lossRate G e i = 0) (z : C → Bool) : rho G e z i = treatInd (e i) z := by
  have hz : ∀ k ∈ univ.erase (e i), R G e i k = 0 := by
    rw [lossRate_eq_sum hi] at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => R_nonneg i k).1 h0
  rw [rho_eq_decomp, h0, Finset.sum_eq_zero fun k hk => by rw [hz k hk, zero_mul]]
  ring

/-- §2.3: if every loss rate is zero then `ρ_i = T_i` for every unit. -/
theorem rho_eq_treat_of_forall_lossRate_eq_zero (hN : ∀ i, (G.N i).Nonempty)
    (h0 : ∀ i, lossRate G e i = 0) (z : C → Bool) (i : U) :
    rho G e z i = treatInd (e i) z :=
  rho_eq_treat_of_lossRate_eq_zero (hN i) (h0 i) z

/-- `R_ik = 0` for a cluster `k` outside `𝒦_i`. -/
lemma R_eq_zero_of_not_mem_Kset {i : U} {k : C} (hk : k ∉ Kset G e i) : R G e i k = 0 := by
  have : nbrIn G e i k = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun j hj hjk => hk ?_
    exact Finset.mem_image.2 ⟨j, Finset.mem_insert_of_mem hj, hjk⟩
  simp [R, this]

lemma mem_Kset_self (i : U) : e i ∈ Kset G e i :=
  Finset.mem_image.2 ⟨i, G.mem_cnbhd_self i, rfl⟩

/-- The text after Assumption 4 (Cauchy–Schwarz): `r_i² ≤ (|𝒦_i| − 1) ∑_{k ≠ e(i)} R_ik²`,
the division-free form of `∑_{k ≠ e(i)} R_ik² ≥ r_i² / (|𝒦_i| − 1)`. -/
theorem sq_lossRate_le_qOut_mul {i : U} (hi : (G.N i).Nonempty) :
    lossRate G e i ^ 2 ≤ ((Kset G e i).card - 1 : ℝ) * qOut G e i := by
  set s := (Kset G e i).erase (e i)
  have hsum : lossRate G e i = ∑ k ∈ s, R G e i k := by
    rw [lossRate_eq_sum hi]
    refine (Finset.sum_subset (Finset.erase_subset_erase _ (Finset.subset_univ _)) ?_).symm
    intro k hk hks
    have hne : k ≠ e i := Finset.ne_of_mem_erase hk
    exact R_eq_zero_of_not_mem_Kset fun hK => hks (Finset.mem_erase.2 ⟨hne, hK⟩)
  have hcard : (s.card : ℝ) = (Kset G e i).card - 1 := by
    have := Finset.card_erase_add_one (mem_Kset_self (G := G) (e := e) i)
    rw [← this]; push_cast; ring
  have hq : ∑ k ∈ s, R G e i k ^ 2 ≤ qOut G e i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun k _ _ => sq_nonneg _
  have hs0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  calc lossRate G e i ^ 2 = (∑ k ∈ s, R G e i k) ^ 2 := by rw [hsum]
    _ ≤ s.card * ∑ k ∈ s, R G e i k ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ s.card * qOut G e i := mul_le_mul_of_nonneg_left hq hs0
    _ = _ := by rw [hcard]

/-- `∑_{k ≠ e(i)} R_ik² ≤ r_i²`, the step behind the upper bound after Assumption 4. -/
lemma qOut_le_sq_lossRate {i : U} (hi : (G.N i).Nonempty) :
    qOut G e i ≤ lossRate G e i ^ 2 := by
  rw [lossRate_eq_sum hi, qOut]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => R_nonneg i k

/-- `∑_k R_ik² = (1 − r_i)² + ∑_{k ≠ e(i)} R_ik²`. -/
lemma sum_sq_R_eq (i : U) :
    ∑ k, R G e i k ^ 2 = (1 - lossRate G e i) ^ 2 + qOut G e i := by
  rw [qOut, ← Finset.add_sum_erase _ _ (Finset.mem_univ (e i)), R_self_eq]

/-- The mean squared deviation as a mean square minus a squared mean. -/
lemma mean_sq_dev_eq [Nonempty U] (f : U → ℝ) :
    (1 / (Fintype.card U : ℝ)) * ∑ i, (f i - (1 / (Fintype.card U : ℝ)) * ∑ j, f j) ^ 2 =
      (1 / (Fintype.card U : ℝ)) * ∑ i, f i ^ 2 -
        ((1 / (Fintype.card U : ℝ)) * ∑ j, f j) ^ 2 := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

/-- The upper bound after Assumption 4 and in the text after Theorem 2:
`b_n ≤ n⁻¹ ∑ r_i² + n⁻¹ ∑ (r_i − r̄_n)²`. -/
theorem bN_le_mean_sq_add_var (hN : ∀ i, (G.N i).Nonempty) :
    bN G e ≤ (1 / (Fintype.card U : ℝ)) * ∑ i, lossRate G e i ^ 2 +
      (1 / (Fintype.card U : ℝ)) * ∑ i, (lossRate G e i - rbar G e) ^ 2 := by
  have h1 : 0 ≤ 1 / (Fintype.card U : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i (_ : i ∈ univ) => qOut_le_sq_lossRate (e := e) (hN i)) h1
  rw [bN]; linarith

/-- The text after Theorem 2: `b_n ≤ r̄_n (2 − r̄_n) ≤ 2 r̄_n`. -/
theorem bN_le_rbar_mul (hN : ∀ i, (G.N i).Nonempty) :
    bN G e ≤ rbar G e * (2 - rbar G e) ∧ rbar G e * (2 - rbar G e) ≤ 2 * rbar G e := by
  rcases isEmpty_or_nonempty U with hU | hU
  · simp [bN, rbar, Fintype.card_eq_zero]
  have hsq : ∀ i, lossRate G e i ^ 2 ≤ lossRate G e i := fun i => by
    have h0 := lossRate_nonneg (e := e) (hN i)
    have h1 := lossRate_le_one (G := G) (e := e) i
    nlinarith
  have h1 : 0 ≤ 1 / (Fintype.card U : ℝ) := by positivity
  have hm : (1 / (Fintype.card U : ℝ)) * ∑ i, lossRate G e i ^ 2 ≤ rbar G e :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsq i) h1
  have hv := mean_sq_dev_eq (fun i => lossRate G e i)
  have hb := bN_le_mean_sq_add_var (e := e) hN
  have hr0 : 0 ≤ rbar G e := mul_nonneg h1 (Finset.sum_nonneg fun i _ =>
    lossRate_nonneg (hN i))
  refine ⟨?_, by nlinarith⟩
  simp only [rbar] at hv hb hm ⊢
  nlinarith

/-- The average loss rate `r̄_n` is the cut share `Graph.bn` of Viviano et al. (when every unit
has a neighbour). -/
theorem rbar_eq_bn (hN : ∀ i, (G.N i).Nonempty) : rbar G e = G.bn e := by
  rw [rbar, Graph.bn]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsplit : ((G.N i).card : ℝ) = (nbrIn G e i (e i)).card + G.cut e i := by
    have := Finset.card_filter_add_card_filter_not (s := G.N i) (fun j => e j = e i)
    rw [Graph.cut]; exact_mod_cast this.symm
  have hpos : (0 : ℝ) < (G.N i).card := by exact_mod_cast (hN i).card_pos
  rw [lossRate, R, degC_eq_card (hN i)]
  field_simp
  linarith

/-! ### Complete randomization: every unit its own cluster -/

/-- Under complete randomization (`e = id`), every loss rate is one. -/
theorem lossRate_id (i : U) : lossRate G id i = 1 := by
  have : nbrIn G id i i = ∅ :=
    Finset.filter_eq_empty_iff.2 fun j hj hji => G.irrefl i (by simpa [← hji] using hj)
  simp [lossRate, R, this]

/-- Under complete randomization, `R_ik = 1/D_i` for `k ∈ 𝒩_i` and `0` otherwise. -/
theorem R_id (i k : U) : R G id i k = if k ∈ G.N i then 1 / G.degC i else 0 := by
  have : nbrIn G id i k = if k ∈ G.N i then {k} else ∅ := by
    ext j; by_cases hk : k ∈ G.N i <;> simp [nbrIn, hk] <;> aesop
  by_cases hk : k ∈ G.N i <;> simp [R, this, hk]

/-- Under complete randomization, `∑_{k ≠ i} R_ik² = 1/D_i`. -/
theorem qOut_id {i : U} (hi : (G.N i).Nonempty) : qOut G id i = 1 / G.degC i := by
  rw [qOut]
  simp only [R_id, id]
  rw [Finset.sum_congr rfl fun k _ => by rw [ite_pow, zero_pow two_ne_zero],
    ← Finset.sum_filter]
  have : (univ.erase i).filter (fun k => k ∈ G.N i) = G.N i := by
    ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.2, fun h => ⟨fun hk => G.irrefl i (hk ▸ h), h⟩⟩
  rw [this, Finset.sum_const, nsmul_eq_mul, degC_eq_card hi]
  have : (0 : ℝ) < (G.N i).card := by exact_mod_cast hi.card_pos
  field_simp

/-- Under complete randomization the two terms of Assumption 4 are `n⁻¹ ∑ 1/D_i` and `0`, so
`b_n = n⁻¹ ∑ 1/D_i`. -/
theorem bN_id (hN : ∀ i, (G.N i).Nonempty) :
    (1 / (Fintype.card U : ℝ)) * ∑ i, (lossRate G id i - rbar G id) ^ 2 = 0 ∧
      bN G id = (1 / (Fintype.card U : ℝ)) * ∑ i, 1 / G.degC i := by
  rcases isEmpty_or_nonempty U with hU | hU
  · simp [bN, Fintype.card_eq_zero]
  have hr : rbar G (id : U → U) = 1 := by
    have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [rbar, lossRate_id, hn]
  have hv : (1 / (Fintype.card U : ℝ)) * ∑ i, (lossRate G id i - rbar G id) ^ 2 = 0 := by
    simp [hr, lossRate_id]
  refine ⟨hv, ?_⟩
  rw [bN, hv, add_zero]
  simp [qOut_id (hN _)]

/-- Under complete randomization, `𝒦_i = 𝒩(i;1)`. -/
theorem Kset_id (i : U) : Kset G id i = G.cnbhd i := by
  simp [Kset]

/-! ### Dependence of `(T_i, ρ_i)` on the ego assignment -/

/-- `ρ_i` depends on the ego assignment only through the egos in `𝒦_i`. -/
theorem rho_congr {i : U} {z z' : C → Bool} (h : ∀ k ∈ Kset G e i, z k = z' k) :
    rho G e z i = rho G e z' i := by
  rw [rho, rho]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [treatInd, treatInd,
    h (e j) (Finset.mem_image.2 ⟨j, Finset.mem_insert_of_mem hj, rfl⟩)]

/-- `T_i` depends on the ego assignment only through the egos in `𝒦_i`. -/
theorem treat_congr {i : U} {z z' : C → Bool} (h : ∀ k ∈ Kset G e i, z k = z' k) :
    treatInd (e i) z = treatInd (e i) z' := by
  rw [treatInd, treatInd, h (e i) (mem_Kset_self i)]

/-! ### §2.1: estimands under the linear-in-means model -/

/-- The potential outcome `Y_i(t, ρ) = α + β t + γ ρ + ε_i` of model (2), for [coefficients
`α, β, γ`](hyp:α,β,γ) and [errors `ε`](hyp:ε). -/
def po (α β γ : ℝ) (ε : U → ℝ) (i : U) (t ρ : ℝ) : ℝ := α + β * t + γ * ρ + ε i

/-- The [global treatment effect](goal) `τ_GTE = n⁻¹ ∑ (Y_i(1,1) − Y_i(0,0))`. -/
noncomputable def tauGTE (α β γ : ℝ) (ε : U → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (po α β γ ε i 1 1 - po α β γ ε i 0 0)

/-- The [spillover effect](goal) `τ_SE = n⁻¹ ∑ (Y_i(t,1) − Y_i(t,0))` at [own treatment
`t`](hyp:t). -/
noncomputable def tauSE (α β γ : ℝ) (ε : U → ℝ) (t : ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (po α β γ ε i t 1 - po α β γ ε i t 0)

/-- §2.1: `τ_GTE = β + γ = τ`. The errors cancel unit by unit, so this holds for every draw of
the errors and hence in expectation. -/
theorem tauGTE_eq [Nonempty U] (α β γ : ℝ) (ε : U → ℝ) : tauGTE α β γ ε = β + γ := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [tauGTE, Finset.sum_congr rfl (fun i _ => show po α β γ ε i 1 1 - po α β γ ε i 0 0 =
    β + γ by simp only [po]; ring), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- §2.1: `τ_SE = γ` for either own treatment `t`. -/
theorem tauSE_eq [Nonempty U] (α β γ : ℝ) (ε : U → ℝ) (t : ℝ) : tauSE α β γ ε t = γ := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [tauSE, po, hn]

end LiuHuZhang
end ExperimentLib
