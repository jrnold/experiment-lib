/-
Copyright (c) 2026 ExperimentLib contributors. All rights reserved.
-/
module

public import ExperimentLib.Papers.LiuHuZhang.Moments

/-!
# Alter reassignment: the update formulas of §4.2

Liu, Hu and Zhang (2026, arXiv:2605.00534), §4.2. Moving an alter `m` from cluster `k₁` to
cluster `k₂` changes the cluster map `e` to `Function.update e m k₂`. The paper gives closed
forms for the new interference matrix, loss rates, average loss rate and `b_n`; all of them hold
as printed.

## Main results

* `R_update`, `R_update_k1`, `R_update_k2`, `R_update_of_ne`: `R*_{hk₁} = R_{hk₁} − 1/D_h` and
  `R*_{hk₂} = R_{hk₂} + 1/D_h` for `h ∈ 𝒩_m`, every other entry unchanged.
* `lossRate_update_k1`, `lossRate_update_k2`, `lossRate_update_self`: the loss-rate updates.
* `rbar_update`: the display for `r̄*_n`.
* `bN_update`: the display for `b*_n`.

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
variable {G : Graph U} {e : U → C} {m : U} {k₁ k₂ : C}

/-- Changing one unit's cluster changes a filtered count only through that unit. -/
lemma card_filter_update (s : Finset U) (k : C) :
    ((s.filter fun j => Function.update e m k₂ j = k).card : ℝ) =
      (s.filter fun j => e j = k).card +
        (if m ∈ s then (if k₂ = k then (1 : ℝ) else 0) - (if e m = k then 1 else 0) else 0) := by
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter]
  have h : ∑ j ∈ s, ((if Function.update e m k₂ j = k then (1 : ℝ) else 0) -
      (if e j = k then 1 else 0)) =
      if m ∈ s then (if k₂ = k then (1 : ℝ) else 0) - (if e m = k then 1 else 0) else 0 := by
    by_cases hm : m ∈ s
    · rw [ite_eq_left hm, Finset.sum_eq_single_of_mem m hm]
      · simp
      · intro j _ hj; simp [Function.update_of_ne hj]
    · rw [ite_eq_right hm]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj : j ≠ m := fun h => hm (h ▸ hj)
      simp [Function.update_of_ne hj]
  rw [Finset.sum_sub_distrib] at h
  linarith

/-- §4.2: the interference matrix after moving `m` from `k₁ = e m` to `k₂`. Only rows
`h ∈ 𝒩_m` change, and only in columns `k₁` and `k₂`. -/
theorem R_update (he : e m = k₁) (h : U) (k : C) :
    R G (Function.update e m k₂) h k = R G e h k +
      (if m ∈ G.N h then
        ((if k₂ = k then (1 : ℝ) else 0) - (if k₁ = k then 1 else 0)) / G.degC h else 0) := by
  rw [R, R, nbrIn, nbrIn, card_filter_update, he]
  split_ifs <;> ring

/-- §4.2: `R*_{hk₁} = R_{hk₁} − 1/D_h` for `h ∈ 𝒩_m`. -/
theorem R_update_k1 (he : e m = k₁) (hk : k₁ ≠ k₂) {h : U} (hh : h ∈ G.N m) :
    R G (Function.update e m k₂) h k₁ = R G e h k₁ - 1 / G.degC h := by
  rw [R_update he, ite_eq_left ((G.symm _ _).1 hh), ite_eq_right hk.symm, ite_eq_left rfl]; ring

/-- §4.2: `R*_{hk₂} = R_{hk₂} + 1/D_h` for `h ∈ 𝒩_m`. -/
theorem R_update_k2 (he : e m = k₁) (hk : k₁ ≠ k₂) {h : U} (hh : h ∈ G.N m) :
    R G (Function.update e m k₂) h k₂ = R G e h k₂ + 1 / G.degC h := by
  rw [R_update he, ite_eq_left ((G.symm _ _).1 hh), ite_eq_left rfl, ite_eq_right hk]; ring

/-- §4.2: every other entry of `R` is unchanged. -/
theorem R_update_of_ne (he : e m = k₁) {h : U} {k : C} (hk : (h ∈ G.N m → k ≠ k₁ ∧ k ≠ k₂)) :
    R G (Function.update e m k₂) h k = R G e h k := by
  rw [R_update he]
  by_cases hh : m ∈ G.N h
  · obtain ⟨h1, h2⟩ := hk ((G.symm _ _).2 hh)
    rw [ite_eq_left hh, ite_eq_right (Ne.symm h2), ite_eq_right (Ne.symm h1)]; ring
  · rw [ite_eq_right hh, add_zero]

/-- The row of `m` itself is unchanged, since `m ∉ 𝒩_m`. -/
lemma R_update_self (he : e m = k₁) (k : C) :
    R G (Function.update e m k₂) m k = R G e m k := by
  rw [R_update he, ite_eq_right (G.irrefl m), add_zero]

/-- The loss rate of a unit `h ≠ m` after the move. -/
lemma lossRate_update_of_ne (he : e m = k₁) {h : U} (hhm : h ≠ m) :
    lossRate G (Function.update e m k₂) h = lossRate G e h -
      (if m ∈ G.N h then
        ((if k₂ = e h then (1 : ℝ) else 0) - (if k₁ = e h then 1 else 0)) / G.degC h else 0) := by
  rw [lossRate, lossRate, Function.update_of_ne hhm, R_update he]; ring

/-- §4.2: `r*_h = r_h + 1/D_h` for `h ∈ E_{k₁} ∩ 𝒩_m`. -/
theorem lossRate_update_k1 (he : e m = k₁) (hk : k₁ ≠ k₂) {h : U} (hh : h ∈ G.N m)
    (hk1 : e h = k₁) :
    lossRate G (Function.update e m k₂) h = lossRate G e h + 1 / G.degC h := by
  have hhm : h ≠ m := fun hm => G.irrefl m (hm ▸ hh)
  rw [lossRate_update_of_ne he hhm, ite_eq_left ((G.symm _ _).1 hh), hk1, ite_eq_right hk.symm,
    ite_eq_left rfl]
  ring

/-- §4.2: `r*_h = r_h − 1/D_h` for `h ∈ E_{k₂} ∩ 𝒩_m`. -/
theorem lossRate_update_k2 (he : e m = k₁) (hk : k₁ ≠ k₂) {h : U} (hh : h ∈ G.N m)
    (hk2 : e h = k₂) :
    lossRate G (Function.update e m k₂) h = lossRate G e h - 1 / G.degC h := by
  have hhm : h ≠ m := fun hm => G.irrefl m (hm ▸ hh)
  rw [lossRate_update_of_ne he hhm, ite_eq_left ((G.symm _ _).1 hh), hk2, ite_eq_left rfl,
    ite_eq_right hk]
  ring

/-- §4.2: `r*_m = r_m + |𝒩_m ∩ E_{k₁}|/D_m − |𝒩_m ∩ E_{k₂}|/D_m`. -/
theorem lossRate_update_self (he : e m = k₁) :
    lossRate G (Function.update e m k₂) m = lossRate G e m +
      (nbrIn G e m k₁).card / G.degC m - (nbrIn G e m k₂).card / G.degC m := by
  rw [lossRate, lossRate, Function.update_self, R_update_self he, he, R, R]; ring

/-- The change of every loss rate, in one formula. -/
lemma lossRate_update_sub (he : e m = k₁) (i : U) :
    lossRate G (Function.update e m k₂) i - lossRate G e i =
      (if i = m then R G e m k₁ - R G e m k₂ else 0) +
        (if m ∈ G.N i then
          ((if k₁ = e i then (1 : ℝ) else 0) - (if k₂ = e i then 1 else 0)) / G.degC i
          else 0) := by
  by_cases him : i = m
  · subst him
    rw [lossRate_update_self he, ite_eq_left rfl, ite_eq_right (G.irrefl i), R, R]; ring
  · rw [lossRate_update_of_ne he him, ite_eq_right him]
    split_ifs <;> ring

/-- Summing over units `i` with `m ∈ 𝒩_i` is summing over `𝒩_m`. -/
lemma sum_ite_mem_N (f : U → ℝ) :
    ∑ i, (if m ∈ G.N i then f i else 0) = ∑ h ∈ G.N m, f h := by
  rw [← Finset.sum_filter]
  congr 1
  ext i; simp [G.symm m i]

/-- §4.2: the average loss rate after the move,
`r̄*_n = r̄_n + n⁻¹ (∑_{h ∈ E_{k₁} ∩ 𝒩_m} 1/D_h − ∑_{h ∈ E_{k₂} ∩ 𝒩_m} 1/D_h +
(|𝒩_m ∩ E_{k₁}| − |𝒩_m ∩ E_{k₂}|)/D_m)`. -/
theorem rbar_update (he : e m = k₁) :
    rbar G (Function.update e m k₂) = rbar G e + (1 / (Fintype.card U : ℝ)) *
      (∑ h ∈ (G.N m).filter (fun h => e h = k₁), 1 / G.degC h -
        ∑ h ∈ (G.N m).filter (fun h => e h = k₂), 1 / G.degC h +
        ((nbrIn G e m k₁).card - (nbrIn G e m k₂).card) / G.degC m) := by
  have hsum : ∑ i, lossRate G (Function.update e m k₂) i = ∑ i, lossRate G e i +
      ((R G e m k₁ - R G e m k₂) +
        ∑ h ∈ G.N m, ((if k₁ = e h then (1 : ℝ) else 0) - (if k₂ = e h then 1 else 0)) /
          G.degC h) := by
    have := Finset.sum_congr rfl fun i (_ : i ∈ univ) => lossRate_update_sub (G := G) (k₂ := k₂)
      he i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' univ m,
      ite_eq_left (Finset.mem_univ _), sum_ite_mem_N] at this
    linarith
  have hsplit : ∑ h ∈ G.N m, ((if k₁ = e h then (1 : ℝ) else 0) - (if k₂ = e h then 1 else 0)) /
      G.degC h = ∑ h ∈ (G.N m).filter (fun h => e h = k₁), 1 / G.degC h -
        ∑ h ∈ (G.N m).filter (fun h => e h = k₂), 1 / G.degC h := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [eq_comm (a := k₁), eq_comm (a := k₂)]
    split_ifs <;> ring
  rw [rbar, rbar, hsum, hsplit, R, R]
  ring

/-- The change of `∑_k R_ik²` after the move. -/
lemma sum_sq_R_update (he : e m = k₁) (hk : k₁ ≠ k₂) (i : U) :
    ∑ k, R G (Function.update e m k₂) i k ^ 2 = ∑ k, R G e i k ^ 2 +
      (if m ∈ G.N i then 2 * (1 / G.degC i ^ 2 - (R G e i k₁ - R G e i k₂) / G.degC i)
        else 0) := by
  by_cases hmi : m ∈ G.N i
  · rw [ite_eq_left hmi]
    have hd := (Finset.sum_sub_distrib (s := univ)
      (f := fun k => R G (Function.update e m k₂) i k ^ 2)
      (g := fun k => R G e i k ^ 2)).symm
    have h2 : ∑ k, (R G (Function.update e m k₂) i k ^ 2 - R G e i k ^ 2) =
        (R G (Function.update e m k₂) i k₁ ^ 2 - R G e i k₁ ^ 2) +
          (R G (Function.update e m k₂) i k₂ ^ 2 - R G e i k₂ ^ 2) := by
      refine Fintype.sum_eq_add k₁ k₂ hk fun k ⟨h1, h2⟩ => ?_
      rw [R_update_of_ne he fun _ => ⟨h1, h2⟩]; ring
    rw [R_update_k1 he hk ((G.symm _ _).2 hmi), R_update_k2 he hk ((G.symm _ _).2 hmi)] at h2
    have : ∑ k, R G (Function.update e m k₂) i k ^ 2 - ∑ k, R G e i k ^ 2 =
        2 * (1 / G.degC i ^ 2 - (R G e i k₁ - R G e i k₂) / G.degC i) := by
      rw [hd, h2]; ring
    linarith
  · rw [ite_eq_right hmi, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [R_update_of_ne he fun hh => absurd ((G.symm _ _).1 hh) hmi]

/-- §4.2: `b*_n = b_n + (2/n) ∑_{h ∈ 𝒩_m} (1/D_h² − (R_{hk₁} − R_{hk₂})/D_h) + (1 − r̄_n)² −
(1 − r̄*_n)²`. -/
theorem bN_update (he : e m = k₁) (hk : k₁ ≠ k₂) :
    bN G (Function.update e m k₂) = bN G e + (2 / (Fintype.card U : ℝ)) *
      ∑ h ∈ G.N m, (1 / G.degC h ^ 2 - (R G e h k₁ - R G e h k₂) / G.degC h) +
      (1 - rbar G e) ^ 2 - (1 - rbar G (Function.update e m k₂)) ^ 2 := by
  have : Nonempty U := ⟨m⟩
  have h1 := avg_sum_sq_R (G := G) (e := Function.update e m k₂)
  have h0 := avg_sum_sq_R (G := G) (e := e)
  have hs : avg (fun i => ∑ k, R G (Function.update e m k₂) i k ^ 2) =
      avg (fun i => ∑ k, R G e i k ^ 2) + (2 / (Fintype.card U : ℝ)) *
        ∑ h ∈ G.N m, (1 / G.degC h ^ 2 - (R G e h k₁ - R G e h k₂) / G.degC h) := by
    simp only [avg, sum_sq_R_update he hk, Finset.sum_add_distrib]
    rw [← sum_ite_mem_N (G := G) (m := m), mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  linarith

end LiuHuZhang
end ExperimentLib
