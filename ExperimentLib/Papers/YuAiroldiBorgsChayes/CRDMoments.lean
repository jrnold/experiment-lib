/-
Yu, Airoldi, Borgs & Chayes (arXiv:2205.12803v2), appendix "Variance for General Linear
Estimators", subsection "Completely Randomized Design": the moments of the treatment vector
under complete randomization.

* `crdMom n k m`, the falling-factorial ratio `k(k − 1)⋯(k − m + 1) / (n(n − 1)⋯(n − m + 1))`,
  and its closed forms `crdMom_one` … `crdMom_four` are in
  `Statistics/DesignBased/CompleteRandomizationMoments` (namespace
  `ExperimentLib.Statistics.DesignBased`).
* `E_crd_prod`: for any set `A` of `m` units, `E[∏_{a ∈ A} z_a] = crdMom n k m` under `crd k`
  (Foundations `E_crdOn_prod`, from PaperLib's uniform-subset moments).
* `E_crd_one`, `E_crd_two`, `E_crd_three`, `E_crd_four`: the moments of distinct units.
* `E_crd_mm`, `E_crd_m3`, `E_crd_m4`: the second, third and fourth moments for arbitrary index
  tuples (with `j ≠ k` and `i ≠ j, k ≠ l` where the paper sums over pairs), written with
  Kronecker deltas. These are the forms the variance computation sums.
* `Cov_crd_self`, `Cov_crd_one_one`, `Cov_crd_one_two_mem`, `Cov_crd_one_two_not_mem`,
  `Cov_crd_two_two_same`, `Cov_crd_two_two_share`, `Cov_crd_two_two_disjoint`: the covariances
  printed in the paper.
  With `p = k/n`, `q = (k − 1)/(n − 1)`, `r = (k − 2)/(n − 2)`, `s = (k − 3)/(n − 3)` they read
  `Cov(z_i, z_j) = p(1 − p)` or `−p(1 − p)/(n − 1)`; `Cov(z_i, z_j z_k) = pq(1 − p)` (`i ∈ {j,k}`)
  or `−2p(1 − p)q/(n − 2)`; `Cov(z_i z_j, z_k z_l) = pq(1 − pq)`, `pq(r − pq)` or
  `pq(rs − pq)` for pairs that coincide, share one unit or are disjoint. They agree with the
  paper's table (`q = (np − 1)/(n − 1)` there).

The theorems hold for every `k ≤ n`. Where a closed form divides by `n − 1` or `n − 2`, the
distinct units in the hypotheses make that denominator nonzero.
-/
module

public import ExperimentLib.Papers.YuAiroldiBorgsChayes.Designs
public import ExperimentLib.Statistics.DesignBased.CompleteRandomizationMoments
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (crdMom crdMom_one crdMom_two crdMom_three crdMom_four)

set_option linter.unusedSectionVars false

namespace YuAiroldiBorgsChayes

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Moments of complete randomization -/

/-- **Product moments of complete randomization.** Under [`crd k`](hyp:k,hk), [the product of
the treatment indicators of any set `A` of units](hyp:A) [has expectation
`crdMom n k |A|`](goal). -/
theorem E_crd_prod (k : ℕ) (hk : k ≤ Fintype.card U) (A : Finset U) :
    (crd k hk).E (fun z => ∏ a ∈ A, zr z a) = crdMom (Fintype.card U) k A.card :=
  ExperimentLib.Statistics.DesignBased.E_crdOn_prod k hk A

section Distinct

variable (k : ℕ) (hk : k ≤ Fintype.card U)

/-- [`E[z_i] = crdMom n k 1`](goal). -/
lemma E_crd_one (i : U) :
    (crd k hk).E (fun z => zr z i) = crdMom (Fintype.card U) k 1 := by
  have h := E_crd_prod k hk {i}
  rw [card_singleton] at h
  rw [← h]
  exact FiniteDesign.E_congr _ fun z => by rw [prod_singleton]

/-- For [distinct units](hyp:hij), [`E[z_i z_j] = crdMom n k 2`](goal). -/
lemma E_crd_two {i j : U} (hij : i ≠ j) :
    (crd k hk).E (fun z => zr z i * zr z j) = crdMom (Fintype.card U) k 2 := by
  have h := E_crd_prod k hk {i, j}
  rw [card_pair hij] at h
  rw [← h]
  exact FiniteDesign.E_congr _ fun z => by rw [prod_pair hij]

/-- For [three distinct units](hyp:hij,hil,hjl), [`E[z_i z_j z_l] = crdMom n k 3`](goal). -/
lemma E_crd_three {i j l : U} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (crd k hk).E (fun z => zr z i * zr z j * zr z l) = crdMom (Fintype.card U) k 3 := by
  have h := E_crd_prod k hk {i, j, l}
  have hc : ({i, j, l} : Finset U).card = 3 := by
    rw [card_insert_of_notMem (by simp [hij, hil]), card_pair hjl]
  rw [hc] at h
  rw [← h]
  refine FiniteDesign.E_congr _ fun z => ?_
  rw [prod_insert (by simp [hij, hil]), prod_pair hjl, mul_assoc]

/-- For [four distinct units](hyp:hij,hik,hil,hjk,hjl,hkl), [`E[z_i z_j z_k z_l] = crdMom n k
4`](goal). -/
lemma E_crd_four {i j k' l : U} (hij : i ≠ j) (hik : i ≠ k') (hil : i ≠ l) (hjk : j ≠ k')
    (hjl : j ≠ l) (hkl : k' ≠ l) :
    (crd k hk).E (fun z => zr z i * zr z j * zr z k' * zr z l) =
      crdMom (Fintype.card U) k 4 := by
  have h := E_crd_prod k hk {i, j, k', l}
  have hc : ({i, j, k', l} : Finset U).card = 4 := by
    rw [card_insert_of_notMem (by simp [hij, hik, hil]),
      card_insert_of_notMem (by simp [hjk, hjl]), card_pair hkl]
  rw [hc] at h
  rw [← h]
  refine FiniteDesign.E_congr _ fun z => ?_
  rw [prod_insert (by simp [hij, hik, hil]), prod_insert (by simp [hjk, hjl]), prod_pair hkl]
  ring

end Distinct

section Delta

variable (k : ℕ) (hk : k ≤ Fintype.card U)

/-- Kronecker delta as a real number. -/
def kd (i j : U) : ℝ := if i = j then 1 else 0

/-- **Second moments.** [`E[z_i z_j] = μ₂ + (μ₁ − μ₂) δ_{ij}`](goal) with `μ_m = crdMom n k m`,
for [any two units](hyp:i,j). -/
lemma E_crd_mm (i j : U) :
    (crd k hk).E (fun z => zr z i * zr z j) =
      crdMom (Fintype.card U) k 2 +
        (crdMom (Fintype.card U) k 1 - crdMom (Fintype.card U) k 2) * kd i j := by
  by_cases h : i = j
  · subst h
    rw [FiniteDesign.E_congr _ fun z => zr_sq z i, E_crd_one]
    simp [kd]
  · rw [E_crd_two k hk h]; simp [kd, h]

/-- **Third moments.** For [`j ≠ l`](hyp:hjl), [`E[z_i z_j z_l] = μ₃ + (μ₂ − μ₃)(δ_{ij} +
δ_{il})`](goal). -/
lemma E_crd_m3 (i j l : U) (hjl : j ≠ l) :
    (crd k hk).E (fun z => zr z i * zr z j * zr z l) =
      crdMom (Fintype.card U) k 3 +
        (crdMom (Fintype.card U) k 2 - crdMom (Fintype.card U) k 3) * (kd i j + kd i l) := by
  by_cases hij : i = j
  · subst hij
    rw [FiniteDesign.E_congr _ fun z => (by
      have h := zr_sq z i
      linear_combination zr z l * h : zr z i * zr z i * zr z l = zr z i * zr z l),
      E_crd_two k hk hjl]
    simp [kd, hjl]
  · by_cases hil : i = l
    · subst hil
      rw [FiniteDesign.E_congr _ fun z => (by
        have h := zr_sq z i
        linear_combination zr z j * h : zr z i * zr z j * zr z i = zr z i * zr z j),
        E_crd_two k hk hij]
      simp [kd, hij]
    · rw [E_crd_three k hk hij hil hjl]
      simp [kd, hij, hil]

/-- **Fourth moments.** For [`i ≠ j` and `k ≠ l`](hyp:hij,hkl), [`E[z_i z_j z_k z_l] = μ₄ +
(μ₃ − μ₄)(δ_{ki} + δ_{kj} + δ_{li} + δ_{lj}) + (μ₂ − 2μ₃ + μ₄)(δ_{ki} δ_{lj} + δ_{kj}
δ_{li})`](goal): the pairs `{i,j}` and `{k,l}` coincide, share one unit, or are disjoint. -/
lemma E_crd_m4 (i j k' l : U) (hij : i ≠ j) (hkl : k' ≠ l) :
    (crd k hk).E (fun z => zr z i * zr z j * zr z k' * zr z l) =
      crdMom (Fintype.card U) k 4 +
        (crdMom (Fintype.card U) k 3 - crdMom (Fintype.card U) k 4) *
          (kd k' i + kd k' j + kd l i + kd l j) +
        (crdMom (Fintype.card U) k 2 - 2 * crdMom (Fintype.card U) k 3 +
          crdMom (Fintype.card U) k 4) * (kd k' i * kd l j + kd k' j * kd l i) := by
  have hji : j ≠ i := fun h => hij h.symm
  by_cases hki : k' = i
  · subst hki
    have hlk : l ≠ k' := fun h => hkl h.symm
    by_cases hlj : l = j
    · subst hlj
      rw [FiniteDesign.E_congr _ fun z => (by
        have h1 := zr_sq z k'
        have h2 := zr_sq z l
        linear_combination (zr z l * zr z l) * h1 + zr z k' * h2 :
          zr z k' * zr z l * zr z k' * zr z l = zr z k' * zr z l),
        E_crd_two k hk hij]
      simp [kd, hij, hji]; ring
    · rw [FiniteDesign.E_congr _ fun z => (by
        have h := zr_sq z k'
        linear_combination (zr z j * zr z l) * h :
          zr z k' * zr z j * zr z k' * zr z l = zr z k' * zr z j * zr z l),
        E_crd_three k hk hij hkl (fun h => hlj h.symm)]
      simp [kd, hij, hlk, hlj]
  · by_cases hkj : k' = j
    · subst hkj
      have hlk : l ≠ k' := fun h => hkl h.symm
      by_cases hli : l = i
      · subst hli
        rw [FiniteDesign.E_congr _ fun z => (by
          have h1 := zr_sq z k'
          have h2 := zr_sq z l
          linear_combination (zr z l * zr z l) * h1 + zr z k' * h2 :
            zr z l * zr z k' * zr z k' * zr z l = zr z l * zr z k'),
          E_crd_two k hk hij]
        simp [kd, hij, hji]; ring
      · rw [FiniteDesign.E_congr _ fun z => (by
          have h := zr_sq z k'
          linear_combination (zr z i * zr z l) * h :
            zr z i * zr z k' * zr z k' * zr z l = zr z i * zr z k' * zr z l),
          E_crd_three k hk hij (fun h => hli h.symm) hkl]
        simp [kd, hji, hlk, hli]
    · by_cases hli : l = i
      · subst hli
        rw [FiniteDesign.E_congr _ fun z => (by
          have h := zr_sq z l
          linear_combination (zr z j * zr z k') * h :
            zr z l * zr z j * zr z k' * zr z l = zr z l * zr z j * zr z k'),
          E_crd_three k hk hij (fun h => hki h.symm) (fun h => hkj h.symm)]
        simp [kd, hij, hki, hkj]
      · by_cases hlj : l = j
        · subst hlj
          rw [FiniteDesign.E_congr _ fun z => (by
            have h := zr_sq z l
            linear_combination (zr z i * zr z k') * h :
              zr z i * zr z l * zr z k' * zr z l = zr z i * zr z l * zr z k'),
            E_crd_three k hk hij (fun h => hki h.symm) (fun h => hkj h.symm)]
          simp [kd, hji, hki, hkj]
        · rw [E_crd_four k hk hij (fun h => hki h.symm) (fun h => hli h.symm)
            (fun h => hkj h.symm) (fun h => hlj h.symm) hkl]
          simp [kd, hki, hkj, hli, hlj]

end Delta

/-! ### The covariances printed in the paper -/

section Cov

variable (k : ℕ) (hk : k ≤ Fintype.card U)

/-- [`Cov(z_i, z_i) = p(1 − p)`](goal) under [`crd k`](hyp:k,hk), `p = k/n`, for [a
unit](hyp:i). -/
lemma Cov_crd_self (i : U) :
    (crd k hk).Cov (fun z => zr z i) (fun z => zr z i) =
      ((k : ℝ) / Fintype.card U) * (1 - (k : ℝ) / Fintype.card U) := by
  rw [FiniteDesign.Cov_eq, E_crd_mm, E_crd_one]
  simp [kd, crdMom_one]; ring

/-- [`Cov(z_i, z_j) = −p(1 − p)/(n − 1)`](goal) for [distinct units](hyp:hij). -/
lemma Cov_crd_one_one {i j : U} (hij : i ≠ j) :
    (crd k hk).Cov (fun z => zr z i) (fun z => zr z j) =
      -(((k : ℝ) / Fintype.card U) * (1 - (k : ℝ) / Fintype.card U)) /
        ((Fintype.card U : ℝ) - 1) := by
  have hn : 2 ≤ Fintype.card U := by
    have := Finset.card_le_univ ({i, j} : Finset U)
    rw [card_pair hij] at this; exact this
  have h0 : (Fintype.card U : ℝ) ≠ 0 := by positivity
  have h1 : (Fintype.card U : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hn
    linarith
  rw [FiniteDesign.Cov_eq, E_crd_two k hk hij, E_crd_one, E_crd_one, crdMom_one, crdMom_two]
  field_simp
  ring

/-- [`Cov(z_i, z_j z_l) = pq(1 − p)`](goal), `p = k/n`, `q = (k − 1)/(n − 1)`, when [`i` is one
of the two distinct units `j`, `l`](hyp:hjl,hi). -/
lemma Cov_crd_one_two_mem {i j l : U} (hjl : j ≠ l) (hi : i = j ∨ i = l) :
    (crd k hk).Cov (fun z => zr z i) (fun z => zr z j * zr z l) =
      ((k : ℝ) / Fintype.card U) * (((k : ℝ) - 1) / ((Fintype.card U : ℝ) - 1)) *
        (1 - (k : ℝ) / Fintype.card U) := by
  rw [FiniteDesign.Cov_eq, E_crd_one, E_crd_two k hk hjl]
  have h3 := E_crd_m3 k hk i j l hjl
  rw [FiniteDesign.E_congr _ fun z => (mul_assoc (zr z i) (zr z j) (zr z l)).symm, h3,
    crdMom_one, crdMom_two]
  rcases hi with rfl | rfl
  · simp [kd, hjl]; ring
  · simp [kd, hjl.symm]; ring

/-- [`Cov(z_i, z_j z_l) = −2p(1 − p)q/(n − 2)`](goal) for [three distinct
units](hyp:hij,hil,hjl). -/
lemma Cov_crd_one_two_not_mem {i j l : U} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (crd k hk).Cov (fun z => zr z i) (fun z => zr z j * zr z l) =
      -2 * ((k : ℝ) / Fintype.card U) * (1 - (k : ℝ) / Fintype.card U) *
        (((k : ℝ) - 1) / ((Fintype.card U : ℝ) - 1)) / ((Fintype.card U : ℝ) - 2) := by
  have hn : 3 ≤ Fintype.card U := by
    have := Finset.card_le_univ ({i, j, l} : Finset U)
    rwa [card_insert_of_notMem (by simp [hij, hil]), card_pair hjl] at this
  have hn' : (3 : ℝ) ≤ Fintype.card U := by exact_mod_cast hn
  have h0 : (Fintype.card U : ℝ) ≠ 0 := by intro h; linarith
  have h2 : (Fintype.card U : ℝ) - 2 ≠ 0 := by intro h; linarith
  rw [FiniteDesign.Cov_eq, E_crd_one, E_crd_two k hk hjl,
    FiniteDesign.E_congr _ fun z => (mul_assoc (zr z i) (zr z j) (zr z l)).symm,
    E_crd_three k hk hij hil hjl, crdMom_one, crdMom_two, crdMom_three]
  field_simp
  ring

/-- [`Cov(z_i z_j, z_i z_j) = pq(1 − pq)`](goal) for [distinct units](hyp:hij). -/
lemma Cov_crd_two_two_same {i j : U} (hij : i ≠ j) :
    (crd k hk).Cov (fun z => zr z i * zr z j) (fun z => zr z i * zr z j) =
      ((k : ℝ) / Fintype.card U) * (((k : ℝ) - 1) / ((Fintype.card U : ℝ) - 1)) *
        (1 - ((k : ℝ) / Fintype.card U) * (((k : ℝ) - 1) / ((Fintype.card U : ℝ) - 1))) := by
  rw [FiniteDesign.Cov_eq, E_crd_two k hk hij,
    FiniteDesign.E_congr _ fun z => (mul_assoc (zr z i * zr z j) (zr z i) (zr z j)).symm,
    E_crd_m4 k hk i j i j hij hij, crdMom_two]
  simp [kd, hij, Ne.symm hij]; ring

/-- [`Cov(z_i z_j, z_i z_l) = pq(r − pq)`](goal), `r = (k − 2)/(n − 2)`, for [three distinct
units](hyp:hij,hil,hjl): two pairs that share exactly one unit. -/
lemma Cov_crd_two_two_share {i j l : U} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (crd k hk).Cov (fun z => zr z i * zr z j) (fun z => zr z i * zr z l) =
      ((k : ℝ) / Fintype.card U) * (((k : ℝ) - 1) / ((Fintype.card U : ℝ) - 1)) *
        (((k : ℝ) - 2) / ((Fintype.card U : ℝ) - 2) -
          ((k : ℝ) / Fintype.card U) * (((k : ℝ) - 1) / ((Fintype.card U : ℝ) - 1))) := by
  rw [FiniteDesign.Cov_eq, E_crd_two k hk hij, E_crd_two k hk hil,
    FiniteDesign.E_congr _ fun z => (mul_assoc (zr z i * zr z j) (zr z i) (zr z l)).symm,
    E_crd_m4 k hk i j i l hij hil, crdMom_two, crdMom_three]
  simp [kd, hij, Ne.symm hjl, Ne.symm hil]; ring

/-- [`Cov(z_i z_j, z_k z_l) = pq(rs − pq)`](goal), `s = (k − 3)/(n − 3)`, for [four distinct
units](hyp:hij,hik,hil,hjk,hjl,hkl): two disjoint pairs. -/
lemma Cov_crd_two_two_disjoint {i j k' l : U} (hij : i ≠ j) (hik : i ≠ k') (hil : i ≠ l)
    (hjk : j ≠ k') (hjl : j ≠ l) (hkl : k' ≠ l) :
    (crd k hk).Cov (fun z => zr z i * zr z j) (fun z => zr z k' * zr z l) =
      ((k : ℝ) / Fintype.card U) * (((k : ℝ) - 1) / ((Fintype.card U : ℝ) - 1)) *
        (((k : ℝ) - 2) / ((Fintype.card U : ℝ) - 2) * (((k : ℝ) - 3) / ((Fintype.card U : ℝ) - 3)) -
          ((k : ℝ) / Fintype.card U) * (((k : ℝ) - 1) / ((Fintype.card U : ℝ) - 1))) := by
  rw [FiniteDesign.Cov_eq, E_crd_two k hk hij, E_crd_two k hk hkl,
    FiniteDesign.E_congr _ fun z => (mul_assoc (zr z i * zr z j) (zr z k') (zr z l)).symm,
    E_crd_four k hk hij hik hil hjk hjl hkl, crdMom_two, crdMom_four]
  ring

end Cov

end YuAiroldiBorgsChayes

/-! ### Deprecated names

Moved to `Statistics/DesignBased/CompleteRandomizationMoments` (JRN-696). The aliases are
`protected`, so a bare `crdMom` inside `namespace YuAiroldiBorgsChayes` resolves to the canonical
name when that is opened. -/

namespace YuAiroldiBorgsChayes

@[deprecated (since := "2026-12-13")]
protected alias crdMom := ExperimentLib.Statistics.DesignBased.crdMom
@[deprecated (since := "2026-12-13")]
protected alias cast_descFactorial_real :=
  ExperimentLib.Statistics.DesignBased.cast_descFactorial_real
@[deprecated (since := "2026-12-13")]
protected alias crdMom_one := ExperimentLib.Statistics.DesignBased.crdMom_one
@[deprecated (since := "2026-12-13")]
protected alias crdMom_two := ExperimentLib.Statistics.DesignBased.crdMom_two
@[deprecated (since := "2026-12-13")]
protected alias crdMom_three := ExperimentLib.Statistics.DesignBased.crdMom_three
@[deprecated (since := "2026-12-13")]
protected alias crdMom_four := ExperimentLib.Statistics.DesignBased.crdMom_four

end YuAiroldiBorgsChayes
