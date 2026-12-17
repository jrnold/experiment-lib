/-
M21c: Erdős–Rényi graphs `G(N, p)` as a finite design, and expectations of the neighborhood
functionals that drive exposure-based HT variances.

Paper-independent. The possible edges are the unordered pairs of distinct units, `Edge U`; the
random graph is the product design `design (C := Edge U) p` of `Estimator.lean` (each edge present
independently with probability `p`), and `erGraph ω` is the `Graph` of a realized edge set.
`cnb ω i` is the closed neighborhood `{i} ∪ N(i)` (`= (erGraph ω).cnbhd i`, `cnb_eq_cnbhd`).

* `E_prod_one_add`: for pairwise disjoint edge blocks `B k`,
  `E ∏ₖ (1 + cₖ 1{B k ⊆ E}) = ∏ₖ (1 + cₖ p^|B k|)` (under any product Bernoulli design).
* `E_prod_cnb`: `E ∏ₖ α^{1{k ∈ N̄(i)}} = α (1 + (α − 1)p)^{N−1}`; so
  `E 2^{|N̄(i)|} = 2(1 + p)^{N−1}` (`E_two_pow_card_cnb`) and `E 2^{−|N̄(i)|} = (1 − p/2)^{N−1}/2`
  (`E_half_pow_card_cnb`).
* `E_prod_cnb_inter` (`i ≠ j`):
  `E ∏ₖ α^{1{k ∈ N̄(i) ∩ N̄(j)}} = (1 + (α² − 1)p)(1 + (α − 1)p²)^{N−2}`; so
  `E 2^{|N̄(i) ∩ N̄(j)|} = (1 + 3p)(1 + p²)^{N−2}` (`E_two_pow_card_inter`) and
  `Pr(N̄(i) ∩ N̄(j) = ∅) = (1 − p)(1 − p²)^{N−2}` (`Pr_disjoint_cnb`).
-/
module

public import ExperimentLib.Core.Exposure.ClusterIndicators
public import ExperimentLib.Core.Exposure.Exposure
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

/-! ### A product lemma for disjoint blocks -/

section Blocks

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- **Disjoint blocks factor.** Under the product Bernoulli design with [probability
`p`](hyp:p,hp0,hp1), for [blocks of coordinates](hyp:B) that are [pairwise disjoint on the index
set](hyp:hB) and [coefficients](hyp:c), [`E ∏_{k ∈ K} (1 + c_k T₁(B_k)) = ∏_{k ∈ K} (1 + c_k
p^{|B_k|})`](goal), where `T₁(B)` indicates that every coordinate of `B` is `true`. -/
theorem E_prod_one_add (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {κ : Type*} (K : Finset κ)
    (B : κ → Finset C) (c : κ → ℝ)
    (hB : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → Disjoint (B k) (B l)) :
    (design (C := C) p hp0 hp1).E (fun z => ∏ k ∈ K, (1 + c k * T1 (B k) z))
      = ∏ k ∈ K, (1 + c k * p ^ (B k).card) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | @insert k K hk ih =>
    have hB' : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → Disjoint (B k) (B l) := fun k₁ h₁ k₂ h₂ hne =>
      hB k₁ (mem_insert_of_mem h₁) k₂ (mem_insert_of_mem h₂) hne
    simp only [Finset.prod_insert hk]
    rw [E_mul_block p hp0 hp1 (B k) (fun z => 1 + c k * T1 (B k) z)
      (fun z => ∏ l ∈ K, (1 + c l * T1 (B l) z)) ?_ ?_, ih hB', FiniteDesign.E_add,
      FiniteDesign.E_const, FiniteDesign.E_const_mul, E_T1]
    · intro z z' h
      simp only [T1]
      rw [Finset.prod_congr rfl fun e he => by rw [h e he]]
    · intro z z' h
      refine Finset.prod_congr rfl fun l hl => ?_
      have hd := hB k (mem_insert_self k K) l (mem_insert_of_mem hl) (fun h => hk (h ▸ hl))
      simp only [T1]
      rw [Finset.prod_congr rfl fun e he => by
        rw [h e fun hek => Finset.disjoint_left.mp hd hek he]]

end Blocks

/-! ### Edges, the random graph and closed neighborhoods -/

section ER

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [possible edges](goal): unordered pairs of distinct units of [the population](hyp:U). -/
abbrev Edge (U : Type*) := {e : Sym2 U // ¬ e.IsDiag}

/-- The [edge `{i, j}`](goal) between [distinct units](hyp:i,j,h). -/
def edge (i j : U) (h : i ≠ j) : Edge U := ⟨s(i, j), by simpa using h⟩

omit [Fintype U] [DecidableEq U] in
lemma edge_comm (i j : U) (h : i ≠ j) : edge i j h = edge j i h.symm :=
  Subtype.ext Sym2.eq_swap

omit [Fintype U] [DecidableEq U] in
lemma edge_eq_edge_iff {i j k l : U} (h : i ≠ j) (h' : k ≠ l) :
    edge i j h = edge k l h' ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  unfold edge; rw [Subtype.mk.injEq, Sym2.eq_iff]

/-- [Units `i` and `j` are adjacent](goal) in [the realized edge set](hyp:ω). -/
def adj (ω : Edge U → Bool) (i j : U) : Prop := ∃ h : i ≠ j, ω (edge i j h) = true

instance (ω : Edge U → Bool) (i j : U) : Decidable (adj ω i j) := by unfold adj; infer_instance

omit [Fintype U] [DecidableEq U] in
lemma adj_comm (ω : Edge U → Bool) (i j : U) : adj ω i j ↔ adj ω j i :=
  ⟨fun ⟨h, e⟩ => ⟨h.symm, by rwa [edge_comm]⟩, fun ⟨h, e⟩ => ⟨h.symm, by rwa [edge_comm]⟩⟩

/-- The [graph](goal) of [a realized edge set](hyp:ω). -/
def erGraph (ω : Edge U → Bool) : Graph U where
  N i := univ.filter (adj ω i)
  symm i j := by simp only [mem_filter, mem_univ, true_and]; exact adj_comm ω i j
  irrefl i := by simp [adj]

/-- The [closed neighborhood](goal) `{i} ∪ N(i)` of [unit `i`](hyp:i) in [the realized
graph](hyp:ω). -/
def cnb (ω : Edge U → Bool) (i : U) : Finset U := univ.filter fun j => j = i ∨ adj ω i j

lemma cnb_eq_cnbhd (ω : Edge U → Bool) (i : U) : cnb ω i = (erGraph ω).cnbhd i := by
  ext j; simp [cnb, Graph.cnbhd, erGraph]

lemma mem_cnb_self (ω : Edge U → Bool) (i : U) : i ∈ cnb ω i := by simp [cnb]

/-- The [indicator that the edge `{i, j}` is present](goal) in [the realized graph](hyp:ω). -/
def adjInd (ω : Edge U → Bool) (i j : U) : ℝ := if adj ω i j then 1 else 0

/-- The [block of edges `{i, k}`](goal) (empty when `i = k`). -/
def pairBlock (i k : U) : Finset (Edge U) := if h : i = k then ∅ else {edge i k h}

omit [Fintype U] in
lemma T1_pairBlock (ω : Edge U → Bool) {i k : U} (h : i ≠ k) :
    T1 (pairBlock i k) ω = adjInd ω i k := by
  have hT : T1 (pairBlock i k) ω = if ω (edge i k h) = true then 1 else 0 := by
    unfold pairBlock T1; rw [dif_neg h, Finset.prod_singleton]
  rw [hT]; unfold adjInd
  by_cases hω : ω (edge i k h) = true
  · have ha : adj ω i k := ⟨h, hω⟩
    rw [if_pos hω, if_pos ha]
  · have ha : ¬ adj ω i k := fun ⟨_, h'⟩ => hω h'
    rw [if_neg hω, if_neg ha]

omit [Fintype U] in
lemma card_pairBlock {i k : U} (h : i ≠ k) : (pairBlock i k).card = 1 := by
  simp [pairBlock, h]

omit [Fintype U] in
lemma adjInd_mem (ω : Edge U → Bool) (i j : U) : adjInd ω i j = 0 ∨ adjInd ω i j = 1 := by
  unfold adjInd; split_ifs <;> simp

omit [Fintype U] in
lemma adjInd_comm (ω : Edge U → Bool) (i j : U) : adjInd ω i j = adjInd ω j i := by
  unfold adjInd; simp only [adj_comm ω i j]

/-- A product of per-unit factors over the closed neighborhood of `i`. -/
lemma prod_cnb (ω : Edge U → Bool) (i : U) (α : ℝ) :
    ∏ k, (if k ∈ cnb ω i then α else 1)
      = α * ∏ k ∈ univ.erase i, (1 + (α - 1) * T1 (pairBlock i k) ω) := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ i), if_pos (mem_cnb_self ω i)]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  have hik : i ≠ k := fun h => (Finset.mem_erase.mp hk).1 h.symm
  rw [T1_pairBlock ω hik]
  have : k ∈ cnb ω i ↔ adj ω i k := by
    simp [cnb, (Finset.mem_erase.mp hk).1]
  unfold adjInd
  by_cases h : adj ω i k
  · rw [if_pos (this.mpr h), if_pos h]; ring
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]; ring

lemma pairBlock_disjoint (i : U) :
    ∀ k ∈ univ.erase i, ∀ l ∈ univ.erase i, k ≠ l →
      Disjoint (pairBlock i k) (pairBlock i l) := by
  intro k hk l hl hkl
  have hik : i ≠ k := fun h => (Finset.mem_erase.mp hk).1 h.symm
  have hil : i ≠ l := fun h => (Finset.mem_erase.mp hl).1 h.symm
  simp only [pairBlock, dif_neg hik, dif_neg hil, Finset.disjoint_singleton]
  rw [Ne, edge_eq_edge_iff]
  rintro (⟨-, h⟩ | ⟨h, -⟩)
  · exact hkl h
  · exact hil h

/-- **Closed-neighborhood product.** Under `G(N, p)`, for [unit `i`](hyp:i) and [a base
`α`](hyp:α), [`E ∏ₖ α^{1{k ∈ N̄(i)}} = α (1 + (α − 1)p)^{N−1}`](goal). -/
theorem E_prod_cnb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : U) (α : ℝ) :
    (design (C := Edge U) p hp0 hp1).E (fun ω => ∏ k, (if k ∈ cnb ω i then α else 1))
      = α * (1 + (α - 1) * p) ^ (Fintype.card U - 1) := by
  simp only [prod_cnb]
  rw [FiniteDesign.E_const_mul, E_prod_one_add p hp0 hp1 _ _ _ (pairBlock_disjoint i)]
  congr 1
  rw [Finset.prod_congr rfl fun k hk => by
    rw [card_pairBlock fun h => (Finset.mem_erase.mp hk).1 h.symm, pow_one],
    Finset.prod_const, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ]

lemma two_pow_card (s : Finset U) (α : ℝ) :
    α ^ s.card = ∏ k, (if k ∈ s then α else 1) := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- `E 2^{|N̄(i)|} = 2(1 + p)^{N−1}` under [`G(N, p)`](hyp:p,hp0,hp1). -/
theorem E_two_pow_card_cnb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : U) :
    (design (C := Edge U) p hp0 hp1).E (fun ω => (2 : ℝ) ^ (cnb ω i).card)
      = 2 * (1 + p) ^ (Fintype.card U - 1) := by
  simp only [two_pow_card]
  rw [E_prod_cnb]; ring_nf

/-- `E 2^{−|N̄(i)|} = (1 − p/2)^{N−1}/2` under [`G(N, p)`](hyp:p,hp0,hp1). -/
theorem E_half_pow_card_cnb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : U) :
    (design (C := Edge U) p hp0 hp1).E (fun ω => (1 / 2 : ℝ) ^ (cnb ω i).card)
      = (1 / 2) * (1 - p / 2) ^ (Fintype.card U - 1) := by
  simp only [two_pow_card]
  rw [E_prod_cnb]; ring_nf

/-- The [edge block `{i, k}, {j, k}`](goal) of a common neighbor `k` of [units `i`,
`j`](hyp:i,j). -/
def wedge (i j k : U) : Finset (Edge U) := pairBlock i k ∪ pairBlock j k

omit [Fintype U] in
lemma T1_wedge (ω : Edge U → Bool) {i j k : U} (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j) :
    T1 (wedge i j k) ω = adjInd ω i k * adjInd ω j k := by
  have hd : Disjoint (pairBlock i k) (pairBlock j k) := by
    simp only [pairBlock, dif_neg hik, dif_neg hjk, Finset.disjoint_singleton]
    rw [Ne, edge_eq_edge_iff]
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact hij h
    · exact hik h
  rw [wedge, T1, Finset.prod_union hd, ← T1, ← T1, T1_pairBlock ω hik, T1_pairBlock ω hjk]

omit [Fintype U] in
lemma card_wedge {i j k : U} (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j) :
    (wedge i j k).card = 2 := by
  have hd : Disjoint (pairBlock i k) (pairBlock j k) := by
    simp only [pairBlock, dif_neg hik, dif_neg hjk, Finset.disjoint_singleton]
    rw [Ne, edge_eq_edge_iff]
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact hij h
    · exact hik h
  rw [wedge, Finset.card_union_of_disjoint hd, card_pairBlock hik, card_pairBlock hjk]

/-- The units other than `i` and `j`. -/
def others (i j : U) : Finset U := (univ.erase i).erase j

lemma mem_others {i j k : U} : k ∈ others i j ↔ k ≠ j ∧ k ≠ i := by
  simp [others]

lemma wedge_disjoint {i j : U} (hij : i ≠ j) :
    ∀ k ∈ others i j, ∀ l ∈ others i j, k ≠ l → Disjoint (wedge i j k) (wedge i j l) := by
  intro k hk l hl hkl
  obtain ⟨hkj, hki⟩ := mem_others.mp hk
  obtain ⟨hlj, hli⟩ := mem_others.mp hl
  simp only [wedge, pairBlock, dif_neg (Ne.symm hki), dif_neg (Ne.symm hkj),
    dif_neg (Ne.symm hli), dif_neg (Ne.symm hlj), Finset.disjoint_union_left,
    Finset.disjoint_union_right, Finset.disjoint_singleton, Ne, edge_eq_edge_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all

lemma pairBlock_disjoint_wedge {i j : U} (hij : i ≠ j) :
    ∀ k ∈ others i j, Disjoint (pairBlock i j) (wedge i j k) := by
  intro k hk
  obtain ⟨hkj, hki⟩ := mem_others.mp hk
  simp only [wedge, pairBlock, dif_neg hij, dif_neg (Ne.symm hki), dif_neg (Ne.symm hkj),
    Finset.disjoint_union_right, Finset.disjoint_singleton, Ne, edge_eq_edge_iff]
  refine ⟨?_, ?_⟩ <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all

/-- A product of per-unit factors over the common closed neighborhood of `i ≠ j`. -/
lemma prod_cnb_inter (ω : Edge U → Bool) {i j : U} (hij : i ≠ j) (α : ℝ) :
    ∏ k, (if k ∈ cnb ω i ∩ cnb ω j then α else 1)
      = (1 + (α ^ 2 - 1) * T1 (pairBlock i j) ω)
        * ∏ k ∈ others i j, (1 + (α - 1) * T1 (wedge i j k) ω) := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, mem_univ j⟩), ← mul_assoc]
  congr 1
  · rw [T1_pairBlock ω hij]
    have hi : i ∈ cnb ω i ∩ cnb ω j ↔ adj ω i j := by
      simp [cnb, hij, adj_comm ω j i]
    have hj : j ∈ cnb ω i ∩ cnb ω j ↔ adj ω i j := by
      simp [cnb, hij.symm]
    unfold adjInd
    by_cases h : adj ω i j
    · rw [if_pos (hi.mpr h), if_pos (hj.mpr h), if_pos h]; ring
    · rw [if_neg (fun h' => h (hi.mp h')), if_neg (fun h' => h (hj.mp h')), if_neg h]; ring
  · refine Finset.prod_congr rfl fun k hk => ?_
    have hk' := mem_others.mp hk
    rw [T1_wedge ω (Ne.symm hk'.2) (Ne.symm hk'.1) hij]
    have hmem : k ∈ cnb ω i ∩ cnb ω j ↔ adj ω i k ∧ adj ω j k := by
      simp [cnb, hk'.1, hk'.2]
    unfold adjInd
    by_cases h1 : adj ω i k <;> by_cases h2 : adj ω j k <;> simp [hmem, h1, h2]

/-- **Common-neighborhood product.** Under `G(N, p)`, for [distinct units](hyp:i,j,hij) and [a
base `α`](hyp:α), [`E ∏ₖ α^{1{k ∈ N̄(i) ∩ N̄(j)}} = (1 + (α² − 1)p)(1 + (α − 1)p²)^{N−2}`](goal). -/
theorem E_prod_cnb_inter (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {i j : U} (hij : i ≠ j) (α : ℝ) :
    (design (C := Edge U) p hp0 hp1).E
        (fun ω => ∏ k, (if k ∈ cnb ω i ∩ cnb ω j then α else 1))
      = (1 + (α ^ 2 - 1) * p) * (1 + (α - 1) * p ^ 2) ^ (Fintype.card U - 2) := by
  simp only [prod_cnb_inter _ hij]
  rw [E_mul_block p hp0 hp1 (pairBlock i j) (fun ω => 1 + (α ^ 2 - 1) * T1 (pairBlock i j) ω)
    (fun ω => ∏ k ∈ others i j, (1 + (α - 1) * T1 (wedge i j k) ω)) ?_ ?_,
    E_prod_one_add p hp0 hp1 _ _ _ (wedge_disjoint hij), FiniteDesign.E_add,
    FiniteDesign.E_const, FiniteDesign.E_const_mul, E_T1, card_pairBlock hij, pow_one]
  · congr 1
    rw [Finset.prod_congr rfl fun k hk => by
      rw [card_wedge (Ne.symm (mem_others.mp hk).2) (Ne.symm (mem_others.mp hk).1) hij],
      Finset.prod_const]
    congr 1
    rw [others, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
      Finset.card_erase_of_mem (mem_univ i), Finset.card_univ]; omega
  · intro z z' h
    simp only [T1]
    rw [Finset.prod_congr rfl fun e he => by rw [h e he]]
  · intro z z' h
    refine Finset.prod_congr rfl fun k hk => ?_
    have hd := pairBlock_disjoint_wedge hij k hk
    simp only [T1]
    rw [Finset.prod_congr rfl fun e he => by
      rw [h e fun hek => Finset.disjoint_left.mp hd hek he]]

/-- `E 2^{|N̄(i) ∩ N̄(j)|} = (1 + 3p)(1 + p²)^{N−2}` for [distinct units](hyp:hij) under
[`G(N, p)`](hyp:p,hp0,hp1). -/
theorem E_two_pow_card_inter (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {i j : U} (hij : i ≠ j) :
    (design (C := Edge U) p hp0 hp1).E (fun ω => (2 : ℝ) ^ (cnb ω i ∩ cnb ω j).card)
      = (1 + 3 * p) * (1 + p ^ 2) ^ (Fintype.card U - 2) := by
  simp only [two_pow_card]
  rw [E_prod_cnb_inter p hp0 hp1 hij]; ring_nf

/-- The indicator that two closed neighborhoods are disjoint is a product over units. -/
lemma ind_disjoint_eq_prod (s t : Finset U) :
    (if Disjoint s t then (1 : ℝ) else 0) = ∏ k, (if k ∈ s ∩ t then (0 : ℝ) else 1) := by
  by_cases h : Disjoint s t
  · rw [if_pos h, Finset.prod_eq_one fun k _ => by
      rw [if_neg fun hk => Finset.disjoint_left.mp h (Finset.mem_inter.mp hk).1
        (Finset.mem_inter.mp hk).2]]
  · rw [if_neg h]
    obtain ⟨k, hks, hkt⟩ := Finset.not_disjoint_iff.mp h
    exact (Finset.prod_eq_zero (mem_univ k) (by rw [if_pos (Finset.mem_inter.mpr ⟨hks, hkt⟩)])).symm

/-- `Pr(N̄(i) ∩ N̄(j) = ∅) = (1 − p)(1 − p²)^{N−2}` for [distinct units](hyp:hij) under
[`G(N, p)`](hyp:p,hp0,hp1). -/
theorem Pr_disjoint_cnb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {i j : U} (hij : i ≠ j) :
    (design (C := Edge U) p hp0 hp1).E
        (fun ω => if Disjoint (cnb ω i) (cnb ω j) then (1 : ℝ) else 0)
      = (1 - p) * (1 - p ^ 2) ^ (Fintype.card U - 2) := by
  simp only [ind_disjoint_eq_prod]
  rw [E_prod_cnb_inter p hp0 hp1 hij]; ring_nf

end ER

end ExperimentLib
