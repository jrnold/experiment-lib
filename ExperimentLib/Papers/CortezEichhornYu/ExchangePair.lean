/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4): two-set exchangeability. The extension of
`E_mono_mul_inv` (`Exchange.lean`) to two monomials on disjoint sets, read through two label
predicates. This is the tool behind the cross-stage covariances of the staggered completely
randomized design, where the two predicates are `[v ≤ t]` and `[v ≤ t']`.

For a permutation-invariant design, any two disjoint pairs `(A, B)` and `(S, S')` with
`|A| = |S|` and `|B| = |S'|` are related by one permutation (`exists_perm_map_pair`). Averaging
over all disjoint pairs of these sizes gives

  `C(n, a) C(n − a, b) · E[∏_S [P] ∏_{S'} [Q] · h] = E[(Σ_{|A| = a} Σ_{|B| = b, B ∩ A = ∅}
  ∏_A [P] ∏_B [Q]) · h]` (`E_mono_pair_mul_inv`).

When `P` implies `Q` (stage `t ≤ t'`: treated at `t` means treated at `t'`), the inner double sum
is `C(K_P, a) · C(K_Q − a, b)` with `K_P = #{j : P(s_j)}` (`sum_pair_mono`). Conditioning on the
`a` units of `S` being `P`-labelled leaves `K_Q − a` of the other `n − a` units `Q`-labelled.

* `mono_map_perm`, `exists_perm_map_pair`.
* `sum_mono_powersetCard_of`: `Σ_{B ⊆ G, |B| = m} ∏_B [Q] = C(#{j ∈ G : Q(s_j)}, m)`.
* `sum_pair_mono`, `E_mono_pair_mul_inv`, `E_mono_pair_inv` (`h = 1`), and
  `E_mono_pair_nested` (`P → Q`, `h = 1`).
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.Exchange
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.BooleanAlgebra

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

variable {U X : Type*} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]

omit [Fintype U] in
omit [DecidableEq U] in
/-- [Relabelling a monomial's set by a permutation relabels its argument](goal). -/
lemma mono_map_perm (σ : Equiv.Perm U) (A : Finset U) (z : U → Bool) :
    mono (A.map σ.toEmbedding) z = mono A (fun j => z (σ j)) := by
  unfold mono
  rw [Finset.prod_map]
  rfl

omit [DecidableEq U] in
omit [Fintype U] in
/-- [Two disjoint pairs of sets with matching sizes are related by one permutation](goal): for
[disjoint `A, B`](hyp:hAB) and [disjoint `S, S'`](hyp:hSS') with [`|A| = |S|`](hyp:hA) and [`|B| =
|S'|`](hyp:hB), some `σ` maps `A` onto `S` and `B` onto `S'`. -/
theorem exists_perm_map_pair {A B S S' : Finset U} (hAB : Disjoint A B) (hSS' : Disjoint S S')
    (hA : A.card = S.card) (hB : B.card = S'.card) :
    ∃ σ : Equiv.Perm U, A.map σ.toEmbedding = S ∧ B.map σ.toEmbedding = S' := by
  classical
  let e1 := A.equivOfCardEq hA
  let e2 := B.equivOfCardEq hB
  let f : A ⊕ B → U := Sum.elim (fun x => (x : U)) (fun x => (x : U))
  let g : A ⊕ B → U := Sum.elim (fun x => (e1 x : U)) (fun x => (e2 x : U))
  have hf : Function.Injective f := by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact ((Finset.disjoint_left.mp hAB x.2) (by
        change (x : U) = (y : U) at h; rw [h]; exact y.2)).elim
    · exact ((Finset.disjoint_left.mp hAB y.2) (by
        change (x : U) = (y : U) at h; rw [← h]; exact x.2)).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have hg : Function.Injective g := by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (e1.injective (Subtype.ext h))
    · exact ((Finset.disjoint_left.mp hSS' (e1 x).2) (by
        change ((e1 x : S) : U) = ((e2 y : S') : U) at h; rw [h]; exact (e2 y).2)).elim
    · exact ((Finset.disjoint_left.mp hSS' (e1 y).2) (by
        change ((e2 x : S') : U) = ((e1 y : S) : U) at h; rw [← h]; exact (e2 x).2)).elim
    · exact congrArg Sum.inr (e2.injective (Subtype.ext h))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨σ, ?_, ?_⟩
  · refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by simp [hA])
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    have := hσ (Sum.inl ⟨a, ha⟩)
    simp only [f, g, Sum.elim_inl] at this
    change σ a ∈ S
    rw [this]; exact (e1 ⟨a, ha⟩).2
  · refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by simp [hB])
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    have := hσ (Sum.inr ⟨a, ha⟩)
    simp only [f, g, Sum.elim_inr] at this
    change σ a ∈ S'
    rw [this]; exact (e2 ⟨a, ha⟩).2

omit [Fintype X] [DecidableEq X] in
/-- [`Σ_{B ⊆ G, |B| = m} ∏_{j ∈ B} [P(s_j)] = C(#{j ∈ G : P(s_j)}, m)`](goal) for [a ground
set](hyp:G). -/
theorem sum_mono_powersetCard_of (P : X → Prop) [DecidablePred P] (G : Finset U) (m : ℕ)
    (s : U → X) :
    ∑ B ∈ powersetCard m G, mono B (fun j => decide (P (s j)))
      = ((G.filter fun j => P (s j)).card.choose m : ℝ) := by
  simp only [mono_pred]
  rw [Finset.sum_boole]
  have : (powersetCard m G).filter (· ⊆ univ.filter fun j => P (s j))
      = powersetCard m (G.filter fun j => P (s j)) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hG, h1⟩, h2⟩
      refine ⟨fun j hj => Finset.mem_filter.mpr ⟨hG hj, ?_⟩, h1⟩
      exact (Finset.mem_filter.mp (h2 hj)).2
    · rintro ⟨h2, h1⟩
      refine ⟨⟨fun j hj => (Finset.mem_filter.mp (h2 hj)).1, h1⟩, fun j hj => ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (h2 hj)).2⟩
  rw [this, Finset.card_powersetCard]

omit [Fintype X] [DecidableEq X] in
/-- **Nested pair count.** If [`P` implies `Q`](hyp:hPQ), then [`Σ_{|A| = a} Σ_{|B| = b, B ⊆
Aᶜ} ∏_A [P(s_j)] ∏_B [Q(s_j)] = C(K_P, a) · C(K_Q − a, b)`](goal), with `K_P = #{j : P(s_j)}`. -/
theorem sum_pair_mono (P Q : X → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x, P x → Q x) (a b : ℕ) (s : U → X) :
    ∑ A ∈ powersetCard a (univ : Finset U), ∑ B ∈ powersetCard b Aᶜ,
        mono A (fun j => decide (P (s j))) * mono B (fun j => decide (Q (s j)))
      = ((count P s).choose a : ℝ) * ((count Q s - a).choose b : ℝ) := by
  have hA : ∀ A ∈ powersetCard a (univ : Finset U),
      ∑ B ∈ powersetCard b Aᶜ,
        mono A (fun j => decide (P (s j))) * mono B (fun j => decide (Q (s j)))
      = mono A (fun j => decide (P (s j))) * ((count Q s - a).choose b : ℝ) := by
    intro A hAmem
    have hcard : A.card = a := (Finset.mem_powersetCard.mp hAmem).2
    rw [← Finset.mul_sum, sum_mono_powersetCard_of Q Aᶜ b s]
    by_cases hsub : A ⊆ univ.filter fun j => P (s j)
    · congr 2
      have hfilt : (Aᶜ.filter fun j => Q (s j)) = (univ.filter fun j => Q (s j)) \ A := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        tauto
      have hAQ : A ⊆ univ.filter fun j => Q (s j) := by
        intro j hj
        have := Finset.mem_filter.mp (hsub hj)
        exact Finset.mem_filter.mpr ⟨this.1, hPQ _ this.2⟩
      rw [hfilt, Finset.card_sdiff_of_subset hAQ, hcard]
      rfl
    · simp only [mono_pred, hsub, ↓reduceIte, zero_mul]
  rw [Finset.sum_congr rfl hA, ← Finset.sum_mul, sum_mono_powersetCard]

omit [DecidableEq X] in
/-- **Two-set exchangeability.** Under [a permutation-invariant design](hyp:hD) and for [a
permutation-invariant statistic](hyp:hh) and [disjoint sets `S, S'`](hyp:hSS'),
[`C(n, |S|) C(n − |S|, |S'|) · E[∏_S [P] ∏_{S'} [Q] · h] = E[(Σ_{|A| = |S|} Σ_{|B| = |S'|, B ⊆
Aᶜ} ∏_A [P] ∏_B [Q]) · h]`](goal). -/
theorem E_mono_pair_mul_inv {D : FiniteDesign (U → X)} (hD : PermInvariant D) (P Q : X → Prop)
    [DecidablePred P] [DecidablePred Q] (h : (U → X) → ℝ)
    (hh : ∀ (σ : Equiv.Perm U) s, h (s ∘ σ) = h s) {S S' : Finset U} (hSS' : Disjoint S S') :
    ((Fintype.card U).choose S.card : ℝ) * ((Fintype.card U - S.card).choose S'.card : ℝ) *
        D.E (fun s => mono S (fun j => decide (P (s j))) * mono S' (fun j => decide (Q (s j)))
          * h s)
      = D.E (fun s => (∑ A ∈ powersetCard S.card (univ : Finset U),
          ∑ B ∈ powersetCard S'.card Aᶜ,
            mono A (fun j => decide (P (s j))) * mono B (fun j => decide (Q (s j)))) * h s) := by
  set F : Finset U → Finset U → (U → X) → ℝ := fun A B s =>
    mono A (fun j => decide (P (s j))) * mono B (fun j => decide (Q (s j))) * h s with hF
  -- every disjoint pair of the same sizes gives the same mean
  have hsame : ∀ A ∈ powersetCard S.card (univ : Finset U), ∀ B ∈ powersetCard S'.card Aᶜ,
      D.E (F A B) = D.E (F S S') := by
    intro A hA B hB
    have hAc := (Finset.mem_powersetCard.mp hA).2
    obtain ⟨hBA, hBc⟩ := Finset.mem_powersetCard.mp hB
    have hdis : Disjoint A B := (Finset.subset_compl_iff_disjoint_left.mp hBA)
    obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_map_pair hdis hSS' hAc hBc
    rw [← E_comp_perm hD σ (F A B)]
    refine D.E_congr fun s => ?_
    simp only [hF, Function.comp_apply, hh σ s]
    rw [← hσ1, ← hσ2, mono_map_perm, mono_map_perm]
  have hsum : ∑ A ∈ powersetCard S.card (univ : Finset U), ∑ B ∈ powersetCard S'.card Aᶜ,
      D.E (F A B)
      = ((Fintype.card U).choose S.card : ℝ) * ((Fintype.card U - S.card).choose S'.card : ℝ) *
          D.E (F S S') := by
    rw [Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => hsame A hA B hB]
    have hin : ∀ A ∈ powersetCard S.card (univ : Finset U),
        ∑ _B ∈ powersetCard S'.card Aᶜ, D.E (F S S')
          = ((Fintype.card U - S.card).choose S'.card : ℝ) * D.E (F S S') := by
      intro A hA
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_compl,
        (Finset.mem_powersetCard.mp hA).2, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hin, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      nsmul_eq_mul]
    ring
  rw [← hsum]
  simp only [← FiniteDesign.E_sum]
  refine D.E_congr fun s => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_mul]

omit [DecidableEq X] in
/-- The case `h = 1`: [`C(n, |S|) C(n − |S|, |S'|) · E[∏_S [P] ∏_{S'} [Q]] = E[Σ_A Σ_B ∏_A [P]
∏_B [Q]]`](goal) under [a permutation-invariant design](hyp:hD) for [disjoint sets](hyp:hSS'). -/
theorem E_mono_pair_inv {D : FiniteDesign (U → X)} (hD : PermInvariant D) (P Q : X → Prop)
    [DecidablePred P] [DecidablePred Q] {S S' : Finset U} (hSS' : Disjoint S S') :
    ((Fintype.card U).choose S.card : ℝ) * ((Fintype.card U - S.card).choose S'.card : ℝ) *
        D.E (fun s => mono S (fun j => decide (P (s j))) * mono S' (fun j => decide (Q (s j))))
      = D.E (fun s => ∑ A ∈ powersetCard S.card (univ : Finset U),
          ∑ B ∈ powersetCard S'.card Aᶜ,
            mono A (fun j => decide (P (s j))) * mono B (fun j => decide (Q (s j)))) := by
  have h := E_mono_pair_mul_inv hD P Q (fun _ => 1) (fun _ _ => rfl) hSS'
  simpa using h

omit [DecidableEq X] in
/-- **Nested two-set exchangeability.** Under [a permutation-invariant design](hyp:hD), for
[disjoint sets `S, S'`](hyp:hSS') and [a predicate `P` that implies `Q`](hyp:hPQ),
[`C(n, |S|) C(n − |S|, |S'|) · E[∏_S [P] ∏_{S'} [Q]] = E[C(K_P, |S|) C(K_Q − |S|, |S'|)]`](goal). -/
theorem E_mono_pair_nested {D : FiniteDesign (U → X)} (hD : PermInvariant D) (P Q : X → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ x, P x → Q x) {S S' : Finset U}
    (hSS' : Disjoint S S') :
    ((Fintype.card U).choose S.card : ℝ) * ((Fintype.card U - S.card).choose S'.card : ℝ) *
        D.E (fun s => mono S (fun j => decide (P (s j))) * mono S' (fun j => decide (Q (s j))))
      = D.E (fun s => ((count P s).choose S.card : ℝ)
      * ((count Q s - S.card).choose S'.card : ℝ)) := by
  rw [E_mono_pair_inv hD P Q hSS']
  exact D.E_congr fun s => sum_pair_mono P Q hPQ S.card S'.card s

end CortezEichhornYu
