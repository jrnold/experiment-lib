/-
Faridani & Leung (arXiv 2609.08335 v1), Lemma B.3 (`lprod`) for every `|S|`.

Lemma B.3 claims `max{∏_{s∈S} Nₛ·E[∏_{s∈S} Mₛ | 𝒳ₙ] : |S| ≤ 4} = O(1)` a.s. Its proof of the cases
`|S| = 3, 4` bounds each factor by a ratio `Nₛ/(Nₛ − mₛₚ − mₛ_q)` and cites Lemma B.2, which
controls only the pairwise ratios `Nₛ/(Nₛ − mₛₚ)` (and is itself false near corners of
`supp(f)`; see the proof-check note). `Witness.lprod_ratio_unbounded` shows the three-site ratio
is unbounded while the pairwise ones stay at most `2`.

The lemma itself is true, deterministically and for every `|S|`:
`prod_mul_Pr_allPotential_le` proves `∏_{s∈S} Nₛ·P(S ⊆ ℳ_r) ≤ |S|!` for every configuration of
proto-sites. The argument peels off tops. If every site of `S` is a potential site, the top of
the union `U` of their balls is one of them (`exists_top_mem`); call it `a`. The event "`a` tops
`U`" is unchanged by swaps inside the balls of the other sites, which do not contain `a`, so
`Pr_and_top` gives a factor `1/|U| ≤ 1/Nₐ`, and induction on `S \ {a}` finishes. With `|S| = 2`
the bound `2` is the bound of eq. `Se2`.
-/
module

public import ExperimentLib.Papers.FaridaniLeung.Design

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.FaridaniLeung

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [PseudoMetricSpace E]
variable {X : ι → E} {r : ℝ}

/-- [The union `⋃_{s∈S} B(Xₛ, r) ∩ 𝒳ₙ`](goal) of the balls of [a set of proto-sites](hyp:S), for
[positions](hyp:X) and [the radius](hyp:r). -/
noncomputable def ballUnion (X : ι → E) (r : ℝ) (S : Finset ι) : Finset ι := S.biUnion (nbhd X r)

/-- [Every proto-site of `S` is a potential site](goal), `S ⊆ ℳ_r`, under [a ranking](hyp:θ), for
[positions](hyp:X), [the radius](hyp:r) and [a set of proto-sites](hyp:S). -/
def AllPotential (X : ι → E) (r : ℝ) (θ : Ranking ι) (S : Finset ι) : Prop :=
  ∀ s ∈ S, IsPotential X r θ s

noncomputable instance (X : ι → E) (r : ℝ) (θ : Ranking ι) (S : Finset ι) :
    Decidable (AllPotential X r θ S) :=
  inferInstanceAs (Decidable (∀ s ∈ S, IsPotential X r θ s))

/-- [The proto-sites of `S` are pairwise more than `r` apart](goal), for [positions](hyp:X),
[the radius](hyp:r) and [a set](hyp:S). -/
def Separated (X : ι → E) (r : ℝ) (S : Finset ι) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r < dist (X a) (X b)

lemma nbhd_subset_ballUnion {S : Finset ι} {a : ι} (ha : a ∈ S) :
    nbhd X r a ⊆ ballUnion X r S :=
  Finset.subset_biUnion_of_mem _ ha

lemma ballUnion_mono {S T : Finset ι} (h : S ⊆ T) : ballUnion X r S ⊆ ballUnion X r T :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- A site of [a separated set](hyp:hS) is not in the balls of [the other sites](goal). -/
lemma not_mem_ballUnion_erase {S : Finset ι} (hS : Separated X r S) {a : ι} (ha : a ∈ S) :
    a ∉ ballUnion X r (S.erase a) := by
  intro h
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp h
  have hb' := Finset.mem_of_mem_erase hb
  have hne := Finset.ne_of_mem_erase hb
  rw [mem_nbhd, dist_comm] at hab
  have := hS a ha b hb' (Ne.symm hne)
  linarith

/-- If [every site of a nonempty `S`](hyp:hS) [is a potential site](hyp:hP), and [`r ≥ 0`](hyp:hr),
then [the top of the union of their balls is a site of `S`](goal). -/
lemma exists_top_mem (hr : 0 ≤ r) {θ : Ranking ι} {S : Finset ι} (hS : S.Nonempty)
    (hP : AllPotential X r θ S) :
    ∃ a ∈ S, above θ (ballUnion X r S) a = 0 := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨t, htU, ht⟩ :=
    exists_above_eq_zero θ (S := ballUnion X r S)
      ⟨s, nbhd_subset_ballUnion hs (mem_nbhd_self (X := X) hr s)⟩
  obtain ⟨a, ha, hta⟩ := Finset.mem_biUnion.mp htU
  have hta' : above θ (nbhd X r a) t = 0 :=
    Nat.eq_zero_of_le_zero ((above_mono θ (nbhd_subset_ballUnion ha) t).trans ht.le)
  have := eq_of_above_eq_zero θ hta (mem_nbhd_self hr a) hta' (hP a ha)
  subst this
  exact ⟨_, ha, ht⟩

/-- Being the top of [a set `U`](hyp:U) is unchanged by swaps inside [a subset `V`](hyp:hVU)
[that does not contain the element](hyp:haV). -/
lemma top_swap_invariant {U V : Finset ι} {a : ι} (hVU : V ⊆ U) (haV : a ∉ V) :
    ∀ x ∈ V, ∀ y ∈ V, ∀ θ : Ranking ι,
      above (precomp (Equiv.swap x y) θ) U a = 0 ↔ above θ U a = 0 := by
  intro x hx y hy θ
  rw [above_precomp_of_mapsTo θ (swap_mem_iff (hVU hx) (hVU hy)),
    Equiv.swap_apply_of_ne_of_ne (fun h : a = x => haV (h ▸ hx))
      (fun h : a = y => haV (h ▸ hy))]

/-- **Lemma B.3, the induction.** For [`r ≥ 0`](hyp:hr), [a separated set `S`](hyp:hsep) of
[size `n`](hyp:hS) and [an event `Φ`](hyp:Φ) [unchanged by swaps inside the balls of `S`](hyp:hΦ),
[`∏_{s∈S} Nₛ·P(Φ ∧ S ⊆ ℳ_r) ≤ n!·P(Φ)`](goal). -/
theorem prod_mul_Pr_and_allPotential_le (hr : 0 ≤ r) (n : ℕ) :
    ∀ (S : Finset ι), S.card = n → Separated X r S →
    ∀ (Φ : Ranking ι → Prop) [DecidablePred Φ],
      (∀ x ∈ ballUnion X r S, ∀ y ∈ ballUnion X r S, ∀ θ,
        Φ (precomp (Equiv.swap x y) θ) ↔ Φ θ) →
      (∏ s ∈ S, (nCount X r s : ℝ)) *
          (rankDesign ι).Pr (fun θ => Φ θ ∧ AllPotential X r θ S)
        ≤ (n.factorial : ℝ) * (rankDesign ι).Pr Φ := by
  induction n with
  | zero =>
    intro S hS _ Φ _ _
    rw [Finset.card_eq_zero] at hS
    subst hS
    rw [Finset.prod_empty, one_mul, Nat.factorial_zero, Nat.cast_one, one_mul]
    exact le_of_eq (FiniteDesign.Pr_congr _ _ _ fun θ => by simp [AllPotential])
  | succ n ih =>
    intro S hS hsep Φ _ hΦ
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set U := ballUnion X r S with hUdef
    -- the union bound over which site of `S` tops `U`
    have hpt : ∀ θ, FiniteDesign.ind (fun θ => Φ θ ∧ AllPotential X r θ S) θ ≤
        ∑ a ∈ S, FiniteDesign.ind (fun θ => (Φ θ ∧ above θ U a = 0) ∧
          AllPotential X r θ (S.erase a)) θ := by
      intro θ
      by_cases h : Φ θ ∧ AllPotential X r θ S
      · obtain ⟨a, ha, htop⟩ := exists_top_mem hr hne h.2
        have hl : FiniteDesign.ind (fun θ => Φ θ ∧ AllPotential X r θ S) θ = 1 := by
          unfold FiniteDesign.ind; exact if_pos h
        have h1 : FiniteDesign.ind (fun θ => (Φ θ ∧ above θ U a = 0) ∧
            AllPotential X r θ (S.erase a)) θ = 1 := by
          unfold FiniteDesign.ind
          exact if_pos ⟨⟨h.1, htop⟩, fun s hs => h.2 s (Finset.mem_of_mem_erase hs)⟩
        rw [hl, ← h1]
        exact Finset.single_le_sum (f := fun a => FiniteDesign.ind (fun θ => (Φ θ ∧
          above θ U a = 0) ∧ AllPotential X r θ (S.erase a)) θ)
          (fun x _ => FiniteDesign.ind_nonneg _ _) ha
      · have hl : FiniteDesign.ind (fun θ => Φ θ ∧ AllPotential X r θ S) θ = 0 := by
          unfold FiniteDesign.ind; exact if_neg h
        rw [hl]
        exact Finset.sum_nonneg fun x _ => FiniteDesign.ind_nonneg _ _
    have hPr : (rankDesign ι).Pr (fun θ => Φ θ ∧ AllPotential X r θ S) ≤
        ∑ a ∈ S, (rankDesign ι).Pr (fun θ => (Φ θ ∧ above θ U a = 0) ∧
          AllPotential X r θ (S.erase a)) := by
      unfold FiniteDesign.Pr
      rw [← FiniteDesign.E_sum]
      exact FiniteDesign.E_mono _ hpt
    -- each term: peel off the top `a`
    have hterm : ∀ a ∈ S, (∏ s ∈ S, (nCount X r s : ℝ)) *
        (rankDesign ι).Pr (fun θ => (Φ θ ∧ above θ U a = 0) ∧ AllPotential X r θ (S.erase a))
        ≤ (n.factorial : ℝ) * (rankDesign ι).Pr Φ := by
      intro a ha
      have hsep' : Separated X r (S.erase a) := fun x hx y hy hxy =>
        hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      have hcard : (S.erase a).card = n := by rw [Finset.card_erase_of_mem ha]; omega
      have hsub : ballUnion X r (S.erase a) ⊆ U := ballUnion_mono (Finset.erase_subset a S)
      have hΦ' : ∀ x ∈ ballUnion X r (S.erase a), ∀ y ∈ ballUnion X r (S.erase a), ∀ θ,
          (Φ (precomp (Equiv.swap x y) θ) ∧ above (precomp (Equiv.swap x y) θ) U a = 0) ↔
            (Φ θ ∧ above θ U a = 0) := by
        intro x hx y hy θ
        rw [hΦ x (hsub hx) y (hsub hy) θ,
          top_swap_invariant hsub (not_mem_ballUnion_erase hsep ha) x hx y hy θ]
      have hIH := ih (S.erase a) hcard hsep' (fun θ => Φ θ ∧ above θ U a = 0) hΦ'
      have haU : a ∈ U := nbhd_subset_ballUnion ha (mem_nbhd_self hr a)
      have htop := Pr_and_top Φ hΦ haU
      have hNU : (nCount X r a : ℝ) ≤ U.card := by
        exact_mod_cast Finset.card_le_card (nbhd_subset_ballUnion ha)
      have hU : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr ⟨a, haU⟩
      have hP0 : 0 ≤ (rankDesign ι).Pr Φ := FiniteDesign.Pr_nonneg _ _
      rw [← Finset.mul_prod_erase S _ ha, mul_assoc]
      calc (nCount X r a : ℝ) * ((∏ s ∈ S.erase a, (nCount X r s : ℝ)) *
            (rankDesign ι).Pr (fun θ => (Φ θ ∧ above θ U a = 0) ∧
              AllPotential X r θ (S.erase a)))
          ≤ (nCount X r a : ℝ) * ((n.factorial : ℝ) * ((rankDesign ι).Pr Φ / U.card)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            rw [← htop]
            exact hIH
        _ = (n.factorial : ℝ) * (rankDesign ι).Pr Φ * ((nCount X r a : ℝ) / U.card) := by ring
        _ ≤ (n.factorial : ℝ) * (rankDesign ι).Pr Φ :=
            mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hP0)
              (div_le_one_of_le₀ hNU hU.le)
    calc (∏ s ∈ S, (nCount X r s : ℝ)) * (rankDesign ι).Pr (fun θ => Φ θ ∧ AllPotential X r θ S)
        ≤ (∏ s ∈ S, (nCount X r s : ℝ)) * ∑ a ∈ S, (rankDesign ι).Pr
            (fun θ => (Φ θ ∧ above θ U a = 0) ∧ AllPotential X r θ (S.erase a)) :=
          mul_le_mul_of_nonneg_left hPr (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      _ = ∑ a ∈ S, (∏ s ∈ S, (nCount X r s : ℝ)) * (rankDesign ι).Pr
            (fun θ => (Φ θ ∧ above θ U a = 0) ∧ AllPotential X r θ (S.erase a)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _a ∈ S, (n.factorial : ℝ) * (rankDesign ι).Pr Φ := Finset.sum_le_sum hterm
      _ = ((n + 1).factorial : ℝ) * (rankDesign ι).Pr Φ := by
          rw [Finset.sum_const, hS, nsmul_eq_mul, Nat.factorial_succ]
          push_cast
          ring

/-- **Lemma B.3 (`lprod`), every `|S|`.** For [`r ≥ 0`](hyp:hr) and [any set of proto-sites
`S`](hyp:S), [`∏_{s∈S} Nₛ·P(S ⊆ ℳ_r) ≤ |S|!`](goal), for every configuration of proto-sites.
If two sites of `S` are within `r` the probability is zero; otherwise this is the induction. -/
theorem prod_mul_Pr_allPotential_le (hr : 0 ≤ r) (S : Finset ι) :
    (∏ s ∈ S, (nCount X r s : ℝ)) * (rankDesign ι).Pr (fun θ => AllPotential X r θ S)
      ≤ S.card.factorial := by
  by_cases hsep : Separated X r S
  · have h := prod_mul_Pr_and_allPotential_le hr S.card S rfl hsep (fun _ => True)
      (fun _ _ _ _ _ => Iff.rfl)
    have h1 : (rankDesign ι).Pr (fun _ : Ranking ι => True) = 1 := by
      unfold FiniteDesign.Pr FiniteDesign.ind
      simp [FiniteDesign.E_const]
    have h2 : (rankDesign ι).Pr (fun θ => True ∧ AllPotential X r θ S)
        = (rankDesign ι).Pr (fun θ => AllPotential X r θ S) :=
      FiniteDesign.Pr_congr _ _ _ fun θ => iff_of_eq (true_and _)
    rw [h1, mul_one, h2] at h
    exact h
  · have h0 : (rankDesign ι).Pr (fun θ => AllPotential X r θ S) = 0 := by
      unfold Separated at hsep
      push_neg at hsep
      obtain ⟨a, ha, b, hb, hab, hd⟩ := hsep
      unfold FiniteDesign.Pr
      rw [FiniteDesign.E_congr _ (fun θ => (?_ : FiniteDesign.ind _ θ = 0)),
        FiniteDesign.E_const]
      unfold FiniteDesign.ind
      rw [if_neg]
      intro hP
      exact not_isPotential_pair hab hd (hP a ha) (hP b hb)
    rw [h0, mul_zero]
    positivity

/-- **Lemma B.3 as stated.** For [`r ≥ 0`](hyp:hr) and [every `S` with `|S| ≤ 4`](hyp:hS),
[`∏_{s∈S} Nₛ·E[∏_{s∈S} Mₛ | 𝒳ₙ] ≤ 24`](goal), uniformly in `n` and the proto-sites; in
particular the maximum is `O(1)` surely. -/
theorem prod_nCount_E_mInd_le (hr : 0 ≤ r) {S : Finset ι} (hS : S.card ≤ 4) :
    (∏ s ∈ S, (nCount X r s : ℝ)) *
        (rankDesign ι).E (fun θ => ∏ s ∈ S, mInd X r s θ) ≤ 24 := by
  have hE : (rankDesign ι).E (fun θ => ∏ s ∈ S, mInd X r s θ)
      = (rankDesign ι).Pr (fun θ => AllPotential X r θ S) := by
    unfold FiniteDesign.Pr
    refine FiniteDesign.E_congr _ fun θ => ?_
    unfold mInd FiniteDesign.ind
    by_cases h : AllPotential X r θ S
    · rw [if_pos h]
      exact Finset.prod_eq_one fun s hs => if_pos (h s hs)
    · rw [if_neg h]
      unfold AllPotential at h
      push_neg at h
      obtain ⟨s, hs, hns⟩ := h
      exact Finset.prod_eq_zero hs (if_neg hns)
  rw [hE]
  refine (prod_mul_Pr_allPotential_le hr S).trans ?_
  have : S.card.factorial ≤ (4 : ℕ).factorial := Nat.factorial_le hS
  have h24 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [← h24]
  exact_mod_cast this

end ExperimentLib.FaridaniLeung

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.FaridaniLeung

@[deprecated (since := "2026-12-13")] alias lemma_B3 := prod_nCount_E_mInd_le

end ExperimentLib.FaridaniLeung
