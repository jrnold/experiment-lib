/-
M18b: uniformly random rankings (paper-independent).

A *ranking* of a finite type `T` is a bijection `θ : T ≃ Fin |T|`; `θ t < θ t'` means `t'` ranks
above `t`. Under the uniform design `rankDesign T` this is the order of i.i.d. continuous scores,
which is all that the randomized clustering algorithms of Ugander & Yin (2023, arXiv:2009.02297)
use: the uniform draws `Xᵢ ~ U(0,1)` of 1-hop-max and the random order of randomized 3-net.

* `above θ S t`: the number of elements of `S` ranked above `t`. It is injective on `S` with
  image `{0, …, |S| − 1}` (`image_above`), and `Pr_above` shows it is uniform:
  `Pr(above θ S t = k) = 1/|S|` for `t ∈ S` and `k < |S|`. The case `k = 0` says each element of
  `S` is the top of `S` with probability `1/|S|`.
* `maxTok θ S`: the top element of a nonempty `S`; `maxTok_eq_iff` (it is the element with nothing
  above it) and `maxTok_congr` (it depends only on how `θ` orders `S`).
* **Block independence** (`E_mul_of_orderLocal`): a statistic that depends only on how `θ` orders
  `A` is independent of one that depends only on how `θ` orders a disjoint `B`. This is what makes
  the clusters seen by far-apart units independent (the paper's Lemma 4.1).
* Weighted rankings: `Tok w = Σ i, Fin (w i)` gives unit `i` `w i` tokens, and a unit's score is
  its best token. Scores ranked this way are the order of independent `Beta(wᵢ, 1)` draws (the
  maximum of `w` uniforms is `Beta(w, 1)`), with integer weights. `Pr_top_owner`: the top token
  of `tok w A` belongs to `i ∈ A` with probability `wᵢ/∑_{j∈A} wⱼ` (the paper's Lemma B.7).
-/
module

public import ExperimentLib.Core.Design.MixtureDesign
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (uniformDesign E_uniformDesign_comp)

namespace ExperimentLib

/-- A [ranking](goal) of [a finite type](hyp:T): a bijection with `Fin |T|`. -/
abbrev Ranking (T : Type*) [Fintype T] := T ≃ Fin (Fintype.card T)

instance (T : Type*) [Fintype T] : Nonempty (Ranking T) := ⟨Fintype.equivFin T⟩

/-- The [uniformly random ranking](goal) of [a finite type](hyp:T). -/
noncomputable def rankDesign (T : Type*) [Fintype T] [DecidableEq T] :
    FiniteDesign (Ranking T) :=
  uniformDesign (Ranking T)

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- For [a ranking](hyp:θ), [a set](hyp:S) and [an element](hyp:t), the [number of elements of
`S` ranked above `t`](goal). -/
def above (θ : Ranking T) (S : Finset T) (t : T) : ℕ := (S.filter fun s => θ t < θ s).card

omit [DecidableEq T] in
lemma above_lt_card (θ : Ranking T) {S : Finset T} {t : T} (ht : t ∈ S) :
    above θ S t < S.card := by
  unfold above
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨t, ht, ?_⟩)
  simp

omit [DecidableEq T] in
lemma above_lt_above (θ : Ranking T) {S : Finset T} {a b : T} (hb : b ∈ S)
    (h : θ a < θ b) : above θ S b < above θ S a := by
  unfold above
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨b, ?_, ?_⟩)
  · intro s hs
    simp only [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, h.trans hs.2⟩
  · simp [hb, h]
  · simp

omit [DecidableEq T] in
lemma above_lt_iff (θ : Ranking T) {S : Finset T} {a b : T} (ha : a ∈ S) (hb : b ∈ S) :
    above θ S b < above θ S a ↔ θ a < θ b := by
  refine ⟨fun h => ?_, above_lt_above θ hb⟩
  rcases lt_trichotomy (θ a) (θ b) with h' | h' | h'
  · exact h'
  · rw [θ.injective h'] at h; exact absurd h (lt_irrefl _)
  · exact absurd (above_lt_above θ ha h') (not_lt.mpr h.le)

omit [DecidableEq T] in
lemma above_injOn (θ : Ranking T) (S : Finset T) : Set.InjOn (above θ S) S := by
  intro a ha b hb h
  rcases lt_trichotomy (θ a) (θ b) with h' | h' | h'
  · exact absurd h (above_lt_above θ (Finset.mem_coe.mp hb) h').ne'
  · exact θ.injective h'
  · exact absurd h (above_lt_above θ (Finset.mem_coe.mp ha) h').ne

omit [DecidableEq T] in
/-- `above θ S` maps `S` onto `{0, …, |S| − 1}`. -/
lemma image_above (θ : Ranking T) (S : Finset T) : S.image (above θ S) = range S.card := by
  refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (above_lt_card θ ht)
  · rw [Finset.card_image_of_injOn (above_injOn θ S), Finset.card_range]

omit [DecidableEq T] in
/-- For each `k < |S|` exactly one element of `S` has `k` elements above it. -/
lemma sum_ind_above (θ : Ranking T) (S : Finset T) {k : ℕ} (hk : k < S.card) :
    ∑ t ∈ S, FiniteDesign.ind (fun θ : Ranking T => above θ S t = k) θ = 1 := by
  obtain ⟨t₀, ht₀, hk₀⟩ := Finset.mem_image.mp
    ((image_above θ S).symm ▸ Finset.mem_range.mpr hk : k ∈ S.image (above θ S))
  rw [Finset.sum_eq_single_of_mem t₀ ht₀]
  · simp [FiniteDesign.ind, hk₀]
  · intro t ht hne
    simp only [FiniteDesign.ind]
    rw [if_neg]
    intro h
    exact hne (above_injOn θ S ht ht₀ (h.trans hk₀.symm))

omit [DecidableEq T] in
lemma sum_ind_above_le (θ : Ranking T) {S S' : Finset T} (hS : S' ⊆ S) {k : ℕ}
    (hk : k < S.card) :
    ∑ t ∈ S', FiniteDesign.ind (fun θ : Ranking T => above θ S t = k) θ ≤ 1 := by
  rw [← sum_ind_above θ S hk]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS fun t _ _ => FiniteDesign.ind_nonneg _ _

/-- Precomposing with [a permutation](hyp:τ): the [bijection](goal) `θ ↦ θ ∘ τ` of rankings. -/
def precomp (τ : Equiv.Perm T) : Ranking T ≃ Ranking T where
  toFun θ := τ.trans θ
  invFun θ := τ.symm.trans θ
  left_inv θ := by ext t; simp
  right_inv θ := by ext t; simp

omit [DecidableEq T] in
@[simp] lemma precomp_apply (τ : Equiv.Perm T) (θ : Ranking T) (t : T) :
    precomp τ θ t = θ (τ t) := rfl

omit [Fintype T] in
lemma swap_mem {S : Finset T} {a b : T} (ha : a ∈ S) (hb : b ∈ S) {s : T} (hs : s ∈ S) :
    Equiv.swap a b s ∈ S := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption

lemma above_precomp_swap (θ : Ranking T) {S : Finset T} {a b : T} (ha : a ∈ S) (hb : b ∈ S) :
    above (precomp (Equiv.swap a b) θ) S b = above θ S a := by
  unfold above
  refine Finset.card_nbij' (Equiv.swap a b) (Equiv.swap a b) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, precomp_apply, Equiv.swap_apply_right] at hs ⊢
    exact ⟨swap_mem ha hb hs.1, hs.2⟩
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, precomp_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_self] at hs ⊢
    exact ⟨swap_mem ha hb hs.1, hs.2⟩
  · intro s _; simp
  · intro s _; simp

/-- **Uniform ranks.** Under [the uniform ranking](goal), for [`t ∈ S`](hyp:ht) and
[`k < |S|`](hyp:hk), [`Pr(above θ S t = k) = 1/|S|`](goal): `t` is equally likely to hold each rank
within `S`. -/ theorem Pr_above (S : Finset T) {t : T} (ht : t ∈ S) {k : ℕ} (hk : k < S.card) :
    (rankDesign T).Pr (fun θ => above θ S t = k) = 1 / (S.card : ℝ) := by
  have hsym : ∀ t' ∈ S, (rankDesign T).Pr (fun θ => above θ S t' = k)
      = (rankDesign T).Pr (fun θ => above θ S t = k) := by
    intro t' ht'
    unfold FiniteDesign.Pr rankDesign
    rw [← E_uniformDesign_comp (precomp (Equiv.swap t t'))]
    refine FiniteDesign.E_congr _ fun θ => ?_
    simp only [FiniteDesign.ind, above_precomp_swap θ ht ht']
  have hsum : ∑ t' ∈ S, (rankDesign T).Pr (fun θ => above θ S t' = k) = 1 := by
    unfold FiniteDesign.Pr
    rw [← FiniteDesign.E_sum]
    rw [FiniteDesign.E_congr _ fun θ => sum_ind_above θ S hk]
    exact FiniteDesign.E_const _ 1
  rw [Finset.sum_congr rfl hsym, Finset.sum_const, nsmul_eq_mul] at hsum
  have hS : (S.card : ℝ) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨t, ht⟩
    exact_mod_cast this.ne'
  field_simp
  linarith

/-! ### The top element -/

/-- The [top element](goal) of [a nonempty set](hyp:S) under [a ranking](hyp:θ). -/
noncomputable def maxTok (θ : Ranking T) (S : Finset T) (hS : S.Nonempty) : T :=
  θ.symm ((S.image θ).max' (hS.image θ))

omit [DecidableEq T] in
lemma maxTok_mem (θ : Ranking T) (S : Finset T) (hS : S.Nonempty) : maxTok θ S hS ∈ S := by
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp ((S.image θ).max'_mem (hS.image θ))
  unfold maxTok; rw [← he]; simpa using hs

omit [DecidableEq T] in
lemma le_maxTok (θ : Ranking T) (S : Finset T) (hS : S.Nonempty) {s : T} (hs : s ∈ S) :
    θ s ≤ θ (maxTok θ S hS) := by
  unfold maxTok
  rw [Equiv.apply_symm_apply]
  exact (S.image θ).le_max' _ (Finset.mem_image_of_mem θ hs)

omit [DecidableEq T] in
/-- The top element is [the element of `S` with nothing above it](goal). -/
lemma maxTok_eq_iff (θ : Ranking T) (S : Finset T) (hS : S.Nonempty) {t : T} (ht : t ∈ S) :
    maxTok θ S hS = t ↔ above θ S t = 0 := by
  unfold above
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · rintro rfl s hs
    exact not_lt.mpr (le_maxTok θ S hS hs)
  · intro h
    have h1 := le_maxTok θ S hS ht
    have h2 := not_lt.mp (h (maxTok_mem θ S hS))
    exact θ.injective (le_antisymm h2 h1)

/-- [`θ` and `θ'` order `A` the same way](goal), for [a set](hyp:A) and [two rankings](hyp:θ,θ'). -/
def SameOrderOn (A : Finset T) (θ θ' : Ranking T) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, (θ a < θ b ↔ θ' a < θ' b)

omit [DecidableEq T] in
lemma SameOrderOn.mono {A B : Finset T} (h : B ⊆ A) {θ θ' : Ranking T}
    (hA : SameOrderOn A θ θ') : SameOrderOn B θ θ' :=
  fun a ha b hb => hA a (h ha) b (h hb)

omit [DecidableEq T] in
lemma above_congr {A : Finset T} {θ θ' : Ranking T} (h : SameOrderOn A θ θ') {t : T}
    (ht : t ∈ A) : above θ A t = above θ' A t := by
  unfold above
  congr 1
  exact Finset.filter_congr fun s hs => h t ht s hs

omit [DecidableEq T] in
/-- [The top element of `S` depends only on how `θ` orders `S`](goal). -/
lemma maxTok_congr {S : Finset T} (hS : S.Nonempty) {θ θ' : Ranking T} (h : SameOrderOn S θ θ') :
    maxTok θ S hS = maxTok θ' S hS := by
  have hm := maxTok_mem θ S hS
  rw [eq_comm, maxTok_eq_iff θ' S hS hm, ← above_congr h hm,
    ← maxTok_eq_iff θ S hS hm]

/-! ### Block independence -/

/-- [A statistic of the ranking depends only on how it orders `A`](goal), for [a set](hyp:A) and
[a statistic](hyp:f). -/
def OrderLocal (A : Finset T) (f : Ranking T → ℝ) : Prop :=
  ∀ θ θ', SameOrderOn A θ θ' → f θ = f θ'

/-- The permutations of `T` that fix everything outside `A`. -/
def fixOutside (A : Finset T) : Finset (Equiv.Perm T) :=
  Finset.univ.filter fun τ => ∀ t, t ∉ A → τ t = t

lemma mem_fixOutside {A : Finset T} {τ : Equiv.Perm T} :
    τ ∈ fixOutside A ↔ ∀ t, t ∉ A → τ t = t := by
  simp [fixOutside]

lemma apply_mem_of_fixOutside {A : Finset T} {τ : Equiv.Perm T} (hτ : τ ∈ fixOutside A)
    {a : T} (ha : a ∈ A) : τ a ∈ A := by
  by_contra h
  have := (mem_fixOutside.mp hτ) _ h
  rw [τ.injective this] at h
  exact h ha

/-- Any two rankings can be matched on `A` by a permutation fixing everything outside `A`. -/
lemma exists_fixOutside_sameOrder (A : Finset T) (θ θ' : Ranking T) :
    ∃ τ ∈ fixOutside A, SameOrderOn A θ (precomp τ θ') := by
  have hex : ∀ a ∈ A, ∃ b ∈ A, above θ' A b = above θ A a := fun a ha => by
    have : above θ A a ∈ A.image (above θ' A) := by
      rw [image_above]; exact Finset.mem_range.mpr (above_lt_card θ ha)
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp this
    exact ⟨b, hb, he⟩
  classical
  let g : T → T := fun t => if h : t ∈ A then (hex t h).choose else t
  have hgA : ∀ a (ha : a ∈ A), g a ∈ A ∧ above θ' A (g a) = above θ A a := fun a ha => by
    simp only [g, dif_pos ha]; exact (hex a ha).choose_spec
  have hgout : ∀ t, t ∉ A → g t = t := fun t ht => by simp only [g, dif_neg ht]
  have hinj : Function.Injective g := by
    intro s t hst
    by_cases hs : s ∈ A <;> by_cases ht : t ∈ A
    · have := (hgA s hs).2
      rw [hst, (hgA t ht).2] at this
      exact above_injOn θ A hs ht this.symm
    · rw [hgout t ht] at hst; exact absurd (hst ▸ (hgA s hs).1) ht
    · rw [hgout s hs] at hst; exact absurd (hst.symm ▸ (hgA t ht).1) hs
    · rwa [hgout s hs, hgout t ht] at hst
  let τ : Equiv.Perm T := Equiv.ofBijective g hinj.bijective_of_finite
  refine ⟨τ, mem_fixOutside.mpr fun t ht => hgout t ht, fun a ha b hb => ?_⟩
  simp only [precomp_apply]
  change θ a < θ b ↔ θ' (g a) < θ' (g b)
  rw [← above_lt_iff θ ha hb, ← above_lt_iff θ' (hgA a ha).1 (hgA b hb).1, (hgA a ha).2,
    (hgA b hb).2]

/-- **Block independence.** Under [the uniform ranking](goal), [a statistic depending only on how
`θ` orders `A`](hyp:hf) and [one depending only on how `θ` orders `B`](hyp:hg) are independent
when [`A` and `B` are disjoint](hyp:hAB): `E[f g] = E[f] E[g]`. -/
theorem E_mul_of_orderLocal {A B : Finset T} (hAB : Disjoint A B) {f g : Ranking T → ℝ}
    (hf : OrderLocal A f) (hg : OrderLocal B g) :
    (rankDesign T).E (fun θ => f θ * g θ) = (rankDesign T).E f * (rankDesign T).E g := by
  have hH : 0 < (fixOutside A).card :=
    Finset.card_pos.mpr ⟨1, mem_fixOutside.mpr fun _ _ => rfl⟩
  have hH' : ((fixOutside A).card : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  -- the average of `f` over the permutations fixing everything outside `A`, which does not
  -- depend on `θ`
  let F : Ranking T → ℝ := fun θ =>
    (1 / ((fixOutside A).card : ℝ)) * ∑ τ ∈ fixOutside A, f (precomp τ θ)
  have hF : ∀ θ θ', F θ = F θ' := by
    intro θ θ'
    obtain ⟨τ₀, hτ₀, hsame⟩ := exists_fixOutside_sameOrder A θ θ'
    simp only [F]
    congr 1
    refine Finset.sum_nbij' (fun τ => τ.trans τ₀) (fun τ => τ.trans τ₀.symm) ?_ ?_ ?_ ?_ ?_
    · intro τ hτ
      rw [mem_fixOutside] at hτ ⊢
      intro t ht
      simp [hτ t ht, (mem_fixOutside.mp hτ₀) t ht]
    · intro τ hτ
      rw [mem_fixOutside] at hτ ⊢
      intro t ht
      simp [hτ t ht, (mem_fixOutside.mp hτ₀) t ht, Equiv.symm_apply_eq]
    · intro τ _; ext t; simp
    · intro τ _; ext t; simp
    · intro τ hτ
      apply hf
      intro a ha b hb
      have ha' := apply_mem_of_fixOutside hτ ha
      have hb' := apply_mem_of_fixOutside hτ hb
      simp only [precomp_apply, Equiv.trans_apply]
      exact hsame (τ a) ha' (τ b) hb'
  have havg : ∀ g' : Ranking T → ℝ, OrderLocal B g' →
      (rankDesign T).E (fun θ => f θ * g' θ) = (rankDesign T).E (fun θ => F θ * g' θ) := by
    intro g' hg'
    have hstep : ∀ τ ∈ fixOutside A, (rankDesign T).E (fun θ => f θ * g' θ)
        = (rankDesign T).E (fun θ => f (precomp τ θ) * g' θ) := by
      intro τ hτ
      unfold rankDesign
      rw [← E_uniformDesign_comp (precomp τ) (fun θ => f θ * g' θ)]
      refine FiniteDesign.E_congr _ fun θ => ?_
      congr 1
      apply hg'
      intro a ha b hb
      have hna : a ∉ A := Finset.disjoint_right.mp hAB ha
      have hnb : b ∉ A := Finset.disjoint_right.mp hAB hb
      simp [(mem_fixOutside.mp hτ) a hna, (mem_fixOutside.mp hτ) b hnb]
    have hsum : ((fixOutside A).card : ℝ) * (rankDesign T).E (fun θ => f θ * g' θ)
        = ∑ τ ∈ fixOutside A, (rankDesign T).E (fun θ => f (precomp τ θ) * g' θ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl hstep
    rw [← FiniteDesign.E_sum] at hsum
    have h2 : (rankDesign T).E (fun θ => F θ * g' θ)
        = (1 / ((fixOutside A).card : ℝ)) * (rankDesign T).E
            (fun θ => ∑ τ ∈ fixOutside A, f (precomp τ θ) * g' θ) := by
      rw [← FiniteDesign.E_const_mul]
      refine FiniteDesign.E_congr _ fun θ => ?_
      simp only [F, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun τ _ => by ring
    rw [h2, ← hsum]
    field_simp
  have hconst : ∀ θ, F θ = F (Fintype.equivFin T) := fun θ => hF θ _
  have h1 := havg g hg
  have h2 := havg (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at h2
  rw [h1, h2, FiniteDesign.E_congr _ fun θ => by rw [hconst θ],
    FiniteDesign.E_congr (X := fun θ => F θ) _ fun θ => by rw [hconst θ],
    FiniteDesign.E_const_mul, FiniteDesign.E_const]

/-! ### Weighted rankings: tokens -/

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- [The tokens](goal) for [integer weights](hyp:w): unit `i` owns `w i` of them. -/
abbrev Tok (w : U → ℕ) := Σ i : U, Fin (w i)

/-- [The tokens owned by the units of `A`](goal), for [weights](hyp:w) and [a set of
units](hyp:A). -/
def tok (w : U → ℕ) (A : Finset U) : Finset (Tok w) := A.sigma fun _ => Finset.univ

omit [Fintype U] [DecidableEq U] in
lemma mem_tok {w : U → ℕ} {A : Finset U} {t : Tok w} : t ∈ tok w A ↔ t.1 ∈ A := by
  simp [tok]

omit [Fintype U] [DecidableEq U] in
lemma card_tok (w : U → ℕ) (A : Finset U) : (tok w A).card = ∑ i ∈ A, w i := by
  simp [tok]

omit [Fintype U] [DecidableEq U] in
lemma tok_mono {w : U → ℕ} {A B : Finset U} (h : A ⊆ B) : tok w A ⊆ tok w B :=
  fun _ ht => mem_tok.mpr (h (mem_tok.mp ht))

omit [Fintype U] [DecidableEq U] in
lemma tok_disjoint {w : U → ℕ} {A B : Finset U} (h : Disjoint A B) :
    Disjoint (tok w A) (tok w B) :=
  Finset.disjoint_left.mpr fun _ ha hb =>
    Finset.disjoint_left.mp h (mem_tok.mp ha) (mem_tok.mp hb)

omit [Fintype U] [DecidableEq U] in
lemma tok_nonempty {w : U → ℕ} (hw : ∀ i, 0 < w i) {A : Finset U} (hA : A.Nonempty) :
    (tok w A).Nonempty := by
  obtain ⟨i, hi⟩ := hA
  exact ⟨⟨i, ⟨0, hw i⟩⟩, mem_tok.mpr hi⟩

/-- **Lemma B.7.** Under [the uniformly random ranking of tokens](goal), the probability that
[the top token of `tok w A`](hyp:A) belongs to [`i ∈ A`](hyp:hi) is `wᵢ/∑_{j∈A} wⱼ` — stated as
the sum over `i`'s tokens of the probability that each is on top. -/
theorem Pr_top_owner (w : U → ℕ) {A : Finset U} {i : U} (hi : i ∈ A) :
    ∑ a : Fin (w i), (rankDesign (Tok w)).Pr (fun θ => above θ (tok w A) ⟨i, a⟩ = 0)
      = (w i : ℝ) / ∑ j ∈ A, (w j : ℝ) := by
  have hmem : ∀ a : Fin (w i), (⟨i, a⟩ : Tok w) ∈ tok w A := fun a => mem_tok.mpr hi
  rcases Nat.eq_zero_or_pos (w i) with h0 | hpos
  · have : IsEmpty (Fin (w i)) := by rw [h0]; infer_instance
    simp [h0]
  have hcard : 0 < (tok w A).card := Finset.card_pos.mpr ⟨_, hmem ⟨0, hpos⟩⟩
  simp only [Pr_above (tok w A) (hmem _) hcard, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, card_tok]
  push_cast
  ring

end ExperimentLib
