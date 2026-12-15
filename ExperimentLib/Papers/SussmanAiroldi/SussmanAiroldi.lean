/-
M20: Sussman & Airoldi, "Elements of estimation theory for causal effects in the presence of
network interference" (arXiv:1702.03578), §§3–5. See `../docs/notes/sussman-airoldi-proof-check.md`.

The paper's numbering (from the LaTeX source): Definition 3.1 is NIA and Definitions 3.3–3.6 are
the four structural assumptions (Remark 3.2 sits between them; the paper numbers definitions,
remarks, propositions, theorems and examples with one counter per section); Proposition 4.1 (`prop:paramSANASIA`) parametrizes SANASIA;
Propositions 5.1, 5.2 and 5.4 (`prop:constraintNIA`, `prop:existNIA`, `prop:existSANIA`) characterize
unbiased linear estimators; §5.1.3 gives the SANASIA constraints and leaves a necessary and
sufficient existence condition open.

* §3: `nia_and_symRecv_iff` (Definition 3.5 "equivalently" depends only on `dᵢᶻ`).
* §4: parametrizations `sania_iff` (eq. (4.2)), `anaia_iff` (Appendix A, ANAIA),
  `sanasia_iff` (Proposition 4.1, sharpened to an iff with `h`-edges), `sanasia_param`
  (Proposition 4.1 as stated, with connected components). Bridge to M12: `anaia_iff_linB`,
  so ANAIA is exactly M12's `linB` model with `B` supported on the network (plus diagonal).
  Inclusions `SANASIA.sania`, `SANASIA.anaia`, `sutva_sanasia`.
* §5 is in `SussmanAiroldiLUE.lean` (Proposition 5.1 is `nia_isLUE_iff`).
-/
module

public import ExperimentLib.Core.Model.NeighborhoodInterference
public import ExperimentLib.Results.LinearInterference
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U : Type*} [DecidableEq U]

/-! ### §3: symmetrically received interference depends only on the treated degree -/

section SymRecv

variable (g : InNbhd U) (μ : U → (U → Bool) → ℝ)

/-- Dependence on the treated degree implies NIA. -/
theorem DependsOnTDeg.nia (h : DependsOnTDeg g μ) : NIA g μ :=
  fun i _ _ h1 h2 => h i _ _ h1 (g.tdeg_congr h2)

/-- Dependence on the treated degree implies Definition 3.5. -/
theorem DependsOnTDeg.symRecv (h : DependsOnTDeg g μ) : SymRecv g μ :=
  fun i z π hπi hπN => h i _ _ (by simp [hπi]) (g.tdeg_comp_perm z i π hπN)

omit [DecidableEq U] in
private lemma bool_eq_of_ne_ne {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Two assignments with the same treated degree that disagree at an in-neighbor `j` also
disagree at a second in-neighbor `k` where `z k ≠ z j`. -/
private lemma exists_swap_partner {i j : U} {z z' : U → Bool} (hj : j ∈ g.N i)
    (hne : z j ≠ z' j) (hd : g.tdeg z i = g.tdeg z' i) :
    ∃ k ∈ g.N i, z k ≠ z' k ∧ z k ≠ z j := by
  by_contra hcon
  push Not at hcon
  unfold InNbhd.tdeg at hd
  cases hzj : z j
  · -- every disagreement has `z k = false`, so `{z = 1} ⊂ {z' = 1}`
    have hlt : ((g.N i).filter (fun k => z k = true)).card
        < ((g.N i).filter (fun k => z' k = true)).card := by
      refine Finset.card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hk ⊢
        refine ⟨hk.1, ?_⟩
        by_contra h'
        have := hcon k hk.1 (by rw [hk.2]; simpa using h')
        rw [hzj, hk.2] at this; exact absurd this (by decide)
      · have := hsub (Finset.mem_filter.mpr ⟨hj, by
          have : z' j ≠ false := fun h => hne (by rw [hzj, h])
          simpa using this⟩)
        simp [hzj] at this
    omega
  · have hlt : ((g.N i).filter (fun k => z' k = true)).card
        < ((g.N i).filter (fun k => z k = true)).card := by
      refine Finset.card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hk ⊢
        refine ⟨hk.1, ?_⟩
        by_contra h'
        have h'' : z k = false := by simpa using h'
        have := hcon k hk.1 (by rw [h'', hk.2]; decide)
        rw [hzj, h''] at this; exact absurd this (by decide)
      · have := hsub (Finset.mem_filter.mpr ⟨hj, hzj⟩)
        have hz' : z' j = false := by
          have : z' j ≠ true := fun h => hne (by rw [hzj, h])
          simpa using this
        simp [hz'] at this
    omega

/-- **Definition 3.5, "equivalently".** Under NIA, [symmetrically received interference (the
permutation form) holds iff each outcome depends on the assignment only through the unit's own
treatment and its treated degree](goal). -/
theorem nia_and_symRecv_iff : NIA g μ ∧ SymRecv g μ ↔ DependsOnTDeg g μ := by
  refine ⟨fun ⟨hN, hS⟩ => ?_, fun h => ⟨h.nia, h.symRecv⟩⟩
  intro i
  suffices H : ∀ m (z z' : U → Bool), ((g.N i).filter (fun j => z j ≠ z' j)).card = m →
      z i = z' i → g.tdeg z i = g.tdeg z' i → μ i z = μ i z' from
    fun z z' h1 h2 => H _ z z' rfl h1 h2
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro z z' hm h1 h2
  by_cases hex : ∃ j ∈ g.N i, z j ≠ z' j
  · obtain ⟨j, hj, hjne⟩ := hex
    obtain ⟨k, hk, hk1, hk2⟩ := exists_swap_partner g hj hjne h2
    have hji : j ≠ i := fun h => g.irrefl i (h ▸ hj)
    have hki : k ≠ i := fun h => g.irrefl i (h ▸ hk)
    have hkj : k ≠ j := fun h => hk2 (h ▸ rfl)
    set π := Equiv.swap j k with hπ
    have hπi : π i = i := Equiv.swap_apply_of_ne_of_ne hji.symm hki.symm
    have hπN : ∀ l, π l ∈ g.N i ↔ l ∈ g.N i := by
      intro l
      by_cases hlj : l = j
      · subst hlj; simp [hπ, Equiv.swap_apply_left, hk, hj]
      · by_cases hlk : l = k
        · subst hlk; simp [hπ, Equiv.swap_apply_right, hk, hj]
        · rw [hπ, Equiv.swap_apply_of_ne_of_ne hlj hlk]
    have e1 : μ i (z ∘ π) = μ i z := hS i z π hπi hπN
    have hzkj : z k = z' j := bool_eq_of_ne_ne hk2 hjne
    have hlt : ((g.N i).filter (fun l => (z ∘ π) l ≠ z' l)).card < m := by
      rw [← hm]
      refine Finset.card_lt_card ⟨fun l hl => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter, Function.comp_apply] at hl ⊢
        refine ⟨hl.1, fun heq => hl.2 ?_⟩
        by_cases hlj : l = j
        · subst hlj; exact absurd heq hjne
        · by_cases hlk : l = k
          · subst hlk; exact absurd heq hk1
          · rw [hπ, Equiv.swap_apply_of_ne_of_ne hlj hlk]; exact heq
      · have := hsub (Finset.mem_filter.mpr ⟨hj, hjne⟩)
        simp only [Finset.mem_filter, Function.comp_apply, hπ, Equiv.swap_apply_left] at this
        exact this.2 hzkj
    have e2 := ih _ hlt (z ∘ π) z' rfl (by simp [hπi, h1])
      (by rw [g.tdeg_comp_perm z i π hπN, h2])
    rw [← e1, e2]
  · push Not at hex
    exact hN i z z' h1 hex

end SymRecv

/-! ### §4: parametrizations -/

section Param

variable (g : InNbhd U)

/-- The [SANIA parametrization](goal) (S&A eq. (4.2)): `Yᵢ(z) = αᵢ + βᵢ zᵢ + Γᵢ(dᵢᶻ)`. -/
noncomputable def saniaOut (α β : U → ℝ) (Γ : U → ℕ → ℝ) : U → (U → Bool) → ℝ :=
  fun i z => α i + β i * treatInd i z + Γ i (g.tdeg z i)

/-- The [ANAIA parametrization](goal) (Appendix A): `Yᵢ(z) = αᵢ + βᵢ zᵢ + ∑_{j ∈ Nᵢ} γᵢⱼ zⱼ`. -/
noncomputable def anaiaOut (α β : U → ℝ) (γ : U → U → ℝ) : U → (U → Bool) → ℝ :=
  fun i z => α i + β i * treatInd i z + ∑ j ∈ g.N i, γ i j * treatInd j z

/-- The [SANASIA parametrization](goal) (S&A eq. (4.3)): `Yᵢ(z) = αᵢ + βᵢ zᵢ + γᵢ dᵢᶻ`. -/
noncomputable def sanasiaOut (α β γ : U → ℝ) : U → (U → Bool) → ℝ :=
  fun i z => α i + β i * treatInd i z + γ i * g.tdeg z i

lemma treatInd_unitAlloc_self (i : U) (b : Bool) : treatInd i (unitAlloc i b) = treatInd i
    (fun j => if j = i then b else false) := rfl

lemma treatInd_unitAlloc_of_ne {i j : U} (h : j ≠ i) (b : Bool) :
    treatInd j (unitAlloc i b) = 0 := by
  simp [treatInd, unitAlloc, h]

omit [DecidableEq U] in
lemma treatInd_of_eq {i : U} {z z' : U → Bool} (h : z i = z' i) :
    treatInd i z = treatInd i z' := by
  simp [treatInd, h]

lemma treatInd_unitAlloc (i : U) (z : U → Bool) :
    treatInd i (unitAlloc i (z i)) = treatInd i z := by
  simp [treatInd, unitAlloc]

omit [DecidableEq U] in
lemma treatInd_const_false (i : U) : treatInd i (fun _ : U => false) = 0 := by
  simp [treatInd]

lemma treatInd_update_self (i : U) (z : U → Bool) :
    treatInd i (Function.update z i false) = 0 := by
  simp [treatInd]

variable {g}

lemma InNbhd.mem_ne {g : InNbhd U} {i j : U} (hj : j ∈ g.N i) : j ≠ i := by
  rintro rfl; exact g.irrefl _ hj

/-- **SANIA parametrization (eq. (4.2)).** [SANIA holds iff `Yᵢ(z) = αᵢ + βᵢ zᵢ + Γᵢ(dᵢᶻ)` with
`Γᵢ(0) = 0`](goal). -/
theorem sania_iff (μ : U → (U → Bool) → ℝ) :
    SANIA g μ ↔ ∃ α β Γ, (∀ i, Γ i 0 = 0) ∧ μ = saniaOut g α β Γ := by
  classical
  constructor
  · rintro ⟨hN, hA, hS⟩
    have hD : DependsOnTDeg g μ := (nia_and_symRecv_iff g μ).1 ⟨hN, hS⟩
    refine ⟨fun i => μ i (fun _ => false), fun i => μ i (unitAlloc i true) - μ i (fun _ => false),
      fun i d => if h : ∃ z : U → Bool, z i = false ∧ g.tdeg z i = d
        then μ i h.choose - μ i (fun _ => false) else 0, fun i => ?_, ?_⟩
    · have h : ∃ z : U → Bool, z i = false ∧ g.tdeg z i = 0 :=
        ⟨fun _ => false, rfl, g.tdeg_const_false i⟩
      dsimp only
      rw [dif_pos h, hD i _ _ (by rw [h.choose_spec.1]) (by rw [h.choose_spec.2,
        g.tdeg_const_false]), sub_self]
    · funext i z
      have hw : ∃ z' : U → Bool, z' i = false ∧ g.tdeg z' i = g.tdeg z i :=
        ⟨Function.update z i false, by simp, g.tdeg_update_self z i false⟩
      have e1 : μ i hw.choose = μ i (Function.update z i false) :=
        hD i _ _ (by rw [hw.choose_spec.1]; simp)
          (by rw [hw.choose_spec.2, g.tdeg_update_self])
      rw [hA i z]
      simp only [saniaOut, dif_pos hw, e1]
      cases hz : z i
      · simp [treatInd, hz]
      · simp [treatInd, hz]; ring
  · rintro ⟨α, β, Γ, hΓ, rfl⟩
    have hD : DependsOnTDeg g (saniaOut g α β Γ) := fun i z z' h1 h2 => by
      simp only [saniaOut, treatInd_of_eq h1, h2]
    refine ⟨hD.nia, fun i z => ?_, hD.symRecv⟩
    simp only [saniaOut, treatInd_unitAlloc, g.tdeg_unitAlloc_self, hΓ,
      treatInd_update_self, g.tdeg_update_self, treatInd_const_false, g.tdeg_const_false]
    ring

/-- Evaluating the ANAIA form at `eⱼ` for an in-neighbor `j` of `i`. -/
lemma anaiaOut_unitAlloc_nbr (α β : U → ℝ) (γ : U → U → ℝ) {i j : U} (hj : j ∈ g.N i) :
    anaiaOut g α β γ i (unitAlloc j true) = α i + γ i j := by
  simp only [anaiaOut, treatInd_unitAlloc_of_ne (InNbhd.mem_ne hj).symm, mul_zero, add_zero]
  rw [Finset.sum_eq_single j]
  · simp [treatInd, unitAlloc]
  · intro k _ hk; simp [treatInd_unitAlloc_of_ne hk]
  · intro h; exact absurd hj h

lemma update_const_false (j : U) (b : Bool) :
    Function.update (fun _ : U => false) j b = if b then unitAlloc j true else fun _ => false := by
  funext k
  cases b <;> by_cases hk : k = j <;> simp [unitAlloc, hk]

/-- **ANAIA parametrization (Appendix A).** [NIA with additive main and interference effects holds
iff `Yᵢ(z) = αᵢ + βᵢ zᵢ + ∑_{j ∈ Nᵢ} γᵢⱼ zⱼ`](goal). -/
theorem anaia_iff (μ : U → (U → Bool) → ℝ) :
    ANAIA g μ ↔ ∃ α β γ, μ = anaiaOut g α β γ := by
  constructor
  · rintro ⟨_, hA, hI⟩
    refine ⟨fun i => μ i (fun _ => false), fun i => μ i (unitAlloc i true) - μ i (fun _ => false),
      fun i j => μ i (unitAlloc j true) - μ i (fun _ => false), ?_⟩
    funext i z
    have h2 := hI i (Function.update z i false)
    simp only [Function.update_self, unitAlloc_false] at h2
    rw [hA i z, h2]
    simp only [anaiaOut]
    have hsum : ∑ j ∈ g.N i, (μ i (Function.update (fun _ => false) j
          (Function.update z i false j)) - μ i (fun _ => false))
        = ∑ j ∈ g.N i, (μ i (unitAlloc j true) - μ i (fun _ => false)) * treatInd j z := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (InNbhd.mem_ne hj) false z, update_const_false]
      cases hz : z j <;> simp [treatInd, hz]
    rw [hsum]
    cases hz : z i
    · simp [treatInd, hz]
    · simp [treatInd, hz]; ring
  · rintro ⟨α, β, γ, rfl⟩
    refine ⟨fun i z z' h1 h2 => ?_, fun i z => ?_, fun i z => ?_⟩
    · simp only [anaiaOut, treatInd_of_eq h1]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by rw [treatInd_of_eq (h2 j hj)]
    · simp only [anaiaOut, treatInd_unitAlloc, treatInd_update_self, treatInd_const_false]
      have h1 : ∑ j ∈ g.N i, γ i j * treatInd j (unitAlloc i (z i)) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [treatInd_unitAlloc_of_ne (InNbhd.mem_ne hj),
          mul_zero]
      have h2 : ∑ j ∈ g.N i, γ i j * treatInd j (Function.update z i false)
          = ∑ j ∈ g.N i, γ i j * treatInd j z :=
        Finset.sum_congr rfl fun j hj => by
          rw [treatInd_of_eq (Function.update_of_ne (InNbhd.mem_ne hj) _ _)]
      rw [h1, h2]; simp only [mul_zero, Finset.sum_const_zero]; ring
    · have hkey : ∀ j ∈ g.N i, ∀ k ∈ g.N i,
          treatInd k (Function.update (unitAlloc i (z i)) j (z j))
            = if k = j then treatInd j z else 0 := by
        intro j hj k hk
        by_cases hkj : k = j
        · subst hkj; simp [treatInd]
        · rw [if_neg hkj, treatInd, Function.update_of_ne hkj]
          simp [unitAlloc, InNbhd.mem_ne hk]
      have hown : ∀ j ∈ g.N i,
          treatInd i (Function.update (unitAlloc i (z i)) j (z j)) = treatInd i z := by
        intro j hj
        rw [treatInd, Function.update_of_ne (InNbhd.mem_ne hj).symm]
        simp [treatInd, unitAlloc]
      simp only [anaiaOut, treatInd_unitAlloc]
      have h1 : ∑ j ∈ g.N i, γ i j * treatInd j (unitAlloc i (z i)) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [treatInd_unitAlloc_of_ne (InNbhd.mem_ne hj),
          mul_zero]
      rw [h1]
      have h2 : ∀ j ∈ g.N i, (α i + β i * treatInd i (Function.update (unitAlloc i (z i)) j (z j))
            + ∑ k ∈ g.N i, γ i k * treatInd k (Function.update (unitAlloc i (z i)) j (z j)))
          - (α i + β i * treatInd i z + 0) = γ i j * treatInd j z := by
        intro j hj
        rw [hown j hj, Finset.sum_congr rfl fun k hk => by rw [hkey j hj k hk]]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', hj, if_true]
        ring
      rw [Finset.sum_congr rfl h2]
      ring

/-- **Bridge to M12.** [ANAIA holds iff the outcomes are M12's linear model `aᵢ + ∑ⱼ Bᵢⱼ zⱼ`
with `B` supported on the diagonal and the network](goal). The diagonal holds the direct effects
`βᵢ` and the off-diagonal entries the spillovers `γᵢⱼ`. -/
theorem anaia_iff_linB [Fintype U] (μ : U → (U → Bool) → ℝ) :
    ANAIA g μ ↔ ∃ a B, (∀ i j, j ≠ i → j ∉ g.N i → B i j = 0) ∧ μ = linB a B := by
  have key : ∀ (β : U → ℝ) (γ : U → U → ℝ) (B : U → U → ℝ),
      (∀ i j, B i j = (if j = i then β i else 0) + (if j ∈ g.N i then γ i j else 0)) →
      ∀ a, linB a B = anaiaOut g a β γ := by
    intro β γ B hB a
    funext i z
    simp only [linB, anaiaOut]
    have : ∀ j, B i j * (if z j then (1 : ℝ) else 0)
        = (if j = i then β i * treatInd i z else 0)
          + (if j ∈ g.N i then γ i j * treatInd j z else 0) := by
      intro j
      rw [hB]
      by_cases hji : j = i
      · subst hji; simp [g.irrefl j, treatInd]
      · simp [hji, treatInd]; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_mem, Finset.univ_inter]
    ring
  rw [anaia_iff]
  constructor
  · rintro ⟨α, β, γ, rfl⟩
    refine ⟨α, fun i j => (if j = i then β i else 0) + (if j ∈ g.N i then γ i j else 0),
      fun i j h1 h2 => by simp [h1, h2], (key β γ _ (fun _ _ => rfl) α).symm⟩
  · rintro ⟨a, B, hB, rfl⟩
    refine ⟨a, fun i => B i i, B, key _ _ B (fun i j => ?_) a⟩
    by_cases hji : j = i
    · subst hji; simp [g.irrefl j]
    · by_cases hj : j ∈ g.N i
      · simp [hji, hj]
      · simp [hji, hj, hB i j hji hj]

/-- **Proposition 4.1 (sharpened).** [SANASIA holds iff `Yᵢ(z) = αᵢ + βᵢ zᵢ + γᵢ dᵢᶻ` with
`γᵢ = γᵢ'` whenever `i` and `i'` share an in-neighbor](goal). -/
theorem sanasia_iff (μ : U → (U → Bool) → ℝ) :
    SANASIA g μ ↔ ∃ α β γ, (∀ i i', g.ShareNbr i i' → γ i = γ i') ∧ μ = sanasiaOut g α β γ := by
  classical
  constructor
  · rintro ⟨hN, hA, hS, hI, hSS⟩
    obtain ⟨α, β, γ₂, rfl⟩ := (anaia_iff (g := g) _).1 ⟨hN, hA, hI⟩
    have hD := (nia_and_symRecv_iff g _).1 ⟨hN, hS⟩
    -- all in-neighbors of `i` send the same spillover
    have hconst : ∀ i, ∀ j ∈ g.N i, ∀ k ∈ g.N i, γ₂ i j = γ₂ i k := by
      intro i j hj k hk
      have := hD i (unitAlloc j true) (unitAlloc k true)
        (by
          have h1 : i ≠ j := (InNbhd.mem_ne hj).symm
          have h2 : i ≠ k := (InNbhd.mem_ne hk).symm
          simp [unitAlloc, h1, h2])
        (by
          have hj1 : g.tdeg (unitAlloc j true) i = 1 := by
            rw [show unitAlloc j true = Function.update (fun _ => false) j true by
              rw [update_const_false]; rfl, g.tdeg_update_true hj rfl, g.tdeg_const_false]
          have hk1 : g.tdeg (unitAlloc k true) i = 1 := by
            rw [show unitAlloc k true = Function.update (fun _ => false) k true by
              rw [update_const_false]; rfl, g.tdeg_update_true hk rfl, g.tdeg_const_false]
          rw [hj1, hk1])
      rw [anaiaOut_unitAlloc_nbr α β γ₂ hj, anaiaOut_unitAlloc_nbr α β γ₂ hk] at this
      linarith
    let c : U → ℝ := fun i => if h : (g.N i).Nonempty then γ₂ i h.choose else 0
    have hc : ∀ i, ∀ j ∈ g.N i, γ₂ i j = c i := by
      intro i j hj
      have hne : (g.N i).Nonempty := ⟨j, hj⟩
      simp only [c, dif_pos hne]
      exact hconst i j hj _ hne.choose_spec
    refine ⟨α, β, c, fun i i' ⟨k, hk, hk'⟩ => ?_, ?_⟩
    · have := hSS i i' k (fun _ => false) hk hk' rfl
      rw [update_const_false, if_pos rfl, anaiaOut_unitAlloc_nbr α β γ₂ hk,
        anaiaOut_unitAlloc_nbr α β γ₂ hk'] at this
      simp only [anaiaOut, treatInd_const_false, mul_zero, Finset.sum_const_zero,
        add_zero] at this
      rw [← hc i k hk, ← hc i' k hk']
      linarith
    · funext i z
      simp only [anaiaOut, sanasiaOut]
      rw [Finset.sum_congr rfl fun j hj => by rw [hc i j hj], ← Finset.mul_sum,
        g.sum_treatInd_eq_tdeg]
  · rintro ⟨α, β, γ, hγ, rfl⟩
    have hS : sanasiaOut g α β γ = saniaOut g α β (fun i d => γ i * d) := rfl
    have hA : sanasiaOut g α β γ = anaiaOut g α β (fun i _ => γ i) := by
      funext i z
      simp only [anaiaOut, sanasiaOut, ← Finset.mul_sum, g.sum_treatInd_eq_tdeg]
    obtain ⟨hN, hM, hR⟩ := (sania_iff (g := g) _).2 ⟨α, β, fun i d => γ i * d,
      fun i => by simp, hS⟩
    obtain ⟨_, _, hI⟩ := (anaia_iff (g := g) _).2 ⟨α, β, _, hA⟩
    refine ⟨hN, hM, hR, hI, fun i i' j z hj hj' hz => ?_⟩
    simp only [sanasiaOut, g.tdeg_update_true hj hz, g.tdeg_update_true hj' hz,
      treatInd_of_eq (Function.update_of_ne (InNbhd.mem_ne hj).symm true z),
      treatInd_of_eq (Function.update_of_ne (InNbhd.mem_ne hj').symm true z)]
    rw [hγ i i' ⟨j, hj, hj'⟩]
    push_cast; ring

/-- **Proposition 4.1 as stated.** Under SANASIA, [`Yᵢ(z) = αᵢ + βᵢ zᵢ + γᵢ dᵢᶻ` with `γ` constant
on the connected components of `h`](goal). -/
theorem sanasia_param {μ : U → (U → Bool) → ℝ} (h : SANASIA g μ) :
    ∃ α β γ, (∀ i i', Relation.EqvGen g.ShareNbr i i' → γ i = γ i') ∧
      μ = sanasiaOut g α β γ := by
  obtain ⟨α, β, γ, hγ, rfl⟩ := (sanasia_iff _).1 h
  refine ⟨α, β, γ, fun i i' hii' => ?_, rfl⟩
  induction hii' with
  | rel _ _ h => exact hγ _ _ h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### Inclusions (Figure 1) -/

theorem SANASIA.sania {μ : U → (U → Bool) → ℝ} (h : SANASIA g μ) : SANIA g μ :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem SANASIA.anaia {μ : U → (U → Bool) → ℝ} (h : SANASIA g μ) : ANAIA g μ :=
  ⟨h.1, h.2.1, h.2.2.2.1⟩

theorem SANIA.nia {μ : U → (U → Bool) → ℝ} (h : SANIA g μ) : NIA g μ := h.1

theorem ANAIA.nia {μ : U → (U → Bool) → ℝ} (h : ANAIA g μ) : NIA g μ := h.1

/-- [No interference is NIA on the empty network](goal). -/
theorem nia_empty_iff_sutva (μ : U → (U → Bool) → ℝ) : NIA InNbhd.empty μ ↔ SUTVA μ :=
  ⟨fun h i z z' h1 => h i z z' h1 (by simp [InNbhd.empty]),
    fun h i z z' h1 _ => h i z z' h1⟩

/-- [SUTVA outcomes satisfy SANASIA on every network](goal): the smallest model of Figure 1 still
contains no-interference outcomes. -/
theorem sutva_sanasia {μ : U → (U → Bool) → ℝ} (h : SUTVA μ) : SANASIA g μ := by
  refine (sanasia_iff _).2 ⟨fun i => μ i (fun _ => false),
    fun i => μ i (unitAlloc i true) - μ i (fun _ => false), fun _ => 0, fun _ _ _ => rfl, ?_⟩
  funext i z
  simp only [sanasiaOut, zero_mul, add_zero]
  cases hz : z i
  · simp [treatInd, hz, h i z (fun _ => false) hz]
  · simp [treatInd, hz, h i z (unitAlloc i true) (by simp [hz])]

/-- [The average direct effect of a SANIA outcome is the mean of the `βᵢ`](goal); `Γ` drops out
because both `eᵢ` and `0` give unit `i` treated degree zero. -/
theorem dirEffect_saniaOut [Fintype U] (α β : U → ℝ) (Γ : U → ℕ → ℝ) :
    dirEffect (saniaOut g α β Γ) = (1 / (Fintype.card U : ℝ)) * ∑ i, β i := by
  unfold dirEffect saniaOut
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun _ : U => false) = unitAlloc i false := (unitAlloc_false i).symm
  rw [this, g.tdeg_unitAlloc_self, g.tdeg_unitAlloc_self]
  simp [treatInd, unitAlloc]

theorem dirEffect_sanasiaOut [Fintype U] (α β γ : U → ℝ) :
    dirEffect (sanasiaOut g α β γ) = (1 / (Fintype.card U : ℝ)) * ∑ i, β i :=
  dirEffect_saniaOut (g := g) α β (fun i d => γ i * d)

end Param

end ExperimentLib
