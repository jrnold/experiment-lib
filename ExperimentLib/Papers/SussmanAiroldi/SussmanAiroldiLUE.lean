/-
M20: Sussman & Airoldi (arXiv:1702.03578), §5: linear unbiased estimation of the average direct
effect `β̄`. See `../docs/notes/sussman-airoldi-proof-check.md`.

The design is any `FiniteDesign Ω` with an assignment map `a : Ω → U → Bool` (so cluster
designs are included); the paper's `p(z)` is the pushforward. Cells are indexed through
Causalean's exposure-mapping layer: `degExpo g a` sends a design outcome to each unit's
(own treatment, treated degree), and `prop D (degExpo g a) id i (t, d)` is the paper's
`Pr[zᵢ = t, dᵢᶻ = d]`.

* `sania_isLUE_iff`: unbiasedness under SANIA iff constraints C1, C2 and C3′ (§5.1.2).
* `stratHT`, `stratHT_isLUE`: the degree-stratified Horvitz–Thompson estimator; with a common
  stratum it is Aronow & Samii's contrast estimator (`linEst_stratHT_eq_htEffectObs`).
* `sania_exists_lue_iff`: **Proposition 5.4.**
* `nia_isLUE_iff`: **Proposition 5.1**, unbiasedness under NIA iff C1–C4, with the
  neighborhood-pattern indicator `nbrInd`.
* `nia_isLUE_stratHT_zero`, `nia_exists_lue_iff`: **Proposition 5.2.**
* `sanasia_isLUE_iff`: unbiasedness under SANASIA iff C1, C2 and C3″ (§5.1.3).
* `sanasia_exists_lue_iff`: a necessary and sufficient condition for existence under SANASIA,
  which the paper leaves open ("we have not found a concise necessary and sufficient
  condition"). With the general `exists_isLUE_iff`, existence is identification on the support.
* `complete_no_lue_sanasia`: Example 5.6, the complete graph (no LUE under SANASIA, hence none
  under SANIA, for any design supported on assignments with a fixed number treated). Example
  5.7 (triangle plus tail) is `tt_no_lue_sania` in `SussmanAiroldiSANASIA.lean`.
-/
module

public import ExperimentLib.Papers.SussmanAiroldi.SussmanAiroldi
public import ExperimentLib.Core.Exposure.ExposureMapping
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U Ω : Type*} [Fintype U] [DecidableEq U] [Fintype Ω]

/-- For [a network](hyp:g) and [an assignment map](hyp:a), the [exposure mapping](goal) sending a
design outcome and a unit to the unit's own treatment and treated degree. -/
def degExpo (g : InNbhd U) (a : Ω → U → Bool) : Ω → U → Bool × ℕ :=
  fun ω i => (a ω i, g.tdeg (a ω) i)

section Cells

variable (g : InNbhd U) (D : FiniteDesign Ω) (a : Ω → U → Bool)

omit [Fintype U] [Fintype Ω] in
lemma expoInd_degExpo (i : U) (t : Bool) (d : ℕ) (ω : Ω) :
    expoInd (degExpo g a) id i (t, d) ω = if a ω i = t ∧ g.tdeg (a ω) i = d then 1 else 0 := by
  simp [expoInd, FiniteDesign.ind, expo, degExpo]

omit [Fintype U] [Fintype Ω] in
lemma expoInd_degExpo_mul_treatInd (i : U) (t : Bool) (d : ℕ) (ω : Ω) :
    expoInd (degExpo g a) id i (t, d) ω * treatInd i (a ω)
      = if t then expoInd (degExpo g a) id i (t, d) ω else 0 := by
  rw [expoInd_degExpo]
  by_cases h : a ω i = t ∧ g.tdeg (a ω) i = d
  · simp only [if_pos h]; cases t <;> simp [treatInd, h.1]
  · simp only [if_neg h]; simp

omit [Fintype U] [Fintype Ω] in
lemma expoInd_degExpo_mul_deg (i : U) (t : Bool) (d d' : ℕ) (ω : Ω) :
    expoInd (degExpo g a) id i (t, d) ω * (if g.tdeg (a ω) i = d' then 1 else 0)
      = if d = d' then expoInd (degExpo g a) id i (t, d) ω else 0 := by
  rw [expoInd_degExpo]
  by_cases h : a ω i = t ∧ g.tdeg (a ω) i = d
  · rw [if_pos h, h.2]; simp
  · rw [if_neg h]; simp

omit [Fintype U] in
/-- A cell visited with positive design probability has positive exposure probability. -/
lemma prop_pos_of_mem {i : U} {e : Bool × ℕ} {ω : Ω} (hω : 0 < D.p ω)
    (he : degExpo g a ω i = e) : 0 < prop D (degExpo g a) id i e := by
  unfold prop FiniteDesign.Pr FiniteDesign.E
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun ω => D.p ω *
    FiniteDesign.ind (fun ω' => expo (degExpo g a) id i ω' = e) ω)
    (fun ω _ => mul_nonneg (D.p_nonneg ω) (by unfold FiniteDesign.ind; split_ifs <;> norm_num))
    (Finset.mem_univ ω))
  simpa [FiniteDesign.ind, expo, he] using hω

omit [Fintype U] in
/-- A cell with zero exposure probability is never visited on the support. -/
lemma not_mem_of_prop_eq_zero {i : U} {e : Bool × ℕ}
    (h : prop D (degExpo g a) id i e = 0) {ω : Ω} (hω : D.p ω ≠ 0) : degExpo g a ω i ≠ e :=
  fun he => (prop_pos_of_mem g D a (lt_of_le_of_ne (D.p_nonneg ω) (Ne.symm hω)) he).ne' h

end Cells

/-! ### SANIA: the unbiasedness constraints -/

section SANIA

variable (g : InNbhd U) (D : FiniteDesign Ω) (a : Ω → U → Bool)

/-- Design expectation of a linear estimator under the SANIA parametrization. -/
lemma E_linEst_saniaOut (w : Ω → U → ℝ) (α β : U → ℝ) (Γ : U → ℕ → ℝ) :
    D.E (linEst a w (saniaOut g α β Γ))
      = ∑ i, (α i * D.E (fun ω => w ω i) + β i * D.E (fun ω => w ω i * treatInd i (a ω))
        + ∑ d ∈ range (Fintype.card U),
            Γ i d * D.E (fun ω => w ω i * (if g.tdeg (a ω) i = d then 1 else 0))) := by
  have hpt : ∀ ω i, w ω i * saniaOut g α β Γ i (a ω)
      = α i * w ω i + β i * (w ω i * treatInd i (a ω))
        + ∑ d ∈ range (Fintype.card U),
            Γ i d * (w ω i * (if g.tdeg (a ω) i = d then 1 else 0)) := by
    intro ω i
    have : Γ i (g.tdeg (a ω) i)
        = ∑ d ∈ range (Fintype.card U), Γ i d * (if g.tdeg (a ω) i = d then 1 else 0) := by
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp [g.tdeg_lt_card (a ω) i]
    rw [show saniaOut g α β Γ i (a ω) = α i + β i * treatInd i (a ω) + Γ i (g.tdeg (a ω) i)
      from rfl, this, mul_add, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun d _ => by ring
  unfold linEst
  rw [D.E_congr fun ω => Finset.sum_congr rfl fun i _ => hpt ω i, FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [FiniteDesign.E_const_mul]

omit [DecidableEq U] in
lemma card_pos_of (i : U) : (0 : ℝ) < Fintype.card U := by
  exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩

/-- **Unbiasedness constraints under SANIA (§5.1.2).** [A linear estimator is unbiased for `β̄`
over SANIA iff for every unit `E[wᵢ zᵢ] = 1/n` (C1), `E[wᵢ] = 0` (C2), and
`E[wᵢ 1{dᵢᶻ = d}] = 0` for every `d ≥ 1` (C3′)](goal). -/
theorem sania_isLUE_iff (w : Ω → U → ℝ) :
    IsLUE D a (SANIA g) dirEffect w ↔ ∀ i,
      D.E (fun ω => w ω i * treatInd i (a ω)) = 1 / (Fintype.card U : ℝ) ∧
      D.E (fun ω => w ω i) = 0 ∧
      ∀ d, 1 ≤ d → D.E (fun ω => w ω i * (if g.tdeg (a ω) i = d then 1 else 0)) = 0 := by
  constructor
  · intro hw i
    have hS : ∀ α β Γ, (∀ j, Γ j 0 = 0) → SANIA g (saniaOut g α β Γ) :=
      fun α β Γ hΓ => (sania_iff _).2 ⟨α, β, Γ, hΓ, rfl⟩
    have ev : ∀ (α β : U → ℝ) (Γ : U → ℕ → ℝ), (∀ j, Γ j 0 = 0) →
        ∑ j, (α j * D.E (fun ω => w ω j) + β j * D.E (fun ω => w ω j * treatInd j (a ω))
          + ∑ d ∈ range (Fintype.card U),
            Γ j d * D.E (fun ω => w ω j * (if g.tdeg (a ω) j = d then 1 else 0)))
        = (1 / (Fintype.card U : ℝ)) * ∑ j, β j := by
      intro α β Γ hΓ
      rw [← E_linEst_saniaOut, hw _ (hS α β Γ hΓ), dirEffect_saniaOut]
    refine ⟨?_, ?_, fun d hd => ?_⟩
    · have := ev (fun _ => 0) (fun j => if j = i then 1 else 0) (fun _ _ => 0) (fun _ => rfl)
      simpa [ite_mul, Finset.sum_ite_eq'] using this
    · have := ev (fun j => if j = i then 1 else 0) (fun _ => 0) (fun _ _ => 0) (fun _ => rfl)
      simpa [ite_mul, Finset.sum_ite_eq'] using this
    · have := ev (fun _ => 0) (fun _ => 0) (fun j e => if j = i ∧ e = d then 1 else 0)
        (fun j => by simp; omega)
      by_cases hdn : d < Fintype.card U
      · have key : ∀ j, (∑ e ∈ range (Fintype.card U), (if j = i ∧ e = d then (1 : ℝ) else 0)
            * D.E (fun ω => w ω j * (if g.tdeg (a ω) j = e then 1 else 0)))
            = if j = i then D.E (fun ω => w ω i * (if g.tdeg (a ω) i = d then 1 else 0))
              else 0 := by
          intro j
          by_cases hj : j = i
          · subst hj
            simp only [true_and, ite_mul, one_mul, zero_mul, if_true]
            rw [Finset.sum_ite_eq' (range (Fintype.card U)) d]
            simp [hdn]
          · simp [hj]
        simp only [zero_mul, zero_add, key, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          Finset.sum_const_zero, mul_zero] at this
        exact this
      · have h0 : ∀ ω, g.tdeg (a ω) i ≠ d := fun ω h => hdn (h ▸ g.tdeg_lt_card (a ω) i)
        simp [h0, FiniteDesign.E]
  · intro h μ hμ
    obtain ⟨α, β, Γ, hΓ, rfl⟩ := (sania_iff _).1 hμ
    rw [E_linEst_saniaOut, dirEffect_saniaOut, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨h1, h2, h3⟩ := h i
    have hs : ∑ d ∈ range (Fintype.card U),
        Γ i d * D.E (fun ω => w ω i * (if g.tdeg (a ω) i = d then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      rcases Nat.eq_zero_or_pos d with hd | hd
      · rw [hd, hΓ, zero_mul]
      · rw [h3 d hd, mul_zero]
    rw [h1, h2, hs]; ring

/-- For [a stratum `dᵢ` per unit](hyp:d), the [degree-stratified Horvitz–Thompson
weights](goal) `(1/n)(1{zᵢ = 1, dᵢᶻ = dᵢ}/πᵢ(1, dᵢ) − 1{zᵢ = 0, dᵢᶻ = dᵢ}/πᵢ(0, dᵢ))`. -/
noncomputable def stratHT (d : U → ℕ) : Ω → U → ℝ := fun ω i =>
  (1 / (Fintype.card U : ℝ)) *
    (expoInd (degExpo g a) id i (true, d i) ω / prop D (degExpo g a) id i (true, d i)
      - expoInd (degExpo g a) id i (false, d i) ω / prop D (degExpo g a) id i (false, d i))

/-- [The stratified HT estimator is unbiased for `β̄` under SANIA](goal) whenever [both cells of
each unit's stratum have positive probability](hyp:hπ). -/
theorem stratHT_isLUE (d : U → ℕ)
    (hπ : ∀ i, 0 < prop D (degExpo g a) id i (true, d i) ∧
      0 < prop D (degExpo g a) id i (false, d i)) :
    IsLUE D a (SANIA g) dirEffect (stratHT g D a d) := by
  rw [sania_isLUE_iff]
  intro i
  obtain ⟨h1, h0⟩ := hπ i
  have hE : ∀ X : Ω → ℝ,
      D.E (fun ω => stratHT g D a d ω i * X ω)
        = (1 / (Fintype.card U : ℝ)) *
          (D.E (fun ω => expoInd (degExpo g a) id i (true, d i) ω * X ω)
              / prop D (degExpo g a) id i (true, d i)
            - D.E (fun ω => expoInd (degExpo g a) id i (false, d i) ω * X ω)
              / prop D (degExpo g a) id i (false, d i)) := by
    intro X
    unfold FiniteDesign.E
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [stratHT]; ring
  refine ⟨?_, ?_, fun d' _ => ?_⟩
  · rw [hE _]
    simp only [expoInd_degExpo_mul_treatInd, if_true, Bool.false_eq_true, if_false,
      E_expoInd]
    simp [FiniteDesign.E, h1.ne']
  · have := hE (fun _ => 1)
    simp only [mul_one] at this
    rw [this, E_expoInd, E_expoInd, div_self h1.ne', div_self h0.ne', sub_self, mul_zero]
  · rw [hE _]
    simp only [expoInd_degExpo_mul_deg]
    by_cases hdd : d i = d'
    · simp only [hdd, if_true, E_expoInd]
      rw [← hdd, div_self h1.ne', div_self h0.ne', sub_self, mul_zero]
    · simp [hdd, FiniteDesign.E]

/-- **Bridge to Aronow & Samii (M16).** With [a common stratum `d₀`](hyp:d₀) the stratified HT
estimate is [Aronow & Samii's contrast estimator `τ̂((1, d₀), (0, d₀))` for the exposure
mapping (own treatment, treated degree)](goal). -/
theorem linEst_stratHT_eq_htEffectObs (d₀ : ℕ) (μ : U → (U → Bool) → ℝ) (ω : Ω) :
    linEst a (stratHT g D a (fun _ => d₀)) μ ω
      = htEffectObs D (degExpo g a) id (fun i ω => μ i (a ω)) (true, d₀) (false, d₀) ω := by
  simp only [linEst, stratHT, htEffectObs, htTotalObs]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Proposition 5.4.** Under SANIA, [an LUE of `β̄` exists iff every unit has a treated
degree `d` at which it is treated with positive probability and in control with positive
probability](goal). -/
theorem sania_exists_lue_iff :
    (∃ w, IsLUE D a (SANIA g) dirEffect w) ↔ ∀ i, ∃ d,
      (∃ ω, 0 < D.p ω ∧ a ω i = true ∧ g.tdeg (a ω) i = d) ∧
      (∃ ω, 0 < D.p ω ∧ a ω i = false ∧ g.tdeg (a ω) i = d) := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hcon
    set S1 : ℕ → Prop := fun e => ∃ ω, 0 < D.p ω ∧ a ω i = true ∧ g.tdeg (a ω) i = e
    set α₀ : ℝ := if S1 0 then -1 else 0
    set G : ℕ → ℝ := fun e => if e = 0 then 0 else if S1 e then -α₀ - 1 else -α₀
    have hS : SANIA g (saniaOut g (fun j => if j = i then α₀ else 0)
        (fun j => if j = i then 1 else 0) (fun j e => if j = i then G e else 0)) :=
      (sania_iff _).2 ⟨_, _, _, fun j => by simp [G], rfl⟩
    have h0 := hw.target_eq_zero D a hS (fun ω hω j => ?_)
    · rw [dirEffect_saniaOut] at h0
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one] at h0
      exact absurd h0 (one_div_pos.mpr (card_pos_of i)).ne'
    · have hp : 0 < D.p ω := lt_of_le_of_ne (D.p_nonneg ω) (Ne.symm hω)
      by_cases hj : j = i
      · subst hj
        simp only [saniaOut, if_true, one_mul]
        cases ht : a ω j
        · have hS0 : ¬ S1 (g.tdeg (a ω) j) := fun h1 => hi _ h1 ω hp ht rfl
          by_cases he : g.tdeg (a ω) j = 0
          · have : ¬ S1 0 := he ▸ hS0
            simp [G, α₀, he, this, treatInd, ht]
          · simp [G, he, hS0, treatInd, ht]
        · have hS1 : S1 (g.tdeg (a ω) j) := ⟨ω, hp, ht, rfl⟩
          by_cases he : g.tdeg (a ω) j = 0
          · have : S1 0 := he ▸ hS1
            simp [G, α₀, he, this, treatInd, ht]
          · simp [G, he, hS1, treatInd, ht]
      · simp [saniaOut, hj]
  · intro h
    choose d hd using h
    refine ⟨stratHT g D a d, stratHT_isLUE g D a d fun i => ⟨?_, ?_⟩⟩
    · obtain ⟨ω, hω, ht, he⟩ := (hd i).1
      exact prop_pos_of_mem g D a hω (by simp [degExpo, ht, he])
    · obtain ⟨ω, hω, ht, he⟩ := (hd i).2
      exact prop_pos_of_mem g D a hω (by simp [degExpo, ht, he])

end SANIA

/-! ### NIA -/

section NIA

variable (g : InNbhd U) (D : FiniteDesign Ω) (a : Ω → U → Bool)

omit [Fintype U] in
lemma InNbhd.nbr_false_of_tdeg_zero {z : U → Bool} {i : U} (h : g.tdeg z i = 0) :
    ∀ j ∈ g.N i, z j = false := by
  intro j hj
  unfold InNbhd.tdeg at h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  simpa using h hj

omit [Fintype U] [Fintype Ω] in
/-- Under NIA, on the event `zᵢ = t, dᵢᶻ = 0` the outcome is the outcome at `t·eᵢ`. -/
lemma expoInd_zero_mul_of_nia {μ : U → (U → Bool) → ℝ} (hμ : NIA g μ) (i : U) (t : Bool)
    (ω : Ω) :
    expoInd (degExpo g a) id i (t, 0) ω * μ i (a ω)
      = expoInd (degExpo g a) id i (t, 0) ω * μ i (unitAlloc i t) := by
  rw [expoInd_degExpo]
  by_cases h : a ω i = t ∧ g.tdeg (a ω) i = 0
  · rw [if_pos h, hμ i (a ω) (unitAlloc i t) (by simp [h.1]) fun j hj => by
      rw [g.nbr_false_of_tdeg_zero h.2 j hj]; simp [unitAlloc, InNbhd.mem_ne hj]]
  · simp [h]

/-- [The HT estimator on the cells `(zᵢ, dᵢᶻ) = (1, 0)` and `(0, 0)` is unbiased for `β̄` under
NIA](goal) when [both cells have positive probability for every unit](hyp:hπ). -/
theorem nia_isLUE_stratHT_zero
    (hπ : ∀ i, 0 < prop D (degExpo g a) id i (true, 0) ∧
      0 < prop D (degExpo g a) id i (false, 0)) :
    IsLUE D a (NIA g) dirEffect (stratHT g D a (fun _ => 0)) := by
  intro μ hμ
  unfold linEst dirEffect
  rw [FiniteDesign.E_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h1, h0⟩ := hπ i
  have : ∀ ω, stratHT g D a (fun _ => 0) ω i * μ i (a ω)
      = (1 / (Fintype.card U : ℝ)) *
        (μ i (unitAlloc i true) / prop D (degExpo g a) id i (true, 0)
            * expoInd (degExpo g a) id i (true, 0) ω
          - μ i (unitAlloc i false) / prop D (degExpo g a) id i (false, 0)
            * expoInd (degExpo g a) id i (false, 0) ω) := by
    intro ω
    have e1 := expoInd_zero_mul_of_nia g a hμ i true ω
    have e0 := expoInd_zero_mul_of_nia g a hμ i false ω
    simp only [stratHT]
    calc _ = (1 / (Fintype.card U : ℝ)) *
          (expoInd (degExpo g a) id i (true, 0) ω * μ i (a ω) / prop D (degExpo g a) id i (true, 0)
            - expoInd (degExpo g a) id i (false, 0) ω * μ i (a ω)
              / prop D (degExpo g a) id i (false, 0)) := by ring
      _ = _ := by rw [e1, e0]; ring
  rw [D.E_congr this, FiniteDesign.E_const_mul, FiniteDesign.E_sub, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, E_expoInd, E_expoInd, div_mul_cancel₀ _ h1.ne',
    div_mul_cancel₀ _ h0.ne', unitAlloc_false]

/-- **Proposition 5.2.** Under NIA, [an LUE of `β̄` exists iff every unit is, with positive
probability, treated with no treated neighbors, and, with positive probability, in control with
no treated neighbors](goal). -/
theorem nia_exists_lue_iff :
    (∃ w, IsLUE D a (NIA g) dirEffect w) ↔ ∀ i,
      (∃ ω, 0 < D.p ω ∧ a ω i = true ∧ g.tdeg (a ω) i = 0) ∧
      (∃ ω, 0 < D.p ω ∧ a ω i = false ∧ g.tdeg (a ω) i = 0) := by
  classical
  constructor
  · rintro ⟨w, hw⟩ i
    have key : ∀ t : Bool, (∃ ω, 0 < D.p ω ∧ a ω i = t ∧ g.tdeg (a ω) i = 0) := by
      intro t
      by_contra hcon
      push Not at hcon
      let μ : U → (U → Bool) → ℝ := fun j z => if j = i ∧ z i = t ∧ g.tdeg z i = 0 then 1 else 0
      have hμ : NIA g μ := fun j z z' h1 h2 => by
        by_cases hj : j = i
        · subst hj; simp only [μ, h1, g.tdeg_congr h2]
        · simp [μ, hj]
      have h0 := hw.target_eq_zero D a hμ fun ω hω j => by
        have hp : 0 < D.p ω := lt_of_le_of_ne (D.p_nonneg ω) (Ne.symm hω)
        simp only [μ]
        rw [if_neg]
        rintro ⟨rfl, h1, h2⟩
        exact hcon ω hp h1 h2
      unfold dirEffect at h0
      have htdeg0 : g.tdeg (fun _ => false) i = 0 := g.tdeg_const_false i
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [μ, hj]) (by simp)] at h0
      have hc : Fintype.card U ≠ 0 := by have : Nonempty U := ⟨i⟩; exact Fintype.card_ne_zero
      cases t <;> simp [μ, htdeg0, g.tdeg_unitAlloc_self i true, hc] at h0
    exact ⟨key true, key false⟩
  · intro h
    refine ⟨_, nia_isLUE_stratHT_zero g D a fun i => ⟨?_, ?_⟩⟩
    · obtain ⟨ω, hω, ht, he⟩ := (h i).1
      exact prop_pos_of_mem g D a hω (by simp [degExpo, ht, he])
    · obtain ⟨ω, hω, ht, he⟩ := (h i).2
      exact prop_pos_of_mem g D a hω (by simp [degExpo, ht, he])

/-- The [neighborhood-pattern indicator](goal) `1{z_{Nᵢ} = z'_{Nᵢ}}`. -/
def nbrInd (i : U) (z' z : U → Bool) : ℝ := if ∀ j ∈ g.N i, z j = z' j then 1 else 0

lemma nbrInd_unitAlloc {i : U} {z' : U → Bool} (hz' : ∃ j ∈ g.N i, z' j = true) (b : Bool) :
    nbrInd g i z' (unitAlloc i b) = 0 := by
  obtain ⟨j, hj, hj'⟩ := hz'
  rw [nbrInd, if_neg fun h => by
    have := h j hj; simp [unitAlloc, InNbhd.mem_ne hj, hj'] at this]

omit [Fintype Ω] in
lemma linEst_single (w : Ω → U → ℝ) (i : U) (f : (U → Bool) → ℝ) (ω : Ω) :
    linEst a w (fun j z => if j = i then f z else 0) ω = w ω i * f (a ω) := by
  simp [linEst]

lemma dirEffect_single (i : U) (f : (U → Bool) → ℝ) :
    dirEffect (fun j z => if j = i then f z else 0)
      = (1 / (Fintype.card U : ℝ)) * (f (unitAlloc i true) - f (fun _ => false)) := by
  simp only [dirEffect]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- Under NIA, [unit `i`'s outcome is its outcome at the projection of `z` to `{i} ∪ Nᵢ`](goal),
written as the no-treated-neighbor value plus one correction per nonzero neighborhood pattern. -/
lemma nia_pattern_sum {μ : U → (U → Bool) → ℝ} (hμ : NIA g μ) (i : U) (z : U → Bool)
    (P : Finset (U → Bool))
    (hP : ∀ p, p ∈ P ↔ (∀ j, j ∉ g.N i → p j = false) ∧ ∃ j ∈ g.N i, p j = true) :
    μ i z = μ i (Function.update (fun _ => false) i (z i))
      + ∑ p ∈ P, nbrInd g i p z * (μ i (Function.update p i (z i))
        - μ i (Function.update (fun _ => false) i (z i))) := by
  classical
  set π : U → Bool := fun j => if j ∈ g.N i then z j else false with hπ
  have hπN : ∀ j ∈ g.N i, π j = z j := fun j hj => by simp [π, hj]
  have hind : ∀ p ∈ P, nbrInd g i p z = if p = π then 1 else 0 := fun p hp => by
    have hp0 := ((hP p).1 hp).1
    unfold nbrInd
    by_cases h : p = π
    · subst h; rw [if_pos fun j hj => (hπN j hj).symm, if_pos rfl]
    · rw [if_neg h, if_neg fun h' => h (funext fun j => ?_)]
      by_cases hj : j ∈ g.N i
      · rw [← h' j hj, hπN j hj]
      · rw [hp0 j hj]; simp [π, hj]
  have hzπ : ∀ x : U → Bool, (∀ j ∈ g.N i, x j = π j) →
      μ i z = μ i (Function.update x i (z i)) := fun x hx =>
    hμ i _ _ (by simp) fun j hj => by
      rw [Function.update_of_ne (InNbhd.mem_ne hj), hx j hj, hπN j hj]
  rw [Finset.sum_congr rfl fun p hp => by rw [hind p hp], ]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rw [hzπ π fun _ _ => rfl]; ring
  · rw [add_zero]
    refine hzπ _ fun j hj => ?_
    by_contra hne
    refine hmem ((hP π).2 ⟨fun k hk => by simp [π, hk], j, hj, ?_⟩)
    simp only [π, if_pos hj] at hne ⊢
    simpa using hne

/-- **Proposition 5.1.** Under NIA, [a linear estimator is unbiased for `β̄` iff for every unit
`E[wᵢ zᵢ] = 1/n` (C1), `E[wᵢ] = 0` (C2), and for every neighborhood pattern `z'` with a treated
neighbor `E[wᵢ 1{z_{Nᵢ} = z'_{Nᵢ}}] = 0` (C3) and `E[wᵢ zᵢ 1{z_{Nᵢ} = z'_{Nᵢ}}] = 0`
(C4)](goal). -/
theorem nia_isLUE_iff (w : Ω → U → ℝ) :
    IsLUE D a (NIA g) dirEffect w ↔ ∀ i,
      D.E (fun ω => w ω i * treatInd i (a ω)) = 1 / (Fintype.card U : ℝ) ∧
      D.E (fun ω => w ω i) = 0 ∧
      (∀ z' : U → Bool, (∃ j ∈ g.N i, z' j = true) →
        D.E (fun ω => w ω i * nbrInd g i z' (a ω)) = 0) ∧
      (∀ z' : U → Bool, (∃ j ∈ g.N i, z' j = true) →
        D.E (fun ω => w ω i * treatInd i (a ω) * nbrInd g i z' (a ω)) = 0) := by
  classical
  constructor
  · intro hw i
    -- test outcomes supported on unit `i`
    have test : ∀ f : (U → Bool) → ℝ,
        (∀ z z', z i = z' i → (∀ j ∈ g.N i, z j = z' j) → f z = f z') →
        D.E (fun ω => w ω i * f (a ω))
          = (1 / (Fintype.card U : ℝ)) * (f (unitAlloc i true) - f (fun _ => false)) := by
      intro f hf
      have hN : NIA g (fun j z => if j = i then f z else 0) := fun j z z' h1 h2 => by
        by_cases hj : j = i
        · subst hj; simp only [if_true]; exact hf z z' h1 h2
        · simp [hj]
      rw [← dirEffect_single, ← hw _ hN]
      exact D.E_congr fun ω => (linEst_single a w i f ω).symm
    have hnb : ∀ z' z z'', (∀ j ∈ g.N i, z j = z'' j) →
        nbrInd g i z' z = nbrInd g i z' z'' := fun z' z z'' h => by
      unfold nbrInd
      exact if_congr ⟨fun H j hj => (h j hj) ▸ H j hj, fun H j hj => (h j hj).symm ▸ H j hj⟩ rfl rfl
    refine ⟨?_, ?_, fun z' hz' => ?_, fun z' hz' => ?_⟩
    · rw [test (fun z => treatInd i z) fun z z' h _ => by simp [treatInd, h]]
      simp [treatInd, unitAlloc]
    · have := test (fun _ => 1) fun _ _ _ _ => rfl
      simpa using this
    · rw [test (fun z => nbrInd g i z' z) fun z z'' _ h => hnb z' z z'' h,
        nbrInd_unitAlloc g hz', ← unitAlloc_false i, nbrInd_unitAlloc g hz']
      ring
    · have := test (fun z => treatInd i z * nbrInd g i z' z) fun z z'' h1 h2 => by
        rw [hnb z' z z'' h2]; simp [treatInd, h1]
      rw [← unitAlloc_false i, nbrInd_unitAlloc g hz', nbrInd_unitAlloc g hz'] at this
      simpa [mul_assoc] using this
  · intro h μ hμ
    unfold linEst dirEffect
    rw [FiniteDesign.E_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨h1, h2, h3, h4⟩ := h i
    set P : Finset (U → Bool) := univ.filter fun p =>
      (∀ j, j ∉ g.N i → p j = false) ∧ ∃ j ∈ g.N i, p j = true with hPdef
    have hP : ∀ p, p ∈ P ↔ (∀ j, j ∉ g.N i → p j = false) ∧ ∃ j ∈ g.N i, p j = true :=
      fun p => by simp [P]
    set m : Bool → (U → Bool) → ℝ := fun b p => μ i (Function.update p i b)
    have hpt : ∀ ω, w ω i * μ i (a ω)
        = m false (fun _ => false) * w ω i
          + (m true (fun _ => false) - m false (fun _ => false)) * (w ω i * treatInd i (a ω))
          + ∑ p ∈ P, ((m false p - m false (fun _ => false)) * (w ω i * nbrInd g i p (a ω))
            + ((m true p - m true (fun _ => false)) - (m false p - m false (fun _ => false)))
              * (w ω i * treatInd i (a ω) * nbrInd g i p (a ω))) := by
      intro ω
      rw [nia_pattern_sum g hμ i (a ω) P hP]
      cases ht : a ω i
      · simp only [treatInd, ht, Bool.false_eq_true, if_false, mul_zero, zero_mul, add_zero,
          m, mul_add, Finset.mul_sum]
        ring_nf
        refine congrArg _ (Finset.sum_congr rfl fun p _ => by ring)
      · simp only [treatInd, ht, if_true, mul_one, m, mul_add, Finset.mul_sum]
        have : ∀ p ∈ P, w ω i * (nbrInd g i p (a ω) * (μ i (Function.update p i true)
              - μ i (Function.update (fun _ => false) i true)))
            = (μ i (Function.update p i false) - μ i (Function.update (fun _ => false) i false))
                * (w ω i * nbrInd g i p (a ω))
              + (μ i (Function.update p i true) - μ i (Function.update (fun _ => false) i true)
                - (μ i (Function.update p i false)
                  - μ i (Function.update (fun _ => false) i false)))
                * (w ω i * nbrInd g i p (a ω)) := fun p _ => by ring
        rw [Finset.sum_congr rfl this]
        ring
    rw [D.E_congr hpt, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul,
      FiniteDesign.E_const_mul, FiniteDesign.E_sum, h1, h2]
    rw [Finset.sum_eq_zero fun p hp => by
      rw [FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul,
        h3 p ((hP p).1 hp).2, h4 p ((hP p).1 hp).2, mul_zero, mul_zero, add_zero]]
    simp only [m, update_const_false, if_true, Bool.false_eq_true, if_false]
    ring

end NIA

/-! ### SANASIA -/

section SANASIA

variable (g : InNbhd U) (D : FiniteDesign Ω) (a : Ω → U → Bool)

lemma E_linEst_sanasiaOut (w : Ω → U → ℝ) (α β γ : U → ℝ) :
    D.E (linEst a w (sanasiaOut g α β γ))
      = ∑ i, (α i * D.E (fun ω => w ω i) + β i * D.E (fun ω => w ω i * treatInd i (a ω))
        + γ i * D.E (fun ω => w ω i * g.tdeg (a ω) i)) := by
  unfold linEst
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← FiniteDesign.E_const_mul, ← FiniteDesign.E_const_mul, ← FiniteDesign.E_const_mul,
    ← FiniteDesign.E_add, ← FiniteDesign.E_add]
  exact D.E_congr fun ω => by simp only [sanasiaOut]; ring

/-- **Unbiasedness constraints under SANASIA (§5.1.3).** [A linear estimator is unbiased for
`β̄` over SANASIA iff C1 and C2 hold for every unit and `∑ᵢ γᵢ E[wᵢ dᵢᶻ] = 0` for every `γ`
that is constant along `h`-edges](goal); taking `γ` the indicator of a connected component of
`h` gives the paper's C3″. -/
theorem sanasia_isLUE_iff (w : Ω → U → ℝ) :
    IsLUE D a (SANASIA g) dirEffect w ↔
      (∀ i, D.E (fun ω => w ω i * treatInd i (a ω)) = 1 / (Fintype.card U : ℝ) ∧
        D.E (fun ω => w ω i) = 0) ∧
      ∀ γ : U → ℝ, (∀ i i', g.ShareNbr i i' → γ i = γ i') →
        ∑ i, γ i * D.E (fun ω => w ω i * g.tdeg (a ω) i) = 0 := by
  constructor
  · intro hw
    have ev : ∀ (α β γ : U → ℝ), (∀ i i', g.ShareNbr i i' → γ i = γ i') →
        ∑ j, (α j * D.E (fun ω => w ω j) + β j * D.E (fun ω => w ω j * treatInd j (a ω))
          + γ j * D.E (fun ω => w ω j * g.tdeg (a ω) j))
        = (1 / (Fintype.card U : ℝ)) * ∑ j, β j := by
      intro α β γ hγ
      rw [← E_linEst_sanasiaOut, hw _ ((sanasia_iff _).2 ⟨α, β, γ, hγ, rfl⟩),
        dirEffect_sanasiaOut]
    refine ⟨fun i => ⟨?_, ?_⟩, fun γ hγ => ?_⟩
    · have := ev (fun _ => 0) (fun j => if j = i then 1 else 0) (fun _ => 0) (fun _ _ _ => rfl)
      simpa [ite_mul, Finset.sum_ite_eq'] using this
    · have := ev (fun j => if j = i then 1 else 0) (fun _ => 0) (fun _ => 0) (fun _ _ _ => rfl)
      simpa [ite_mul, Finset.sum_ite_eq'] using this
    · have := ev (fun _ => 0) (fun _ => 0) γ hγ
      simpa using this
  · rintro ⟨h12, h3⟩ μ hμ
    obtain ⟨α, β, γ, hγ, rfl⟩ := (sanasia_iff _).1 hμ
    rw [E_linEst_sanasiaOut, dirEffect_sanasiaOut, Finset.sum_add_distrib, h3 γ hγ, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(h12 i).1, (h12 i).2]; ring

/-- **Existence of LUEs under SANASIA (new; the paper leaves this open).** [An LUE of `β̄`
exists under SANASIA iff (i) every unit is treated with positive probability and in control
with positive probability, and (ii) for every set `K` of units closed under `h` on which each
unit's treated degree is determined by its own treatment on the support (`D₁ᵢ` if treated,
`D₀ᵢ` if not), `∑_{i ∈ K} (D₀ᵢ − D₁ᵢ) = 0`](goal). -/
theorem sanasia_exists_lue_iff [DecidableEq Ω] :
    (∃ w, IsLUE D a (SANASIA g) dirEffect w) ↔
      (∀ i, (∃ ω, 0 < D.p ω ∧ a ω i = true) ∧ (∃ ω, 0 < D.p ω ∧ a ω i = false)) ∧
      ∀ K : Finset U, (∀ i i', g.ShareNbr i i' → (i ∈ K ↔ i' ∈ K)) →
        ∀ D₀ D₁ : U → ℕ, (∀ i ∈ K, ∀ ω, 0 < D.p ω →
            g.tdeg (a ω) i = if a ω i then D₁ i else D₀ i) →
          ∑ i ∈ K, ((D₀ i : ℝ) - D₁ i) = 0 := by
  classical
  have hLUE : ∀ w, IsLUE D a (SANASIA g) dirEffect w ↔
      IsLUE D a (· ∈ sanasiaSub g) dirEffectL w := by
    intro w
    simp only [IsLUE, mem_sanasiaSub, dirEffectL_apply]
  simp only [hLUE]
  rw [exists_isLUE_iff D a (sanasiaSub g) dirEffectL]
  have hpos : ∀ ω, D.p ω ≠ 0 → 0 < D.p ω :=
    fun ω hω => lt_of_le_of_ne (D.p_nonneg ω) (Ne.symm hω)
  have hmem : ∀ α β γ, (∀ i i', g.ShareNbr i i' → γ i = γ i') →
      sanasiaOut g α β γ ∈ sanasiaSub g :=
    fun α β γ hγ => (mem_sanasiaSub g _).2 ((sanasia_iff _).2 ⟨α, β, γ, hγ, rfl⟩)
  constructor
  · intro hid
    have hβ : ∀ (α β γ : U → ℝ), (∀ i i', g.ShareNbr i i' → γ i = γ i') →
        (∀ ω, D.p ω ≠ 0 → ∀ i, sanasiaOut g α β γ i (a ω) = 0) → ∑ i, β i = 0 := by
      intro α β γ hγ h0
      have := hid _ (hmem α β γ hγ) h0
      rw [dirEffectL_apply, dirEffect_sanasiaOut] at this
      rcases isEmpty_or_nonempty U with hU | hU
      · simp [Finset.univ_eq_empty]
      · obtain ⟨i⟩ := hU
        exact (mul_eq_zero.mp this).resolve_left (one_div_pos.mpr (card_pos_of i)).ne'
    refine ⟨fun i => ⟨?_, ?_⟩, fun K hK D₀ D₁ hdet => ?_⟩
    · by_contra hcon
      push Not at hcon
      have := hβ (fun _ => 0) (fun j => if j = i then 1 else 0) (fun _ => 0)
        (fun _ _ _ => rfl) fun ω hω j => by
          by_cases hj : j = i
          · subst hj
            have : a ω j = false := by simpa using hcon ω (hpos ω hω)
            simp [sanasiaOut, treatInd, this]
          · simp [sanasiaOut, hj]
      simp at this
    · by_contra hcon
      push Not at hcon
      have := hβ (fun j => if j = i then -1 else 0) (fun j => if j = i then 1 else 0)
        (fun _ => 0) (fun _ _ _ => rfl) fun ω hω j => by
          by_cases hj : j = i
          · subst hj
            have : a ω j = true := by simpa using hcon ω (hpos ω hω)
            simp [sanasiaOut, treatInd, this]
          · simp [sanasiaOut, hj]
      simp at this
    · have := hβ (fun j => if j ∈ K then -(D₀ j : ℝ) else 0)
        (fun j => if j ∈ K then (D₀ j : ℝ) - D₁ j else 0) (fun j => if j ∈ K then 1 else 0)
        (fun i i' h => by simp only [hK i i' h]) fun ω hω j => by
          by_cases hj : j ∈ K
          · have hd := hdet j hj ω (hpos ω hω)
            simp only [sanasiaOut, if_pos hj, one_mul, hd]
            cases ht : a ω j
            · simp [treatInd, ht]
            · simp [treatInd, ht]; ring
          · simp [sanasiaOut, hj]
      rwa [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at this
  · rintro ⟨h1, h2⟩ μ hμ h0
    obtain ⟨α, β, γ, hγ, rfl⟩ := (sanasia_iff _).1 ((mem_sanasiaSub g μ).1 hμ)
    rw [dirEffectL_apply, dirEffect_sanasiaOut]
    choose ω₁ hω₁ using fun i => (h1 i).1
    choose ω₀ hω₀ using fun i => (h1 i).2
    set D₁ : U → ℕ := fun i => g.tdeg (a (ω₁ i)) i
    set D₀ : U → ℕ := fun i => g.tdeg (a (ω₀ i)) i
    have e1 : ∀ i, α i + β i + γ i * D₁ i = 0 := fun i => by
      have := h0 (ω₁ i) (hω₁ i).1.ne' i
      simpa [sanasiaOut, treatInd, (hω₁ i).2] using this
    have e0 : ∀ i, α i + γ i * D₀ i = 0 := fun i => by
      have := h0 (ω₀ i) (hω₀ i).1.ne' i
      simpa [sanasiaOut, treatInd, (hω₀ i).2] using this
    have hβi : ∀ i, β i = γ i * ((D₀ i : ℝ) - D₁ i) := fun i => by
      linear_combination e1 i - e0 i
    -- level sets of `γ`
    have hlevel : ∀ c ∈ Finset.univ.image γ,
        ∑ i ∈ Finset.univ.filter (fun i => γ i = c), β i = 0 := by
      intro c _
      rw [Finset.sum_congr rfl fun i _ => hβi i]
      by_cases hc : c = 0
      · exact Finset.sum_eq_zero fun i hi => by
          rw [(Finset.mem_filter.mp hi).2, hc, zero_mul]
      · rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
          ← Finset.mul_sum]
        refine mul_eq_zero_of_right _ (h2 _ (fun i i' h => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hγ i i' h]) D₀ D₁ ?_)
        intro i hi ω hω
        have hγi : γ i = c := (Finset.mem_filter.mp hi).2
        have := h0 ω hω.ne' i
        simp only [sanasiaOut, hγi] at this
        have hc' : (c : ℝ) ≠ 0 := hc
        cases ht : a ω i
        · have e := e0 i
          rw [hγi] at e
          simp only [treatInd, ht, Bool.false_eq_true, if_false, mul_zero, add_zero] at this
          have : (g.tdeg (a ω) i : ℝ) = D₀ i :=
            mul_left_cancel₀ hc' (by linear_combination this - e)
          simpa using this
        · have e := e1 i
          rw [hγi] at e
          simp only [treatInd, ht, if_true, mul_one] at this
          have : (g.tdeg (a ω) i : ℝ) = D₁ i :=
            mul_left_cancel₀ hc' (by linear_combination this - e)
          simpa using this
    rw [← Finset.sum_fiberwise_of_maps_to (g := γ) (t := Finset.univ.image γ)
      (fun i _ => Finset.mem_image_of_mem γ (Finset.mem_univ i)),
      Finset.sum_eq_zero hlevel, mul_zero]

/-- **§5.2, complete graph.** On the complete network, [no design supported on assignments with a
fixed number `k` of treated units admits an LUE of `β̄` under SANASIA](goal) (so none under SANIA
or NIA either): a treated unit always has `k − 1` treated neighbors and a control unit `k`. -/
theorem complete_no_lue_sanasia [DecidableEq Ω] [Nonempty U] (k : ℕ)
    (hsupp : ∀ ω, 0 < D.p ω → (Finset.univ.filter (fun j => a ω j = true)).card = k) :
    ¬ ∃ w, IsLUE D a (SANASIA ⟨fun i => Finset.univ.erase i, fun i => by simp⟩) dirEffect w := by
  classical
  intro hex
  obtain ⟨_, h2⟩ := (sanasia_exists_lue_iff _ D a).1 hex
  have := h2 Finset.univ (fun _ _ _ => by simp) (fun _ => k) (fun _ => k - 1) fun i _ ω hω => by
    have hk := hsupp ω hω
    simp only [InNbhd.tdeg]
    rw [← hk, Finset.filter_erase]
    cases ht : a ω i
    · rw [Finset.erase_eq_of_notMem (by simp [ht])]; simp
    · rw [Finset.card_erase_of_mem (by simp [ht])]; simp
  by_cases hk : k = 0
  · -- with nobody treated, (i) fails
    obtain ⟨h1, _⟩ := (sanasia_exists_lue_iff _ D a).1 hex
    obtain ⟨i⟩ := ‹Nonempty U›
    obtain ⟨ω, hω, ht⟩ := (h1 i).1
    have := hsupp ω hω
    rw [hk, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this (Finset.mem_univ i) ht
  · have hk1 : ((k : ℝ) - ((k - 1 : ℕ) : ℝ)) = 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk)]; ring
    simp only [hk1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
    exact absurd this (by exact_mod_cast Fintype.card_ne_zero)

end SANASIA

end ExperimentLib
