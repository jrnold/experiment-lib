/-
M21b: Basse & Airoldi (2018), "Limitations of design-based causal inference and A/B testing
under arbitrary and network interference", Sociological Methodology 48(1), 136–151
(doi:10.1177/0081175018782569; arXiv:1705.05752), §2 and §4.1. See
`docs/notes/basse-airoldi-proof-check.md`.

The framework (estimators see the assignment and the observed outcomes; unbiasedness for every
schedule in a class) is `ReferenceGroups.lean`. Treatment `A` is `true`, `B` is `false`; the
estimands `θ(A, B) = g(Y(A), Y(B))` are `abEstimand g`; outcomes lie in a set `𝒴`, B&A
Assumption 1 being `𝒴 = Set.Ioo 0 M`.

* **Theorem 1** (`not_unbiasedOn_of_Pr_eq_zero`): if the design never assigns everyone to `A` nor
  everyone to `B`, no estimand `g(Y(A), Y(B))` that is non-constant on `𝒴` has an unbiased
  estimator. For the global effect this is an iff under any design
  (`exists_unbiased_gate_iff_arbitrary`, from `exists_unbiased_gate_iff` with `Gᵢ = univ`).
  CRD instance: `not_unbiasedOn_crd`.
* **Proposition 1**: under *any* design, an unbiasedly estimable `g(Y(A), Y(B))` is additive
  (`estimand_additive_of_unbiasedOn`, stronger than the paper, which states it for the Bernoulli
  design); under the Bernoulli design the unbiased estimators of an additive estimand are exactly
  `C(Z) + 2ᴺ 1(Z = A) θ₁(A) + 2ᴺ 1(Z = B) θ₂(B)` with `∑ C = 0` (`unbiasedOn_additive_iff`). Both
  rest on `unbiasedOn_separable_iff`, a characterization for any full-support design.
* **Example 2 is off by `2ᴺ`**: the printed "only unbiased estimator" `Ȳ(A)1(Z = A) −
  Ȳ(B)1(Z = B)` has mean `τ/2ᴺ` (`E_gateEstPrinted`, `not_unbiasedOn_gateEstPrinted`); with the
  factor `2ᴺ` it is unbiased (`unbiasedOn_gateEstCorrected`).
* **Proposition 3** (§4.1, average primary effect): the main-text form `C(Z) + (2ᴺ/N) ∑ᵢ
  1(Z = Z⁽ⁱ⁾)
  Yᵢ(Z⁽ⁱ⁾)` is right (`unbiasedOn_primaryEffect_iff`); the appendix restatement without `1/N`
  has mean `N·θ` (`E_singletonPrimaryEst`, `not_unbiasedOn_primaryEstAppendix`).
* **Theorem 2, corrected** (`mse_lower_bound`, `prob_error_lower_bound`): for any design,
  estimator and estimand attaining `u` and `v` on `𝒴`, some schedule has
  `MSE ≥ (1 − Pr(Z = A) − Pr(Z = B))·((v − u)/2)²` and
  `Pr(|θ̂ − θ| ≥ (v − u)/2) ≥ (1 − Pr(Z = A) − Pr(Z = B))/2`. The paper's proof takes the estimator
  to be one constant on the uninformative assignments; estimators that depend on `Z` (such as the
  difference in means) need the averaging step here. Paper's statement: true for CRD
  (`exists_mse_ge_crd`, with `M²/4`) and for the Bernoulli design when `N ≥ 2` (`exists_mse_ge_bd`),
  **false for the Bernoulli design with `N = 1`** (`mse_lower_bound_fails_bd_one`: worst-case MSE
  `≤ M²/16`).
* A/B testing: for the global effect with outcomes in `(0, M)` the error is at least `M − δ` with
  probability at least `(1 − Pr(Z = A) − Pr(Z = B))/2` for some schedule (`gate_error_lower_bound`),
  for every `N ≥ 2` (`no_consistent_gate_estimator`); under complete randomization the difference in
  means can be identically `0` while `τ = M − δ` (`dim_blind_crd`), although it is unbiased
  under no interference (Causalean `unbiased_diffInMeans`).
-/
module

public import ExperimentLib.Core.Model.ReferenceGroups
public import Causalean.Experimentation.DesignBased.Estimators.DifferenceInMeans
public import Causalean.Experimentation.TwoStageInterference.CompleteRandomization

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

section Setup

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [estimand `θ(A, B) = g(Y(A), Y(B))`](goal) of [a function `g` of the all-`A` and all-`B`
outcome vectors](hyp:g) at [a schedule](hyp:μ). -/
def abEstimand (g : (U → ℝ) → (U → ℝ) → ℝ) (μ : U → (U → Bool) → ℝ) : ℝ :=
  g (fun i => μ i fun _ => true) (fun i => μ i fun _ => false)

/-- [Every coordinate of the vector](hyp:y) [lies in the set](hyp:𝒴) ([the condition](goal)). -/
def BoxVec (𝒴 : Set ℝ) (y : U → ℝ) : Prop := ∀ i, y i ∈ 𝒴

/-- The schedule whose outcome vector is [`ya`](hyp:ya) at `Z = A`, [`yb`](hyp:yb) at `Z = B`
and [`f`](hyp:f) at every other assignment ([the schedule](goal)). -/
def abSched (f ya yb : U → ℝ) : U → (U → Bool) → ℝ := fun i z =>
  if z = (fun _ => true) then ya i else if z = (fun _ => false) then yb i else f i

omit [Fintype U] [DecidableEq U] in
lemma allTrue_ne_allFalse [Nonempty U] : (fun _ : U => true) ≠ (fun _ => false) := fun h => by
  have := congrFun h (Classical.arbitrary U); simp at this

omit [DecidableEq U] in
lemma inSet_abSched {𝒴 : Set ℝ} {f ya yb : U → ℝ} (hf : BoxVec 𝒴 f) (ha : BoxVec 𝒴 ya)
    (hb : BoxVec 𝒴 yb) : InSet 𝒴 (abSched f ya yb) := by
  intro i z; unfold abSched; split_ifs <;> [exact ha i; exact hb i; exact hf i]

omit [DecidableEq U] in
lemma abEstimand_abSched [Nonempty U] (g : (U → ℝ) → (U → ℝ) → ℝ) (f ya yb : U → ℝ) :
    abEstimand g (abSched f ya yb) = g ya yb := by
  unfold abEstimand abSched
  simp only [if_true, if_neg (allTrue_ne_allFalse (U := U)).symm]

omit [DecidableEq U] in
lemma abSched_of_ne {f ya yb : U → ℝ} {z : U → Bool} (hA : z ≠ fun _ => true)
    (hB : z ≠ fun _ => false) (i : U) : abSched f ya yb i z = f i := by
  unfold abSched; rw [if_neg hA, if_neg hB]

omit [Fintype U] [DecidableEq U] in
lemma funext_of_isEmpty (h : IsEmpty U) (x y : U → ℝ) : x = y := funext fun i => h.elim i

end Setup

/-! ### Theorem 1 -/

section Theorem1

variable {U : Type*} [Fintype U] [DecidableEq U] {Ω : Type*} [Fintype Ω]

omit [DecidableEq U] in
/-- **Basse & Airoldi, Theorem 1.** Let [the design never assign everyone to `A`](hyp:hA) nor
[everyone to `B`](hyp:hB), and let [the estimand `g(Y(A), Y(B))` be non-constant on outcomes in
`𝒴`](hyp:hg). Then under arbitrary interference [no estimator is unbiased for it](goal): the two
schedules that differ only at `Z = A` and `Z = B` give the same observed data. -/
theorem not_unbiasedOn_of_Pr_eq_zero (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (hA : D.Pr (fun ω => a ω = fun _ => true) = 0) (hB : D.Pr (fun ω => a ω = fun _ => false) = 0)
    {𝒴 : Set ℝ} (g : (U → ℝ) → (U → ℝ) → ℝ)
    (hg : ∃ ya yb ya' yb', BoxVec 𝒴 ya ∧ BoxVec 𝒴 yb ∧ BoxVec 𝒴 ya' ∧ BoxVec 𝒴 yb' ∧
      g ya yb ≠ g ya' yb')
    (T : Ω → (U → ℝ) → ℝ) : ¬ UnbiasedOn D a {μ | InSet 𝒴 μ} (abEstimand g) T := by
  obtain ⟨ya, yb, ya', yb', ha, hb, ha', hb', hne⟩ := hg
  rcases isEmpty_or_nonempty U with hU | hU
  · exact absurd (by rw [funext_of_isEmpty hU ya ya', funext_of_isEmpty hU yb yb']) hne
  refine not_unbiasedOn_of_agree D a (μ := abSched ya ya yb) (μ' := abSched ya ya' yb')
    (inSet_abSched ha ha hb) (inSet_abSched ha ha' hb') (fun ω hω i => ?_) ?_ T
  · rw [abSched_of_ne (not_of_Pr_eq_zero D _ hA hω) (not_of_Pr_eq_zero D _ hB hω),
      abSched_of_ne (not_of_Pr_eq_zero D _ hA hω) (not_of_Pr_eq_zero D _ hB hω)]
  · rwa [abEstimand_abSched, abEstimand_abSched]

/-- **Theorem 1 for the global effect, as an iff.** Under arbitrary interference, for [any
design](hyp:D) and [outcome set with two points](hyp:h₀,h₁,hne), [the global effect has an
unbiased estimator iff both `Z = A` and `Z = B` have positive probability](goal). -/
theorem exists_unbiased_gate_iff_arbitrary [Nonempty U] (D : FiniteDesign Ω) (a : Ω → U → Bool)
    {𝒴 : Set ℝ} {y₀ y₁ : ℝ} (h₀ : y₀ ∈ 𝒴) (h₁ : y₁ ∈ 𝒴) (hne : y₀ ≠ y₁) :
    (∃ T, UnbiasedOn D a {μ | InSet 𝒴 μ} gate T) ↔
      D.Pr (fun ω => a ω = fun _ => true) ≠ 0 ∧ D.Pr (fun ω => a ω = fun _ => false) ≠ 0 := by
  have hcl : grpClass (fun _ : U => Finset.univ) 𝒴 = {μ | InSet 𝒴 μ} := by
    ext μ; exact ⟨fun h => h.2, fun h => ⟨respectsGroups_univ μ, h⟩⟩
  have hx : ∀ (x : Bool) (i : U), expProb D a (grpExp (fun _ => Finset.univ) x) i
      = D.Pr (fun ω => a ω = fun _ => x) := fun x i =>
    D.Pr_congr _ _ fun ω => ⟨fun h => funext fun j => h j (mem_univ j), fun h j _ => by rw [h]⟩
  rw [← hcl, exists_unbiased_gate_iff D a _ h₀ h₁ hne]
  simp only [hx]
  exact ⟨fun h => h (Classical.arbitrary U), fun h _ => h⟩

/-- The unit-level assignment of complete randomization: `i` is treated iff `i ∈ S`
(Causalean's `crdToBoolOn`). -/
abbrev crdAssign (n₁ : ℕ) : {S : Finset U // S.card = n₁} → U → Bool :=
  Causalean.Experimentation.TwoStageInterference.crdToBoolOn n₁

omit [DecidableEq U] in
lemma Pr_eq_zero_of_forall_not (D : FiniteDesign Ω) (A : Ω → Prop) [DecidablePred A]
    (h : ∀ ω, ¬ A ω) : D.Pr A = 0 := by
  unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
  simp [h]

/-- Complete randomization with [`0 < n₁ < N`](hyp:h0,hN) [never treats everyone and never treats
no one](goal). -/
theorem crd_Pr_all (n₁ : ℕ) (h0 : 0 < n₁) (hN : n₁ < Fintype.card U) :
    (completeRandomization n₁ hN.le).Pr (fun S => crdAssign n₁ S = fun _ => true) = 0 ∧
      (completeRandomization n₁ hN.le).Pr (fun S => crdAssign n₁ S = fun _ => false) = 0 := by
  constructor <;> refine Pr_eq_zero_of_forall_not _ _ fun S h => ?_
  · have hS : S.1 = Finset.univ := Finset.eq_univ_of_forall fun i => by
      simpa [crdAssign, Causalean.Experimentation.TwoStageInterference.crdToBoolOn] using
        congrFun h i
    have := S.2; rw [hS, Finset.card_univ] at this; omega
  · have hS : S.1 = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      simpa [crdAssign, Causalean.Experimentation.TwoStageInterference.crdToBoolOn, hi] using
        congrFun h i
    have := S.2; rw [hS, Finset.card_empty] at this; omega

/-- **Theorem 1 under complete randomization** with [`0 < N_A < N`](hyp:h0,hN), for [any estimand
non-constant on `𝒴`](hyp:hg): [no unbiased estimator exists](goal). -/
theorem not_unbiasedOn_crd (n₁ : ℕ) (h0 : 0 < n₁) (hN : n₁ < Fintype.card U) {𝒴 : Set ℝ}
    (g : (U → ℝ) → (U → ℝ) → ℝ)
    (hg : ∃ ya yb ya' yb', BoxVec 𝒴 ya ∧ BoxVec 𝒴 yb ∧ BoxVec 𝒴 ya' ∧ BoxVec 𝒴 yb' ∧
      g ya yb ≠ g ya' yb')
    (T : {S : Finset U // S.card = n₁} → (U → ℝ) → ℝ) :
    ¬ UnbiasedOn (completeRandomization n₁ hN.le) (crdAssign n₁) {μ | InSet 𝒴 μ}
      (abEstimand g) T :=
  not_unbiasedOn_of_Pr_eq_zero _ _ (crd_Pr_all n₁ h0 hN).1 (crd_Pr_all n₁ h0 hN).2 g hg T

end Theorem1

/-! ### Proposition 1: only additive estimands are estimable -/

section Prop1

variable {U : Type*} [Fintype U] [DecidableEq U] {Ω : Type*} [Fintype Ω]

omit [DecidableEq U] in
/-- **Basse & Airoldi, Proposition 1 (second part), for any design.** If [some estimator is
unbiased for `g(Y(A), Y(B))` over outcomes in `𝒴`](hyp:hT), then [`g` satisfies the rectangle
identity on `𝒴`](goal) `g(a, b) + g(f, f) = g(a, f) + g(f, b)`, i.e. it is additive:
`g(a, b) = θ₁(a) + θ₂(b)` with `θ₁ = g(·, f)`, `θ₂ = g(f, ·) − g(f, f)`. The paper states this for
the Bernoulli design; it holds for every design. -/
theorem estimand_additive_of_unbiasedOn (D : FiniteDesign Ω) (a : Ω → U → Bool) {𝒴 : Set ℝ}
    {g : (U → ℝ) → (U → ℝ) → ℝ} {T : Ω → (U → ℝ) → ℝ}
    (hT : UnbiasedOn D a {μ | InSet 𝒴 μ} (abEstimand g) T) {ya yb f : U → ℝ}
    (ha : BoxVec 𝒴 ya) (hb : BoxVec 𝒴 yb) (hf : BoxVec 𝒴 f) :
    g ya yb + g f f = g ya f + g f yb := by
  rcases isEmpty_or_nonempty U with hU | hU
  · rw [funext_of_isEmpty hU ya f, funext_of_isEmpty hU yb f]
  have e : ∀ x w : U → ℝ, BoxVec 𝒴 x → BoxVec 𝒴 w →
      D.E (estimate a T (abSched f x w)) = g x w := fun x w hx hw => by
    rw [hT _ (inSet_abSched hf hx hw), abEstimand_abSched]
  rw [← e ya yb ha hb, ← e f f hf hf, ← e ya f ha hf, ← e f yb hf hb, ← FiniteDesign.E_add,
    ← FiniteDesign.E_add]
  refine D.E_congr fun ω => ?_
  unfold estimate obs abSched
  by_cases hA : a ω = fun _ => true
  · simp [hA]
  · by_cases hB : a ω = fun _ => false
    · simp [hB, (allTrue_ne_allFalse (U := U)).symm]; ring
    · simp [hA, hB]

omit [DecidableEq U] in
/-- **Proposition 1, contrapositive.** If [`g` is not additive on `𝒴`](hyp:hg), [no estimator is
unbiased for `g(Y(A), Y(B))` under any design](goal). -/
theorem not_unbiased_of_not_additive (D : FiniteDesign Ω) (a : Ω → U → Bool) {𝒴 : Set ℝ}
    {g : (U → ℝ) → (U → ℝ) → ℝ}
    (hg : ∃ ya yb f, BoxVec 𝒴 ya ∧ BoxVec 𝒴 yb ∧ BoxVec 𝒴 f ∧
      g ya yb + g f f ≠ g ya f + g f yb)
    (T : Ω → (U → ℝ) → ℝ) : ¬ UnbiasedOn D a {μ | InSet 𝒴 μ} (abEstimand g) T := fun hT => by
  obtain ⟨ya, yb, f, ha, hb, hf, hne⟩ := hg
  exact hne (estimand_additive_of_unbiasedOn D a hT ha hb hf)

/-- The schedule equal to [`y`](hyp:y) at [the assignment `z₀`](hyp:z₀) and to [`f`](hyp:f)
elsewhere ([the schedule](goal)). -/
def sliceSched (f : U → ℝ) (z₀ : U → Bool) (y : U → ℝ) : U → (U → Bool) → ℝ :=
  fun i z => if z = z₀ then y i else f i

omit [DecidableEq U] in
lemma inSet_sliceSched {𝒴 : Set ℝ} {f y : U → ℝ} (hf : BoxVec 𝒴 f) (hy : BoxVec 𝒴 y)
    (z₀ : U → Bool) : InSet 𝒴 (sliceSched f z₀ y) := by
  intro i z; unfold sliceSched; split_ifs <;> [exact hy i; exact hf i]

/-- Sum over assignments of a slice schedule: only the slice `z₀` changes. -/
lemma sum_sliceSched (F : (U → Bool) → (U → ℝ) → ℝ) (f : U → ℝ) (z₀ : U → Bool) (y : U → ℝ) :
    ∑ z, F z (fun i => sliceSched f z₀ y i z) = ∑ z, F z f + (F z₀ y - F z₀ f) := by
  rw [← Finset.add_sum_erase _ _ (mem_univ z₀), ← Finset.add_sum_erase _ _ (mem_univ z₀)]
  have h1 : (fun i => sliceSched f z₀ y i z₀) = y := funext fun i => by simp [sliceSched]
  have h2 : ∀ z ∈ univ.erase z₀, F z (fun i => sliceSched f z₀ y i z) = F z f := fun z hz => by
    have : (fun i => sliceSched f z₀ y i z) = f :=
      funext fun i => by simp [sliceSched, (Finset.mem_erase.mp hz).1]
    rw [this]
  rw [h1, Finset.sum_congr rfl h2]; ring

/-- **Unbiased estimators of a separable estimand.** Under [a design on assignments with full
support](hyp:hD), with [a reference outcome vector in `𝒴`](hyp:hf), [`T` is unbiased for
`θ(μ) = ∑_z φ_z(Y(z))` over outcomes in `𝒴` iff `T(z, y) = C(z) + φ_z(y)/p(z)` on `𝒴` for some
`C` with `∑_z p(z) C(z) = 0`](goal). B&A Propositions 1 and 3 are instances. -/
theorem unbiasedOn_separable_iff (D : FiniteDesign (U → Bool)) (hD : ∀ z, D.p z ≠ 0)
    {𝒴 : Set ℝ} {f : U → ℝ} (hf : BoxVec 𝒴 f) (φ : (U → Bool) → (U → ℝ) → ℝ)
    (T : (U → Bool) → (U → ℝ) → ℝ) :
    UnbiasedOn D (fun z => z) {μ | InSet 𝒴 μ} (fun μ => ∑ z, φ z (fun i => μ i z)) T ↔
      ∃ C : (U → Bool) → ℝ, ∑ z, D.p z * C z = 0 ∧
        ∀ z y, BoxVec 𝒴 y → T z y = C z + φ z y / D.p z := by
  have hE : ∀ μ : U → (U → Bool) → ℝ,
      D.E (estimate (fun z => z) T μ) = ∑ z, D.p z * T z (fun i => μ i z) := fun _ => rfl
  constructor
  · intro hT
    have h0 := hT (fun i _ => f i) fun i _ => hf i
    rw [hE] at h0
    refine ⟨fun z => T z f - φ z f / D.p z, ?_, fun z₀ y hy => ?_⟩
    · have : ∀ z, D.p z * (T z f - φ z f / D.p z) = D.p z * T z f - φ z f := fun z => by
        field_simp [hD z]
      simp only [this, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h0
    · have h1 := hT (sliceSched f z₀ y) (inSet_sliceSched hf hy z₀)
      dsimp only at h1
      rw [hE, sum_sliceSched (fun z v => D.p z * T z v), sum_sliceSched φ] at h1
      have h0' : ∑ z, D.p z * T z f = ∑ z, φ z f := h0
      rw [h0'] at h1
      have : D.p z₀ * T z₀ y - D.p z₀ * T z₀ f = φ z₀ y - φ z₀ f := by linarith
      field_simp [hD z₀]
      linear_combination this
  · rintro ⟨C, hC, hTC⟩ μ hμ
    rw [hE]
    have : ∀ z, D.p z * T z (fun i => μ i z) = D.p z * C z + φ z (fun i => μ i z) := fun z => by
      rw [hTC z _ fun i => hμ i z]; field_simp [hD z]
    simp only [this, Finset.sum_add_distrib, hC, zero_add]

/-- The [Bernoulli design with probability `1/2`](goal) (B&A's BD) on assignments of `U`. -/
noncomputable abbrev bd (U : Type*) [Fintype U] [DecidableEq U] : FiniteDesign (U → Bool) :=
  design (C := U) (1 / 2) (by norm_num) (by norm_num)

/-- Every assignment has probability `2⁻ᴺ` under the Bernoulli design. -/
lemma bd_p (z : U → Bool) : (bd U).p z = (1 / 2) ^ Fintype.card U := by
  have hc : ∀ b : Bool, cond b (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 := by intro b; cases b <;> norm_num
  change ∏ i, cond (z i) (1 / 2 : ℝ) (1 - 1 / 2) = _
  simp only [hc, Finset.prod_const, Finset.card_univ]

lemma bd_p_ne (z : U → Bool) : (bd U).p z ≠ 0 := by rw [bd_p]; positivity

lemma bd_E (X : (U → Bool) → ℝ) : (bd U).E X = (1 / 2) ^ Fintype.card U * ∑ z, X z := by
  unfold FiniteDesign.E; simp only [bd_p, Finset.mul_sum]

/-- **Basse & Airoldi, Proposition 1.** Under the Bernoulli design, with [`N ≥ 1`](hyp:U) and
[a reference outcome vector in `𝒴`](hyp:hf), [an estimator is unbiased for the additive estimand
`θ₁(Y(A)) + θ₂(Y(B))` iff on `𝒴` it is `C(Z) + 2ᴺ 1(Z = A) θ₁(Y(A)) + 2ᴺ 1(Z = B) θ₂(Y(B))`
with `∑_Z C(Z) = 0`](goal). -/
theorem unbiasedOn_additive_iff {𝒴 : Set ℝ} {f : U → ℝ} (hf : BoxVec 𝒴 f)
    (g₁ g₂ : (U → ℝ) → ℝ) (T : (U → Bool) → (U → ℝ) → ℝ) :
    UnbiasedOn (bd U) (fun z => z) {μ | InSet 𝒴 μ} (abEstimand fun ya yb => g₁ ya + g₂ yb) T ↔
      ∃ C : (U → Bool) → ℝ, ∑ z, C z = 0 ∧ ∀ z y, BoxVec 𝒴 y →
        T z y = C z + 2 ^ Fintype.card U * (if z = (fun _ => true) then g₁ y else 0)
          + 2 ^ Fintype.card U * (if z = (fun _ => false) then g₂ y else 0) := by
  set φ : (U → Bool) → (U → ℝ) → ℝ := fun z y =>
    (if z = (fun _ => true) then g₁ y else 0) + (if z = (fun _ => false) then g₂ y else 0)
  have hθ : (abEstimand fun ya yb => g₁ ya + g₂ yb) = fun μ => ∑ z, φ z (fun i => μ i z) := by
    funext μ
    simp only [φ, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true, abEstimand]
  have h2 : (2 : ℝ) ^ Fintype.card U * (1 / 2) ^ Fintype.card U = 1 := by
    rw [← mul_pow]; norm_num
  rw [hθ, unbiasedOn_separable_iff (bd U) bd_p_ne hf φ T]
  simp only [bd_p]
  refine exists_congr fun C => and_congr ?_ (forall_congr' fun z => forall_congr' fun y =>
    imp_congr_right fun _ => ?_)
  · rw [← Finset.mul_sum]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (by positivity), fun h => by rw [h, mul_zero]⟩
  · rw [show φ z y / (1 / 2) ^ Fintype.card U = 2 ^ Fintype.card U * φ z y by
      rw [one_div, inv_pow, div_inv_eq_mul]; ring]
    simp only [φ]; ring_nf

end Prop1

/-! ### Example 2: the missing factor `2ᴺ` -/

section Example2

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [mean of a vector](goal) [`y`](hyp:y). -/
noncomputable def vmean (y : U → ℝ) : ℝ := (∑ i, y i) / (Fintype.card U : ℝ)

omit [DecidableEq U] in
/-- The global effect is the additive estimand `Ȳ(A) − Ȳ(B)`. -/
lemma gate_eq_abEstimand (μ : U → (U → Bool) → ℝ) :
    gate μ = abEstimand (fun ya yb => vmean ya + -vmean yb) μ := by
  unfold gate abEstimand vmean; rw [Finset.sum_sub_distrib]; ring

/-- The [estimator printed in Example 2](goal): `Ȳ(A)` if `Z = A`, `−Ȳ(B)` if `Z = B`, else `0`,
as a function of [the assignment](hyp:z) and [the observed outcomes](hyp:y). -/
noncomputable def gateEstPrinted (z : U → Bool) (y : U → ℝ) : ℝ :=
  if z = (fun _ => true) then vmean y else if z = (fun _ => false) then -vmean y else 0

/-- [Example 2 corrected](goal): the printed estimator times `2ᴺ`. -/
noncomputable def gateEstCorrected (z : U → Bool) (y : U → ℝ) : ℝ :=
  2 ^ Fintype.card U * gateEstPrinted z y

/-- Under the Bernoulli design [the printed Example 2 estimator has mean `τ/2ᴺ`](goal) for
[every schedule](hyp:μ) ([`N ≥ 1`](hyp:U)). -/
theorem E_gateEstPrinted [Nonempty U] (μ : U → (U → Bool) → ℝ) :
    (bd U).E (estimate (fun z => z) gateEstPrinted μ) = (1 / 2) ^ Fintype.card U * gate μ := by
  rw [bd_E, gate_eq_abEstimand]
  congr 1
  unfold estimate gateEstPrinted abEstimand
  rw [← Finset.add_sum_erase _ _ (mem_univ (fun _ => true)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨(allTrue_ne_allFalse (U := U)).symm,
      mem_univ (fun _ => false)⟩)]
  rw [Finset.sum_eq_zero fun z hz => by
    rw [if_neg (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1,
      if_neg (Finset.mem_erase.mp hz).1]]
  simp only [if_true, if_neg (allTrue_ne_allFalse (U := U)).symm]
  unfold obs
  ring

/-- **Example 2 as printed is biased.** For [`N ≥ 1`](hyp:U) and [an outcome set with two
points](hyp:h₀,h₁,hne), [the printed estimator is not unbiased for `Ȳ(A) − Ȳ(B)` under the
Bernoulli design](goal). -/
theorem not_unbiasedOn_gateEstPrinted [Nonempty U] {𝒴 : Set ℝ} {y₀ y₁ : ℝ} (h₀ : y₀ ∈ 𝒴)
    (h₁ : y₁ ∈ 𝒴) (hne : y₀ ≠ y₁) :
    ¬ UnbiasedOn (bd U) (fun z => z) {μ | InSet 𝒴 μ} gate gateEstPrinted := by
  intro hT
  set μ := abSched (fun _ : U => y₀) (fun _ => y₁) (fun _ => y₀)
  have hμ := hT μ (inSet_abSched (fun _ => h₀) (fun _ => h₁) (fun _ => h₀))
  rw [E_gateEstPrinted] at hμ
  have hg : gate μ = y₁ - y₀ := by
    rw [gate_eq_abEstimand, abEstimand_abSched]
    unfold vmean
    have : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp; ring
  rw [hg] at hμ
  have hlt : (1 / 2 : ℝ) ^ Fintype.card U < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) Fintype.card_ne_zero
  have hd : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  have : ((1 / 2 : ℝ) ^ Fintype.card U - 1) * (y₁ - y₀) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact hd h

/-- **Example 2 corrected.** With the factor `2ᴺ`, [the estimator is unbiased for `Ȳ(A) − Ȳ(B)`
under the Bernoulli design for every schedule](goal) ([`N ≥ 1`](hyp:U)). -/
theorem unbiasedOn_gateEstCorrected [Nonempty U] (𝒴 : Set ℝ) :
    UnbiasedOn (bd U) (fun z => z) {μ | InSet 𝒴 μ} gate gateEstCorrected := fun μ _ => by
  have : estimate (fun z => z) gateEstCorrected μ
      = fun z => 2 ^ Fintype.card U * estimate (fun z => z) gateEstPrinted μ z := rfl
  rw [this, FiniteDesign.E_const_mul, E_gateEstPrinted, ← mul_assoc, ← mul_pow]
  norm_num

end Example2

/-! ### Proposition 3 (§4.1): the average primary effect -/

section Prop3

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- [The assignment `Z⁽ⁱ⁾`](goal): only [unit `i`](hyp:i) is treated. -/
def onlyAt (i : U) : U → Bool := fun j => decide (j = i)

/-- The [average primary effect](goal) `θ = (1/N) ∑ᵢ Yᵢ(Z⁽ⁱ⁾)` of [a schedule](hyp:μ). -/
noncomputable def primaryEffect (μ : U → (U → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, μ i (onlyAt i)

/-- **Basse & Airoldi, Proposition 3 (main text).** Under the Bernoulli design, with [a
reference outcome vector in `𝒴`](hyp:hf), [the unbiased estimators of the average primary effect
are exactly `C(Z) + (2ᴺ/N) ∑ᵢ 1(Z = Z⁽ⁱ⁾) Yᵢ` on `𝒴` with `∑_Z C(Z) = 0`](goal). -/
theorem unbiasedOn_primaryEffect_iff {𝒴 : Set ℝ} {f : U → ℝ} (hf : BoxVec 𝒴 f)
    (T : (U → Bool) → (U → ℝ) → ℝ) :
    UnbiasedOn (bd U) (fun z => z) {μ | InSet 𝒴 μ} primaryEffect T ↔
      ∃ C : (U → Bool) → ℝ, ∑ z, C z = 0 ∧ ∀ z y, BoxVec 𝒴 y →
        T z y = C z + 2 ^ Fintype.card U / (Fintype.card U : ℝ) *
          ∑ i, (if z = onlyAt i then y i else 0) := by
  set φ : (U → Bool) → (U → ℝ) → ℝ := fun z y =>
    (1 / (Fintype.card U : ℝ)) * ∑ i, (if z = onlyAt i then y i else 0)
  have hθ : (primaryEffect : (U → (U → Bool) → ℝ) → ℝ) = fun μ => ∑ z, φ z (fun i => μ i z) := by
    funext μ
    simp only [φ, primaryEffect, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', mem_univ, if_true]
  rw [hθ, unbiasedOn_separable_iff (bd U) bd_p_ne hf φ T]
  simp only [bd_p]
  refine exists_congr fun C => and_congr ?_ (forall_congr' fun z => forall_congr' fun y =>
    imp_congr_right fun _ => ?_)
  · rw [← Finset.mul_sum]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (by positivity), fun h => by rw [h, mul_zero]⟩
  · simp only [φ]
    rw [show (1 / 2 : ℝ) ^ Fintype.card U = 1 / 2 ^ Fintype.card U by rw [one_div_pow]]
    field_simp

/-- [The appendix restatement of Proposition 3](goal) (`2ᴺ` in place of `2ᴺ/N`, `C = 0`), as a
function of [the assignment](hyp:z) and [the observed outcomes](hyp:y). -/
noncomputable def singletonPrimaryEst (z : U → Bool) (y : U → ℝ) : ℝ :=
  2 ^ Fintype.card U * ∑ i, (if z = onlyAt i then y i else 0)

/-- Under the Bernoulli design [the appendix estimator has mean `N·θ`](goal). -/
theorem E_singletonPrimaryEst [Nonempty U] (μ : U → (U → Bool) → ℝ) :
    (bd U).E (estimate (fun z => z) singletonPrimaryEst μ) =
        (Fintype.card U : ℝ) * primaryEffect μ := by
  rw [bd_E]
  unfold estimate singletonPrimaryEst primaryEffect obs
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', mem_univ, if_true]
  have : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, ← mul_pow]; field_simp; norm_num

/-- **The appendix version of Proposition 3 is biased** when [`N ≥ 2`](hyp:hN) and [`𝒴` contains
a nonzero point](hyp:h₁,hy): [it is not unbiased for the average primary effect](goal). -/
theorem not_unbiasedOn_primaryEstAppendix (hN : 2 ≤ Fintype.card U) {𝒴 : Set ℝ} {y₁ : ℝ}
    (h₁ : y₁ ∈ 𝒴) (hy : y₁ ≠ 0) :
    ¬ UnbiasedOn (bd U) (fun z => z) {μ | InSet 𝒴 μ} primaryEffect singletonPrimaryEst := by
  intro hT
  have : Nonempty U := (Fintype.card_pos_iff (α := U)).mp (by omega)
  have h := hT (fun _ _ => y₁) fun _ _ => h₁
  rw [E_singletonPrimaryEst] at h
  have hθ : primaryEffect (U := U) (fun _ _ => y₁) = y₁ := by
    unfold primaryEffect
    have : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  rw [hθ] at h
  have hN' : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN
  have : ((Fintype.card U : ℝ) - 1) * y₁ = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · linarith
  · exact hy h'

end Prop3

/-! ### Theorem 2, corrected: worst-case error bounded away from zero -/

section Theorem2

variable {U : Type*} [Fintype U] [DecidableEq U] {Ω : Type*} [Fintype Ω]

omit [DecidableEq U] in
/-- `Pr(Z ∉ {A, B}) ≥ 1 − Pr(Z = A) − Pr(Z = B)`. -/
lemma Pr_uninformative_ge (D : FiniteDesign Ω) (a : Ω → U → Bool) :
    1 - D.Pr (fun ω => a ω = fun _ => true) - D.Pr (fun ω => a ω = fun _ => false)
      ≤ D.Pr (fun ω => a ω ≠ (fun _ => true) ∧ a ω ≠ fun _ => false) := by
  have h := FiniteDesign.E_mono D (X := fun _ => (1 : ℝ))
    (Y := fun ω => FiniteDesign.ind (fun ω => a ω ≠ (fun _ => true) ∧ a ω ≠ fun _ => false) ω
      + FiniteDesign.ind (fun ω => a ω = fun _ => true) ω
      + FiniteDesign.ind (fun ω => a ω = fun _ => false) ω) fun ω => by
    unfold FiniteDesign.ind
    by_cases hA : a ω = fun _ => true <;> by_cases hB : a ω = fun _ => false <;>
      simp [hA, hB] <;> split_ifs <;> norm_num
  rw [FiniteDesign.E_const, FiniteDesign.E_add, FiniteDesign.E_add] at h
  unfold FiniteDesign.Pr
  linarith

omit [Fintype Ω] [DecidableEq U] in
/-- Two schedules that share the filler `f` off `{A, B}` share the estimator's value there. -/
lemma estimate_abSched_of_ne (a : Ω → U → Bool) (T : Ω → (U → ℝ) → ℝ) {f ya yb : U → ℝ}
    {ω : Ω} (hA : a ω ≠ fun _ => true) (hB : a ω ≠ fun _ => false) :
    estimate a T (abSched f ya yb) ω = T ω f := by
  unfold estimate obs
  congr 1
  exact funext fun i => abSched_of_ne hA hB i

omit [DecidableEq U] in
/-- **Theorem 2, corrected (MSE).** For [any design](hyp:D), [any estimator](hyp:T) and [any
estimand `g(Y(A), Y(B))` that takes the values `u`](hyp:hu) [and `v`](hyp:hv) on outcomes in
`𝒴`, [some schedule with outcomes in `𝒴` has
`MSE ≥ (1 − Pr(Z = A) − Pr(Z = B))·((v − u)/2)²`](goal). -/
theorem mse_lower_bound (D : FiniteDesign Ω) (a : Ω → U → Bool) {𝒴 : Set ℝ}
    (g : (U → ℝ) → (U → ℝ) → ℝ) {u v : ℝ}
    (hu : ∃ ya yb, BoxVec 𝒴 ya ∧ BoxVec 𝒴 yb ∧ g ya yb = u)
    (hv : ∃ ya yb, BoxVec 𝒴 ya ∧ BoxVec 𝒴 yb ∧ g ya yb = v) (T : Ω → (U → ℝ) → ℝ) :
    ∃ μ, InSet 𝒴 μ ∧
      (1 - D.Pr (fun ω => a ω = fun _ => true) - D.Pr (fun ω => a ω = fun _ => false))
          * ((v - u) / 2) ^ 2
        ≤ D.E (fun ω => (estimate a T μ ω - abEstimand g μ) ^ 2) := by
  obtain ⟨ua, ub, hua, hub, rfl⟩ := hu
  obtain ⟨va, vb, hva, hvb, rfl⟩ := hv
  set q := 1 - D.Pr (fun ω => a ω = fun _ => true) - D.Pr (fun ω => a ω = fun _ => false)
  rcases isEmpty_or_nonempty U with hU | hU
  · -- `A = B`: both probabilities are one.
    refine ⟨abSched ua ua ub, inSet_abSched hua hua hub, le_trans ?_ (D.E_nonneg fun _ =>
      sq_nonneg _)⟩
    have h1 : D.Pr (fun ω => a ω = fun _ => true) = 1 := by
      unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
      simp [show ∀ ω, a ω = fun _ => true from fun ω => funext fun i => hU.elim i, D.p_sum]
    have : q ≤ 0 := by
      simp only [q, h1]; linarith [D.Pr_nonneg (fun ω => a ω = fun _ => false)]
    exact mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg _)
  set W : Ω → Prop := fun ω => a ω ≠ (fun _ => true) ∧ a ω ≠ fun _ => false
  set μu := abSched ua ua ub
  set μv := abSched ua va vb
  -- on `W` both estimates are `T ω ua`
  have key : ∀ (μ : U → (U → Bool) → ℝ) (c : ℝ),
      (∀ ω, W ω → estimate a T μ ω = T ω ua) →
      D.E (fun ω => FiniteDesign.ind W ω * (T ω ua - c) ^ 2)
        ≤ D.E (fun ω => (estimate a T μ ω - c) ^ 2) := fun μ c hμ =>
          FiniteDesign.E_mono D fun ω => by
    unfold FiniteDesign.ind
    by_cases hω : W ω
    · rw [if_pos hω, hμ ω hω, one_mul]
    · rw [if_neg hω, zero_mul]; exact sq_nonneg _
  have hu' := key μu (g ua ub) fun ω hω => estimate_abSched_of_ne a T hω.1 hω.2
  have hv' := key μv (g va vb) fun ω hω => estimate_abSched_of_ne a T hω.1 hω.2
  have hsum : D.E (fun ω => FiniteDesign.ind W ω * ((g va vb - g ua ub) ^ 2 / 2))
      ≤ D.E (fun ω => FiniteDesign.ind W ω * (T ω ua - g ua ub) ^ 2)
        + D.E (fun ω => FiniteDesign.ind W ω * (T ω ua - g va vb) ^ 2) := by
    rw [← FiniteDesign.E_add]
    refine FiniteDesign.E_mono D fun ω => ?_
    have hi := FiniteDesign.ind_nonneg W ω
    nlinarith [sq_nonneg (T ω ua - (g ua ub + g va vb) / 2)]
  rw [FiniteDesign.E_mul_const] at hsum
  have hW := Pr_uninformative_ge D a
  have hq : q * ((g va vb - g ua ub) / 2) ^ 2 * 2
      ≤ D.E (FiniteDesign.ind W) * ((g va vb - g ua ub) ^ 2 / 2) := by
    have : q * ((g va vb - g ua ub) / 2) ^ 2 * 2 = q * ((g va vb - g ua ub) ^ 2 / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hW (by positivity)
  by_cases hcase : q * ((g va vb - g ua ub) / 2) ^ 2
      ≤ D.E (fun ω => (estimate a T μu ω - abEstimand g μu) ^ 2)
  · exact ⟨μu, inSet_abSched hua hua hub, hcase⟩
  · refine ⟨μv, inSet_abSched hua hva hvb, ?_⟩
    rw [abEstimand_abSched] at hcase ⊢
    linarith


omit [DecidableEq U] in
/-- **Theorem 2, corrected (probability).** For [any design](hyp:D), [any estimator](hyp:T) and
[any estimand `g(Y(A), Y(B))` that takes the values `u`](hyp:hu) [and `v`](hyp:hv) on outcomes in
`𝒴`, [some schedule with outcomes in `𝒴` has
`Pr(|θ̂ − θ| ≥ (v − u)/2) ≥ (1 − Pr(Z = A) − Pr(Z = B))/2`](goal). So no estimator is consistent
under arbitrary interference unless the design puts mass near one on `{A, B}`. -/
theorem prob_error_lower_bound (D : FiniteDesign Ω) (a : Ω → U → Bool) {𝒴 : Set ℝ}
    (g : (U → ℝ) → (U → ℝ) → ℝ) {u v : ℝ}
    (hu : ∃ ya yb, BoxVec 𝒴 ya ∧ BoxVec 𝒴 yb ∧ g ya yb = u)
    (hv : ∃ ya yb, BoxVec 𝒴 ya ∧ BoxVec 𝒴 yb ∧ g ya yb = v) (T : Ω → (U → ℝ) → ℝ) :
    ∃ μ, InSet 𝒴 μ ∧
      (1 - D.Pr (fun ω => a ω = fun _ => true) - D.Pr (fun ω => a ω = fun _ => false)) / 2
        ≤ D.Pr (fun ω => (v - u) / 2 ≤ |estimate a T μ ω - abEstimand g μ|) := by
  obtain ⟨ua, ub, hua, hub, rfl⟩ := hu
  obtain ⟨va, vb, hva, hvb, rfl⟩ := hv
  set q := 1 - D.Pr (fun ω => a ω = fun _ => true) - D.Pr (fun ω => a ω = fun _ => false)
  rcases isEmpty_or_nonempty U with hU | hU
  · refine ⟨abSched ua ua ub, inSet_abSched hua hua hub, le_trans ?_ (D.Pr_nonneg _)⟩
    have h1 : D.Pr (fun ω => a ω = fun _ => true) = 1 := by
      unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
      simp [show ∀ ω, a ω = fun _ => true from fun ω => funext fun i => hU.elim i, D.p_sum]
    have : q ≤ 0 := by
      simp only [q, h1]; linarith [D.Pr_nonneg (fun ω => a ω = fun _ => false)]
    linarith
  set W : Ω → Prop := fun ω => a ω ≠ (fun _ => true) ∧ a ω ≠ fun _ => false
  set r := (g va vb - g ua ub) / 2
  set μu := abSched ua ua ub
  set μv := abSched ua va vb
  have key : ∀ (μ : U → (U → Bool) → ℝ) (c : ℝ),
      (∀ ω, W ω → estimate a T μ ω = T ω ua) →
      D.E (fun ω => FiniteDesign.ind W ω * FiniteDesign.ind (fun ω => r ≤ |T ω ua - c|) ω)
        ≤ D.Pr (fun ω => r ≤ |estimate a T μ ω - c|) := fun μ c hμ =>
          FiniteDesign.E_mono D fun ω => by
    unfold FiniteDesign.ind
    by_cases hω : W ω
    · dsimp only; rw [if_pos hω, one_mul]; simp only [hμ ω hω, le_refl]
    · rw [if_neg hω, zero_mul]; split_ifs <;> norm_num
  have hu' := key μu (g ua ub) fun ω hω => estimate_abSched_of_ne a T hω.1 hω.2
  have hv' := key μv (g va vb) fun ω hω => estimate_abSched_of_ne a T hω.1 hω.2
  have hsum : D.Pr W ≤
      D.E (fun ω => FiniteDesign.ind W ω * FiniteDesign.ind (fun ω => r ≤ |T ω ua - g ua ub|) ω)
      + D.E (fun ω =>
          FiniteDesign.ind W ω * FiniteDesign.ind (fun ω => r ≤ |T ω ua - g va vb|) ω) := by
    rw [← FiniteDesign.E_add]
    refine FiniteDesign.E_mono D fun ω => ?_
    unfold FiniteDesign.ind
    by_cases hω : W ω
    · simp only [if_pos hω, one_mul]
      by_cases h1 : r ≤ |T ω ua - g ua ub|
      · rw [if_pos h1]; split_ifs <;> norm_num
      · rw [if_neg h1, if_pos]
        · norm_num
        · push Not at h1
          have := abs_sub_abs_le_abs_sub (T ω ua - g ua ub) (T ω ua - g va vb)
          have h3 : |g va vb - g ua ub| ≤ |T ω ua - g ua ub| + |T ω ua - g va vb| := by
            calc |g va vb - g ua ub| = |(T ω ua - g ua ub) - (T ω ua - g va vb)| := by ring_nf
              _ ≤ |T ω ua - g ua ub| + |T ω ua - g va vb| := abs_sub _ _
          have h4 : g va vb - g ua ub ≤ |g va vb - g ua ub| := le_abs_self _
          simp only [r] at h1 ⊢
          linarith
    · simp only [if_neg hω, zero_mul, add_zero]; exact le_refl 0
  have hW := Pr_uninformative_ge D a
  by_cases hcase : q / 2 ≤ D.Pr (fun ω => r ≤ |estimate a T μu ω - abEstimand g μu|)
  · exact ⟨μu, inSet_abSched hua hua hub, hcase⟩
  · refine ⟨μv, inSet_abSched hua hva hvb, ?_⟩
    rw [abEstimand_abSched] at hcase ⊢
    linarith

/-- The paper's hypothesis on `g`: [it is onto `[0, M]` from outcome vectors in `𝒴`](goal)
(B&A Theorem 2, "`g` is onto `[0, M]`"). -/
def OntoIcc (𝒴 : Set ℝ) (g : (U → ℝ) → (U → ℝ) → ℝ) (M : ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 M, ∃ ya yb, BoxVec 𝒴 ya ∧ BoxVec 𝒴 yb ∧ g ya yb = x

omit [DecidableEq U] in
/-- **Theorem 2 whenever `Pr(Z = A) + Pr(Z = B) ≤ 1/2`.** For [such a design](hyp:h),
[`M ≥ 0`](hyp:hM) and [`g` onto `[0, M]` from outcomes in `(0, M)`](hyp:hg), [every estimator has
MSE at least `M²/8` at some schedule satisfying Assumption 1](goal). -/
theorem exists_mse_ge_of_Pr_le (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (h : D.Pr (fun ω => a ω = fun _ => true) + D.Pr (fun ω => a ω = fun _ => false) ≤ 1 / 2)
    {M : ℝ} (hM : 0 ≤ M) (g : (U → ℝ) → (U → ℝ) → ℝ) (hg : OntoIcc (Set.Ioo 0 M) g M)
    (T : Ω → (U → ℝ) → ℝ) :
    ∃ μ, InSet (Set.Ioo 0 M) μ ∧
      M ^ 2 / 8 ≤ D.E (fun ω => (estimate a T μ ω - abEstimand g μ) ^ 2) := by
  obtain ⟨μ, hμ, hb⟩ := mse_lower_bound D a g (hg 0 ⟨le_refl 0, hM⟩) (hg M ⟨hM, le_refl M⟩) T
  refine ⟨μ, hμ, le_trans ?_ hb⟩
  have : 0 ≤ ((M - 0) / 2) ^ 2 := sq_nonneg _
  nlinarith

/-- **Basse & Airoldi, Theorem 2 under complete randomization.** With [`0 < N_A < N`](hyp:h0,hN)
and [`g` onto `[0, M]`](hyp:hg), [some schedule satisfying Assumption 1 gives MSE at least
`M²/4`](goal) (the paper states `M²/8`). -/
theorem exists_mse_ge_crd (n₁ : ℕ) (h0 : 0 < n₁) (hN : n₁ < Fintype.card U) {M : ℝ}
    (hM : 0 ≤ M) (g : (U → ℝ) → (U → ℝ) → ℝ) (hg : OntoIcc (Set.Ioo 0 M) g M)
    (T : {S : Finset U // S.card = n₁} → (U → ℝ) → ℝ) :
    ∃ μ, InSet (Set.Ioo 0 M) μ ∧ M ^ 2 / 4 ≤ (completeRandomization n₁ hN.le).E
      (fun S => (estimate (crdAssign n₁) T μ S - abEstimand g μ) ^ 2) := by
  obtain ⟨μ, hμ, hb⟩ := mse_lower_bound (completeRandomization n₁ hN.le) (crdAssign n₁) g
    (hg 0 ⟨le_refl 0, hM⟩) (hg M ⟨hM, le_refl M⟩) T
  rw [(crd_Pr_all n₁ h0 hN).1, (crd_Pr_all n₁ h0 hN).2] at hb
  exact ⟨μ, hμ, le_trans (le_of_eq (by ring)) hb⟩

/-- Under the Bernoulli design each assignment has probability `2⁻ᴺ`. -/
lemma bd_Pr_eq (z₀ : U → Bool) : (bd U).Pr (fun z => z = z₀) = (1 / 2) ^ Fintype.card U := by
  unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
  simp [bd_p]

/-- **Basse & Airoldi, Theorem 2 under the Bernoulli design.** With [`N ≥ 2`](hyp:hN) and
[`g` onto `[0, M]`](hyp:hg), [some schedule satisfying Assumption 1 gives MSE at least
`M²/8`](goal). -/
theorem exists_mse_ge_bd (hN : 2 ≤ Fintype.card U) {M : ℝ} (hM : 0 ≤ M)
    (g : (U → ℝ) → (U → ℝ) → ℝ) (hg : OntoIcc (Set.Ioo 0 M) g M)
    (T : (U → Bool) → (U → ℝ) → ℝ) :
    ∃ μ, InSet (Set.Ioo 0 M) μ ∧
      M ^ 2 / 8 ≤ (bd U).E (fun z => (estimate (fun z => z) T μ z - abEstimand g μ) ^ 2) := by
  refine exists_mse_ge_of_Pr_le (bd U) (fun z => z) ?_ hM g hg T
  rw [bd_Pr_eq, bd_Pr_eq]
  have : (1 / 2 : ℝ) ^ Fintype.card U ≤ (1 / 2) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
  linarith

/-- The clamp `t ↦ max 0 (min M (2t − M/2))`, which maps `(0, M)` onto `[0, M]`. -/
noncomputable def clampTwo (M t : ℝ) : ℝ := max 0 (min M (2 * t - M / 2))

lemma clampTwo_mem {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : 0 ≤ clampTwo M t ∧ clampTwo M t ≤ M :=
  ⟨le_max_left _ _, max_le hM (min_le_left _ _)⟩

/-- The [estimand of the `N = 1` counterexample](goal) `(φ(Y(A)) + φ(Y(B)))/2`, `φ = clampTwo M`,
for [a bound](hyp:M). -/
noncomputable def cexG (M : ℝ) (ya yb : Fin 1 → ℝ) : ℝ :=
    (clampTwo M (ya 0) + clampTwo M (yb 0)) / 2

/-- The [estimator of the `N = 1` counterexample](goal) `φ(Y)/2 + M/4`, for [a bound](hyp:M). -/
noncomputable def cexT (M : ℝ) (_ : Fin 1 → Bool) (y : Fin 1 → ℝ) : ℝ :=
    clampTwo M (y 0) / 2 + M / 4

/-- **Theorem 2 is false for the Bernoulli design with `N = 1`.** For [`M > 0`](hyp:hM), [the
estimand `cexG` is onto `[0, M]` from outcomes in `(0, M)`, and the estimator `cexT` has MSE at
most `M²/16 < M²/8` at every schedule](goal) (every schedule, not only those satisfying
Assumption 1). -/
theorem mse_lower_bound_fails_bd_one {M : ℝ} (hM : 0 < M) :
    OntoIcc (Set.Ioo 0 M) (cexG M) M ∧
      (∀ μ : Fin 1 → (Fin 1 → Bool) → ℝ,
        (bd (Fin 1)).E (fun z => (estimate (fun z => z) (cexT M) μ z - abEstimand (cexG M) μ) ^ 2)
          ≤ M ^ 2 / 16) ∧ M ^ 2 / 16 < M ^ 2 / 8 := by
  refine ⟨fun x hx => ?_, fun μ => ?_, by nlinarith⟩
  · refine ⟨fun _ => (x + M / 2) / 2, fun _ => (x + M / 2) / 2,
      fun _ => ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      fun _ => ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    have : clampTwo M ((x + M / 2) / 2) = x := by
      unfold clampTwo
      rw [show 2 * ((x + M / 2) / 2) - M / 2 = x by ring, min_eq_right hx.2, max_eq_right hx.1]
    simp only [cexG, this]; ring
  · refine le_trans (FiniteDesign.E_mono _ fun z => ?_) (le_of_eq (FiniteDesign.E_const _ _))
    have hz : z = (fun _ => true) ∨ z = (fun _ => false) := by
      have : z = fun _ => z 0 := funext fun i => by fin_cases i; rfl
      cases h : z 0
      · right; rw [this, h]
      · left; rw [this, h]
    have hA := clampTwo_mem hM.le (μ 0 fun _ => true)
    have hB := clampTwo_mem hM.le (μ 0 fun _ => false)
    unfold estimate obs cexT abEstimand cexG
    rcases hz with rfl | rfl <;> simp only <;>
      nlinarith [mul_nonneg hA.1 (sub_nonneg.2 hA.2), mul_nonneg hB.1 (sub_nonneg.2 hB.2)]

end Theorem2

/-! ### A/B testing: the global effect and the difference in means -/

section AB

variable {U : Type*} [Fintype U] [DecidableEq U] {Ω : Type*} [Fintype Ω]

omit [DecidableEq U] in
lemma vmean_const [Nonempty U] (c : ℝ) : vmean (fun _ : U => c) = c := by
  unfold vmean
  have : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

omit [DecidableEq U] in
/-- The global effect takes every value in `(−M, M)` on outcomes in `(0, M)`. -/
lemma gate_attains [Nonempty U] {M δ : ℝ} (hδ : 0 < δ) (hδM : δ < M) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ ya yb : U → ℝ, BoxVec (Set.Ioo 0 M) ya ∧ BoxVec (Set.Ioo 0 M) yb ∧
      (fun ya yb : U → ℝ => vmean ya + -vmean yb) ya yb = s * (M - δ) := by
  have h1 : δ / 2 ∈ Set.Ioo 0 M := ⟨by linarith, by linarith⟩
  have h2 : M - δ / 2 ∈ Set.Ioo 0 M := ⟨by linarith, by linarith⟩
  rcases hs with rfl | rfl
  · exact ⟨fun _ => M - δ / 2, fun _ => δ / 2, fun _ => h2, fun _ => h1, by
      simp only [vmean_const]; ring⟩
  · exact ⟨fun _ => δ / 2, fun _ => M - δ / 2, fun _ => h1, fun _ => h2, by
      simp only [vmean_const]; ring⟩

omit [DecidableEq U] in
/-- **The A/B-testing estimand.** For [any design](hyp:D), [estimator](hyp:T), [`N ≥ 1`](hyp:U) and
[`0 < δ < M`](hyp:hδ,hδM), [some schedule with outcomes in `(0, M)` has
`Pr(|θ̂ − τ| ≥ M − δ) ≥ (1 − Pr(Z = A) − Pr(Z = B))/2` for the global effect
`τ = Ȳ(A) − Ȳ(B)`](goal): the error can be nearly the whole outcome range. -/
theorem gate_error_lower_bound [Nonempty U] (D : FiniteDesign Ω) (a : Ω → U → Bool) {M δ : ℝ}
    (hδ : 0 < δ) (hδM : δ < M) (T : Ω → (U → ℝ) → ℝ) :
    ∃ μ, InSet (Set.Ioo 0 M) μ ∧
      (1 - D.Pr (fun ω => a ω = fun _ => true) - D.Pr (fun ω => a ω = fun _ => false)) / 2
        ≤ D.Pr (fun ω => M - δ ≤ |estimate a T μ ω - gate μ|) := by
  obtain ⟨μ, hμ, hb⟩ := prob_error_lower_bound D a _ (gate_attains hδ hδM (-1) (Or.inr rfl))
    (gate_attains hδ hδM 1 (Or.inl rfl)) T
  refine ⟨μ, hμ, hb.trans (le_of_eq ?_)⟩
  rw [gate_eq_abEstimand]
  congr 1; funext ω; congr 1; ring

/-- **No consistent estimator of the global effect.** Along [a sequence of designs on `N = n + 2`
units](hyp:D,a) with [`Pr(Z = A) + Pr(Z = B) ≤ 1/2`](hyp:hq) (e.g. complete randomization, or the
Bernoulli design), for [any estimators](hyp:T) and [`0 < δ < M`](hyp:hδ,hδM) [there are schedules
with outcomes in `(0, M)` whose error is at least `M − δ` with probability at least `1/4` for every
`n`](goal).

The units start at two: on one unit every assignment is all-`A` or all-`B`, so `hq` cannot hold,
and the conclusion is false there (`Witness.BasseAiroldi.no_consistent_gate_estimator_hyp_false`,
`one_unit_error_lt`). An earlier version indexed by `Fin (n + 1)` and was vacuous. -/
theorem no_consistent_gate_estimator {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (D : ∀ n, FiniteDesign (Ω n)) (a : ∀ n, Ω n → Fin (n + 2) → Bool)
    (hq : ∀ n, (D n).Pr (fun ω => a n ω = fun _ => true)
      + (D n).Pr (fun ω => a n ω = fun _ => false) ≤ 1 / 2)
    {M δ : ℝ} (hδ : 0 < δ) (hδM : δ < M) (T : ∀ n, Ω n → (Fin (n + 2) → ℝ) → ℝ) :
    ∃ μ : ∀ n, Fin (n + 2) → (Fin (n + 2) → Bool) → ℝ, (∀ n, InSet (Set.Ioo 0 M) (μ n)) ∧
      ∀ n, 1 / 4 ≤ (D n).Pr (fun ω => M - δ ≤ |estimate (a n) (T n) (μ n) ω - gate (μ n)|) := by
  have h := fun n => gate_error_lower_bound (D n) (a n) hδ hδM (T n)
  choose μ hμ hb using h
  exact ⟨μ, hμ, fun n => le_trans (by linarith [hq n]) (hb n)⟩

/-- The [difference-in-means estimator from observed outcomes](goal) under complete randomization
with [`n₁` treated](hyp:n₁) (Causalean's `diffInMeans` with `Y₁ = Y₀ = Y`). -/
noncomputable def dimObs (n₁ : ℕ) (S : {S : Finset U // S.card = n₁}) (y : U → ℝ) : ℝ :=
  diffInMeans n₁ y y S

lemma crdAssign_ne (n₁ : ℕ) (h0 : 0 < n₁) (hN : n₁ < Fintype.card U)
    (S : {S : Finset U // S.card = n₁}) :
    crdAssign n₁ S ≠ (fun _ => true) ∧ crdAssign n₁ S ≠ fun _ => false := by
  constructor <;> intro h
  · have hS : S.1 = Finset.univ := Finset.eq_univ_of_forall fun i => by
      simpa [crdAssign, Causalean.Experimentation.TwoStageInterference.crdToBoolOn] using
        congrFun h i
    have := S.2; rw [hS, Finset.card_univ] at this; omega
  · have hS : S.1 = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      simpa [crdAssign, Causalean.Experimentation.TwoStageInterference.crdToBoolOn, hi] using
        congrFun h i
    have := S.2; rw [hS, Finset.card_empty] at this; omega

lemma dimObs_const (n₁ : ℕ) (h0 : 0 < n₁) (hN : n₁ < Fintype.card U)
    (S : {S : Finset U // S.card = n₁}) (c : ℝ) : dimObs n₁ S (fun _ => c) = 0 := by
  unfold dimObs diffInMeans treatedMean controlMean
  have h1 : (∑ i, if i ∈ S.val then c else 0) = n₁ * c := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, S.2, nsmul_eq_mul]
  have h2 : (∑ i, if i ∈ S.val then 0 else c) = ((Fintype.card U - n₁ : ℕ) : ℝ) * c := by
    have hs : ∀ i, (if i ∈ S.val then (0 : ℝ) else c) = c - (if i ∈ S.val then c else 0) :=
      fun i => by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ => hs i, Finset.sum_sub_distrib, h1, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hN.le]
    ring
  have hn : (n₁ : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have hc : ((Fintype.card U - n₁ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hN).ne'
  rw [h1, h2]; field_simp; ring

/-- **The difference in means under complete randomization can see nothing.** For
[`0 < N_A < N`](hyp:h0,hN) and [`0 < δ < M`](hyp:hδ,hδM) [there is a schedule with outcomes in
`(0, M)` whose difference in means is `0` at every assignment while
`τ = Ȳ(A) − Ȳ(B) = M − δ`](goal). Its bias is `−(M − δ)` and its variance `0` for every `N`. Under
no interference it is unbiased (Causalean `unbiased_diffInMeans`). -/
theorem dim_blind_crd (n₁ : ℕ) (h0 : 0 < n₁) (hN : n₁ < Fintype.card U) {M δ : ℝ} (hδ : 0 < δ)
    (hδM : δ < M) :
    ∃ μ : U → (U → Bool) → ℝ, InSet (Set.Ioo 0 M) μ ∧
      (∀ S, estimate (crdAssign n₁) (dimObs n₁) μ S = 0) ∧ gate μ = M - δ := by
  have : Nonempty U := (Fintype.card_pos_iff (α := U)).mp (by omega)
  have h1 : δ / 2 ∈ Set.Ioo 0 M := ⟨by linarith, by linarith⟩
  have h2 : M - δ / 2 ∈ Set.Ioo 0 M := ⟨by linarith, by linarith⟩
  have hm : M / 2 ∈ Set.Ioo 0 M := ⟨by linarith, by linarith⟩
  refine ⟨abSched (fun _ => M / 2) (fun _ => M - δ / 2) (fun _ => δ / 2),
    inSet_abSched (fun _ => hm) (fun _ => h2) (fun _ => h1), fun S => ?_, ?_⟩
  · have hS := crdAssign_ne n₁ h0 hN S
    unfold estimate obs
    rw [show (fun i => abSched (fun _ => M / 2) (fun _ => M - δ / 2) (fun _ => δ / 2) i
        (crdAssign n₁ S)) = fun _ => M / 2 from funext fun i => abSched_of_ne hS.1 hS.2 i]
    exact dimObs_const n₁ h0 hN S _
  · rw [gate_eq_abEstimand, abEstimand_abSched, vmean_const, vmean_const]; ring

end AB

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias basse_airoldi_theorem1 := not_unbiasedOn_of_Pr_eq_zero
@[deprecated (since := "2026-12-13")] alias theorem1_crd := not_unbiasedOn_crd
@[deprecated (since := "2026-12-13")]
alias basse_airoldi_prop1_additive := estimand_additive_of_unbiasedOn
@[deprecated (since := "2026-12-13")] alias basse_airoldi_prop1 := unbiasedOn_additive_iff
@[deprecated (since := "2026-12-13")] alias example2Printed := gateEstPrinted
@[deprecated (since := "2026-12-13")] alias example2Corrected := gateEstCorrected
@[deprecated (since := "2026-12-13")] alias E_example2Printed := E_gateEstPrinted
@[deprecated (since := "2026-12-13")]
alias example2_printed_not_unbiased := not_unbiasedOn_gateEstPrinted
@[deprecated (since := "2026-12-13")]
alias example2_corrected_unbiased := unbiasedOn_gateEstCorrected
@[deprecated (since := "2026-12-13")] alias basse_airoldi_prop3 := unbiasedOn_primaryEffect_iff
@[deprecated (since := "2026-12-13")] alias prop3Appendix := singletonPrimaryEst
@[deprecated (since := "2026-12-13")] alias E_prop3Appendix := E_singletonPrimaryEst
@[deprecated (since := "2026-12-13")]
alias prop3_appendix_not_unbiased := not_unbiasedOn_primaryEstAppendix
@[deprecated (since := "2026-12-13")] alias theorem2_of_Pr_le := exists_mse_ge_of_Pr_le
@[deprecated (since := "2026-12-13")] alias basse_airoldi_theorem2_crd := exists_mse_ge_crd
@[deprecated (since := "2026-12-13")] alias basse_airoldi_theorem2_bd := exists_mse_ge_bd
@[deprecated (since := "2026-12-13")]
alias theorem2_bd_one_counterexample := mse_lower_bound_fails_bd_one

end ExperimentLib
