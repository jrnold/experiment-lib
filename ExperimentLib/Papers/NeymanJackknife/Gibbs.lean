/-
Park & Wager, "Neyman Jackknife: Design-Based Variance Estimation for Causal Inference under
Interference" (arXiv:2604.24017v2): the estimator and Gibbs rerandomization. See
`docs/notes/park-wager-neyman-jackknife-proof-check.md`. Numbering is v2's.

`W ∈ ∏ᵢ αᵢ` (finite alphabets, `m = |ι|` intervention units) is drawn from any design `π`
(`D : FiniteDesign (∀ i, α i)`). The conditional-expectation layer is
`Core/Probability/FibreExpectation.lean`; the product-design layer is
`Core/Probability/Hoeffding.lean`.

* Definition 1: `SubsetRule` (`μ(w, ·)` a probability on subsets for `w` in the support),
  `Computable g` (the proxy `g(A, ·)` depends on `W_{−A}` only), `njSum`, `njVar`
  (`V̂ = (m/s_eff) ∑_A μ(W, A) (f(W) − g(A, W_{−A}))²`).
* Definition 5 (Gibbs rerandomization): `jointDesign` (the law of `(S, W)`), `maskOut`
  (`(S, W_{−S})`), `gibbsKernel` (the transition `W → W'`), `gibbsE` (expectation over
  `(S, W, W')`); `gibbsKernel_reversible`, `gibbsKernel_stochastic`.
* Definitions 3–4 and Lemma 2: `IsReversible`, `poincareGap`, `poincare_of_eigen` (in
  `FibreExpectation.lean`); `Spectral.lean` shows `poincareGap = 1 − θ₂` given an eigenbasis.
  Definition 6: `sEff = m · poincareGap`.
* Lemma 3: `gibbs_exchangeable`. Lemma 4: `dirichlet_gibbsKernel`, `var_le_fibre_residual`.
* Lemma S6: `robust_identity`.
-/
module

public import ExperimentLib.Core.Probability.FibreExpectation
public import ExperimentLib.Core.Probability.Hoeffding
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace NeymanJackknife

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- [The proxy is computable](goal): [`g(A, ·)`](hyp:g) depends only on the coordinates outside
`A` (Definition 1(2): `f^{(−A)}(W_{−A})`). -/
def Computable (g : Finset ι → (∀ i, α i) → ℝ) : Prop := ∀ A, DepOutside A (g A)

section General

variable [∀ i, DecidableEq (α i)] (D : FiniteDesign (∀ i, α i))

/-- A [subset-sampling rule](goal) for [a design](hyp:D) (Definition 1(1)): `μ(w, ·)` is a
probability on subsets of `ι` for every `w` in the support. It may depend on `w`. -/
structure SubsetRule where
  /-- `Pr(S = A | W = w)`. -/
  μ : (∀ i, α i) → Finset ι → ℝ
  nonneg : ∀ w A, D.p w ≠ 0 → 0 ≤ μ w A
  sum_one : ∀ w, D.p w ≠ 0 → ∑ A, μ w A = 1

variable {D}

/-- [The joint law of `(S, W)`](goal): `Pr(S = A, W = w) = π(w) μ(w, A)` for [a subset-sampling
rule](hyp:R). -/
noncomputable def jointDesign (R : SubsetRule D) : FiniteDesign (Finset ι × (∀ i, α i)) where
  p x := D.p x.2 * R.μ x.2 x.1
  p_nonneg x := by
    by_cases h : D.p x.2 = 0
    · simp [h]
    · exact mul_nonneg (D.p_nonneg _) (R.nonneg _ _ h)
  p_sum := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ w, ∑ A, D.p (A, w).2 * R.μ (A, w).2 (A, w).1 = ∑ w, D.p w := by
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only
          rw [← Finset.mul_sum]
          by_cases h : D.p w = 0
          · rw [h, zero_mul]
          · rw [R.sum_one w h, mul_one]
      _ = 1 := D.p_sum

omit [∀ i, DecidableEq (α i)] in
@[simp] lemma jointDesign_p (R : SubsetRule D) (A : Finset ι) (w : ∀ i, α i) :
    (jointDesign R).p (A, w) = D.p w * R.μ w A := rfl

/-- [`(S, W_{−S})`](goal): [the subset and the coordinates outside it](hyp:x). -/
def maskOut (x : Finset ι × (∀ i, α i)) : Finset ι × (∀ i, Option (α i)) :=
  (x.1, fun i => if i ∈ x.1 then none else some (x.2 i))

omit [Fintype ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
lemma maskOut_eq_iff {x y : Finset ι × (∀ i, α i)} :
    maskOut x = maskOut y ↔ x.1 = y.1 ∧ ∀ i, i ∉ x.1 → x.2 i = y.2 i := by
  constructor
  · intro h
    have h1 : x.1 = y.1 := by simpa [maskOut] using congrArg Prod.fst h
    refine ⟨h1, fun i hi => ?_⟩
    have := congrFun (congrArg Prod.snd h) i
    simp only [maskOut, hi, ↓reduceIte, h1 ▸ hi] at this
    exact Option.some_injective _ this
  · rintro ⟨h1, h2⟩
    refine Prod.ext h1 (funext fun i => ?_)
    by_cases hi : i ∈ x.1
    · simp [maskOut, hi, h1 ▸ hi]
    · simp [maskOut, hi, ← h1, h2 i hi]

omit [Fintype ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
lemma maskOut_same_iff (A : Finset ι) (w w' : ∀ i, α i) :
    maskOut (A, w) = maskOut (A, w') ↔ ∀ i, i ∉ A → w i = w' i := by
  rw [maskOut_eq_iff]; simp

/-- **Gibbs rerandomization** (Definition 5) as [a transition matrix on assignments](goal): from
`w`, draw `S ∼ μ(w, ·)`, then redraw `W_S` from its conditional law given `(S, W_{−S})` (under
the joint law of [the rule](hyp:R) and the design). -/
noncomputable def gibbsKernel (R : SubsetRule D) (w w' : ∀ i, α i) : ℝ :=
  ∑ A, R.μ w A * (if maskOut (A, w') = maskOut (A, w) then
    (jointDesign R).p (A, w') * (fibreMass (jointDesign R) maskOut (A, w))⁻¹ else 0)

/-- [The expectation of `F(S, W, W')`](goal) where `W'` is [Gibbs rerandomization](hyp:R) of `W`
with update set `S`. -/
noncomputable def gibbsE (R : SubsetRule D) (F : Finset ι → (∀ i, α i) → (∀ i, α i) → ℝ) : ℝ :=
  pairE (jointDesign R) maskOut (fun x y => F x.1 x.2 y.2)

variable (R : SubsetRule D)

/-- `gibbsE` as a triple sum over `(A, w, w')`. -/
lemma gibbsE_eq (F : Finset ι → (∀ i, α i) → (∀ i, α i) → ℝ) :
    gibbsE R F = ∑ A, ∑ w, ∑ w', if maskOut (A, w') = maskOut (A, w) then
      (jointDesign R).p (A, w) * (jointDesign R).p (A, w')
        * (fibreMass (jointDesign R) maskOut (A, w))⁻¹ * F A w w' else 0 := by
  unfold gibbsE pairE
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single A]
  · intro B _ hB
    refine Finset.sum_eq_zero fun w' _ => ?_
    rw [ite_eq_right]
    intro h
    exact hB (maskOut_eq_iff.mp h).1
  · intro h; exact absurd (Finset.mem_univ A) h

/-- **The transition matrix and the triple law agree**: [`∑ π(w) P(w, w') F(w, w') = E F(W,
W')`](goal). -/
theorem sum_p_gibbsKernel (F : (∀ i, α i) → (∀ i, α i) → ℝ) :
    ∑ w, ∑ w', D.p w * gibbsKernel R w w' * F w w' = gibbsE R (fun _ w w' => F w w') := by
  rw [gibbsE_eq]
  unfold gibbsKernel
  calc ∑ w, ∑ w', D.p w * (∑ A, R.μ w A * (if maskOut (A, w') = maskOut (A, w) then
          (jointDesign R).p (A, w') * (fibreMass (jointDesign R) maskOut (A, w))⁻¹ else 0))
          * F w w'
      = ∑ w, ∑ A, ∑ w', if maskOut (A, w') = maskOut (A, w) then
          (jointDesign R).p (A, w) * (jointDesign R).p (A, w')
            * (fibreMass (jointDesign R) maskOut (A, w))⁻¹ * F w w' else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs
        · simp only [jointDesign_p]; ring
        · ring
    _ = _ := Finset.sum_comm

/-- **Lemma 3** (exchangeability): [`(S, W, W')` has the law of `(S, W', W)`](goal). -/
theorem gibbs_exchangeable (F : Finset ι → (∀ i, α i) → (∀ i, α i) → ℝ) :
    gibbsE R F = gibbsE R (fun A w w' => F A w' w) := by
  unfold gibbsE
  rw [pairE_comm]
  unfold pairE
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · dsimp only; rw [(maskOut_eq_iff.mp h).1]
  · rfl

/-- Gibbs rerandomization [is reversible with respect to the design](goal). -/
theorem gibbsKernel_reversible : IsReversible D (gibbsKernel R) := by
  intro w w'
  unfold gibbsKernel
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : maskOut (A, w') = maskOut (A, w)
  · rw [ite_eq_left h, ite_eq_left h.symm, fibreMass_congr (jointDesign R) maskOut h]
    simp only [jointDesign_p]; ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring

/-- Gibbs rerandomization [is a transition matrix on the support](goal). -/
theorem gibbsKernel_stochastic : IsStochasticOn D (gibbsKernel R) := by
  intro w hw
  unfold gibbsKernel
  rw [Finset.sum_comm]
  rw [← R.sum_one w hw]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.mul_sum]
  by_cases hμ : R.μ w A = 0
  · rw [hμ, zero_mul]
  have hm : fibreMass (jointDesign R) maskOut (A, w) ≠ 0 := by
    have h1 := p_le_fibreMass (jointDesign R) maskOut (A, w)
    have h2 : 0 < (jointDesign R).p (A, w) := by
      rw [jointDesign_p]
      exact mul_pos (lt_of_le_of_ne (D.p_nonneg w) (Ne.symm hw))
        (lt_of_le_of_ne (R.nonneg w A hw) (Ne.symm hμ))
    linarith
  -- the fibre of `(A, w)` is `{(A, w') : w'_{−A} = w_{−A}}`
  have hfib : fibreMass (jointDesign R) maskOut (A, w)
      = ∑ w', if maskOut (A, w') = maskOut (A, w) then (jointDesign R).p (A, w') else 0 := by
    unfold fibreMass
    rw [Fintype.sum_prod_type, Finset.sum_eq_single A]
    · intro B _ hB
      refine Finset.sum_eq_zero fun w' _ => ?_
      rw [ite_eq_right]; intro h; exact hB (maskOut_eq_iff.mp h).1
    · simp
  have : (∑ w', if maskOut (A, w') = maskOut (A, w) then (jointDesign R).p (A, w')
      * (fibreMass (jointDesign R) maskOut (A, w))⁻¹ else 0) = 1 := by
    rw [← mul_inv_cancel₀ hm, hfib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w' _ => by split_ifs <;> ring
  rw [this, mul_one]

lemma gibbsKernel_nonneg (w w' : ∀ i, α i) : 0 ≤ D.p w * gibbsKernel R w w' := by
  by_cases hw : D.p w = 0
  · rw [hw, zero_mul]
  refine mul_nonneg (D.p_nonneg w) (Finset.sum_nonneg fun A _ => ?_)
  refine mul_nonneg (R.nonneg w A hw) ?_
  split_ifs
  · exact mul_nonneg ((jointDesign R).p_nonneg _)
      (inv_nonneg.mpr (fibreMass_nonneg (jointDesign R) maskOut _))
  · exact le_refl 0

omit [∀ i, DecidableEq (α i)] in
/-- A function of `W` has the same law under `(S, W)` as under the design. -/
lemma jointDesign_E_snd (F : (∀ i, α i) → ℝ) : (jointDesign R).E (fun x => F x.2) = D.E F := by
  unfold FiniteDesign.E
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [jointDesign_p]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  by_cases h : D.p w = 0
  · rw [h, zero_mul, zero_mul]
  · rw [R.sum_one w h, mul_one]

omit [∀ i, DecidableEq (α i)] in
lemma jointDesign_Var_snd (F : (∀ i, α i) → ℝ) : (jointDesign R).Var (fun x => F x.2)
    = D.Var F := by
  unfold FiniteDesign.Var
  rw [jointDesign_E_snd R F]
  exact jointDesign_E_snd R (fun w => (F w - D.E F) ^ 2)

/-- **Lemma 4, first step.** [The Dirichlet form of Gibbs rerandomization is the mean squared
residual of `f(W)` given `(S, W_{−S})`](goal): `½ E(f(W) − f(W'))² = E(f(W) − E[f(W) | S,
W_{−S}])²`. -/
theorem dirichlet_gibbsKernel (f : (∀ i, α i) → ℝ) :
    dirichlet D (gibbsKernel R) f
      = (jointDesign R).E (fun x =>
          (f x.2 - fibreE (jointDesign R) maskOut (fun y => f y.2) x) ^ 2) := by
  unfold dirichlet
  rw [sum_p_gibbsKernel R (fun w w' => (f w - f w') ^ 2)]
  unfold gibbsE
  have := pairE_sq_sub (jointDesign R) maskOut (fun y => f y.2)
  rw [this]; ring

/-- **Lemma 4.** If [`λ` is a Poincaré constant of Gibbs rerandomization](hyp:hλ), then [`λ Var
f(W) ≤ E(f(W) − E[f(W) | S, W_{−S}])²`](goal). -/
theorem var_le_fibre_residual (lam : ℝ) (hlam : IsPoincareConst D (gibbsKernel R) lam)
    (f : (∀ i, α i) → ℝ) :
    lam * D.Var f ≤ (jointDesign R).E (fun x =>
      (f x.2 - fibreE (jointDesign R) maskOut (fun y => f y.2) x) ^ 2) := by
  rw [← dirichlet_gibbsKernel]; exact hlam f

/-- **Lemma S6** (approximate measurability). For [any `G(S, W)`](hyp:G), [`E(G − E[G | S,
W_{−S}])² = ½ E(G(S, W) − G(S, W'))²`](goal) under Gibbs rerandomization. -/
theorem robust_identity (G : Finset ι → (∀ i, α i) → ℝ) :
    (jointDesign R).E (fun x => (G x.1 x.2
        - fibreE (jointDesign R) maskOut (fun y => G y.1 y.2) x) ^ 2)
      = (1 / 2) * gibbsE R (fun A w w' => (G A w - G A w') ^ 2) := by
  have h := pairE_sq_sub (jointDesign R) maskOut (fun y => G y.1 y.2)
  unfold gibbsE
  have : pairE (jointDesign R) maskOut (fun x y => (G x.1 x.2 - G x.1 y.2) ^ 2)
      = pairE (jointDesign R) maskOut (fun x y => (G x.1 x.2 - G y.1 y.2) ^ 2) := by
    unfold pairE
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hxy
    · dsimp only; rw [(maskOut_eq_iff.mp hxy).1]
    · rfl
  rw [this, h]; ring

/-! ### The estimator -/

/-- [`∑_A μ(W, A) (f(W) − g(A, W_{−A}))²`](goal) for [a rule](hyp:R), [an estimator](hyp:f) and
[a proxy](hyp:g). -/
noncomputable def njSum (f : (∀ i, α i) → ℝ) (g : Finset ι → (∀ i, α i) → ℝ) (w : ∀ i, α i) : ℝ :=
  ∑ A, R.μ w A * (f w - g A w) ^ 2

/-- [The Neyman Jackknife variance estimator](goal) (Definition 1, eq. (NJ_main)) `V̂ =
(m/s_eff) ∑_A μ(W, A) (f(W) − g(A, W_{−A}))²` with [effective subset size](hyp:s). -/
noncomputable def njVar (s : ℝ) (f : (∀ i, α i) → ℝ) (g : Finset ι → (∀ i, α i) → ℝ)
    (w : ∀ i, α i) : ℝ :=
  (Fintype.card ι / s) * njSum R f g w

/-- [The effective subset size](goal) `s_eff = m λ` (Definition 6) of [a rule](hyp:R), with `λ`
the spectral gap of Gibbs rerandomization read as its best Poincaré constant. -/
noncomputable def sEff : ℝ := Fintype.card ι * poincareGap D (gibbsKernel R)

omit [∀ i, DecidableEq (α i)] in
lemma E_njSum (f : (∀ i, α i) → ℝ) (g : Finset ι → (∀ i, α i) → ℝ) :
    D.E (njSum R f g) = (jointDesign R).E (fun x => (f x.2 - g x.1 x.2) ^ 2) := by
  unfold FiniteDesign.E njSum
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ => by simp only [jointDesign_p]; ring

omit [Fintype ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
lemma fibreConst_proxy (g : Finset ι → (∀ i, α i) → ℝ) (hg : Computable g) :
    FibreConst maskOut (fun x : Finset ι × (∀ i, α i) => g x.1 x.2) := by
  intro x y h
  obtain ⟨h1, h2⟩ := maskOut_eq_iff.mp h
  dsimp only
  rw [hg x.1 x.2 y.2 h2, h1]

end General

end NeymanJackknife
end ExperimentLib
