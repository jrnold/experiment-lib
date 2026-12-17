/-
Park & Wager (arXiv:2604.24017v2), Theorem 11 (independent entries) for finite alphabets, and
Lemma 6 (`spectral_ber`).

* Theorem 11: `nj_conservative_indep` (any `λ ≤ Pr(j ∈ S)` for all `j`; the law of `S` only
  needs nonnegative weights), `nj_conservative_indep_min` (`s_eff = m · min_j Pr(j ∈ S)`). The
  paper states it for any measurable alphabet; here the alphabets are finite.
* Lemma 6 for any product design with nondegenerate coordinates and `S ⊥ W` (Bernoulli designs
  with `π_j ∈ (0, 1)` included): `isPoincareConst_gibbs_prod`, `poincareGap_gibbs_prod`
  (`s_eff = m · min_j Pr(j ∈ S)`), `sEff_indepRule`.
-/
module

public import ExperimentLib.Papers.NeymanJackknife.Gibbs
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace NeymanJackknife

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-! ### Theorem 11: independent entries -/

section Independent

variable (D : ∀ i, FiniteDesign (α i))

/-- [The inclusion probability `Pr(j ∈ S)`](goal) of [a law of `S`](hyp:q) for [a unit](hyp:j). -/
def inclProb (q : Finset ι → ℝ) (j : ι) : ℝ := ∑ A ∈ Finset.univ.filter (j ∈ ·), q A

/-- **Theorem 11, any `λ`.** Under [a product design](hyp:D), with [`S` drawn independently of `W`
with nonnegative weights `q`](hyp:hq), [a positive `λ`](hyp:hpos) [below every inclusion
probability](hyp:hlam) and [a computable proxy](hyp:hg), [`Var f(W) ≤ E[(1/λ) ∑_A q_A (f(W) −
g(A, W_{−A}))²]`](goal). -/
theorem nj_conservative_indep (q : Finset ι → ℝ) (hq : ∀ A, 0 ≤ q A) (lam : ℝ) (hpos : 0 < lam)
    (hlam : ∀ j, lam ≤ inclProb q j) (f : (∀ i, α i) → ℝ) (g : Finset ι → (∀ i, α i) → ℝ)
    (hg : Computable g) :
    (prodDesign D).Var f ≤ (prodDesign D).E
    (fun w => (1 / lam) * ∑ A, q A * (f w - g A w) ^ 2) := by
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum, one_div, le_inv_mul_iff₀ hpos]
  refine (efronStein_subset D f q hq lam hlam).trans (Finset.sum_le_sum fun A _ => ?_)
  rw [FiniteDesign.E_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hq A)
  rw [E_sq_sub_eq_add_intOut D A f (g A) (hg A)]
  linarith [(prodDesign D).E_nonneg (X := fun w => (intOut D A f w - g A w) ^ 2)
    fun _ => sq_nonneg _]

/-- [The effective subset size of Theorem 11](goal), `s_eff = m · min_j Pr(j ∈ S)` (eq.
(explicit_eff)) for [a law of `S`](hyp:q). -/
noncomputable def sEffIndep [Nonempty ι] (q : Finset ι → ℝ) : ℝ :=
  Fintype.card ι * Finset.univ.inf' Finset.univ_nonempty (inclProb q)

/-- **Theorem 11.** Under [a product design](hyp:D), with [`S ⊥ W` of law `q`](hyp:hq),
[positive `s_eff = m · min_j Pr(j ∈ S)`](hyp:hs) and [a computable proxy](hyp:hg), [`Var f(W) ≤
E V̂` with `V̂ = (m/s_eff) ∑_A Pr(S = A)(f(W) − f^{(−A)}(W_{−A}))²`](goal). -/
theorem nj_conservative_indep_min [Nonempty ι] (q : Finset ι → ℝ) (hq : ∀ A, 0 ≤ q A)
    (hs : 0 < sEffIndep q) (f : (∀ i, α i) → ℝ) (g : Finset ι → (∀ i, α i) → ℝ)
    (hg : Computable g) :
    (prodDesign D).Var f
      ≤ (prodDesign D).E (fun w => (Fintype.card ι / sEffIndep q) * ∑ A,
      q A * (f w - g A w) ^ 2) := by
  have hm : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hmin : 0 < Finset.univ.inf' Finset.univ_nonempty (inclProb q) := by
    unfold sEffIndep at hs; exact pos_of_mul_pos_right hs hm.le
  have h := nj_conservative_indep D q hq _ hmin
    (fun j => Finset.inf'_le _ (Finset.mem_univ j)) f g hg
  refine h.trans (le_of_eq ((prodDesign D).E_congr fun w => ?_))
  unfold sEffIndep
  rw [div_mul_cancel_left₀ hm.ne']
  ring

end Independent

/-! ### Lemma 6 (spectral_ber): the Gibbs gap of a product design with `S ⊥ W` -/

section ProductGap

variable [∀ i, DecidableEq (α i)] (D : ∀ i, FiniteDesign (α i))

/-- [A rule that ignores `W`](goal): `S` has [law `q`](hyp:q) whatever `W` is. -/
noncomputable def indepRule (q : Finset ι → ℝ) (hq : ∀ A, 0 ≤ q A) (hq1 : ∑ A, q A = 1) :
    SubsetRule (prodDesign D) where
  μ _ A := q A
  nonneg _ A _ := hq A
  sum_one _ _ := hq1

variable (q : Finset ι → ℝ) (hq : ∀ A, 0 ≤ q A) (hq1 : ∑ A, q A = 1)

omit [∀ i, DecidableEq (α i)] in
lemma indepRule_E (H : Finset ι → (∀ i, α i) → ℝ) :
    (jointDesign (indepRule D q hq hq1)).E (fun x => H x.1 x.2)
      = ∑ A, q A * (prodDesign D).E (H A) := by
  unfold FiniteDesign.E
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by simp only [jointDesign_p, indepRule]; ring

/-- The Dirichlet form of Gibbs rerandomization with `S ⊥ W` under a product design is
[`∑_A Pr(S = A) E(f − E[f | W_{−A}])²`](goal). -/
theorem dirichlet_gibbs_prod (f : (∀ i, α i) → ℝ) :
    dirichlet (prodDesign D) (gibbsKernel (indepRule D q hq hq1)) f
      = ∑ A, q A * (prodDesign D).E (fun w => (f w - intOut D A f w) ^ 2) := by
  set R := indepRule D q hq hq1
  set J := jointDesign R
  set c := fibreE J maskOut (fun y => f y.2)
  rw [dirichlet_gibbsKernel]
  apply le_antisymm
  · -- `E[f | W_{−A}]` is a function of `(S, W_{−S})`
    have h := E_sq_sub_fibreE_le J maskOut (fun y => f y.2) (fun x => intOut D x.1 f x.2)
      (fibreConst_proxy (fun A w => intOut D A f w) (fun A => depOutside_intOut D A f))
    have e := indepRule_E D q hq hq1 (fun A w => (f w - intOut D A f w) ^ 2)
    exact h.trans (le_of_eq e)
  · -- for each `A`, `c(A, ·)` is a function of `W_{−A}`
    have e := indepRule_E D q hq hq1 (fun A w => (f w - c (A, w)) ^ 2)
    refine le_of_le_of_eq (Finset.sum_le_sum fun A _ => ?_) e.symm
    refine mul_le_mul_of_nonneg_left ?_ (hq A)
    have hdep : DepOutside A (fun w => c (A, w)) := fun w w' hw =>
      fibreConst_fibreE J maskOut _ _ _ ((maskOut_same_iff A w w').mpr hw)
    rw [E_sq_sub_eq_add_intOut D A f _ hdep]
    linarith [(prodDesign D).E_nonneg (X := fun w => (intOut D A f w - c (A, w)) ^ 2)
      fun _ => sq_nonneg _]

/-- **Lemma 6 (spectral_ber), lower bound.** Under a product design with [`S ⊥ W`](hyp:q), [every
`λ ≤ min_j Pr(j ∈ S)` is a Poincaré constant of Gibbs rerandomization](goal). -/
theorem isPoincareConst_gibbs_prod (lam : ℝ) (hlam : ∀ j, lam ≤ inclProb q j) :
    IsPoincareConst (prodDesign D) (gibbsKernel (indepRule D q hq hq1)) lam := by
  intro f
  rw [dirichlet_gibbs_prod]
  exact efronStein_subset D f q hq lam hlam

omit [∀ i, DecidableEq (α i)] in
/-- A function of one coordinate: `E[f | W_{−A}] = f` if `j ∉ A`, else `E f`. -/
lemma intOut_coord (j : ι) (φ : α j → ℝ) (A : Finset ι) (w : ∀ i, α i) :
    intOut D A (fun v => φ (v j)) w = if j ∈ A then (D j).E φ else φ (w j) := by
  unfold intOut
  split_ifs with hj
  · simp only [mergeOn, hj, ↓reduceIte]
    exact FiniteDesign.E_prod_apply D j φ
  · simp only [mergeOn, hj, ↓reduceIte]
    exact FiniteDesign.E_const _ _

/-- **Lemma 6 (spectral_ber), sharpness.** If [every coordinate's design is
nondegenerate](hyp:hnd), [the best Poincaré constant of Gibbs rerandomization is `min_j Pr(j ∈
S)`](goal), so `s_eff = m · min_j Pr(j ∈ S)` (Bernoulli designs with `π_j ∈ (0, 1)`, and any
finite alphabets). -/
theorem poincareGap_gibbs_prod [Nonempty ι] (hnd : ∀ j, ∃ φ : α j → ℝ, 0 < (D j).Var φ) :
    poincareGap (prodDesign D) (gibbsKernel (indepRule D q hq hq1))
      = Finset.univ.inf' Finset.univ_nonempty (inclProb q) := by
  set lam0 := Finset.univ.inf' Finset.univ_nonempty (inclProb q)
  have h0 : IsPoincareConst (prodDesign D) (gibbsKernel (indepRule D q hq hq1)) lam0 :=
    isPoincareConst_gibbs_prod D q hq hq1 lam0 (fun j => Finset.inf'_le _ (Finset.mem_univ j))
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (inclProb q)
  obtain ⟨φ, hφ⟩ := hnd j
  set f : (∀ i, α i) → ℝ := fun v => φ (v j)
  have hVar : (prodDesign D).Var f = (D j).Var φ := by
    unfold FiniteDesign.Var
    rw [FiniteDesign.E_prod_apply D j φ]
    exact FiniteDesign.E_prod_apply D j (fun a => (φ a - (D j).E φ) ^ 2)
  have hdir : dirichlet (prodDesign D) (gibbsKernel (indepRule D q hq hq1)) f
      = inclProb q j * (D j).Var φ := by
    rw [dirichlet_gibbs_prod, inclProb, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [f, intOut_coord]
    split_ifs with hA
    · exact congrArg (q A * ·) (FiniteDesign.E_prod_apply D j (fun a => (φ a - (D j).E φ) ^ 2))
    · simp
  have hle : ∀ lam, IsPoincareConst (prodDesign D) (gibbsKernel (indepRule D q hq hq1)) lam →
      lam ≤ lam0 := by
    intro lam h
    have := h f
    rw [hdir, hVar, ← hj] at this
    exact le_of_mul_le_mul_right this hφ
  exact le_antisymm (csSup_le ⟨_, h0⟩ hle) (le_csSup ⟨lam0, hle⟩ h0)

/-- **Lemma 6 (spectral_ber).** Under a product design with nondegenerate coordinates and `S ⊥
W`, [`s_eff = m · min_j Pr(j ∈ S)`](goal): Theorem 11's explicit `s_eff` is Definition 6's. -/
theorem sEff_indepRule [Nonempty ι] (hnd : ∀ j, ∃ φ : α j → ℝ, 0 < (D j).Var φ) :
    sEff (indepRule D q hq hq1) = sEffIndep q := by
  rw [sEff, sEffIndep, poincareGap_gibbs_prod D q hq hq1 hnd]

end ProductGap

end NeymanJackknife
end ExperimentLib
