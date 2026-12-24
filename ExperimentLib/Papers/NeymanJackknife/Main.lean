/-
Park & Wager (arXiv:2604.24017v2), Theorems 1 and 5: the Neyman Jackknife is conservative in
expectation, and it needs `s_eff > 0`.

* Theorem 5 ("Main"): `nj_decomp`, `E_njVar_decomp` (eq. (decomp)),
  `nj_conservative_of_poincare` (any Poincaré constant `λ > 0`), `nj_conservative` (`0 < s_eff`).
* Theorem 1: `var_le_E_njVar_bool`, Theorem 5 with `𝒳 = {0, 1}`.
* The paper allows `s_eff ∈ [0, m]`: `nj_seff_zero_counterexample` (`s_eff = 0`, `V̂ = 0 < Var
  f`, and every summand is `0`).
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

section General

variable [∀ i, DecidableEq (α i)] {D : FiniteDesign (∀ i, α i)} (R : SubsetRule D)

/-- **Eq. (decomp).** For [a computable proxy](hyp:hg), with `c = E[f(W) | S, W_{−S}]`, [`E ∑_A
μ(W, A)(f − g)² = E(f − c)² + E(c − g)²`](goal): the oracle term plus the proxy error. -/
theorem nj_decomp (f : (∀ i, α i) → ℝ) (g : Finset ι → (∀ i, α i) → ℝ) (hg : Computable g) :
    D.E (njSum R f g)
      = (jointDesign R).E (fun x =>
          (f x.2 - fibreE (jointDesign R) maskOut (fun y => f y.2) x) ^ 2)
        + (jointDesign R).E (fun x =>
          (fibreE (jointDesign R) maskOut (fun y => f y.2) x - g x.1 x.2) ^ 2) := by
  rw [E_njSum]
  exact E_sq_sub_eq_add (jointDesign R) maskOut (fun y => f y.2) (fun x => g x.1 x.2)
    (fibreConst_proxy g hg)

/-- **Eq. (decomp), as printed**: for [a computable proxy](hyp:hg), [`E V̂ = (m/s) E(f − c)² + (m/s)
E(g − c)²`](goal) with `c = E[f(W) | S, W_{−S}]`, for [any value `s`](hyp:s) in the factor `m/s`
(the paper's is `s_eff = m λ`, for which `m/s_eff = 1/λ`). -/
theorem E_njVar_decomp (s : ℝ) (f : (∀ i, α i) → ℝ) (g : Finset ι → (∀ i, α i) → ℝ)
    (hg : Computable g) :
    D.E (njVar R s f g)
      = (Fintype.card ι / s) * (jointDesign R).E (fun x =>
          (f x.2 - fibreE (jointDesign R) maskOut (fun y => f y.2) x) ^ 2)
        + (Fintype.card ι / s) * (jointDesign R).E (fun x =>
          (g x.1 x.2 - fibreE (jointDesign R) maskOut (fun y => f y.2) x) ^ 2) := by
  unfold njVar
  rw [FiniteDesign.E_const_mul, nj_decomp R f g hg, mul_add]
  congr 2
  exact FiniteDesign.E_congr _ fun x => by ring

/-- **Theorem 5 ("Main"), any Poincaré constant.** For [a positive](hyp:hpos) [Poincaré constant
`λ` of Gibbs rerandomization](hyp:hlam) and [a computable proxy](hyp:hg), [`Var f(W) ≤ E[(1/λ)
∑_A μ(W, A)(f(W) − g(A, W_{−A}))²]`](goal). -/
theorem nj_conservative_of_poincare (lam : ℝ) (hpos : 0 < lam)
    (hlam : IsPoincareConst D (gibbsKernel R) lam) (f : (∀ i, α i) → ℝ)
    (g : Finset ι → (∀ i, α i) → ℝ) (hg : Computable g) :
    D.Var f ≤ D.E (fun w => (1 / lam) * njSum R f g w) := by
  rw [FiniteDesign.E_const_mul, nj_decomp R f g hg]
  have h1 := var_le_fibre_residual R lam hlam f
  have h2 := (jointDesign R).E_nonneg (X := fun x =>
    (fibreE (jointDesign R) maskOut (fun y => f y.2) x - g x.1 x.2) ^ 2) fun _ => sq_nonneg _
  rw [one_div, le_inv_mul_iff₀ hpos]
  linarith

/-- **Theorem 5 ("Main").** If [the effective subset size is positive](hyp:hs), then for [every
computable proxy](hyp:hg) [the Neyman Jackknife is conservative in expectation: `E V̂ ≥ Var
f(W)`](goal). -/
theorem nj_conservative (hs : 0 < sEff R) (f : (∀ i, α i) → ℝ) (g : Finset ι → (∀ i, α i) → ℝ)
    (hg : Computable g) : D.Var f ≤ D.E (njVar R (sEff R) f g) := by
  have hm : (0 : ℝ) < Fintype.card ι := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).lt_or_eq with h | h
    · exact h
    · rw [sEff, ← h, zero_mul] at hs; exact absurd hs (lt_irrefl 0)
  have hgap : 0 < poincareGap D (gibbsKernel R) := by
    rw [sEff] at hs; exact pos_of_mul_pos_right hs hm.le
  have h := nj_conservative_of_poincare R _ hgap
    (isPoincareConst_poincareGap D _ (gibbsKernel_nonneg R)) f g hg
  refine h.trans (le_of_eq (D.E_congr fun w => ?_))
  unfold njVar sEff
  rw [div_mul_cancel_left₀ hm.ne']
  ring

/-- If [the update set is empty](hyp:h) whenever `π(w) > 0`, Gibbs rerandomization never moves:
[its Dirichlet form is `0`](goal). -/
theorem dirichlet_gibbsKernel_of_empty (h : ∀ w A, D.p w ≠ 0 → A ≠ ∅ → R.μ w A = 0)
    (f : (∀ i, α i) → ℝ) : dirichlet D (gibbsKernel R) f = 0 := by
  rw [dirichlet_gibbsKernel]
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases x with ⟨A, w⟩
  by_cases hp : (jointDesign R).p (A, w) = 0
  · rw [hp, zero_mul]
  have hw : D.p w ≠ 0 := fun h0 => hp (by rw [jointDesign_p, h0, zero_mul])
  have hA : A = ∅ := by
    by_contra hA
    exact hp (by rw [jointDesign_p, h w A hw hA, mul_zero])
  subst hA
  -- the fibre of `(∅, w)` is `{(∅, w)}`
  have hfe : fibreE (jointDesign R) maskOut (fun y => f y.2) (∅, w) = f w := by
    unfold fibreE fibreMass
    have hsum : ∀ (F : Finset ι × (∀ i, α i) → ℝ),
        (∑ y, if maskOut y = maskOut (∅, w) then F y else 0) = F (∅, w) := by
      intro F
      rw [Finset.sum_eq_single (∅, w)]
      · simp
      · intro y _ hy
        rw [ite_eq_right]
        intro hyx
        obtain ⟨h1, h2⟩ := maskOut_eq_iff.mp hyx
        exact hy (Prod.ext h1 (funext fun i => h2 i (by rw [h1]; exact Finset.notMem_empty i)))
      · simp
    rw [hsum (fun y => (jointDesign R).p y * f y.2), hsum (fun y => (jointDesign R).p y)]
    exact mul_div_cancel_left₀ _ hp
  simp only [hfe, sub_self]
  ring

end General

/-- **Theorem 1.** For [a design on `{0, 1}^m`](hyp:D), [a subset-sampling rule](hyp:R) with
[positive effective subset size](hyp:hs) and [any computable proxy](hyp:hg), [`E V̂ ≥ Var
f(W)`](goal): Theorem 5 with `𝒳 = {0, 1}`. -/
theorem var_le_E_njVar_bool {D : FiniteDesign (ι → Bool)} (R : SubsetRule D) (hs : 0 < sEff R)
    (f : (ι → Bool) → ℝ) (g : Finset ι → (ι → Bool) → ℝ) (hg : Computable g) :
    D.Var f ≤ D.E (njVar R (sEff R) f g) :=
  nj_conservative R hs f g hg

/-! ### `s_eff = 0`: the gap in Theorems 1, 5 and 11 -/

section Counterexample

/-- A fair coin. -/
noncomputable def fairCoin : FiniteDesign Bool where
  p _ := 1 / 2
  p_nonneg _ := by norm_num
  p_sum := by rw [Fintype.sum_bool]; norm_num

/-- One intervention unit with a fair coin; `S = ∅` always. -/
noncomputable def emptyRule : SubsetRule (prodDesign (fun _ : Fin 1 => fairCoin)) where
  μ _ A := if A = ∅ then 1 else 0
  nonneg _ A _ := by split_ifs <;> norm_num
  sum_one _ _ := by rw [Finset.sum_ite_eq']; simp

/-- **`s_eff = 0` breaks Theorems 1, 5 and 11.** One unit, a fair coin, and the rule `S = ∅`
(independent of `W`, so `min_j Pr(j ∈ S) = 0` too). Then [`s_eff = 0`; for `f(W) = W₁` and the
exact proxy `g(∅, W) = f(W)` (`g = 0` otherwise) every summand of `V̂` with positive weight is
`0`; so `V̂ = 0` (Lean's `x/0 = 0`, or `∞ · 0 = 0`) while `Var f = 1/4`](goal). The paper states
the estimator for `s_eff ∈ [0, m]`; Theorems 1, 5 and 11 need `s_eff > 0`. -/
theorem nj_seff_zero_counterexample :
    let D := prodDesign (fun _ : Fin 1 => fairCoin)
    let f : (Fin 1 → Bool) → ℝ := fun w => if w 0 then 1 else 0
    let g : Finset (Fin 1) → (Fin 1 → Bool) → ℝ := fun A w => if A = ∅ then f w else 0
    sEff emptyRule = 0 ∧ Computable g ∧ (∀ w, njSum emptyRule f g w = 0)
      ∧ D.E (njVar emptyRule (sEff emptyRule) f g) = 0 ∧ D.Var f = 1 / 4 := by
  intro D f g
  have hVar : D.Var f = 1 / 4 := by
    have hE : ∀ F : Bool → ℝ, D.E (fun w => F (w 0)) = (F true + F false) / 2 := by
      intro F
      rw [FiniteDesign.E_prod_apply (fun _ : Fin 1 => fairCoin) 0 F]
      unfold FiniteDesign.E fairCoin
      rw [Fintype.sum_bool]; ring
    unfold FiniteDesign.Var
    have h1 : D.E f = 1 / 2 := by
      have := hE (fun b => if b then 1 else 0); simp only [f]; rw [this]; norm_num
    rw [h1]
    have := hE (fun b => ((if b then (1 : ℝ) else 0) - 1 / 2) ^ 2)
    simp only [f]; rw [this]; norm_num
  have hdir : ∀ F, dirichlet D (gibbsKernel emptyRule) F = 0 :=
    dirichlet_gibbsKernel_of_empty emptyRule (fun _ A _ hA => by simp [emptyRule, hA])
  have hgap : poincareGap D (gibbsKernel emptyRule) = 0 := by
    have h0 : IsPoincareConst D (gibbsKernel emptyRule) 0 := fun F => by rw [zero_mul, hdir]
    have hle : ∀ lam, IsPoincareConst D (gibbsKernel emptyRule) lam → lam ≤ 0 := by
      intro lam h
      have := h f
      rw [hdir, hVar] at this
      linarith
    exact le_antisymm (csSup_le ⟨0, h0⟩ hle) (le_csSup ⟨0, hle⟩ h0)
  have hs : sEff emptyRule = 0 := by rw [sEff, hgap, mul_zero]
  have hsum : ∀ w, njSum emptyRule f g w = 0 := by
    intro w
    unfold njSum
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases hA : A = ∅
    · simp [emptyRule, g, hA]
    · simp [emptyRule, hA]
  refine ⟨hs, ?_, hsum, ?_, hVar⟩
  · intro A w w' h
    by_cases hA : A = ∅
    · simp only [g, hA, ↓reduceIte]
      congr 1
      funext i
      exact h i (by rw [hA]; exact Finset.notMem_empty i)
    · simp [g, hA]
  · unfold njVar
    simp [hsum]

end Counterexample

end NeymanJackknife
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.NeymanJackknife

@[deprecated (since := "2026-12-13")] alias thm1_conservative := var_le_E_njVar_bool

end ExperimentLib.NeymanJackknife
