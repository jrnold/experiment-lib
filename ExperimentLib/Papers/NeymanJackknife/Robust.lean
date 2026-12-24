/-
Park & Wager (arXiv:2604.24017v2), §S5: robustness to approximate measurability.

* `sqrt_E_sq_add_le`: Minkowski's inequality `√E(X + Y)² ≤ √E X² + √E Y²` on a finite design.
* Lemma S5, finite form: `robust_finite`. For any `G(S, W)` (not necessarily computable from
  `(S, W_{−S})`) and any Poincaré constant `λ` of Gibbs rerandomization, `√E(f − G)² ≥ √(λ Var f) −
  √E(G − E[G | S, W_{−S}])²`. `robust_finite_sq` squares it.
* Lemma S5 as printed (asymptotic): `robust_asymptotic`, for a sequence of problems with spectral
  gaps `λₘ > 0`. If `ε = o(λ Var f)` then `λ⁻¹ E(f − G)² ≥ (1 − o(1)) Var f`.
* `pairE_le`, `gibbsE_le_of_local`: a pointwise bound on `F(S, W, W')` over pairs that agree off
  `S` bounds its Gibbs expectation by `∑_A Pr(S = A) B_A`.
* Prop S7 (time series), finite core for any product design and any partition:
  `robust_parts`, with the proxy `(T − |D_k|)⁻¹ ∑_{t ∉ D_k} ψ_t` and per-unit sensitivities
  `δ_{k,t}`: `√E V̂ ≥ √Var τ̂ − √(K ε)`, `ε = ½ K⁻¹ ∑_k (T − |D_k|)⁻¹ ∑_{t∉D_k} δ_{k,t}²`.
-/
module

public import ExperimentLib.Papers.NeymanJackknife.BiasVariance
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace NeymanJackknife

/-! ### Minkowski's inequality on a finite design -/

section Minkowski

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-- **Cauchy–Schwarz** on a finite design: [`E[XY] ≤ √E X² √E Y²`](goal). -/
theorem E_mul_le_sqrt (X Y : Ω → ℝ) :
    D.E (fun z => X z * Y z) ≤ Real.sqrt (D.E (fun z => X z ^ 2))
      * Real.sqrt (D.E (fun z => Y z ^ 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z => Real.sqrt (D.p z) * X z) (fun z => Real.sqrt (D.p z) * Y z)
  have hp : ∀ z, Real.sqrt (D.p z) ^ 2 = D.p z := fun z => Real.sq_sqrt (D.p_nonneg z)
  have e1 : ∑ z, Real.sqrt (D.p z) * X z * (Real.sqrt (D.p z) * Y z)
    = D.E (fun z => X z * Y z) := by
    unfold FiniteDesign.E
    exact Finset.sum_congr rfl fun z _ => by linear_combination (X z * Y z) * hp z
  have e2 : ∑ z, (Real.sqrt (D.p z) * X z) ^ 2 = D.E (fun z => X z ^ 2) := by
    unfold FiniteDesign.E
    exact Finset.sum_congr rfl fun z _ => by linear_combination (X z ^ 2) * hp z
  have e3 : ∑ z, (Real.sqrt (D.p z) * Y z) ^ 2 = D.E (fun z => Y z ^ 2) := by
    unfold FiniteDesign.E
    exact Finset.sum_congr rfl fun z _ => by linear_combination (Y z ^ 2) * hp z
  rw [e1, e2, e3] at hcs
  have hX : 0 ≤ D.E (fun z => X z ^ 2) := D.E_nonneg fun z => sq_nonneg _
  have hY : 0 ≤ D.E (fun z => Y z ^ 2) := D.E_nonneg fun z => sq_nonneg _
  calc D.E (fun z => X z * Y z) ≤ |D.E (fun z => X z * Y z)| := le_abs_self _
    _ = Real.sqrt (D.E (fun z => X z * Y z) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (D.E (fun z => X z ^ 2) * D.E (fun z => Y z ^ 2)) := Real.sqrt_le_sqrt hcs
    _ = _ := Real.sqrt_mul hX _

/-- **Minkowski's inequality** on a finite design: [`√E(X + Y)² ≤ √E X² + √E Y²`](goal). -/
theorem sqrt_E_sq_add_le (X Y : Ω → ℝ) :
    Real.sqrt (D.E (fun z => (X z + Y z) ^ 2))
      ≤ Real.sqrt (D.E (fun z => X z ^ 2)) + Real.sqrt (D.E (fun z => Y z ^ 2)) := by
  have hX : 0 ≤ D.E (fun z => X z ^ 2) := D.E_nonneg fun z => sq_nonneg _
  have hY : 0 ≤ D.E (fun z => Y z ^ 2) := D.E_nonneg fun z => sq_nonneg _
  have hexp : D.E (fun z => (X z + Y z) ^ 2)
      = D.E (fun z => X z ^ 2) + 2 * D.E (fun z => X z * Y z) + D.E (fun z => Y z ^ 2) := by
    rw [← D.E_const_mul, ← D.E_add, ← D.E_add]
    exact D.E_congr fun z => by ring
  have hcs := E_mul_le_sqrt D X Y
  have hsum : D.E (fun z => (X z + Y z) ^ 2)
      ≤ (Real.sqrt (D.E (fun z => X z ^ 2)) + Real.sqrt (D.E (fun z => Y z ^ 2))) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
    nlinarith
  calc Real.sqrt (D.E (fun z => (X z + Y z) ^ 2))
      ≤ Real.sqrt ((Real.sqrt (D.E (fun z => X z ^ 2))
          + Real.sqrt (D.E (fun z => Y z ^ 2))) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = _ := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end Minkowski

/-! ### Lemma S5 -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
  [∀ i, DecidableEq (α i)] {D : FiniteDesign (∀ i, α i)} (R : SubsetRule D)

/-- **Lemma S5, finite form.** For [a Poincaré constant `λ` of Gibbs
rerandomization](hyp:hlam), [an estimator](hyp:f) and [any function `G(S, W)`](hyp:G) (it need not
be computable from `(S, W_{−S})`), with `c = E[G | S, W_{−S}]`: [`√E(f(W) − G(S, W))² ≥ √(λ Var
f(W)) − √E(G − c)²`](goal). -/
theorem robust_finite (lam : ℝ)
    (hlam : IsPoincareConst D (gibbsKernel R) lam) (f : (∀ i, α i) → ℝ)
    (G : Finset ι → (∀ i, α i) → ℝ) :
    Real.sqrt (lam * D.Var f)
        - Real.sqrt ((jointDesign R).E (fun x =>
            (G x.1 x.2 - fibreE (jointDesign R) maskOut (fun y => G y.1 y.2) x) ^ 2))
      ≤ Real.sqrt ((jointDesign R).E (fun x => (f x.2 - G x.1 x.2) ^ 2)) := by
  set J := jointDesign R
  set c := fibreE J maskOut (fun y => G y.1 y.2)
  -- `E(f − c)² ≥ λ Var f`: `c` is a computable proxy
  have h1 : lam * D.Var f ≤ J.E (fun x => (f x.2 - c x) ^ 2) := by
    have hc : FibreConst maskOut c := fibreConst_fibreE J maskOut _
    have := E_sq_sub_fibreE_le J maskOut (fun y => f y.2) c hc
    exact (var_le_fibre_residual R lam hlam f).trans this
  -- Minkowski: `‖f − c‖ ≤ ‖f − G‖ + ‖G − c‖`
  have h2 := sqrt_E_sq_add_le J (fun x => f x.2 - G x.1 x.2) (fun x => G x.1 x.2 - c x)
  have h3 : J.E (fun x => ((f x.2 - G x.1 x.2) + (G x.1 x.2 - c x)) ^ 2)
      = J.E (fun x => (f x.2 - c x) ^ 2) := J.E_congr fun x => by ring
  rw [h3] at h2
  have h4 : Real.sqrt (lam * D.Var f) ≤ Real.sqrt (J.E (fun x => (f x.2 - c x) ^ 2)) :=
    Real.sqrt_le_sqrt h1
  linarith

/-- **Lemma S5, squared.** Under the hypotheses of `robust_finite`, if [the measurability error
`ε = E(G − E[G | S, W_{−S}])²` is at most `λ Var f`](hyp:hsmall), then [`E(f − G)² ≥ (√(λ Var f) −
√ε)²`](goal). -/
theorem robust_finite_sq (lam : ℝ)
    (hlam : IsPoincareConst D (gibbsKernel R) lam) (f : (∀ i, α i) → ℝ)
    (G : Finset ι → (∀ i, α i) → ℝ)
    (hsmall : (jointDesign R).E (fun x =>
        (G x.1 x.2 - fibreE (jointDesign R) maskOut (fun y => G y.1 y.2) x) ^ 2)
      ≤ lam * D.Var f) :
    (Real.sqrt (lam * D.Var f)
        - Real.sqrt ((jointDesign R).E (fun x =>
            (G x.1 x.2 - fibreE (jointDesign R) maskOut (fun y => G y.1 y.2) x) ^ 2))) ^ 2
      ≤ (jointDesign R).E (fun x => (f x.2 - G x.1 x.2) ^ 2) := by
  have h := robust_finite R lam hlam f G
  have hnn : 0 ≤ Real.sqrt (lam * D.Var f)
      - Real.sqrt ((jointDesign R).E (fun x =>
          (G x.1 x.2 - fibreE (jointDesign R) maskOut (fun y => G y.1 y.2) x) ^ 2)) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt hsmall)
  have hE : 0 ≤ (jointDesign R).E (fun x => (f x.2 - G x.1 x.2) ^ 2) :=
    (jointDesign R).E_nonneg fun _ => sq_nonneg _
  calc _ ≤ Real.sqrt ((jointDesign R).E (fun x => (f x.2 - G x.1 x.2) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hnn h 2
    _ = _ := Real.sq_sqrt hE

end General

/-- The limit step of Lemma S5, for real sequences: if [`√aₘ ≥ √(λₘ Vₘ) − √εₘ`](hyp:hfin) with
[`λₘ > 0`](hyp:hlam), [`Vₘ ≥ 0`](hyp:hV), [`aₘ ≥ 0`](hyp:ha0) and [`εₘ = o(λₘ Vₘ)`](hyp:hlim),
then [for every `δ > 0`, eventually `λₘ⁻¹ aₘ ≥ (1 − δ) Vₘ`](goal). -/
lemma one_sub_mul_le_of_sqrt_sub_le (lam V e a : ℕ → ℝ) (hlam : ∀ m, 0 < lam m)
    (hV : ∀ m, 0 ≤ V m) (ha0 : ∀ m, 0 ≤ a m)
    (hfin : ∀ m, Real.sqrt (lam m * V m) - Real.sqrt (e m) ≤ Real.sqrt (a m))
    (hlim : e =o[atTop] fun m => lam m * V m) :
    ∀ δ > 0, ∀ᶠ m in atTop, (1 - δ) * V m ≤ (1 / lam m) * a m := by
  intro δ hδ
  set η : ℝ := min δ 1 / 2 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by rw [hη]; linarith [min_le_right δ 1]
  have hηδ : 2 * η ≤ δ := by rw [hη]; linarith [min_le_left δ 1]
  filter_upwards [hlim.bound (show 0 < η ^ 2 by positivity)] with m hm
  have hLV : 0 ≤ lam m * V m := mul_nonneg (hlam m).le (hV m)
  -- `√εₘ ≤ η √(λₘ Vₘ)`
  have hse : Real.sqrt (e m) ≤ η * Real.sqrt (lam m * V m) := by
    have : e m ≤ η ^ 2 * (lam m * V m) := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hLV] at hm
      exact (le_abs_self _).trans hm
    calc Real.sqrt (e m) ≤ Real.sqrt (η ^ 2 * (lam m * V m)) := Real.sqrt_le_sqrt this
      _ = η * Real.sqrt (lam m * V m) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hη0.le]
  have hsa : (1 - η) * Real.sqrt (lam m * V m) ≤ Real.sqrt (a m) := by
    have := hfin m; nlinarith
  have hnn : 0 ≤ (1 - η) * Real.sqrt (lam m * V m) := by
    have : 0 ≤ 1 - η := by linarith
    positivity
  have ha : (1 - η) ^ 2 * (lam m * V m) ≤ a m := by
    have h2 := pow_le_pow_left₀ hnn hsa 2
    rw [mul_pow, Real.sq_sqrt hLV, Real.sq_sqrt (ha0 m)] at h2
    exact h2
  have hcoef : 1 - δ ≤ (1 - η) ^ 2 := by nlinarith
  rw [one_div, le_inv_mul_iff₀ (hlam m)]
  calc lam m * ((1 - δ) * V m) = (1 - δ) * (lam m * V m) := by ring
    _ ≤ (1 - η) ^ 2 * (lam m * V m) := mul_le_mul_of_nonneg_right hcoef hLV
    _ ≤ a m := ha

/-- **Lemma S5 (asymptotic form).** Take a sequence of problems, the `m`-th with [a design on a
finite product space](hyp:D), [a subset-sampling rule](hyp:R) whose Gibbs rerandomization has
[spectral gap `λₘ > 0`](hyp:hlam), [an estimator `fₘ`](hyp:f) and [any function `Gₘ(S,
W)`](hyp:G) as proxy. If [`E(Gₘ − E[Gₘ | S, W_{−S}])² = o(λₘ Var fₘ)`](hyp:hlim), then [for every
`δ > 0`, eventually `λₘ⁻¹ E(fₘ − Gₘ)² ≥ (1 − δ) Var fₘ`](goal), that is `λ⁻¹ E(f − f^{(−S)})² ≥
(1 − o(1)) Var f`. -/
theorem robust_asymptotic {ι : ℕ → Type*} [∀ m, Fintype (ι m)] [∀ m, DecidableEq (ι m)]
    {α : ∀ m, ι m → Type*} [∀ m i, Fintype (α m i)] [∀ m i, DecidableEq (α m i)]
    (D : ∀ m, FiniteDesign (∀ i, α m i)) (R : ∀ m, SubsetRule (D m))
    (f : ∀ m, (∀ i, α m i) → ℝ) (G : ∀ m, Finset (ι m) → (∀ i, α m i) → ℝ)
    (hlam : ∀ m, 0 < poincareGap (D m) (gibbsKernel (R m)))
    (hlim : (fun m => (jointDesign (R m)).E (fun x =>
        (G m x.1 x.2 - fibreE (jointDesign (R m)) maskOut (fun y => G m y.1 y.2) x) ^ 2))
      =o[atTop] fun m => poincareGap (D m) (gibbsKernel (R m)) * (D m).Var (f m)) :
    ∀ δ > 0, ∀ᶠ m in atTop, (1 - δ) * (D m).Var (f m)
      ≤ (1 / poincareGap (D m) (gibbsKernel (R m)))
        * (jointDesign (R m)).E (fun x => (f m x.2 - G m x.1 x.2) ^ 2) :=
  one_sub_mul_le_of_sqrt_sub_le _ _ _ _ hlam (fun _ => FiniteDesign.Var_nonneg _ _)
    (fun m => (jointDesign (R m)).E_nonneg fun _ => sq_nonneg _)
    (fun m => robust_finite (R m) _
      (isPoincareConst_poincareGap (D m) _ (gibbsKernel_nonneg (R m))) (f m) (G m)) hlim

/-! ### Bounding the measurability error -/

section Local

variable {Ω : Type*} [Fintype Ω] {β : Type*} [DecidableEq β] (D : FiniteDesign Ω) (κ : Ω → β)

/-- If [`F(ω, ω') ≤ B(ω)` whenever `κ ω = κ ω'`](hyp:hF), then [the fibre-redraw expectation of
`F` is at most `E B`](goal). -/
theorem pairE_le (F : Ω → Ω → ℝ) (B : Ω → ℝ) (hF : ∀ x y, κ y = κ x → F x y ≤ B x) :
    pairE D κ F ≤ D.E B := by
  unfold pairE FiniteDesign.E
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hm : fibreMass D κ x = 0
  · have hp : D.p x = 0 := le_antisymm (hm ▸ p_le_fibreMass D κ x) (D.p_nonneg x)
    rw [hp, zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun y _ => by split_ifs <;> simp)
  · have hmass : ∑ y, (if κ y = κ x then D.p x * D.p y * (fibreMass D κ x)⁻¹ * B x else 0)
        = D.p x * B x := by
      have : ∑ y, (if κ y = κ x then D.p x * D.p y * (fibreMass D κ x)⁻¹ * B x else 0)
          = (D.p x * (fibreMass D κ x)⁻¹ * B x) * fibreMass D κ x := by
        unfold fibreMass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      rw [this]; field_simp
    rw [← hmass]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with h
    · have hw : 0 ≤ D.p x * D.p y * (fibreMass D κ x)⁻¹ :=
        mul_nonneg (mul_nonneg (D.p_nonneg x) (D.p_nonneg y))
          (inv_nonneg.mpr (fibreMass_nonneg D κ x))
      exact mul_le_mul_of_nonneg_left (hF x y h) hw
    · exact le_refl 0

end Local

section Indep

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
  [∀ i, DecidableEq (α i)] {D : FiniteDesign (∀ i, α i)} (R : SubsetRule D)

/-- If [`F(A, w, w') ≤ B_A` whenever `w, w'` agree off `A`](hyp:hF), then [the Gibbs expectation
of `F(S, W, W')` is at most `∑_A E[μ(W, A)] B_A`](goal). -/
theorem gibbsE_le_of_local (F : Finset ι → (∀ i, α i) → (∀ i, α i) → ℝ) (B : Finset ι → ℝ)
    (hF : ∀ A w w', (∀ i, i ∉ A → w i = w' i) → F A w w' ≤ B A) :
    gibbsE R F ≤ ∑ A, D.E (fun w => R.μ w A) * B A := by
  unfold gibbsE
  refine (pairE_le (jointDesign R) maskOut _ (fun x => B x.1) fun x y h => ?_).trans (le_of_eq ?_)
  · obtain ⟨h1, h2⟩ := maskOut_eq_iff.mp h
    exact hF x.1 x.2 y.2 fun i hi => (h2 i (by rw [h1]; exact hi)).symm
  · unfold FiniteDesign.E
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by simp only [jointDesign_p]

end Indep

/-! ### Prop S7, finite core: parts with an approximately computable proxy -/

section Parts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
  [∀ i, DecidableEq (α i)] (D : ∀ i, FiniteDesign (α i))
  {U : Type*} [Fintype U] [DecidableEq U] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [∀ i, Fintype (α i)] in
lemma sum_qParts (pt : ι → κ) (hK : 0 < Fintype.card κ) : ∑ A, qParts pt A = 1 := by
  have := sum_qParts_mul pt (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rw [this]; field_simp

omit [∀ i, Fintype (α i)] [DecidableEq ι] [Fintype κ] in
lemma part_injective {pt : ι → κ} (hpt : Function.Surjective pt) :
    Function.Injective (part pt) := by
  intro k k' h
  obtain ⟨j, rfl⟩ := hpt k
  have : j ∈ part pt (pt j) := by simp [part]
  rw [h] at this
  simpa [part] using this

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
/-- [The mean of `ψ` off a dropped set](goal) `(n − |D|)⁻¹ ∑_{t ∉ D} ψ_t`, for [a set of
outcome units](hyp:Dk). -/
noncomputable def dropMeanAt (Dk : Finset U) (ψ : U → (∀ i, α i) → ℝ) (w : ∀ i, α i) : ℝ :=
  (1 / ((Fintype.card U : ℝ) - Dk.card)) * ∑ t ∈ Dkᶜ, ψ t w

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
/-- If [`|ψ_t(w) − ψ_t(w')| ≤ δ_t` for `t ∉ D`](hyp:hδ) and [`|D| < n`](hyp:hD), then [`(mean
off D at w − mean off D at w')² ≤ (n − |D|)⁻¹ ∑_{t ∉ D} δ_t²`](goal). -/
theorem dropMeanAt_sub_sq_le (Dk : Finset U) (hD : Dk.card < Fintype.card U)
    (ψ : U → (∀ i, α i) → ℝ) (δ : U → ℝ) (w w' : ∀ i, α i)
    (hδ : ∀ t, t ∉ Dk → |ψ t w - ψ t w'| ≤ δ t) :
    (dropMeanAt Dk ψ w - dropMeanAt Dk ψ w') ^ 2
      ≤ (1 / ((Fintype.card U : ℝ) - Dk.card)) * ∑ t ∈ Dkᶜ, δ t ^ 2 := by
  have hpos : (0 : ℝ) < (Fintype.card U : ℝ) - Dk.card := by
    have : (Dk.card : ℝ) < Fintype.card U := by exact_mod_cast hD
    linarith
  have hcard : ((Dkᶜ).card : ℝ) = (Fintype.card U : ℝ) - Dk.card := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]
  unfold dropMeanAt
  rw [← mul_sub, ← Finset.sum_sub_distrib, mul_pow]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Dkᶜ) (f := fun t => ψ t w - ψ t w')
  have hδ2 : ∑ t ∈ Dkᶜ, (ψ t w - ψ t w') ^ 2 ≤ ∑ t ∈ Dkᶜ, δ t ^ 2 :=
    Finset.sum_le_sum fun t ht => by
      have h := hδ t (Finset.mem_compl.mp ht)
      have h0 : 0 ≤ |ψ t w - ψ t w'| := abs_nonneg _
      calc (ψ t w - ψ t w') ^ 2 = |ψ t w - ψ t w'| ^ 2 := (sq_abs _).symm
        _ ≤ δ t ^ 2 := pow_le_pow_left₀ h0 h 2
  rw [hcard] at hcs
  have hc : (1 / ((Fintype.card U : ℝ) - Dk.card)) ^ 2 * ((Fintype.card U : ℝ) - Dk.card)
      = 1 / ((Fintype.card U : ℝ) - Dk.card) := by field_simp
  calc (1 / ((Fintype.card U : ℝ) - Dk.card)) ^ 2 * (∑ t ∈ Dkᶜ, (ψ t w - ψ t w')) ^ 2
      ≤ (1 / ((Fintype.card U : ℝ) - Dk.card)) ^ 2
          * (((Fintype.card U : ℝ) - Dk.card) * ∑ t ∈ Dkᶜ, (ψ t w - ψ t w') ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (1 / ((Fintype.card U : ℝ) - Dk.card)) * ∑ t ∈ Dkᶜ, (ψ t w - ψ t w') ^ 2 := by
        rw [← mul_assoc, hc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hδ2 (by positivity)

/-- **Prop S7, finite core.** Under [a product design](hyp:D) with [a partition whose parts are
nonempty](hyp:hpt), let `S` be a uniformly random part (so `s_eff = m/K`, Lemma 6) and let the
proxy for part `k` be the mean of `ψ_t` off [a dropped set `D_k` with `|D_k| < n`](hyp:hD), which
need not be computable from `W_{−V_k}`. If [`|ψ_t(w) − ψ_t(w')| ≤ δ_{k,t}` for `t ∉ D_k` whenever
`w, w'` agree off `V_k`](hyp:hδ), then for [any estimator](hyp:f) [`√E V̂ ≥ √Var f − √(½ ∑_k
b_k)`, `V̂ = ∑_k (f − f^{(−V_k)})²`, `b_k = (n − |D_k|)⁻¹ ∑_{t ∉ D_k} δ_{k,t}²`](goal). -/
theorem robust_parts (pt : ι → κ) (hpt : Function.Surjective pt) (hK : 0 < Fintype.card κ)
    (Dset : κ → Finset U) (hD : ∀ k, (Dset k).card < Fintype.card U)
    (ψ : U → (∀ i, α i) → ℝ) (δ : κ → U → ℝ)
    (hδ : ∀ k t, t ∉ Dset k → ∀ w w', (∀ i, i ∉ part pt k → w i = w' i) →
      |ψ t w - ψ t w'| ≤ δ k t)
    (f : (∀ i, α i) → ℝ) :
    Real.sqrt ((prodDesign D).Var f)
        - Real.sqrt ((1 / 2) * ∑ k, (1 / ((Fintype.card U : ℝ) - (Dset k).card))
            * ∑ t ∈ (Dset k)ᶜ, δ k t ^ 2)
      ≤ Real.sqrt ((prodDesign D).E (fun w => ∑ k, (f w - dropMeanAt (Dset k) ψ w) ^ 2)) := by
  set K : ℝ := (Fintype.card κ : ℝ) with hKdef
  have hK0 : (0 : ℝ) < K := by rw [hKdef]; exact_mod_cast hK
  set q := qParts pt
  have hq : ∀ A, 0 ≤ q A := qParts_nonneg pt
  have hq1 : ∑ A, q A = 1 := sum_qParts pt hK
  set R := indepRule D q hq hq1
  set b : κ → ℝ := fun k => (1 / ((Fintype.card U : ℝ) - (Dset k).card))
    * ∑ t ∈ (Dset k)ᶜ, δ k t ^ 2 with hb
  -- the proxy as a function of `(S, W)`
  set G : Finset ι → (∀ i, α i) → ℝ := fun A w =>
    ∑ k, if part pt k = A then dropMeanAt (Dset k) ψ w else 0 with hG
  have hinj := part_injective hpt
  have hGk : ∀ k w, G (part pt k) w = dropMeanAt (Dset k) ψ w := by
    intro k w
    simp only [hG]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; have : part pt k' ≠ part pt k := fun h => hk' (hinj h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- `1/K` is a Poincaré constant (Lemma 6)
  have hpc : IsPoincareConst (prodDesign D) (gibbsKernel R) (1 / K) :=
    isPoincareConst_gibbs_prod D q hq hq1 (1 / K) fun j => le_of_eq (inclProb_qParts pt j).symm
  have hfin := robust_finite R (1 / K) hpc f G
  -- the measurability error
  set B : Finset ι → ℝ := fun A => ∑ k, if part pt k = A then b k else 0 with hB
  have hBk : ∀ k, B (part pt k) = b k := by
    intro k
    simp only [hB]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; have : part pt k' ≠ part pt k := fun h => hk' (hinj h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hloc : ∀ A w w', (∀ i, i ∉ A → w i = w' i) → (G A w - G A w') ^ 2 ≤ B A := by
    intro A w w' hw
    by_cases hA : ∃ k, part pt k = A
    · obtain ⟨k, rfl⟩ := hA
      rw [hGk, hGk, hBk]
      exact dropMeanAt_sub_sq_le (Dset k) (hD k) ψ (δ k) w w' fun t ht => hδ k t ht w w' hw
    · push Not at hA
      have h0 : ∀ v, G A v = 0 := fun v =>
        Finset.sum_eq_zero fun k _ => by simp [hA k]
      have hB0 : B A = 0 := Finset.sum_eq_zero fun k _ => by simp [hA k]
      rw [h0, h0, hB0]; norm_num
  have hgibbs := gibbsE_le_of_local R (fun A w w' => (G A w - G A w') ^ 2) B hloc
  have hEμ : ∀ A, (prodDesign D).E (fun w => R.μ w A) = q A := fun A =>
    FiniteDesign.E_const _ _
  have hsumB : ∑ A, (prodDesign D).E (fun w => R.μ w A) * B A = (1 / K) * ∑ k, b k := by
    simp only [hEμ]
    rw [sum_qParts_mul pt B]
    simp only [hBk, hKdef]
  have herr : (jointDesign R).E (fun x =>
      (G x.1 x.2 - fibreE (jointDesign R) maskOut (fun y => G y.1 y.2) x) ^ 2)
        ≤ (1 / K) * ((1 / 2) * ∑ k, b k) := by
    rw [robust_identity R G]
    calc (1 / 2) * gibbsE R (fun A w w' => (G A w - G A w') ^ 2)
        ≤ (1 / 2) * ((1 / K) * ∑ k, b k) := by
          have := hgibbs.trans (le_of_eq hsumB)
          linarith
      _ = _ := by ring
  -- `E(f − G)²` over `(S, W)` is `K⁻¹ E V̂`
  have hEJ : (jointDesign R).E (fun x => (f x.2 - G x.1 x.2) ^ 2)
      = (1 / K) * (prodDesign D).E (fun w => ∑ k, (f w - dropMeanAt (Dset k) ψ w) ^ 2) := by
    rw [indepRule_E D q hq hq1 (fun A w => (f w - G A w) ^ 2), sum_qParts_mul pt,
      FiniteDesign.E_sum]
    simp only [hGk, hKdef]
  rw [hEJ] at hfin
  -- scale by `√K`
  have hb0 : 0 ≤ ∑ k, b k := Finset.sum_nonneg fun k _ => by
    simp only [hb]
    refine mul_nonneg ?_ (Finset.sum_nonneg fun t _ => sq_nonneg _)
    have : ((Dset k).card : ℝ) < Fintype.card U := by exact_mod_cast hD k
    have : (0 : ℝ) < (Fintype.card U : ℝ) - (Dset k).card := by linarith
    positivity
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
  have hscale : ∀ x : ℝ, 0 ≤ x → Real.sqrt K * Real.sqrt ((1 / K) * x) = Real.sqrt x := by
    intro x hx
    rw [← Real.sqrt_mul hK0.le, ← mul_assoc, mul_one_div_cancel hK0.ne', one_mul]
  have hVar0 : 0 ≤ (prodDesign D).Var f := (prodDesign D).E_nonneg fun _ => sq_nonneg _
  have hEV0 : 0 ≤ (prodDesign D).E (fun w => ∑ k, (f w - dropMeanAt (Dset k) ψ w) ^ 2) :=
    (prodDesign D).E_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have herr' := Real.sqrt_le_sqrt herr
  have key : Real.sqrt ((1 / K) * (prodDesign D).Var f) - Real.sqrt ((1 / K) * ((1 / 2) * ∑ k, b k))
      ≤ Real.sqrt ((1 / K) * (prodDesign D).E
      (fun w => ∑ k, (f w - dropMeanAt (Dset k) ψ w) ^ 2)) := by
    linarith
  have := mul_le_mul_of_nonneg_left key hsK.le
  rw [mul_sub, hscale _ hVar0, hscale _ (by positivity), hscale _ hEV0] at this
  exact this

end Parts

end NeymanJackknife
end ExperimentLib
