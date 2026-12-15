/-
M37: Pollmann, "Causal Inference for Spatial Treatments" (arXiv:2011.00373 v3), Theorem 1(iv)
and Remark 1. See `docs/notes/pollmann-proof-check.md`.

The variance of the infeasible estimator `τ̃` is a quadratic form in the indicators
`Mᵢᵐ Tₛᵃ = 1(exposure of i is m, s has status a)`, indexed by `k = (i, m, s, a)`. Online
Appendix 5 splits it into the terms `Ṽ_t, Ṽ_c, Ṽ_×, Ṽ_tt, Ṽ_cc, Ṽ_ct` by separating pairs of
exposures that can occur together (`π_{i,i'}^{m,m'} > 0`) from pairs that cannot, and rewriting
the latter with the two binomial formulas.

* `quad_split`: that split for an abstract quadratic form `∑ₖ ∑ₗ Ỹₖ Ỹₗ (P₂(k, l) − P₁(k)P₁(l))`
  with an incompatibility relation `Z` (`P₂ = 0` on `Z`, symmetric) — the algebra of
  Online Appendix 5, design-free.
* Paper notation, for any design and any exposure mapping `e : I → (C → Bool) → Δ`: `pIS`
  (`π_{i,s}^{m,a}`), `pISIS` (`π_{i,s,i',s'}^{m,a,m',a'}`), `pII` (`π_{i,i'}^{m,m'}`), `vW`
  (`v_{i,s}^{m,a}`), `VA` (`Ṽ_a`), `VX` (`Ṽ_×`), `VAA` (`Ṽ_aa`, for one arm `a`), `VCT` (`Ṽ_ct`).
* `var_tauTilde_exposure`: for a properly specified exposure mapping (`Yᵢ(S) = yᵢ(eᵢ(S))`) and any
  design, `var τ̃ = (Ṽ_t + Ṽ_c + Ṽ_× − Ṽ_tt − Ṽ_cc − Ṽ_ct)/|𝕊|`.
* **Theorem 1(iv)** `var_tauTilde_eq_of_noEffectBeyond`: under Assumption 3(a), with the paper's
  exposure `Mᵢ = S ∩ {s : d(s, rᵢ) ≤ d₀}` (`restrictNear`), the same formula. Independence
  (Assumption 1) is not needed: the identity holds for every design.
* **Remark 1** `var_tauTilde_le`: with nonnegative weights, `Ṽ_tt, Ṽ_cc, Ṽ_ct ≥ 0`
  (`VAA_nonneg`, `VCT_nonneg`), so `var τ̃ ≤ (Ṽ_t + Ṽ_c + Ṽ_×)/|𝕊|`.

`VA_add`, `VX_eq`, `VAA_add` and `VCT_eq` identify the paper's terms with the parts of
`quad_split` over the index `k = (i, m, s, a)`; `tauTilde_eq_quad` writes `τ̃` through the
indicators `Mᵢᵐ Tₛᵃ` (`kX`), and `cov_kX` gives their covariances.

The paper's inner sums `∑_{m' ∈ 𝕄_i}` are read as `∑_{m' ∈ 𝕄_{i'}}`. The appendix's display of
`Ṽ_aa` carries its own `∑_{a ∈ {c, t}}`; read literally, `Ṽ_tt` and
`Ṽ_cc` would each be the sum over both arms and the formula would subtract it twice. The terms
here are for one arm, as the theorem's statement requires.
-/
module

public import ExperimentLib.Papers.Pollmann.Pollmann
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Pollmann

open Spatial

/-! ### The quadratic-form split -/

/-- The [sign of arm `a`](goal): `+1` for treatment, `−1` for control. -/
def armSign (a : Bool) : ℝ := if a then 1 else -1

section Quad

variable {K : Type*} [Fintype K] [DecidableEq K]
  (P1 : K → ℝ) (P2 : K → K → ℝ) (Z sk : K → K → Prop) [DecidableRel Z] [DecidableRel sk]
  (arm : K → Bool) (r wk yk : K → ℝ) (μ : Bool → ℝ)

/-- The [coefficient `Ỹₖ = ±rₖ wₖ (yₖ − μ_{aₖ})`](goal) of the quadratic form. -/
def qCoef (k : K) : ℝ := armSign (arm k) * r k * wk k * (yk k - μ (arm k))

/-- The [single-index part](goal) `∑ₖ P₁(k) wₖ vₖ (yₖ − μ_{aₖ})²` with
`vₖ = rₖ ((1 − P₁(k)) rₖ wₖ + ∑_{l : Z(k, l)} P₁(l) rₗ wₗ)` (`Ṽ_t + Ṽ_c`). -/
noncomputable def qOne : ℝ :=
  ∑ k, P1 k * wk k * (r k * ((1 - P1 k) * r k * wk k
      + ∑ l, if Z k l then P1 l * r l * wk l else 0)) * (yk k - μ (arm k)) ^ 2

/-- The [compatible cross part](goal) (`Ṽ_×`): pairs `k ≠ l` with `Z(k, l)` false, outside the
diagonal relation `sk`. -/
noncomputable def qCross : ℝ :=
  ∑ k, ∑ l, if ¬ sk k l ∧ ¬ Z k l then (P2 k l - P1 k * P1 l) * (armSign (arm k) * r k)
      * (armSign (arm l) * r l) * (wk k * wk l) * (yk k - μ (arm k)) * (yk l - μ (arm l))
    else 0

/-- The [same-arm incompatible part](goal) (`Ṽ_tt + Ṽ_cc` without the factor 2). -/
noncomputable def qSame : ℝ :=
  ∑ k, ∑ l, if Z k l ∧ arm k = arm l then P1 k * P1 l * (r k * r l) * (wk k * wk l)
      * ((yk k + yk l) / 2 - μ (arm k)) ^ 2 else 0

/-- The [treated–control incompatible part](goal) (`Ṽ_ct`). -/
noncomputable def qCT : ℝ :=
  ∑ k, ∑ l, if Z k l ∧ arm k = true ∧ arm l = false then P1 k * P1 l * r l * (wk k * wk l)
      * ((yk k - yk l) - (μ true - μ false)) ^ 2 else 0

omit [DecidableEq K] in
/-- **The split of Online Appendix 5.** For [first- and second-order inclusion
probabilities](hyp:P1,P2) with [`P₂ = 0` on incompatible pairs](hyp:hZ2), [`P₂(k, k) =
P₁(k)`](hyp:hdiag), [a diagonal relation](hyp:sk) such that [compatible `sk`-pairs are
equal](hyp:hsk) and [`sk` is reflexive](hyp:hskd), [a symmetric incompatibility relation](hyp:hZs)
and [`rₖ = 1` on the treated arm](hyp:hr), [`∑ₖ ∑ₗ ỸₖỸₗ (P₂(k, l) − P₁(k)P₁(l)) = qOne + qCross −
2 qSame − qCT`](goal). -/
theorem quad_split (hZ2 : ∀ k l, Z k l → P2 k l = 0) (hdiag : ∀ k, P2 k k = P1 k)
    (hsk : ∀ k l, sk k l → ¬ Z k l → k = l) (hskd : ∀ k, sk k k)
    (hZs : ∀ k l, Z k l → Z l k) (hr : ∀ k, arm k = true → r k = 1) :
    ∑ k, ∑ l, qCoef arm r wk yk μ k * qCoef arm r wk yk μ l * (P2 k l - P1 k * P1 l)
      = qOne P1 Z arm r wk yk μ + qCross P1 P2 Z sk arm r wk yk μ
        - 2 * qSame P1 Z arm r wk yk μ - qCT P1 Z arm r wk yk μ := by
  set A : K → ℝ := fun k => yk k - μ (arm k) with hA
  set G : K → K → ℝ := fun k l => P1 k * P1 l * (r k * r l) * (wk k * wk l) with hG
  have hGs : ∀ k l, G k l = G l k := fun k l => by simp only [hG]; ring
  -- pointwise split by the type of the pair
  have hpt : ∀ k l, qCoef arm r wk yk μ k * qCoef arm r wk yk μ l * (P2 k l - P1 k * P1 l)
      = ((if Z k l then G k l * (A k ^ 2 / 2 + A l ^ 2 / 2) else 0)
        - 2 * (if Z k l ∧ arm k = arm l then G k l * ((yk k + yk l) / 2 - μ (arm k)) ^ 2 else 0)
        - (if Z k l ∧ arm k = true ∧ arm l = false then G k l * (A k - A l) ^ 2 / 2 else 0)
        - (if Z k l ∧ arm k = false ∧ arm l = true then G k l * (A k - A l) ^ 2 / 2 else 0))
      + (if ¬ Z k l ∧ sk k l then
          qCoef arm r wk yk μ k * qCoef arm r wk yk μ l * (P2 k l - P1 k * P1 l) else 0)
      + (if ¬ sk k l ∧ ¬ Z k l then (P2 k l - P1 k * P1 l) * (armSign (arm k) * r k)
          * (armSign (arm l) * r l) * (wk k * wk l) * (yk k - μ (arm k)) * (yk l - μ (arm l))
        else 0) := by
    intro k l
    by_cases hz : Z k l
    · simp only [hz, true_and, not_true_eq_false, false_and, and_false, if_false, if_true,
        add_zero, hZ2 k l hz, zero_sub, qCoef, hG, hA]
      cases hak : arm k <;> cases hal : arm l <;> simp [armSign] <;> ring
    · by_cases hs : sk k l
      · simp [hz, hs]
      · simp only [hz, hs, false_and, and_false, if_false, not_false_eq_true, and_self,
          if_true, sub_zero, qCoef]
        ring
  simp only [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hpt k l,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- the diagonal pairs
  have hdg : ∑ k, ∑ l, (if ¬ Z k l ∧ sk k l then
        qCoef arm r wk yk μ k * qCoef arm r wk yk μ l * (P2 k l - P1 k * P1 l) else 0)
      = ∑ k, P1 k * (1 - P1 k) * (r k * wk k * A k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · by_cases hz : Z k k
      · have h0 : P1 k = 0 := by rw [← hdiag k]; exact hZ2 k k hz
        simp [hz, h0]
      · simp only [hz, not_false_eq_true, hskd k, and_self, if_true, hdiag k, qCoef, hA]
        cases arm k <;> simp [armSign] <;> ring
    · intro l _ hlk
      rw [if_neg]
      rintro ⟨hz, hs⟩
      exact hlk (hsk k l hs hz).symm
    · intro h; exact absurd (Finset.mem_univ k) h
  -- the symmetric halves
  have hhalf : ∑ k, ∑ l, (if Z k l then G k l * (A k ^ 2 / 2 + A l ^ 2 / 2) else 0)
      = ∑ k, ∑ l, (if Z k l then G k l * A k ^ 2 else 0) := by
    have hsw : ∑ k, ∑ l, (if Z k l then G k l * (A l ^ 2 / 2) else 0)
        = ∑ k, ∑ l, (if Z k l then G k l * (A k ^ 2 / 2) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      by_cases h : Z l k
      · rw [if_pos h, if_pos (hZs l k h), hGs]
      · rw [if_neg h, if_neg fun h' => h (hZs k l h')]
    have hsplit : ∀ k l, (if Z k l then G k l * (A k ^ 2 / 2 + A l ^ 2 / 2) else 0)
        = (if Z k l then G k l * (A k ^ 2 / 2) else 0)
          + (if Z k l then G k l * (A l ^ 2 / 2) else 0) := fun k l => by
      split_ifs <;> ring
    have e1 : ∑ k, ∑ l, (if Z k l then G k l * (A k ^ 2 / 2 + A l ^ 2 / 2) else 0)
        = ∑ k, ∑ l, (if Z k l then G k l * (A k ^ 2 / 2) else 0)
          + ∑ k, ∑ l, (if Z k l then G k l * (A l ^ 2 / 2) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => hsplit k l
    rw [e1, hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
  have hct : ∑ k, ∑ l, (if Z k l ∧ arm k = false ∧ arm l = true then
        G k l * (A k - A l) ^ 2 / 2 else 0)
      = ∑ k, ∑ l, (if Z k l ∧ arm k = true ∧ arm l = false then
        G k l * (A k - A l) ^ 2 / 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases h : Z l k ∧ arm l = false ∧ arm k = true
    · rw [if_pos h, if_pos ⟨hZs l k h.1, h.2.2, h.2.1⟩, hGs]; ring
    · rw [if_neg h, if_neg]
      rintro ⟨h1, h2, h3⟩
      exact h ⟨hZs k l h1, h3, h2⟩
  rw [hdg, hhalf, hct]
  -- assemble
  have hOne : qOne P1 Z arm r wk yk μ = ∑ k, P1 k * (1 - P1 k) * (r k * wk k * A k) ^ 2
      + ∑ k, ∑ l, (if Z k l then G k l * A k ^ 2 else 0) := by
    unfold qOne
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∑ l, (if Z k l then G k l * A k ^ 2 else 0)
        = P1 k * r k * wk k * A k ^ 2 * ∑ l, (if Z k l then P1 l * r l * wk l else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs
      · simp only [hG]; ring
      · ring
    rw [this]
    simp only [hA]
    ring
  have hSame : qSame P1 Z arm r wk yk μ
      = ∑ k, ∑ l, (if Z k l ∧ arm k = arm l then G k l * ((yk k + yk l) / 2 - μ (arm k)) ^ 2
          else 0) := rfl
  have hCT : qCT P1 Z arm r wk yk μ
      = 2 * ∑ k, ∑ l, (if Z k l ∧ arm k = true ∧ arm l = false then
          G k l * (A k - A l) ^ 2 / 2 else 0) := by
    unfold qCT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : Z k l ∧ arm k = true ∧ arm l = false
    · rw [if_pos h, if_pos h]
      simp only [hG, hA, h.2.1, h.2.2, hr k h.2.1]
      ring
    · rw [if_neg h, if_neg h, mul_zero]
  rw [hOne, hSame, hCT]
  unfold qCross
  ring

end Quad


/-! ### Paper notation for an exposure mapping -/

section Exposure

variable {C I Δ : Type*} [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
  [Fintype Δ] [DecidableEq Δ]
  (D : FiniteDesign (C → Bool)) (e : I → (C → Bool) → Δ)

/-- The [probability `π_{i,s}^{m,a} = Pr(Mᵢᵐ Tₛᵃ = 1)`](goal) that [individual `i`](hyp:i) has
[exposure `m`](hyp:m) and [location `s`](hyp:s) has [status `a`](hyp:a) (`true` is `t`, `false`
is `c`), under [a design](hyp:D) and [an exposure mapping](hyp:e). -/
noncomputable def pIS (i : I) (m : Δ) (s : C) (a : Bool) : ℝ :=
  D.Pr (fun z => e i z = m ∧ z s = a)

/-- The [joint probability `π_{i,s,i',s'}^{m,a,m',a'}`](goal) of the two events
`Mᵢᵐ Tₛᵃ = 1` and `M_{i'}^{m'} T_{s'}^{a'} = 1`, under [a design](hyp:D) and [an exposure
mapping](hyp:e). -/
noncomputable def pISIS (i : I) (m : Δ) (s : C) (a : Bool) (i' : I) (m' : Δ) (s' : C)
    (a' : Bool) : ℝ :=
  D.Pr (fun z => (e i z = m ∧ z s = a) ∧ (e i' z = m' ∧ z s' = a'))

/-- The [joint exposure probability `π_{i,i'}^{m,m'} = Pr(Mᵢᵐ = 1, M_{i'}^{m'} = 1)`](goal),
under [a design](hyp:D) and [an exposure mapping](hyp:e). -/
noncomputable def pII (i : I) (m : Δ) (i' : I) (m' : Δ) : ℝ :=
  D.Pr (fun z => e i z = m ∧ e i' z = m')

/-- The [odds factor `(π_s/(1 − π_s))^{1(a = c)}`](goal) of [location `s`](hyp:s) in [arm
`a`](hyp:a), under [a design](hyp:D). -/
noncomputable def armOdds (s : C) (a : Bool) : ℝ := if a then 1 else candOdds D s

variable (w : I → C → ℝ) (Y : I → (C → Bool) → ℝ) (y : I → Δ → ℝ)

/-- The [arm mean `μ_a(d)`](goal): `μ_t` for `a = t`, `μ_c` for `a = c`, for [a design](hyp:D),
[weights](hyp:w) and [potential outcomes](hyp:Y). -/
noncomputable def muA (a : Bool) : ℝ := if a then muT D w Y else muC D w Y

/-- The [weight `v_{i,s}^{m,a}(d)`](goal) of Appendix 1, for [a design](hyp:D), [an exposure
mapping](hyp:e) and [weights](hyp:w). The paper's inner sum `∑_{m' ∈ 𝕄_i}` is read as
`∑_{m' ∈ 𝕄_{i'}}`; here `m'` ranges over the whole exposure type, and exposures that never occur
contribute zero. -/
noncomputable def vW (i : I) (m : Δ) (s : C) (a : Bool) : ℝ :=
  armOdds D s a * ((1 - pIS D e i m s a) * armOdds D s a * (w i s / nBar D w)
    + ∑ i', ∑ m', ∑ s', ∑ a', if pII D e i m i' m' = 0 then
        pIS D e i' m' s' a' * armOdds D s' a' * (w i' s' / nBar D w) else 0)

/-- The [term `Ṽ_a(d)`](goal) of Appendix 1, for [arm `a`](hyp:a), with [exposure
outcomes](hyp:y) `Yᵢ(m)`. -/
noncomputable def VA (a : Bool) : ℝ :=
  (1 / (Fintype.card C : ℝ)) * ∑ i, ∑ m, ∑ s,
    pIS D e i m s a * (w i s / nBar D w) * vW D e w i m s a * (y i m - muA D w Y a) ^ 2

/-- The [term `Ṽ_×(d)`](goal) of Appendix 1: pairs that are not the same `(i, s, a)` and whose
exposures can occur together (`π_{i,i'}^{m,m'} ≠ 0`, equivalently `> 0`). The factor
`w w'/n̄²` is written `(w/n̄)(w'/n̄)`. -/
noncomputable def VX : ℝ :=
  (1 / (Fintype.card C : ℝ)) * ∑ i, ∑ m, ∑ s, ∑ a, ∑ i', ∑ m', ∑ s', ∑ a',
    if ¬ (i = i' ∧ s = s' ∧ a = a') ∧ ¬ pII D e i m i' m' = 0 then
      (pISIS D e i m s a i' m' s' a' - pIS D e i m s a * pIS D e i' m' s' a')
        * (armSign a * armOdds D s a) * (armSign a' * armOdds D s' a')
        * (w i s / nBar D w * (w i' s' / nBar D w))
        * (y i m - muA D w Y a) * (y i' m' - muA D w Y a')
    else 0

/-- The [term `Ṽ_aa(d)`](goal) of Appendix 1 for [one arm `a`](hyp:a): exposures that cannot
occur together, with the average of the two outcomes centered at `μ_a`. -/
noncomputable def VAA (a : Bool) : ℝ :=
  (2 / (Fintype.card C : ℝ)) * ∑ i, ∑ m, ∑ s, ∑ i', ∑ m', ∑ s',
    if pII D e i m i' m' = 0 then
      pIS D e i m s a * pIS D e i' m' s' a * (armOdds D s a * armOdds D s' a)
        * (w i s / nBar D w * (w i' s' / nBar D w))
        * ((y i m + y i' m') / 2 - muA D w Y a) ^ 2
    else 0

/-- The [term `Ṽ_ct(d)`](goal) of Appendix 1: a treated and a control exposure that cannot occur
together, with the difference of the two outcomes centered at `μ_t − μ_c`. -/
noncomputable def VCT : ℝ :=
  (1 / (Fintype.card C : ℝ)) * ∑ i, ∑ m, ∑ s, ∑ i', ∑ m', ∑ s',
    if pII D e i m i' m' = 0 then
      pIS D e i m s true * pIS D e i' m' s' false * candOdds D s'
        * (w i s / nBar D w * (w i' s' / nBar D w))
        * ((y i m - y i' m') - (muA D w Y true - muA D w Y false)) ^ 2
    else 0

end Exposure

/-! ### From the paper's terms to the quadratic form -/

section Bridge

variable {C I Δ : Type*} [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
  [Fintype Δ] [DecidableEq Δ]
  (D : FiniteDesign (C → Bool)) (e : I → (C → Bool) → Δ)
  (w : I → C → ℝ) (Y : I → (C → Bool) → ℝ) (y : I → Δ → ℝ)

/-- The index `k = (i, m, s, a)` of the quadratic form. -/
abbrev Idx (C I Δ : Type*) := I × Δ × C × Bool

/-- `P₁(k) = π_{i,s}^{m,a}`. -/
noncomputable def kP1 (k : Idx C I Δ) : ℝ := pIS D e k.1 k.2.1 k.2.2.1 k.2.2.2
/-- `P₂(k, l) = π_{i,s,i',s'}^{m,a,m',a'}`. -/
noncomputable def kP2 (k l : Idx C I Δ) : ℝ :=
  pISIS D e k.1 k.2.1 k.2.2.1 k.2.2.2 l.1 l.2.1 l.2.2.1 l.2.2.2
/-- Incompatible exposures: `π_{i,i'}^{m,m'} = 0`. -/
def kZ (k l : Idx C I Δ) : Prop := pII D e k.1 k.2.1 l.1 l.2.1 = 0
/-- The same `(i, s, a)`. -/
def kS (k l : Idx C I Δ) : Prop := k.1 = l.1 ∧ k.2.2.1 = l.2.2.1 ∧ k.2.2.2 = l.2.2.2
/-- The arm of `k`. -/
def kArm (k : Idx C I Δ) : Bool := k.2.2.2
/-- The odds factor of `k`. -/
noncomputable def kR (k : Idx C I Δ) : ℝ := armOdds D k.2.2.1 k.2.2.2
/-- The scaled weight `wᵢ(s, d)/n̄(d)` of `k`. -/
noncomputable def kW (k : Idx C I Δ) : ℝ := w k.1 k.2.2.1 / nBar D w
/-- The exposure outcome `Yᵢ(m)` of `k`. -/
def kY (k : Idx C I Δ) : ℝ := y k.1 k.2.1

noncomputable instance : DecidableRel (kZ (C := C) (I := I) (Δ := Δ) D e) := fun k l => by
  unfold kZ; infer_instance

noncomputable instance : DecidableRel (kS (C := C) (I := I) (Δ := Δ)) := fun k l => by
  unfold kS; infer_instance

omit [DecidableEq I] in
lemma VA_add :
    VA D e w Y y true + VA D e w Y y false = (1 / (Fintype.card C : ℝ)) *
      qOne (kP1 D e) (kZ D e) kArm (kR D) (kW D w) (kY y) (muA D w Y) := by
  unfold VA qOne vW
  rw [← mul_add]
  congr 1
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  rfl

lemma VX_eq :
    VX D e w Y y = (1 / (Fintype.card C : ℝ)) *
      qCross (kP1 D e) (kP2 D e) (kZ D e) kS kArm (kR D) (kW D w) (kY y) (muA D w Y) := by
  unfold VX qCross
  congr 1
  simp only [Fintype.sum_prod_type]
  rfl

omit [DecidableEq I] in
lemma VAA_add :
    VAA D e w Y y true + VAA D e w Y y false = (2 / (Fintype.card C : ℝ)) *
      qSame (kP1 D e) (kZ D e) kArm (kR D) (kW D w) (kY y) (muA D w Y) := by
  unfold VAA qSame
  rw [← mul_add]
  congr 1
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, kArm]
  simp only [Bool.true_eq_false, Bool.false_eq_true, and_true, and_false, if_false,
    add_zero, zero_add, ← Finset.sum_add_distrib]
  rfl

omit [DecidableEq I] in
lemma VCT_eq :
    VCT D e w Y y = (1 / (Fintype.card C : ℝ)) *
      qCT (kP1 D e) (kZ D e) kArm (kR D) (kW D w) (kY y) (muA D w Y) := by
  unfold VCT qCT
  congr 1
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, kArm]
  simp only [Bool.true_eq_false, Bool.false_eq_true, and_true, and_false, if_false,
    Finset.sum_const_zero, add_zero, zero_add]
  rfl

/-- The [indicator `Mᵢᵐ Tₛᵃ`](goal) of index `k = (i, m, s, a)`, for [an exposure
mapping](hyp:e). -/
noncomputable def kX (k : Idx C I Δ) : (C → Bool) → ℝ :=
  FiniteDesign.ind (fun z => e k.1 z = k.2.1 ∧ z k.2.2.1 = k.2.2.2)

omit [DecidableEq I] in
/-- For a [properly specified exposure mapping](hyp:hY), [`τ̃` is `τ_marg` plus
`(1/|𝕊|) ∑ₖ Ỹₖ Mᵢᵐ Tₛᵃ`](goal) (Online Appendix 5's rewriting of the numerator). -/
theorem tauTilde_eq_quad (hY : ∀ i z, Y i z = y i (e i z)) (z : C → Bool) :
    tauTilde D w Y z = tauMarg D w Y + (1 / (Fintype.card C : ℝ)) *
      ∑ k : Idx C I Δ, qCoef kArm (kR D) (kW D w) (kY y) (muA D w Y) k * kX e k z := by
  unfold tauTilde
  congr 2
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (e i z)]
  · simp only [Fintype.sum_bool, kX, FiniteDesign.ind, qCoef, kArm, kR, kW, kY, armSign, armOdds,
      muA, hY i z, true_and]
    cases z s <;> simp <;> ring_nf
  · intro m _ hm
    simp [kX, FiniteDesign.ind, Ne.symm hm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Adding a constant does not change the variance. -/
lemma var_const_add {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (c : ℝ) (X : Ω → ℝ) :
    D.Var (fun z => c + X z) = D.Var X := by
  unfold FiniteDesign.Var
  have h := D.E_add (fun _ => c) X
  simp only [FiniteDesign.E_const] at h
  rw [h]
  exact D.E_congr fun z => by ring

omit [DecidableEq I] [Fintype I] [Fintype Δ] in
/-- The [covariance of two exposure indicators is `π_{i,s,i',s'}^{m,a,m',a'} −
π_{i,s}^{m,a} π_{i',s'}^{m',a'}`](goal), under [any design](hyp:D). -/
lemma cov_kX (k l : Idx C I Δ) :
    D.Cov (kX e k) (kX e l) = kP2 D e k l - kP1 D e k * kP1 D e l := by
  rw [FiniteDesign.Cov_eq]
  congr 1
  unfold kP2 pISIS FiniteDesign.Pr
  exact D.E_congr fun z => by
    unfold kX FiniteDesign.ind; split_ifs <;> simp_all

/-- **Online Appendix 5, for any exposure mapping.** For [any design](hyp:D) and [a properly
specified exposure mapping](hyp:hY) `Yᵢ(S) = yᵢ(eᵢ(S))`, [`Var τ̃ = (Ṽ_t + Ṽ_c + Ṽ_× − Ṽ_tt −
Ṽ_cc − Ṽ_ct)/|𝕊|`](goal). -/
theorem var_tauTilde_exposure (hY : ∀ i z, Y i z = y i (e i z)) :
    D.Var (tauTilde D w Y) = (VA D e w Y y true + VA D e w Y y false + VX D e w Y y
      - VAA D e w Y y true - VAA D e w Y y false - VCT D e w Y y) / (Fintype.card C : ℝ) := by
  rw [D.Var_congr (tauTilde_eq_quad D e w Y y hY), var_const_add, FiniteDesign.Var_const_mul,
    FiniteDesign.Var_linear_comb]
  simp only [cov_kX]
  rw [quad_split (kP1 D e) (kP2 D e) (kZ D e) kS kArm (kR D) (kW D w) (kY y) (muA D w Y)
    ?hZ2 ?hdiag ?hsk ?hskd ?hZs ?hr]
  · have h1 := VA_add D e w Y y
    have h2 := VX_eq D e w Y y
    have h3 := VAA_add D e w Y y
    have h4 := VCT_eq D e w Y y
    have hv : VA D e w Y y true + VA D e w Y y false + VX D e w Y y - VAA D e w Y y true
        - VAA D e w Y y false - VCT D e w Y y
        = (VA D e w Y y true + VA D e w Y y false) + VX D e w Y y
          - (VAA D e w Y y true + VAA D e w Y y false) - VCT D e w Y y := by ring
    rw [hv, h1, h2, h3, h4]
    ring
  case hZ2 =>
    intro k l hz
    have hle : kP2 D e k l ≤ pII D e k.1 k.2.1 l.1 l.2.1 :=
      D.Pr_mono _ _ fun z h => ⟨h.1.1, h.2.1⟩
    have h0 : 0 ≤ kP2 D e k l := D.Pr_nonneg _
    unfold kZ at hz
    linarith
  case hdiag =>
    intro k
    exact D.Pr_congr _ _ fun z => and_self_iff
  case hsk =>
    rintro ⟨i, m, s, a⟩ ⟨i', m', s', a'⟩ ⟨hi, hs, ha⟩ hz
    simp only at hi hs ha
    subst hi hs ha
    by_contra hne
    apply hz
    have hm : m ≠ m' := fun h => hne (by rw [h])
    unfold kZ pII
    simp only
    rw [D.Pr_congr _ (fun _ => False) fun z => ⟨fun h => hm (h.1.symm.trans h.2), False.elim⟩]
    unfold FiniteDesign.Pr FiniteDesign.ind
    simp
  case hskd =>
    intro k; exact ⟨rfl, rfl, rfl⟩
  case hZs =>
    intro k l hz
    unfold kZ pII at *
    rw [D.Pr_congr _ _ fun z => and_comm]
    exact hz
  case hr =>
    intro k hk
    simp [kR, armOdds, show k.2.2.2 = true from hk]

/-- **Theorem 1(iv).** Under [Assumption 3(a)](hyp:h) (no effect beyond `d₀`), with the paper's
approximate exposure `Mᵢ = S ∩ {s : d(s, rᵢ) ≤ d₀}` (`restrictNear`) and `Yᵢ(m)` the outcome
under the assignment `m`, [`Var τ̃(d) = (Ṽ_t + Ṽ_c + Ṽ_× − Ṽ_tt − Ṽ_cc − Ṽ_ct)/|𝕊|`](goal), for
[any design](hyp:D), [weights](hyp:w) and [a distance](hyp:dist). Independent assignment
(Assumption 1) is not used. -/
theorem var_tauTilde_eq_of_noEffectBeyond (dist : C → I → ℝ) (d0 : ℝ)
    (h : NoEffectBeyond dist d0 Y) :
    D.Var (tauTilde D w Y)
      = (VA D (restrictNear dist d0) w Y Y true + VA D (restrictNear dist d0) w Y Y false
        + VX D (restrictNear dist d0) w Y Y - VAA D (restrictNear dist d0) w Y Y true
        - VAA D (restrictNear dist d0) w Y Y false - VCT D (restrictNear dist d0) w Y Y)
        / (Fintype.card C : ℝ) :=
  var_tauTilde_exposure D (restrictNear dist d0) w Y Y
    (fun i z => eq_restrictNear_of_noEffectBeyond h i z)

/-! ### Remark 1: the conservative variance -/

omit [DecidableEq I] in
lemma armOdds_nonneg (s : C) (a : Bool) : 0 ≤ armOdds D s a := by
  unfold armOdds; split_ifs
  · norm_num
  · exact candOdds_nonneg D s

omit [DecidableEq I] [DecidableEq Δ] [Fintype Δ] in
lemma scaledW_mul_nonneg (hw : ∀ i s, 0 ≤ w i s) (i i' : I) (s s' : C) :
    0 ≤ w i s / nBar D w * (w i' s' / nBar D w) := by
  rw [div_mul_div_comm]
  exact div_nonneg (mul_nonneg (hw i s) (hw i' s')) (mul_self_nonneg _)

omit [DecidableEq I] in
/-- With [nonnegative weights](hyp:hw), [`Ṽ_aa ≥ 0`](goal) for [each arm](hyp:a). -/
theorem VAA_nonneg (hw : ∀ i s, 0 ≤ w i s) (a : Bool) : 0 ≤ VAA D e w Y y a := by
  unfold VAA
  refine mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) ?_
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun s _ =>
    Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun m' _ => Finset.sum_nonneg fun s' _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (D.Pr_nonneg _) (D.Pr_nonneg _))
      (mul_nonneg (armOdds_nonneg D s a) (armOdds_nonneg D s' a)))
      (scaledW_mul_nonneg D w hw i i' s s')) (sq_nonneg _)
  · exact le_rfl

omit [DecidableEq I] in
/-- With [nonnegative weights](hyp:hw), [`Ṽ_ct ≥ 0`](goal). -/
theorem VCT_nonneg (hw : ∀ i s, 0 ≤ w i s) : 0 ≤ VCT D e w Y y := by
  unfold VCT
  refine mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) ?_
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun s _ =>
    Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun m' _ => Finset.sum_nonneg fun s' _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (D.Pr_nonneg _) (D.Pr_nonneg _))
      (candOdds_nonneg D s')) (scaledW_mul_nonneg D w hw i i' s s')) (sq_nonneg _)
  · exact le_rfl

/-- **Remark 1 (conservative variance).** Under [Assumption 3(a)](hyp:h) and with [nonnegative
weights](hyp:hw), [`Var τ̃(d) ≤ (Ṽ_t + Ṽ_c + Ṽ_×)/|𝕊|`](goal), for [any design](hyp:D). -/
theorem var_tauTilde_le (dist : C → I → ℝ) (d0 : ℝ) (h : NoEffectBeyond dist d0 Y)
    (hw : ∀ i s, 0 ≤ w i s) :
    D.Var (tauTilde D w Y)
      ≤ (VA D (restrictNear dist d0) w Y Y true + VA D (restrictNear dist d0) w Y Y false
        + VX D (restrictNear dist d0) w Y Y) / (Fintype.card C : ℝ) := by
  rw [var_tauTilde_eq_of_noEffectBeyond D w Y dist d0 h]
  have h1 := VAA_nonneg D (restrictNear dist d0) w Y Y hw true
  have h2 := VAA_nonneg D (restrictNear dist d0) w Y Y hw false
  have h3 := VCT_nonneg D (restrictNear dist d0) w Y Y hw
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end Bridge

end Pollmann
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Pollmann

@[deprecated (since := "2026-12-13")] alias pollmann_thm1_iv := var_tauTilde_eq_of_noEffectBeyond

end ExperimentLib.Pollmann
