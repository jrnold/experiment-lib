module

public import Causalean.Stat.FiniteDesign.DesignCore
public import Mathlib.Algebra.BigOperators.Field

/-!
# Reweighted and conditional designs

A finite design `D` reweighted by a nonnegative statistic `h` with positive mean has
`p'(ω) = p(ω) h(ω) / E[h]`, so `E'[F] = E[F h] / E[h]`. With `h` the indicator of an event `A`
of positive probability this is the conditional design given `A`.

## Main definitions

* `reweightDesign D h h0 hpos`: `D` reweighted by `h ≥ 0` with `E[h] > 0`.
* `condOnDesign D A hA`: `D` conditioned on an event `A` with `P(A) > 0`, defined as
  `reweightDesign` by the indicator of `A`.

## Main results

* `E_reweightDesign`: `E'[F] = E[F h] / E[h]`.
* `condOnDesign_p`: the conditional design puts mass `p(ω)/P(A)` on `A` and `0` off it.
* `E_condOnDesign`: `E[F | A] = E[F 1_A] / P(A)`.

## Implementation notes

Two papers defined `condDesign` (JRN-696). `Papers/CortezEichhornYu/RealizedCounts.lean`
reweighted by a statistic; that is `reweightDesign`, and the old name is a deprecated alias.
`Papers/DengXuKohaviWalker/Stratification.lean` conditioned on a stratum `S = k`; that is
`condOnDesign` on the event `S = k`, and Deng's `condDesign` is now defined through it.
-/

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.DesignBased

variable {Ω : Type*} [Fintype Ω]

/-- The [design `D` reweighted by a statistic `h`](goal), for [`h ≥ 0`](hyp:h0) with [positive
mean](hyp:hpos): `p'(ω) = p(ω) h(ω)/E[h]`. -/
noncomputable def reweightDesign (D : FiniteDesign Ω) (h : Ω → ℝ) (h0 : ∀ ω, 0 ≤ h ω)
    (hpos : 0 < D.E h) : FiniteDesign Ω where
  p ω := D.p ω * h ω / D.E h
  p_nonneg ω := div_nonneg (mul_nonneg (D.p_nonneg ω) (h0 ω)) hpos.le
  p_sum := by
    rw [← Finset.sum_div]
    exact div_self hpos.ne'

/-- [Expectations under the reweighted design are `E[F h]/E[h]`](goal), for [any statistic
`F`](hyp:F). -/
lemma E_reweightDesign (D : FiniteDesign Ω) (h : Ω → ℝ) (h0 : ∀ ω, 0 ≤ h ω) (hpos : 0 < D.E h)
    (F : Ω → ℝ) :
    (reweightDesign D h h0 hpos).E F = D.E (fun ω => F ω * h ω) / D.E h := by
  have key : ∀ c : ℝ, ∑ ω, D.p ω * h ω / c * F ω = (∑ ω, D.p ω * (F ω * h ω)) / c := by
    intro c
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun ω _ => by ring
  exact key (D.E h)

/-- The [design `D` conditioned on an event `A`](goal) of [positive probability](hyp:hA): `D`
reweighted by the indicator of `A`. -/
noncomputable def condOnDesign (D : FiniteDesign Ω) (A : Ω → Prop) [DecidablePred A]
    (hA : 0 < D.Pr A) : FiniteDesign Ω :=
  reweightDesign D (FiniteDesign.ind A)
    (fun ω => by unfold FiniteDesign.ind; split_ifs <;> norm_num) hA

/-- [The conditional design puts mass `p(ω)/P(A)` on `A` and `0` off it](goal), for [an event of
positive probability](hyp:hA). -/
lemma condOnDesign_p (D : FiniteDesign Ω) (A : Ω → Prop) [DecidablePred A] (hA : 0 < D.Pr A)
    (ω : Ω) : (condOnDesign D A hA).p ω = if A ω then D.p ω / D.Pr A else 0 := by
  change D.p ω * FiniteDesign.ind A ω / D.Pr A = _
  by_cases h : A ω <;> simp [FiniteDesign.ind, h]

/-- [Conditional expectations are `E[F 1_A]/P(A)`](goal), for [an event of positive
probability](hyp:hA) and [any statistic `F`](hyp:F). -/
lemma E_condOnDesign (D : FiniteDesign Ω) (A : Ω → Prop) [DecidablePred A] (hA : 0 < D.Pr A)
    (F : Ω → ℝ) :
    (condOnDesign D A hA).E F = D.E (fun ω => F ω * FiniteDesign.ind A ω) / D.Pr A :=
  E_reweightDesign D _ _ hA F

end ExperimentLib.Statistics.DesignBased
