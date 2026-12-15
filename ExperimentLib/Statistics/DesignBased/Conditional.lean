module

public import Causalean.Experimentation.DesignBased.Risk
public import ExperimentLib.Core.Probability.FibreExpectation
import Mathlib.Tactic.Linarith

/-!
# Conditional means on a finite design

The regression function `E(Y | X = v)` of a statistic `Y` on a discrete statistic `X`, computed
as `E[Y 1{X = v}] / P(X = v)`, and its least-squares property: the residual `Y − E(Y | X)` is
orthogonal to every function of `X`, so `E(Y | X)` minimizes `Var(Y − f(X))` over all `f`
[deng2013].

## Main definitions

* `condE D A X`: `E(X | A) = E[X 1_A]/Pr(A)` for an event `A` (zero when `Pr(A) = 0`).
* `condMean D Y X v`: `E(Y | X = v)` (zero on null fibres).

## Main results

* `E_resid_mul`, `E_resid`, `Cov_resid`: the residual is orthogonal to functions of `X`.
* `Var_sub_fun`: `Var(Y − f(X)) = Var(Y − E(Y|X)) + Var(E(Y|X) − f(X))`.
* `condMean_optimal`: `E(Y | X)` minimizes `Var(Y − f(X))`.
* `condE_eq_of_on`: `E(X | A) = c` when `X = c` on `A` and `Pr(A) ≠ 0`.
* `condE_eq_condMean`, `fibreE_eq_condMean`: the event form, the fibre form and the pointwise
  `fibreE` (Core/Probability/FibreExpectation) agree.

## Implementation notes

`condMean` was moved from `Papers/DengXuKohaviWalker/ControlVariate.lean` (eq. (6) of
[deng2013]), which DengYuanTriggering imported for it. `condE` was moved from
`Results/DiffInMeans.lean` (which re-exports it as `ExperimentLib.condE`); Pollmann's
`condMean` was the same definition and is now a deprecated alias of it, and
`LuShiDing.condE` (the product written `X 1_A`) is proved equal to it there.

## References

* [deng2013]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.DesignBased

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

section Nonlinear

variable {V : Type*} [DecidableEq V] (Y : Ω → ℝ) (X : Ω → V)

/-- The regression function `E(Y | X = v)`, as the ratio `E[Y 1{X = v}] / P(X = v)`
(zero when `P(X = v) = 0`). -/
noncomputable def condMean (v : V) : ℝ :=
  (∑ z ∈ univ.filter (fun z => X z = v), D.p z * Y z) /
    ∑ z ∈ univ.filter (fun z => X z = v), D.p z

/-- On each fibre `{X = v}`, `E[Y 1{X = v}] = E(Y | X = v) P(X = v)`, including null fibres. -/
lemma fiber_resid (v : V) :
    (∑ z ∈ univ.filter (fun z => X z = v), D.p z * Y z) -
      condMean D Y X v * ∑ z ∈ univ.filter (fun z => X z = v), D.p z = 0 := by
  unfold condMean
  by_cases hP : (∑ z ∈ univ.filter (fun z => X z = v), D.p z) = 0
  · have h0 : ∀ z ∈ univ.filter (fun z => X z = v), D.p z = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => D.p_nonneg z)).1 hP
    rw [hP, mul_zero, sub_zero]
    exact Finset.sum_eq_zero fun z hz => by rw [h0 z hz, zero_mul]
  · rw [div_mul_cancel₀ _ hP, sub_self]

/-- The residual `Y − E(Y|X)` is orthogonal to every function of `X`. -/
theorem E_resid_mul (g : V → ℝ) :
    D.E (fun z => (Y z - condMean D Y X (X z)) * g (X z)) = 0 := by
  unfold FiniteDesign.E
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image X) (g := X)
    (fun z _ => Finset.mem_image_of_mem X (Finset.mem_univ z))]
  refine Finset.sum_eq_zero fun v _ => ?_
  have h : ∀ z ∈ univ.filter (fun z => X z = v),
      D.p z * ((Y z - condMean D Y X (X z)) * g (X z)) =
        g v * (D.p z * Y z) - g v * condMean D Y X v * D.p z := by
    intro z hz
    rw [(Finset.mem_filter.1 hz).2]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_assoc, ← mul_sub, fiber_resid, mul_zero]

/-- The residual has mean zero. -/
theorem E_resid : D.E (fun z => Y z - condMean D Y X (X z)) = 0 := by
  simpa using E_resid_mul D Y X (fun _ => 1)

/-- The residual is uncorrelated with every function of `X`. -/
theorem Cov_resid (g : V → ℝ) :
    D.Cov (fun z => Y z - condMean D Y X (X z)) (fun z => g (X z)) = 0 := by
  rw [D.Cov_eq, E_resid_mul, E_resid, zero_mul, sub_zero]

/-- Pythagoras: `var(Y − f(X)) = var(Y − E(Y|X)) + var(E(Y|X) − f(X))`. -/
theorem Var_sub_fun (f : V → ℝ) :
    D.Var (fun z => Y z - f (X z)) =
      D.Var (fun z => Y z - condMean D Y X (X z)) +
        D.Var (fun z => condMean D Y X (X z) - f (X z)) := by
  have hc := Cov_resid D Y X (fun v => f v - condMean D Y X v)
  beta_reduce at hc
  have h := D.Var_sub (fun z => Y z - condMean D Y X (X z))
    (fun z => f (X z) - condMean D Y X (X z))
  rw [hc, mul_zero, sub_zero] at h
  have h1 : D.Var (fun z => Y z - f (X z)) =
      D.Var (fun z => (Y z - condMean D Y X (X z)) - (f (X z) - condMean D Y X (X z))) :=
    D.Var_congr fun z => by ring
  have h3 : D.Var (fun z => condMean D Y X (X z) - f (X z)) =
      D.Var (fun z => (-1) * (f (X z) - condMean D Y X (X z))) :=
    D.Var_congr fun z => by ring
  rw [h1, h, h3, D.Var_const_mul]; ring

/-- **Eq. (6).** The regression function `E(Y | X)` minimizes `var(Y − f(X))` over all `f`. -/
theorem condMean_optimal (f : V → ℝ) :
    D.Var (fun z => Y z - condMean D Y X (X z)) ≤ D.Var (fun z => Y z - f (X z)) := by
  rw [Var_sub_fun D Y X f]
  linarith [D.Var_nonneg (fun z => condMean D Y X (X z) - f (X z))]

end Nonlinear

section Event

/-- For [a design](hyp:D), [an event](hyp:A) and [a random variable](hyp:X), the [conditional
expectation of `X` given `A`](goal), `E[X 1_A]/Pr(A)` (`0` when `Pr(A) = 0`). -/
noncomputable def condE (A : Ω → Prop) [DecidablePred A] (X : Ω → ℝ) : ℝ :=
  D.E (fun ω => FiniteDesign.ind A ω * X ω) / D.Pr A

/-- If [`X` equals `c` on the event `A`](hyp:h) and [`A` has positive probability](hyp:hA), then
[`E[X ∣ A] = c`](goal), under [any design](hyp:D). -/
theorem condE_eq_of_on (A : Ω → Prop) [DecidablePred A] (X : Ω → ℝ) (c : ℝ)
    (h : ∀ ω, A ω → X ω = c) (hA : D.Pr A ≠ 0) : condE D A X = c := by
  unfold condE
  rw [D.E_congr (Y := fun ω => FiniteDesign.ind A ω * c), FiniteDesign.E_mul_const,
    FiniteDesign.E_ind, mul_div_cancel_left₀ _ hA]
  intro ω
  unfold FiniteDesign.ind
  split_ifs with hω
  · rw [h ω hω]
  · simp

variable {V : Type*} [DecidableEq V]

/-- [Conditioning on the event `{X = v}`](goal) is [the regression function at
`v`](hyp:v): `E(Y | X = v)`. -/
theorem condE_eq_condMean (Y : Ω → ℝ) (X : Ω → V) (v : V) :
    condE D (fun ω => X ω = v) Y = condMean D Y X v := by
  unfold condE condMean FiniteDesign.E FiniteDesign.Pr FiniteDesign.ind
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp_all
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp_all

/-- [The pointwise fibre expectation](goal) `fibreE D κ Y ω` is [the regression function of `Y`
on `κ`](hyp:κ) at `κ ω`. -/
theorem fibreE_eq_condMean (κ : Ω → V) (Y : Ω → ℝ) (ω : Ω) :
    fibreE D κ Y ω = condMean D Y κ (κ ω) := by
  unfold fibreE fibreMass condMean
  rw [Finset.sum_filter, Finset.sum_filter]

end Event

end ExperimentLib.Statistics.DesignBased
