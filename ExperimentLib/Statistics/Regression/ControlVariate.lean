module

public import Causalean.Experimentation.DesignBased.Risk
public import Mathlib.Analysis.Real.Sqrt

/-!
# Control variates (CUPED) on a finite design

For a statistic `A` and a control variate `B`, the adjusted statistic `A − θB` has variance
`Var A − 2θ Cov(A, B) + θ² Var B`. The coefficient `θ* = Cov(A, B)/Var B` minimizes it; this is
the CUPED adjustment of [deng2013].

## Main definitions

* `thetaStar`: the optimal coefficient `θ* = Cov(A, B)/Var B`.

## Main results

* `Var_cv`: the variance of `A − θB`.
* `thetaStar_optimal`: `θ*` minimizes it, uniquely when `Var B > 0`.
* `Var_thetaStar_corr`: the minimum is `Var A (1 − ρ²)`.
* `Var_cv_lt_iff`: a fixed `θ` lowers the variance exactly when it lies strictly between `0`
  and `2θ*`.

## Implementation notes

PaperLib's `Probability/MonteCarlo/ControlVariate.lean` proves the same optimum for affine mixes
`αX + (1 − α)Y` under a probability measure with `MemLp X 2` hypotheses. Reaching it from a
`FiniteDesign` through the measure bridge costs more than these few-line proofs, so they are
stated here natively. Before, the same lemmas were proved in DengXuKohaviWalker/ControlVariate
and again for the bipartite CA-ERL estimator; DengYuanTriggering and
DengHagarStevens used the DengXuKohaviWalker copy.

## References

* [deng2013]
-/

@[expose] public section

open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.Regression

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-- The [Pearson correlation](goal) `ρ = Cov(A, B)/√(Var A Var B)` of [two
statistics](hyp:A,B). -/
noncomputable def corr (A B : Ω → ℝ) : ℝ := D.Cov A B / Real.sqrt (D.Var A * D.Var B)

/-- [`ρ² = Cov(A, B)²/(Var A Var B)`](goal). -/
theorem corr_sq (A B : Ω → ℝ) : corr D A B ^ 2 = D.Cov A B ^ 2 / (D.Var A * D.Var B) := by
  unfold corr
  rw [div_pow, Real.sq_sqrt (mul_nonneg (D.Var_nonneg A) (D.Var_nonneg B))]

variable (A B : Ω → ℝ)

/-- [`Var(A − θB) = Var A − 2θ Cov(A, B) + θ² Var B`](goal) for [any fixed
coefficient](hyp:θ). -/
theorem Var_cv (θ : ℝ) :
    D.Var (fun z => A z - θ * B z) = D.Var A - 2 * θ * D.Cov A B + θ ^ 2 * D.Var B := by
  rw [D.Var_sub, D.Var_const_mul, D.Cov_const_mul_right]; ring

/-- The [optimal control-variate coefficient](goal) `θ* = Cov(A, B)/Var B`. -/
noncomputable def thetaStar : ℝ := D.Cov A B / D.Var B

/-- **Completing the square.** For [`Var B > 0`](hyp:hB),
[`Var(A − θB) = Var B (θ − θ*)² + (Var A − Cov(A, B)²/Var B)`](goal). -/
theorem Var_cv_eq_sq (hB : 0 < D.Var B) (θ : ℝ) :
    D.Var (fun z => A z - θ * B z) =
      D.Var B * (θ - thetaStar D A B) ^ 2 + (D.Var A - D.Cov A B ^ 2 / D.Var B) := by
  rw [Var_cv, thetaStar]
  field_simp
  ring

/-- For [`Var B > 0`](hyp:hB), [`θ*` minimizes `Var(A − θB)`](goal). -/
theorem thetaStar_optimal (hB : 0 < D.Var B) (θ : ℝ) :
    D.Var (fun z => A z - thetaStar D A B * B z) ≤ D.Var (fun z => A z - θ * B z) := by
  rw [Var_cv_eq_sq D A B hB, Var_cv_eq_sq D A B hB, sub_self]
  have := mul_nonneg hB.le (sq_nonneg (θ - thetaStar D A B))
  nlinarith

/-- For [`Var B > 0`](hyp:hB), [`θ*` is the only minimizer](goal). -/
theorem thetaStar_unique (hB : 0 < D.Var B) (θ : ℝ) :
    D.Var (fun z => A z - θ * B z) = D.Var (fun z => A z - thetaStar D A B * B z) ↔
      θ = thetaStar D A B := by
  rw [Var_cv_eq_sq D A B hB, Var_cv_eq_sq D A B hB, sub_self]
  constructor
  · intro h
    have h2 : D.Var B * (θ - thetaStar D A B) ^ 2 = 0 := by nlinarith
    have := (mul_eq_zero.1 h2).resolve_left hB.ne'
    exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  · intro h; rw [h, sub_self]

/-- For [`Var B > 0`](hyp:hB), [the minimal variance is
`Var A − Cov(A, B)²/Var B`](goal). -/
theorem Var_thetaStar (hB : 0 < D.Var B) :
    D.Var (fun z => A z - thetaStar D A B * B z) = D.Var A - D.Cov A B ^ 2 / D.Var B := by
  rw [Var_cv_eq_sq D A B hB, sub_self]; ring

/-- For [`Var A > 0`](hyp:hA) and [`Var B > 0`](hyp:hB), [the minimal variance is
`Var A (1 − ρ²)`](goal). -/
theorem Var_thetaStar_corr (hA : 0 < D.Var A) (hB : 0 < D.Var B) :
    D.Var (fun z => A z - thetaStar D A B * B z) = D.Var A * (1 - corr D A B ^ 2) := by
  rw [Var_thetaStar D A B hB, corr_sq]
  field_simp

/-- [The adjustment by a fixed `θ` lowers the variance exactly when
`θ (θ Var B − 2 Cov(A, B)) < 0`](goal), that is, when `θ` lies strictly between `0` and
`2θ*`. -/
theorem Var_cv_lt_iff (θ : ℝ) :
    D.Var (fun z => A z - θ * B z) < D.Var A ↔ θ * (θ * D.Var B - 2 * D.Cov A B) < 0 := by
  rw [Var_cv]
  constructor <;> intro h <;> nlinarith

end ExperimentLib.Statistics.Regression


/-! ### Deprecated names from the former `Foundations/` folder -/

namespace ExperimentLib.Foundations.Regression

@[deprecated (since := "2026-12-13")]
alias corr := ExperimentLib.Statistics.Regression.corr
@[deprecated (since := "2026-12-13")]
alias corr_sq := ExperimentLib.Statistics.Regression.corr_sq
@[deprecated (since := "2026-12-13")]
alias Var_cv := ExperimentLib.Statistics.Regression.Var_cv
@[deprecated (since := "2026-12-13")]
alias thetaStar := ExperimentLib.Statistics.Regression.thetaStar
@[deprecated (since := "2026-12-13")]
alias Var_cv_eq_sq := ExperimentLib.Statistics.Regression.Var_cv_eq_sq
@[deprecated (since := "2026-12-13")]
alias thetaStar_optimal := ExperimentLib.Statistics.Regression.thetaStar_optimal
@[deprecated (since := "2026-12-13")]
alias thetaStar_unique := ExperimentLib.Statistics.Regression.thetaStar_unique
@[deprecated (since := "2026-12-13")]
alias Var_thetaStar := ExperimentLib.Statistics.Regression.Var_thetaStar
@[deprecated (since := "2026-12-13")]
alias Var_thetaStar_corr := ExperimentLib.Statistics.Regression.Var_thetaStar_corr
@[deprecated (since := "2026-12-13")]
alias Var_cv_lt_iff := ExperimentLib.Statistics.Regression.Var_cv_lt_iff

end ExperimentLib.Foundations.Regression
