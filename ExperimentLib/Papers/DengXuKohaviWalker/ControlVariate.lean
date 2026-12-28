/-
Control variates for one draw (Deng, Xu, Kohavi & Walker 2013, §3.2.1, eqs. (3)–(6), and the
exact part of Appendix B), on a finite probability space `D`. `Paper.lean` tags the versions for any
probability space, in `Population.lean`.

The linear results are the shared ones in `Statistics/Regression/ControlVariate.lean`:
- `Var_cv`: `var(A − θB) = var A − 2θ cov(A,B) + θ² var B`.
- `Var_cv_eq_sq`, `thetaStar_optimal`, `thetaStar_unique`: eq. (4), `θ* = cov(A,B)/var B` is the
  unique minimizer.
- `Var_thetaStar`, `Var_thetaStar_corr`: eq. (5), the minimum is `var A − cov²/var B =
  var A (1 − ρ²)`.
- `Var_cv_lt_iff`: the adjustment helps exactly when `θ` lies strictly between `0` and `2θ*`.
- Eq. (6), the regression function `E(Y | X)` minimizes `var(Y − f(X))` over all `f`: the shared
  `condMean_optimal` and `Var_sub_fun` in `Statistics/DesignBased/Conditional.lean`.
- `appB_theta`: Appendix B, `θ* = β₁ᵀΣβ₂ / β₂ᵀΣβ₂` for linear combinations `β₁ᵀZ`, `β₂ᵀZ`.
-/
module

public import ExperimentLib.Statistics.Regression.ControlVariate

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.Regression (thetaStar)

namespace ExperimentLib
namespace DengXuKohaviWalker

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-! ### Appendix B: the coefficient for linearized ratio metrics -/

/-- **Appendix B.** For linear combinations `β₁ᵀZ` and `β₂ᵀZ` of a random vector `Z` with
covariance matrix `Σ`, the optimal coefficient is `θ* = β₁ᵀΣβ₂ / β₂ᵀΣβ₂`. -/
theorem appB_theta {ι : Type*} [Fintype ι] (β₁ β₂ : ι → ℝ) (Z : ι → Ω → ℝ) :
    thetaStar D (fun z => ∑ i, β₁ i * Z i z) (fun z => ∑ i, β₂ i * Z i z) =
      (∑ i, ∑ j, β₁ i * β₂ j * D.Cov (Z i) (Z j)) /
        (∑ i, ∑ j, β₂ i * β₂ j * D.Cov (Z i) (Z j)) := by
  unfold thetaStar
  rw [D.Cov_linear_comb, D.Var_linear_comb]

end DengXuKohaviWalker
end ExperimentLib

/-! ### Deprecated names

These names were `export`ed here before JRN-696. They are `protected`, so a bare name inside
`namespace ExperimentLib.DengXuKohaviWalker` resolves to the canonical declaration when that is
opened. -/

namespace ExperimentLib.DengXuKohaviWalker

@[deprecated (since := "2026-12-13")]
protected alias corr := Statistics.Regression.corr
@[deprecated (since := "2026-12-13")]
protected alias corr_sq := Statistics.Regression.corr_sq
@[deprecated (since := "2026-12-13")]
protected alias Var_cv := Statistics.Regression.Var_cv
@[deprecated (since := "2026-12-13")]
protected alias thetaStar := Statistics.Regression.thetaStar
@[deprecated (since := "2026-12-13")]
protected alias Var_cv_eq_sq := Statistics.Regression.Var_cv_eq_sq
@[deprecated (since := "2026-12-13")]
protected alias thetaStar_optimal := Statistics.Regression.thetaStar_optimal
@[deprecated (since := "2026-12-13")]
protected alias thetaStar_unique := Statistics.Regression.thetaStar_unique
@[deprecated (since := "2026-12-13")]
protected alias Var_thetaStar := Statistics.Regression.Var_thetaStar
@[deprecated (since := "2026-12-13")]
protected alias Var_thetaStar_corr := Statistics.Regression.Var_thetaStar_corr
@[deprecated (since := "2026-12-13")]
protected alias Var_cv_lt_iff := Statistics.Regression.Var_cv_lt_iff

end ExperimentLib.DengXuKohaviWalker
