/-
Index of Deng, Xu, Kohavi & Walker, "Improving the sensitivity of online controlled experiments
by utilizing pre-experiment data" (WSDM 2013; no arXiv version), by the paper's numbering:
equations (1)–(8), with unnumbered claims labelled by section. Each result with mathematical
content has an alias pointing to the Lean result that formalizes it.
`docs/notes/deng-xu-kohavi-walker-proof-check.md` gives the verdicts.

Setting: users are independent draws from a finite superpopulation (`FiniteDesign`); continuous
outcome distributions are not covered, though every identity used is a moment identity.

Not formalized:
* The `1 − R²` display of §3.2.1 (several control variates).
* §3.1.2 post-stratification with random stratum counts (checked exactly in Python).
* §4.2 (missing pre-experiment data), which states no precise result, and §5 (empirical).
* The Taylor linearization in Appendix B (asymptotic).
-/
module

public import ExperimentLib.Papers.DengXuKohaviWalker.Stratification
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace DengXuKohaviWalker
namespace Paper

open ExperimentLib.ResultsIndex
open ExperimentLib.Statistics.DesignBased ExperimentLib.Statistics.Regression

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title :=
    "Improving the sensitivity of online controlled experiments by utilizing pre-experiment data"
  authors := ["Alex Deng", "Ya Xu", "Ron Kohavi", "Toby Walker"]
  arxiv := ""
  arxivVersion := 0
  venue :=
    some
      "Proceedings of the Sixth ACM International Conference on Web Search and Data Mining (WSDM \
        '13), 123–132 (2013)"
  doi := some "10.1145/2433396.2433413"
  license := "ACM copyright (no open licence)"
  formalPapers := .ineligible
  linear := ["JRN-672"]
  note := "docs/notes/deng-xu-kohavi-walker-proof-check.md"
  folders := ["ExperimentLib/Papers/DengXuKohaviWalker"]

/-! ### §2.1: the plain delta -/

/-- Eq. (1): `Δ = Ȳ⁽ᵗ⁾ − Ȳ⁽ᶜ⁾` is unbiased (the `θ = 0` case of `E Δcv`). -/
@[paper_result "Equation (1)" (verdict := asStated)]
alias eq_1_unbiased := E_deltaCV
/-- §2.1: `var Δ = var Ȳ⁽ᵗ⁾ + var Ȳ⁽ᶜ⁾` for independent arms (the `θ = 0` case). -/
@[paper_result "Section 2.1, variance of the delta" (verdict := asStated)]
alias sec_2_1_var := Var_deltaCV

/-! ### §3.1: stratification -/

/-- §3.1.1: `var(Ȳ) = ∑ₖ (wₖ/n)σₖ² + ∑ₖ (wₖ/n)(μₖ − μ)² ≥ var(Ŷstrat)` under proportional
allocation. -/
@[paper_result "Section 3.1.1, variance decomposition" (verdict := asStated)]
alias sec_3_1_1_display := strat_display
/-- §3.1.1: the between/within decomposition of `var Y` on any finite distribution. -/
@[paper_result "Section 3.1.1, variance decomposition" (verdict := asStated)]
alias sec_3_1_1_total := Var_total
/-- Eq. (2): the stratified mean is unbiased under stratified sampling. -/
@[paper_result "Equation (2)" (verdict := asStated)]
alias eq_2_unbiased := E_yStrat
/-- Eq. (2): `var Ŷstrat = ∑ₖ wₖ²σₖ²/nₖ` for any fixed allocation. -/
@[paper_result "Equation (2)" (verdict := asStated)]
alias eq_2_var := Var_yStrat
/-- Eq. (2): `var Ŷstrat = ∑ₖ wₖσₖ²/n` under proportional allocation `nₖ = n wₖ`. -/
@[paper_result "Equation (2)" (verdict := asStated)]
alias eq_2_var_prop := Var_yStrat_prop

/-- §3.1.2: post-stratification "enjoys the same variance reduction" as eq. (2). With random
stratum counts the estimator is undefined when a stratum is empty and its variance exceeds
`∑ₖ wₖσₖ²/n` at every finite `n`; the claim holds only asymptotically (the paper cites Asmussen
and Glynn for that). Checked by exact enumeration in `tests/test_exact_deng_xu_kohavi_walker.py`. -/
paper_not_formalized "Section 3.1.2, post-stratification" (severity := remark)

/-! ### §3.2: control variates -/

/-- Eq. (3): `Ŷcv = Ȳ − θX̄ + θE X` is unbiased for every fixed `θ`. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3_unbiased := E_yCV
/-- §3.2.1: `var(Ŷcv) = var(Y − θX)/n`. -/
@[paper_result "Section 3.2.1, variance display" (verdict := asStated)]
alias sec_3_2_1_var := Var_yCV
/-- §3.2.1: `var(Y − θX) = var Y + θ² var X − 2θ cov(Y, X)`. -/
@[paper_result "Section 3.2.1, variance display" (verdict := asStated)]
alias sec_3_2_1_expand := Var_cv
/-- §3.2.1: the adjustment lowers the variance exactly when `θ` lies strictly between `0` and
`2θ*`. -/
@[paper_result "Section 3.2.1, variance display" (verdict := asStated)]
alias sec_3_2_1_helps := Var_cv_lt_iff
/-- Eq. (4): `θ* = cov(Y, X)/var X` minimizes `var(Ŷcv)`. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4 := thetaStar_optimal
/-- Eq. (4): the minimizer is unique when `var X > 0`. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_unique := thetaStar_unique
/-- Eq. (5): at `θ*`, `var(Ŷcv) = var(Ȳ)(1 − ρ²)`. -/
@[paper_result "Equation (5)" (verdict := asStated)]
alias eq_5 := Var_yCV_opt
/-- Eq. (5) for one draw: the minimum of `var(Y − θX)` is `var Y (1 − ρ²)`. -/
@[paper_result "Equation (5)" (verdict := asStated)]
alias eq_5_single := Var_thetaStar_corr
/-- The `1 − R²` display for several control variates (a matrix statement). -/
paper_not_formalized "Section 3.2.1, R² display"
/-- Eq. (6): the regression function `E(Y | X)` minimizes `var(Y − f(X))` over all `f`. -/
@[paper_result "Equation (6)" (verdict := asStated)]
alias eq_6 := condMean_optimal
/-- Eq. (6): `var(Y − f(X)) = var(Y − E(Y|X)) + var(E(Y|X) − f(X))`. -/
@[paper_result "Equation (6)" (verdict := asStated)]
alias eq_6_pythagoras := Var_sub_fun
/-- Eq. (7): `E Δcv = δ − θ(E X₁ − E X₀)`, so `Δcv` is unbiased for every fixed `θ` when the
covariate is unaffected by treatment. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7 := deltaCV_unbiased
/-- Eq. (7): `var Δcv = var(Y₁ − θX₁)/nt + var(Y₀ − θX₀)/nc`. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7_var := Var_deltaCV
/-- §3.2.2: the claim `var(Δcv) = var(Δ)(1 − ρ²)` with the per-user `ρ = cor(Y, X)` fails when
treatment changes `var Y`: both arms have `ρ² = 1`, yet every common `θ` leaves
`var Δcv ≥ 1/2` while `var Δ = 5`. -/
@[paper_result "Section 3.2.2, variance factor 1 − ρ²" (verdict := corrected) (severity := minor)]
alias sec_3_2_2_counterexample := common_theta_counterexample
/-- §3.2.2, repaired: the best common `θ` gives `var Δ (1 − ρ_Δ²)` with `ρ_Δ = cor(Δ, Δ_X)`. -/
@[paper_result "Section 3.2.2, variance factor 1 − ρ²" (verdict := corrected) (severity := minor)]
alias sec_3_2_2_repair := deltaCV_opt
/-- §3.2.2, repaired: the pooled `θ* = (cov₁/nt + cov₀/nc)/(var X₁/nt + var X₀/nc)`. -/
@[paper_result "Section 3.2.2, variance factor 1 − ρ²" (verdict := corrected) (severity := minor)]
alias sec_3_2_2_theta := thetaStar_delta_eq
/-- §3.2.2, repaired: with equal second moments in both arms the printed `1 − ρ²` is exact. -/
@[paper_result "Section 3.2.2, variance factor 1 − ρ²" (verdict := corrected) (severity := minor)]
alias sec_3_2_2_equal := deltaCV_opt_equal

/-! ### §3.3 and Appendix A: stratification as control variates -/

/-- §3.3, Appendix A: with indicator control variates and `θₖ = Ȳₖ − Ȳ₀`, `Ŷcv = Ŷstrat`.
The identity is per sample; for a delta it needs per-arm coefficients, while §3.2.2 asks for a
pooled `θ`, under which `Δcv ≠ Δstrat` in general (checked in Python). -/
@[paper_result "Appendix A" (verdict := asStated) (severity := remark)]
alias app_a := appA_cv_eq_strat
/-- Appendix A: `θₖ = Ȳₖ − Ȳ₀` are the least-squares coefficients (normal equations). -/
@[paper_result "Appendix A" (verdict := asStated) (severity := remark)]
alias app_a_ols := appA_normal_eqs
/-- Appendix A: for binary `X`, `ĉov(Y, X)/v̂ar(X) = Ȳ₁ − Ȳ₀`. -/
@[paper_result "Appendix A" (verdict := asStated) (severity := remark)]
alias app_a_binary := appA_binary_theta

/-! ### §4.3 and §5.3: covariates affected by treatment -/

/-- §4.3, §5.3: with a covariate affected by treatment, `Δcv` is biased by
`−θ(E X₁ − E X₀)`. -/
@[paper_result "Section 4.3, covariates unaffected by treatment" (verdict := asStated)]
alias sec_4_3_bias := E_deltaCV

/-- §4.2: setting missing covariates to a constant and adding a presence indicator; the paper
gives the idea, not a statement. -/
paper_not_formalized "Section 4.2, missing pre-experiment data"

/-! ### Appendix B: other analysis units -/

/-- Eq. (8), Appendix B: the exact step, `θ* = β₁ᵀΣβ₂ / β₂ᵀΣβ₂` for linear combinations of a
random vector. The Taylor linearization of the ratios is asymptotic and not formalized. -/
@[paper_result "Equation (8)" (verdict := partialProof) (severity := remark)]
alias eq_8 := appB_theta

end Paper
end DengXuKohaviWalker
end ExperimentLib
