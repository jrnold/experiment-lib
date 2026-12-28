/-
Index of Deng, Xu, Kohavi & Walker, "Improving the sensitivity of online controlled experiments
by utilizing pre-experiment data" (WSDM 2013; no arXiv version), by the paper's numbering:
equations (1)–(8), with unnumbered claims labelled by section. Each result with mathematical
content has an alias pointing to the Lean result that formalizes it.
`docs/notes/deng-xu-kohavi-walker-proof-check.md` gives the verdicts.

Setting: observations are independent copies of integrable or square-integrable population
variables on an arbitrary probability space (`Population.lean`, `PopulationStrata.lean`), so
continuous outcomes are covered. The §3.2.2 counterexamples and the Appendix A sample identities
are on finite designs.

Not formalized:
* The `1 − R²` display of §3.2.1 (several control variates).
* §3.1.2 post-stratification with random stratum counts (examples enumerated in Python).
* §4.2 (missing pre-experiment data), which states no precise result, and §5 (empirical).
* The Taylor linearization in Appendix B (asymptotic).
-/
module

public import ExperimentLib.Papers.DengXuKohaviWalker.PopulationStrata
public import ExperimentLib.Papers.DengXuKohaviWalker.Stratification
public import ExperimentLib.Papers.DengXuKohaviWalker.Witness
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace DengXuKohaviWalker
namespace Paper

open ExperimentLib.ResultsIndex
open ExperimentLib.Statistics.Regression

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
  source := .pdfText
  review := .rederivation

/-! ### §2.1: the plain delta -/

/-- Eq. (1): `Δ = Ȳ⁽ᵗ⁾ − Ȳ⁽ᶜ⁾` is unbiased for `E Y₁ − E Y₀`. -/
@[paper_result "Equation (1)" (verdict := asStated)]
alias eq_1_unbiased := Population.integral_delta
/-- §2.1: `var Δ = var Ȳ⁽ᵗ⁾ + var Ȳ⁽ᶜ⁾` for independent arms, which is `var Y₁/nt + var Y₀/nc`. -/
@[paper_result "Section 2.1, variance of the delta" (verdict := asStated)]
alias sec_2_1_var := Population.variance_delta

/-! ### §3.1: stratification -/

/-- §3.1.1: `var(Ȳ) = ∑ₖ (wₖ/n)σₖ² + ∑ₖ (wₖ/n)(μₖ − μ)² ≥ ∑ₖ (wₖ/n)σₖ² = var(Ŷstrat)` under
proportional allocation. -/
@[paper_result "Section 3.1.1, variance decomposition" (verdict := asStated)]
alias sec_3_1_1_display := Population.variance_avg_strata
/-- §3.1.1: the decomposition of `var Y` into within-strata and between-strata variance. -/
@[paper_result "Section 3.1.1, variance decomposition" (verdict := asStated)]
alias sec_3_1_1_total := Population.variance_eq_within_add_between
/-- Eq. (2): the stratified mean is unbiased for `E Y` under stratified sampling. -/
@[paper_result "Equation (2)" (verdict := asStated)]
alias eq_2_unbiased := Population.integral_stratMean
/-- Eq. (2): `Ŷstrat` has the same mean as `Ȳ`, and a strictly smaller variance when two stratum
means differ. -/
@[paper_result "Equation (2)" (verdict := asStated)]
alias eq_2_compare := Population.stratMean_vs_avg
/-- Eq. (2): `var Ŷstrat = ∑ₖ wₖ²σₖ²/nₖ` for any fixed allocation. A stratum with no draws
contributes `0`, and the estimator is then biased in general. -/
@[paper_result "Equation (2)" (verdict := asStated)]
alias eq_2_var := Population.variance_stratMean
/-- Eq. (2): `var Ŷstrat = ∑ₖ (wₖ/n)σₖ²` under proportional allocation `nₖ = n wₖ`. -/
@[paper_result "Equation (2)" (verdict := asStated)]
alias eq_2_var_prop := Population.variance_stratMean_prop

/-- §3.1.2: post-stratification "enjoys the same variance reduction" as eq. (2). With random
stratum counts the estimator is undefined when a stratum is empty. Given non-empty strata its
variance differs from `∑ₖ wₖσₖ²/n` in general: it was larger in the equal-weight example checked,
and is smaller in one with unequal weights. The claim holds only asymptotically (the paper cites
Asmussen and Glynn for that). Both examples are enumerated exactly in
`tests/test_exact_deng_xu_kohavi_walker.py`; nothing is proved in Lean. -/
paper_not_formalized "Section 3.1.2, post-stratification" (severity := remark) (scope := cited)

/-! ### §3.2: control variates -/

/-- Eq. (3): `Ŷcv = Ȳ − θX̄ + θE X` is unbiased for every fixed `θ`. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3_unbiased := Population.integral_cvMean
/-- §3.2.1: `var(Ŷcv) = var(Ȳ − θX̄) = var(Y − θX)/n = (var Y + θ² var X − 2θ cov(Y, X))/n`. -/
@[paper_result "Section 3.2.1, variance display" (verdict := asStated)]
alias sec_3_2_1_var := Population.variance_cvMean
/-- §3.2.1: `var(Y − θX) = var Y + θ² var X − 2θ cov(Y, X)`. -/
@[paper_result "Section 3.2.1, variance display" (verdict := asStated)]
alias sec_3_2_1_expand := Population.variance_sub_mul
/-- Not in the paper: a fixed `θ` lowers the variance exactly when
`θ(θ var X − 2 cov(Y, X)) < 0`, that is, strictly between `0` and `2θ*` when `var X > 0`. -/
@[paper_result "Section 3.2.1, variance display" (verdict := asStated)]
alias sec_3_2_1_helps := Population.variance_sub_mul_lt_iff
/-- Eq. (4): `θ* = cov(Y, X)/var X` minimizes `var(Ŷcv)` when `var X > 0`. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4 := Population.variance_cvMean_le
/-- Eq. (4): the minimizer is unique when `var X > 0`, which the paper does not claim. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_unique := Population.variance_cvMean_eq_iff
/-- Eq. (5): at `θ*`, `var(Ŷcv) = var(Ȳ)(1 − ρ²)`. -/
@[paper_result "Equation (5)" (verdict := asStated)]
alias eq_5 := Population.variance_cvMean_cvCoef
/-- Eq. (5) for one draw: at `θ*`, `var(Y − θX)` is `var Y (1 − ρ²)`. -/
@[paper_result "Equation (5)" (verdict := asStated)]
alias eq_5_single := Population.variance_sub_cvCoef
/-- The `1 − R²` display for several control variates (a matrix statement). -/
paper_not_formalized "Section 3.2.1, R² display"
/-- Eq. (6): a version `g(X)` of `E(Y | X)` exists, and it gives `var(Ŷcv)` at most that of any
measurable `f` with `f(X)` square-integrable. -/
@[paper_result "Equation (6)" (verdict := asStated)]
alias eq_6 := Population.adjMean_optimal
/-- Eq. (6): `var(Y − f(X)) = var(Y − E(Y|X)) + var(E(Y|X) − f(X))`. -/
@[paper_result "Equation (6)" (verdict := asStated)]
alias eq_6_pythagoras := Population.variance_sub_comp_eq
/-- Eq. (7): when `E X₁ = E X₀`, `Δcv` does not involve the mean of `X` and is unbiased for `δ`
for every fixed `θ`. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7 := Population.deltaCv_unbiased
/-- Eq. (7): `var Δcv = var(Y₁ − θX₁)/nt + var(Y₀ − θX₀)/nc`. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7_var := Population.variance_deltaCv
/-- §3.2.2: `var(Δcv) = var(Δ)(1 − ρ²)` can fail with `ρ = cor(Y, X)` read within each arm. For
`X = ±1`, `Y₀ = X`, `Y₁ = 2X`, and one user per arm, both arms have `ρ² = 1`, yet every common `θ`
leaves `var Δcv ≥ 1/2` while `var Δ = 5`. With `ρ` from the pooled arms the formula holds here. -/
@[paper_result "Section 3.2.2, variance factor 1 − ρ²" (verdict := corrected) (severity := minor)]
alias sec_3_2_2_counterexample := common_theta_counterexample
/-- §3.2.2: with unbalanced arms the formula can fail for the per-arm and the pooled `ρ`. For
`Y₀ = X`, `Y₁ = 5X`, nine treated users, and one control, the pooled `θ = 23/5` raises the variance
from `34/9` to `584/45`, and no common `θ` attains `var(Δ)(1 − ρ²)` for either `ρ`. -/
@[paper_result "Section 3.2.2, variance factor 1 − ρ²" (verdict := corrected) (severity := minor)]
alias sec_3_2_2_unbalanced := pooled_theta_counterexample
/-- §3.2.2, repaired: the best common `θ` gives `var Δ (1 − ρ_Δ²)` with `ρ_Δ = cor(Δ, Δ_X)`. -/
@[paper_result "Section 3.2.2, variance factor 1 − ρ²" (verdict := corrected) (severity := minor)]
alias sec_3_2_2_repair := Population.variance_deltaCv_opt
/-- §3.2.2, repaired: the best common `θ` is `(cov₁/nt + cov₀/nc)/(var X₁/nt + var X₀/nc)`. It
weights each arm by the inverse of its size, so in general it is not the coefficient of a
regression on the pooled data. -/
@[paper_result "Section 3.2.2, variance factor 1 − ρ²" (verdict := corrected) (severity := minor)]
alias sec_3_2_2_theta := Population.cvCoef_delta
/-- §3.2.2, repaired: with equal second moments in both arms the printed `1 − ρ²` is exact, for
any arm sizes. -/
@[paper_result "Section 3.2.2, variance factor 1 − ρ²" (verdict := corrected) (severity := minor)]
alias sec_3_2_2_equal := Population.variance_deltaCv_equal
/-- §3.2.2, repaired: with `nt = nc` the printed `1 − ρ²` is exact for any second moments, when
`θ` and `ρ` come from the within-arm variances and covariances averaged over the arms. -/
@[paper_result "Section 3.2.2, variance factor 1 − ρ²" (verdict := corrected) (severity := minor)]
alias sec_3_2_2_balanced := Population.variance_deltaCv_balanced

/-! ### §3.3 and Appendix A: stratification as control variates -/

/-- §3.3, Appendix A: with indicator control variates and `θₖ = Ȳₖ − Ȳ₀`, `Ŷcv = Ŷstrat`.
The identity is per sample; for a delta it needs per-arm coefficients, while §3.2.2 asks for one
`θ` in both arms, under which `Δcv` and `Δstrat` can differ (a six-user example in Python). -/
@[paper_result "Appendix A" (verdict := asStated) (severity := remark)]
alias app_a := appA_cv_eq_strat
/-- Appendix A: `θₖ = Ȳₖ − Ȳ₀`, with intercept `Ȳ₀`, satisfy the least-squares normal
equations. -/
@[paper_result "Appendix A" (verdict := asStated) (severity := remark)]
alias app_a_ols := appA_normal_eqs
/-- Appendix A: for binary `X`, `ĉov(Y, X)/v̂ar(X) = Ȳ₁ − Ȳ₀`. -/
@[paper_result "Appendix A" (verdict := asStated) (severity := remark)]
alias app_a_binary := appA_binary_theta

/-! ### §4.3 and §5.3: covariates affected by treatment -/

/-- §4.3, §5.3: `E Δcv = δ − θ(E X₁ − E X₀)`, so `Δcv` is biased when `θ ≠ 0` and treatment moves
`E X`. -/
@[paper_result "Section 4.3, covariates unaffected by treatment" (verdict := asStated)]
alias sec_4_3_bias := Population.integral_deltaCv

/-- §4.2: setting missing covariates to a constant and adding a presence indicator; the paper
gives the idea, not a statement. -/
paper_not_formalized "Section 4.2, missing pre-experiment data" (scope := imprecise)

/-! ### Appendix B: other analysis units -/

/-- Eq. (8), Appendix B: the exact steps. For linear combinations `β₁ᵀZ + a` and `β₂ᵀZ + b` of a
square-integrable vector, the constants drop out and the optimal `θ` is `β₁ᵀΣβ₂ / β₂ᵀΣβ₂`. The
Taylor linearization of the ratios is asymptotic and not formalized. -/
@[paper_result "Equation (8)" (verdict := partialProof) (severity := remark)]
alias eq_8 := Population.cvCoef_linear_comb

/-! ### The hypotheses can hold -/

/-- `n` draws with a standard normal covariate and `Y = 2X`. -/
@[paper_witness "Equation (3)" "Section 3.2.1, variance display" "Equation (4)" "Equation (5)"
  "Equation (6)"]
alias witness_one_sample := Population.witness_one_sample
/-- Two arms of any positive sizes with a standard normal covariate, `Y₁ = 5X`, and `Y₀ = X`. -/
@[paper_witness "Equation (1)" "Section 2.1, variance of the delta" "Equation (7)"
  "Section 3.2.2, variance factor 1 − ρ²" "Section 4.3, covariates unaffected by treatment"]
alias witness_two_arm := Population.witness_two_arm
/-- Two equally likely strata with different means and one draw from each. -/
@[paper_witness "Section 3.1.1, variance decomposition" "Equation (2)"]
alias witness_strata := Population.witness_strata

end Paper
end DengXuKohaviWalker
end ExperimentLib
