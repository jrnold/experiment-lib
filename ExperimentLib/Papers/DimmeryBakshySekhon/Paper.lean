/-
Index of Dimmery, Bakshy & Sekhon, "Shrinkage Estimators in Online Experiments" (KDD 2019;
arXiv:1904.12918v1). The paper has no numbered theorems; its mathematical content is Eq. (1) (the
estimator), Eqs. (2)–(3) (variance estimators), the claims of §2 (dominance, consistency), one
claim of §3.1 about three arms, and the derivations of Appendices A–B (Eqs. (4)–(11), numbered
consecutively in the arXiv PDF). Each claim has an alias pointing to the Lean result that
formalizes it; where the printed statement is wrong, the aliases name the counterexample and the
repair. `docs/notes/dimmery-bakshy-sekhon-proof-check.md` gives the verdicts.
-/
module

public import ExperimentLib.Papers.DimmeryBakshySekhon.GrandMean
public import ExperimentLib.Papers.DimmeryBakshySekhon.Heteroscedastic
public import ExperimentLib.Papers.DimmeryBakshySekhon.Variance
public import ExperimentLib.Papers.DimmeryBakshySekhon.Posterior
public import ExperimentLib.Papers.DimmeryBakshySekhon.FlatPrior
public import ExperimentLib.Papers.DimmeryBakshySekhon.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace DimmeryBakshySekhon
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Shrinkage Estimators in Online Experiments"
  authors := ["Drew Dimmery", "Eytan Bakshy", "Jasjeet Sekhon"]
  arxiv := "1904.12918"
  arxivVersion := 1
  license := "arXiv non-exclusive distribution 1.0"
  formalPapers := .ineligible
  linear := ["JRN-681"]
  note := "docs/notes/dimmery-bakshy-sekhon-proof-check.md"
  folders := ["ExperimentLib/Papers/DimmeryBakshySekhon"]
  source := .latex
  review := .rederivation

/-! ### §2: the estimator and its properties -/

/-- Eq. (1): `mₖᴶˢ = m̄ + (1 − ξₖ)(mₖ − m̄)`, `ξₖ = min(σₖ²(K − 3)/s², 1)`. -/
@[paper_result "Equation (1)" (verdict := asStated) (scope := definition)]
alias eq_1 := js
/-- Eq. (1) at `K = 3` is the sample mean (`ξₖ = 0`). -/
@[paper_result "Equation (1)" (verdict := asStated) (scope := definition)]
alias eq_1_card_three := js_eq_self_of_card_three
/-- Eq. (1) at `K ≤ 2` has `ξₖ < 0` and moves arms away from `m̄`; the paper never uses `K < 3`. -/
@[paper_result "Equation (1)" (verdict := asStated) (scope := definition)]
alias eq_1_card_lt_three := xi_neg_of_card_lt_three

/-- §2 "guaranteed to be ... more accurate than the naïve estimator" holds under the common variance
that §2 assumes, once `K ≥ 4`: for a common `σ ≠ 0`, Eq. (1) has strictly smaller compound MSE than
the sample means for every `μ`. Eq. (1) is nevertheless printed with arm-specific `σₖ`, where the
claim fails. -/
@[paper_result "Section 2, dominance claim" (verdict := conditional) (severity := moderate)]
alias sec_2_dominance_repair := js_risk_lt
/-- Outside §2's equal-variance setting: with the arm-specific `σₖ` of Eq. (1) as printed, a 20-arm
instance has larger compound MSE for Eq. (1) than for the sample means. The paper says unequal
variances "will not be addressed here". -/
@[paper_result "Section 2, dominance claim" (verdict := conditional) (severity := moderate)]
alias sec_2_dominance_counterexample := cx_not_dominate
/-- The same unequal-variance instance: Eq. (1)'s compound MSE exceeds `8/5`. -/
@[paper_result "Section 2, dominance claim" (verdict := conditional) (severity := moderate)]
alias sec_2_dominance_cx_js := cx_js_risk_gt
/-- The same instance: the sample means' compound MSE is `1 + 19·10⁻⁶`. -/
@[paper_result "Section 2, dominance claim" (verdict := conditional) (severity := moderate)]
alias sec_2_dominance_cx_mle := cx_mle_risk
/-- With a common `σ`, the sample means' compound MSE is `Kσ²`. -/
@[paper_result "Section 2, dominance claim" (verdict := conditional) (severity := moderate)]
alias sec_2_dominance_mle := mle_risk
/-- The canonical step: positive-part James–Stein toward zero dominates `y ~ N(θ, I_d)`, `d ≥ 3`. -/
@[paper_result "Section 2, dominance claim" (verdict := conditional) (severity := moderate)]
alias sec_2_dominance_canonical := jsPlus_risk_lt

/-- §2 cites Stein (1956) for inadmissibility of the sample means at `K > 3`: Eq. (1) with a common
`σ` is a better estimator for every `K ≥ 4`. The threshold is not sharp: shrinking toward a fixed
point already wins at `K = 3` (`jsPlus_risk_lt`). -/
@[paper_result "Section 2, Stein inadmissibility" (verdict := asStated) (severity := remark)
  (scope := cited)]
alias sec_2_stein := js_risk_lt

/-- §2 consistency holds for every configuration of means: if `mₖ → μₖ` in probability and `σₖ → 0`,
then `mₖᴶˢ → μₖ` in probability. The printed argument has a gap at equal means. -/
@[paper_result "Section 2, consistency" (verdict := asStated) (severity := minor)]
alias sec_2_consistency := tendstoInMeasure_js
/-- The bound behind consistency: `|mₖᴶˢ − mₖ| ≤ √(σₖ²(K − 3))` for every data vector. -/
@[paper_result "Section 2, consistency" (verdict := asStated) (severity := minor)]
alias sec_2_consistency_bound := abs_js_sub_le
/-- At equal means and a common `σ`, `ξₖ` does not depend on `σ`. -/
@[paper_result "Section 2, consistency" (verdict := asStated) (severity := minor)]
alias sec_2_consistency_gap := xi_scale_free
/-- The printed step "`ξₖ` will approach zero" fails at equal means: for `K ≥ 4` and noise that is
not constant across arms, `ξₖ` does not tend to zero along any sequence `σₙ`. -/
@[paper_result "Section 2, consistency" (verdict := asStated) (severity := minor)]
alias sec_2_consistency_gap_limit := not_tendsto_xi_zero
/-- Consistency applied to four arms with means `0, 1, 2, 3` and `σₖ² = 1/(n + 1)`. -/
@[paper_witness "Section 2, consistency"]
alias witness_sec_2_consistency := ExperimentLib.DimmeryBakshySekhon.witness_tendstoInMeasure_js

/-! ### §2: variance estimators -/

/-- Eq. (2): with `m̄` and `s²/(K − 3)` taken as the known `μ` and `τ²`, the posterior of Eq. (4) is
normal with mean Eq. (1) and variance `(1 − ξₖ)σₖ²`, when the cap on `ξₖ` does not bind. -/
@[paper_result "Equation (2)" (verdict := asStated)]
alias eq_2 := plugin_posterior

/-- Eq. (3) prints `ξₖ s²/K` where the derivation it cites, Eq. (9), gives `ξₖ σₖ²/K`; they differ
by `ξ(s² − σ²)/K`. -/
@[paper_result "Equation (3)" (verdict := corrected) (severity := major)]
alias eq_3_vs_eq_9 := varMain_sub_varApp
/-- Eq. (3) can be far too small: for `K = 4`, `σ = 1`, `m = (−1/10, 0, 0, 1/10)` it gives `1/40`
against `27/100` from Eq. (9) at arm 1, and `1/200` against `1/4` at arm 2. -/
@[paper_result "Equation (3)" (verdict := corrected) (severity := major)]
alias eq_3_collapse := var_collapse_example
/-- With `ξ = 1`, Eq. (3) goes to zero with `s²`, the collapse §2 says it is built to avoid, while
Eq. (9) stays at least `σ²/K`. -/
@[paper_result "Equation (3)" (verdict := corrected) (severity := major)]
alias eq_3_collapse_bound := varMain_capped_le
/-- Eq. (3) is below Eq. (9) whenever `ξ > 0` and `s² < σ²`. -/
@[paper_result "Equation (3)" (verdict := corrected) (severity := major)]
alias eq_3_too_small := varMain_lt_varApp
/-- When the cap on `ξ` does not bind and `K ≥ 4`, Eq. (3) is at least Eq. (9). -/
@[paper_result "Equation (3)" (verdict := corrected) (severity := major)]
alias eq_3_too_large := varApp_le_varMain
/-- With `ξ` not capped, Eq. (3)'s middle term is `σ²(K − 3)/K`, which does not depend on `s²`. -/
@[paper_result "Equation (3)" (verdict := corrected) (severity := major)]
alias eq_3_middle := varMain_middle
/-- With `ξ` not capped, Eq. (3) is at least the unshrunk variance `σ²` whenever `s² ≥ Kσ²`. -/
@[paper_result "Equation (3)" (verdict := corrected) (severity := major)]
alias eq_3_ge := varMain_ge
/-- An instance (`K = 10`, `σ² = 1`, `s² = 70`, `mₖ − m̄ = 1`): Eq. (3) gives `1.6029`, Eq. (9)
gives `0.9129`, and the unshrunk variance is `1`. -/
@[paper_result "Equation (3)" (verdict := corrected) (severity := major)]
alias eq_3_example := var_example
/-- Repair: the posterior variance of `μₖ`, at the Gamma moments of `τ⁻²`, is Eq. (9), with `ξσ²/K`
in the middle. -/
@[paper_result "Equation (3)" (verdict := corrected) (severity := major)]
alias eq_3_repair := posterior_mean_variance

/-! ### §3 -/

/-- §3.1 "so long as there are three arms empirical Bayes provides greater accuracy than the MLEs":
at `K = 3` Eq. (1) and the sample means have the same compound MSE, whatever the law of the data. -/
@[paper_result "Section 3.1, three arms" (verdict := corrected) (severity := minor)]
alias sec_3_1_three_arms_risk := risk_eq_of_card_three
/-- The reason: at `K = 3`, `ξₖ = 0` and Eq. (1) is the sample mean. -/
@[paper_result "Section 3.1, three arms" (verdict := corrected) (severity := minor)]
alias sec_3_1_three_arms := js_eq_self_of_card_three
/-- Repair: the gain is strict from four arms on, with a common `σ`. -/
@[paper_result "Section 3.1, three arms" (verdict := corrected) (severity := minor)]
alias sec_3_1_repair := js_risk_lt

/-- §3.1, the expected maximum of two normals (Nadarajah & Kotz 2008), cited. -/
paper_not_formalized "Section 3.1, maximum of two normals" (scope := cited)
/-- §3.1–3.2 simulations (MSE, coverage, regret, best-arm play) are empirical. -/
paper_not_formalized "Section 3, simulations" (scope := noClaim)
/-- §3.2 sequential decisions: no theorem. The bandit uses a beta prior fitted to the arm means, not
Eq. (1). -/
paper_not_formalized "Section 3.2, Thompson sampling" (scope := noClaim)

/-! ### Appendix A -/

/-- Eq. (4), second line, by Bayes' rule: given `μ` and `τ² ≥ σ² > 0`, the posterior of `μₖ` given
its own sample mean and any data independent of the arm is
`N(μ + (1 − σ²/τ²)(mₖ − μ), (1 − σ²/τ²)σ²)`. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4 := arm_posterior
/-- Eq. (4), first line: the precision-weighted form has the same mean and variance. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_precision := precision_form
/-- Eq. (5): `N(μ, τ² − σ²)` plus independent `N(0, σ²)` noise is `N(μ, τ²)`. -/
@[paper_result "Equation (5)" (verdict := asStated)]
alias eq_5 := marginal_law
/-- Appendix A: `E[(K − 3)/s²] = 1/τ²` when `mₖ ~ N(μ, τ²)` i.i.d. and `K ≥ 4`, a condition the
paper does not state. -/
@[paper_result "Appendix A, unbiased precision" (verdict := conditional) (severity := minor)]
alias app_A_precision := integral_K3_div_s2
/-- At `K = 3` the left side of `E[(K − 3)/s²] = 1/τ²` is zero. -/
@[paper_result "Appendix A, unbiased precision" (verdict := conditional) (severity := minor)]
alias app_A_precision_card_three := integral_K3_div_s2_card_three
/-- Appendix A: `E m̄ = μ`. -/
@[paper_result "Appendix A, unbiased precision" (verdict := conditional) (severity := minor)]
alias app_A_mean := integral_mbar
/-- Eq. (6): the James–Stein estimator with a common `σ` and `ξ` not capped. It prints `ȳ` for `m̄`.
-/
@[paper_result "Equation (6)" (verdict := asStated) (severity := nit) (scope := definition)]
alias eq_6 := ebRaw
/-- Appendix A: Eq. (6) with `ξ` restricted to be at most one, the positive-part estimator. -/
@[paper_result "Appendix A, positive part" (verdict := asStated) (scope := definition)]
alias app_A_positive_part_def := ebPos
/-- The positive part of Eq. (6) is Eq. (1) with a common standard error. -/
@[paper_result "Appendix A, positive part" (verdict := asStated) (scope := definition)]
alias app_A_positive_part_eq_1 := ebPos_eq_js
/-- The restriction matters: for `K = 4`, `σ = 1`, `m = (−1/10, 0, 0, 1/10)`, Eq. (6) gives `49/10`
at arm 1 and its positive part gives `0`. -/
@[paper_result "Appendix A, positive part" (verdict := asStated) (scope := definition)]
alias app_A_positive_part_example := ebRaw_ne_ebPos_example
/-- A fact the paper does not state: in the canonical problem, shrinking toward zero, the positive
part does not raise the risk of the James–Stein estimator (Baranchik 1964). -/
@[paper_result "Appendix A, positive part" (verdict := asStated) (scope := definition)]
alias app_A_positive_part := jsPlus_risk_le
/-- Eq. (7): the plug-in posterior of Eq. (4) has variance `(1 − ξ)σ²`, when `ξ ≤ 1`. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7 := plugin_posterior

/-! ### Appendix B -/

/-- Eq. (8): under flat priors the posterior density of `(μ, τ²)` is proportional to the
`N(m̄, τ²/K)` density times the Inverse-Gamma`((K − 3)/2, s²/2)` density. This needs `K ≥ 4`, which
the paper does not state. -/
@[paper_result "Equation (8)" (verdict := conditional) (severity := minor)]
alias eq_8 := flat_posterior
/-- At `K = 3` the flat-prior posterior is improper, on `τ² > c` for every `c`, so with or without
the restriction `τ² ≥ σ²`. -/
@[paper_result "Equation (8)" (verdict := conditional) (severity := minor)]
alias eq_8_card_three := flat_posterior_improper
/-- Eq. (10): `E[(1 − σ²τ⁻²)σ²] = (1 − ξ)σ²`; exact under the untruncated Gamma posterior. -/
@[paper_result "Equation (10)" (verdict := asStated) (severity := remark)]
alias eq_10 := posterior_first_term
/-- Eq. (11): with `τ⁻² | m` Gamma and `μ | τ², m ~ N(m̄, τ²/K)`, the variance of
`μ + (1 − σ²/τ²)(mₖ − μ)` is `σ²ξ/K + 2ξ²(mₖ − m̄)²/(K − 3)`; exact under the untruncated Gamma law.
-/
@[paper_result "Equation (11)" (verdict := asStated) (severity := remark)]
alias eq_11 := second_term_gamma
/-- Eq. (9): with `τ² ≥ σ²` respected, the posterior mean and variance of `μₖ` are explicit
functions of the mean and variance of `τ⁻²`; at the untruncated Gamma moments, which the paper uses,
they are Eq. (6) and `(1 − ξ)σ² + ξσ²/K + 2ξ²(mₖ − m̄)²/(K − 3)`. -/
@[paper_result "Equation (9)" (verdict := asStated) (severity := remark)]
alias eq_9 := posterior_mean_variance
/-- The variance formula with exact moments, for any law of `τ⁻²` on `(0, 1/σ²]`. -/
@[paper_result "Equation (9)" (verdict := asStated) (severity := remark)]
alias eq_9_exact := armPost_variance
/-- With `ξ` not capped, Eq. (9) can be negative: `−53/10` at `K = 10`, `σ² = s² = 1`, `mₖ = m̄`. -/
@[paper_result "Equation (9)" (verdict := asStated) (severity := remark)]
alias eq_9_negative := varApp_neg_example
/-- Appendix B: the mixture `(1 − ξ)N(mₖ, σ²) + ξN(m̄, σ²/K)`, `0 ≤ ξ ≤ 1`, has the James–Stein mean
`m̄ + (1 − ξ)(mₖ − m̄)`. -/
@[paper_result "Appendix B, mixture view" (verdict := asStated)]
alias app_B_mixture_mean := mixPost_mean
/-- Appendix B: that mixture has variance `(1 − ξ)σ² + ξσ²/K + ξ(1 − ξ)(mₖ − m̄)²`. -/
@[paper_result "Appendix B, mixture view" (verdict := asStated)]
alias app_B_mixture_var := mixPost_variance
/-- Appendix B, the prior `p(τ²) ∝ 1/τ²`: the posterior of `τ²` is Inverse-Gamma`((K − 1)/2, s²/2)`.
-/
@[paper_result "Appendix B, alternative prior" (verdict := asStated) (severity := nit)]
alias app_B_alternative_prior := inv_prior_posterior
/-- Under that prior the posterior mean and variance of `μₖ` are those of Eq. (9) with `K − 3`
replaced by `K − 1`. The paper prints `ȳ` for `m̄`. -/
@[paper_result "Appendix B, alternative prior" (verdict := asStated) (severity := nit)]
alias app_B_alternative_moments := posterior_mean_variance_alt

end Paper
end DimmeryBakshySekhon
end ExperimentLib
