/-
Index of Dimmery, Bakshy & Sekhon, "Shrinkage Estimators in Online Experiments" (KDD 2019;
arXiv:1904.12918v1). The paper has no numbered theorems; its mathematical content is Eq. (1) (the
estimator), Eqs. (2)–(3) (variance estimators), the claims of §2 (dominance, consistency), one
claim of §3.1 about three arms, and the derivations of Appendices A–B (Eqs. (4)–(11), numbered
consecutively in the arXiv PDF). Each claim has an alias pointing to the Lean result that
formalizes it; where the printed statement is wrong, the alias names the counterexample and the
repair. `docs/notes/dimmery-bakshy-sekhon-proof-check.md` gives the verdicts.
-/
module

public import ExperimentLib.Papers.DimmeryBakshySekhon.GrandMean
public import ExperimentLib.Papers.DimmeryBakshySekhon.Heteroscedastic
public import ExperimentLib.Papers.DimmeryBakshySekhon.Variance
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

/-! ### §2: the estimator and its properties -/

/-- Eq. (1): `mₖᴶˢ = m̄ + (1 − ξₖ)(mₖ − m̄)`, `ξₖ = min(σₖ²(K − 3)/s², 1)`. -/
@[paper_result "Equation (1)" (verdict := asStated)]
alias eq_1 := js
/-- Eq. (1) at `K = 3` is the sample mean (`ξₖ = 0`). -/
@[paper_result "Equation (1)" (verdict := asStated)]
alias eq_1_card_three := js_eq_self_of_card_three
/-- Eq. (1) at `K ≤ 2` has `ξₖ < 0` and moves arms away from `m̄`; the paper never uses `K < 3`. -/
@[paper_result "Equation (1)" (verdict := asStated)]
alias eq_1_card_lt_three := xi_neg_of_card_lt_three

/-- §2 "guaranteed to be ... more accurate than the naïve estimator" is false for Eq. (1) as
printed, with arm-specific `σₖ`: a 20-arm instance has compound MSE above `8/5` against
`1 + 19·10⁻⁶` for the sample means. The instance leaves the homoskedasticity the paper says it
assumes in §2; Eq. (1) itself is printed with arm-specific `σₖ`. -/
@[paper_result "Section 2, dominance claim" (verdict := corrected) (severity := major)]
alias sec_2_dominance_counterexample := cx_not_dominate
/-- The same instance: Eq. (1)'s compound MSE exceeds `8/5`. -/
@[paper_result "Section 2, dominance claim" (verdict := corrected) (severity := major)]
alias sec_2_dominance_cx_js := cx_js_risk_gt
/-- The same instance: the sample means' compound MSE is `1 + 19·10⁻⁶`. -/
@[paper_result "Section 2, dominance claim" (verdict := corrected) (severity := major)]
alias sec_2_dominance_cx_mle := cx_mle_risk
/-- Repair: with a common `σ ≠ 0` and `K ≥ 4`, Eq. (1) has strictly smaller compound MSE than the
sample means for every `μ`. -/
@[paper_result "Section 2, dominance claim" (verdict := corrected) (severity := major)]
alias sec_2_dominance_repair := js_risk_lt
/-- The sample means' compound MSE is `Kσ²`. -/
@[paper_result "Section 2, dominance claim" (verdict := corrected) (severity := major)]
alias sec_2_dominance_mle := mle_risk
/-- The canonical step: positive-part James–Stein toward zero dominates `y ~ N(θ, I_d)`, `d ≥ 3`. -/
@[paper_result "Section 2, dominance claim" (verdict := corrected) (severity := major)]
alias sec_2_dominance_canonical := jsPlus_risk_lt

/-- §2 cites Stein (1956) for inadmissibility at `K > 3`; that is the threshold for shrinking to the
grand mean (proved here), while Stein's fixed-target result needs only `K ≥ 3`. -/
@[paper_result "Section 2, Stein inadmissibility" (verdict := asStated) (severity := nit)]
alias sec_2_stein := js_risk_lt

/-- §2 consistency holds for every configuration of means: `|mₖᴶˢ − mₖ| ≤ √(σₖ²(K − 3))`, so
`mₖᴶˢ → μₖ` in probability when `σₖ → 0`. -/
@[paper_result "Section 2, consistency" (verdict := asStated) (severity := minor)]
alias sec_2_consistency := tendstoInMeasure_js
/-- The deterministic bound behind consistency. -/
@[paper_result "Section 2, consistency" (verdict := asStated) (severity := minor)]
alias sec_2_consistency_bound := abs_js_sub_le
/-- The printed argument's step "`(K − 3)/s²` converges to a constant, so `ξₖ → 0`" fails at equal
means: `ξₖ` does not depend on `σ` there. -/
@[paper_result "Section 2, consistency" (verdict := asStated) (severity := minor)]
alias sec_2_consistency_gap := xi_scale_free
/-- The hypotheses of `tendstoInMeasure_js` are satisfiable. -/
@[paper_witness "Section 2, consistency"]
alias witness_sec_2_consistency := ExperimentLib.DimmeryBakshySekhon.witness_tendstoInMeasure_js

/-! ### §2: variance estimators -/

/-- Eq. (2): the Normal–Normal posterior variance with known hyperparameters (standard). -/
paper_not_formalized "Equation (2)"

/-- Eq. (3) prints `ξₖ s²/K` where the derivation (Eq. (9)) gives `ξₖ σₖ²/K`; they differ by
`ξ(s² − σ²)/K`. -/
@[paper_result "Equation (3)" (verdict := corrected) (severity := moderate)]
alias eq_3_vs_eq_9 := varMain_sub_varApp
/-- As printed, Eq. (3)'s middle term is `σ²(K − 3)/K`, not shrinking with `ξ`. -/
@[paper_result "Equation (3)" (verdict := corrected) (severity := moderate)]
alias eq_3_middle := varMain_middle
/-- As printed, Eq. (3) is at least the unshrunk variance `σ²` whenever `s² ≥ Kσ²`. -/
@[paper_result "Equation (3)" (verdict := corrected) (severity := moderate)]
alias eq_3_ge := varMain_ge
/-- A numerical instance: Eq. (3) gives `1.6029`, Eq. (9) gives `0.9129`, the unshrunk `1`. -/
@[paper_result "Equation (3)" (verdict := corrected) (severity := moderate)]
alias eq_3_example := var_example
/-- Repair: Eq. (9), the derivation's own formula. -/
@[paper_result "Equation (3)" (verdict := corrected) (severity := moderate)]
alias eq_3_repair := posterior_var_eq

/-! ### §3.1: three arms -/

/-- §3.1 "so long as there are three arms empirical Bayes provides greater accuracy than the
MLEs": at `K = 3`, Eq. (1) is the sample mean, so the two have the same MSE. -/
@[paper_result "Section 3.1, three arms" (verdict := falseCounterexample) (severity := minor)]
alias sec_3_1_three_arms := js_eq_self_of_card_three

/-- §3.1, the expected maximum of two normals (Nadarajah & Kotz 2008), cited. -/
paper_not_formalized "Section 3.1, maximum of two normals"
/-- §3.1–3.2 simulations (MSE, coverage, regret, best-arm play) are empirical. -/
paper_not_formalized "Section 3, simulations"
/-- §3.2 sequential decisions: no theorem. The bandit uses a beta prior fitted to the arm means,
not Eq. (1). -/
paper_not_formalized "Section 3.2, Thompson sampling"

/-! ### Appendix A -/

/-- Eq. (4): Normal–Normal conjugate posterior (standard). Eq. (5): the marginal `N(μ, τ²)`. -/
paper_not_formalized "Equation (4)"
/-- Appendix A: `E[(K − 3)/s²] = 1/τ²` when `mₖ ~ N(μ, τ²)` i.i.d., `K ≥ 4`. -/
@[paper_result "Appendix A, unbiased precision" (verdict := asStated)]
alias app_A_precision := integral_K3_div_s2
/-- Eq. (6) is Eq. (1) with a common `σ`; it prints `ȳ` for `m̄`. -/
@[paper_result "Equation (6)" (verdict := asStated) (severity := nit)]
alias eq_6 := js
/-- Appendix A, positive part: restricting `ξ ≤ 1` lowers the risk (Baranchik 1964). -/
@[paper_result "Appendix A, positive part" (verdict := asStated)]
alias app_A_positive_part := jsPlus_risk_le

/-! ### Appendix B -/

/-- Eq. (8): the posterior of `(μ, τ²)` under flat priors (Inverse-Gamma((K − 3)/2, s²/2) for
`τ²`), derived by hand; checked, not formalized. -/
paper_not_formalized "Equation (8)"
/-- Eq. (10): `E[(1 − σ²τ⁻²)σ²] = (1 − ξ)σ²`; exact under the untruncated Gamma posterior. -/
@[paper_result "Equation (10)" (verdict := asStated) (severity := remark)]
alias eq_10 := posterior_first_term
/-- Eq. (11): `σ⁴(E τ⁻²/K + d² Var τ⁻²) = σ²ξ/K + 2ξ²d²/(K − 3)`; exact under the Gamma posterior.
-/
@[paper_result "Equation (11)" (verdict := asStated) (severity := remark)]
alias eq_11 := posterior_second_term
/-- Eq. (9): the sum of Eqs. (10) and (11). -/
@[paper_result "Equation (9)" (verdict := asStated) (severity := remark)]
alias eq_9 := posterior_var_eq
/-- Appendix B, mixture view: mean is the James–Stein estimate. -/
@[paper_result "Appendix B, mixture view" (verdict := asStated)]
alias app_B_mixture_mean := mixture_mean
/-- Appendix B, mixture view: variance `(1 − ξ)σ² + ξσ²/K + ξ(1 − ξ)(mₖ − m̄)²`. -/
@[paper_result "Appendix B, mixture view" (verdict := asStated)]
alias app_B_mixture_var := mixture_var
/-- Appendix B, the prior `p(τ²) ∝ 1/τ²` replaces `K − 3` by `K − 1` (checked by hand). -/
paper_not_formalized "Appendix B, alternative prior"

end Paper
end DimmeryBakshySekhon
end ExperimentLib
