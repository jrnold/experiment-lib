/-
Index of Johnson, Lewis and Nubbemeyer, "Ghost Ads: Improving the Economics of Measuring Online
Ad Effectiveness" (SSRN 2620078, version of January 12, 2017; not on arXiv), by lemma, equation
and footnote. `docs/notes/johnson-lewis-nubbemeyer-proof-check.md` gives the verdicts.

Settings: a consumer drawn from a population, with assignment `Z` (`true` = treatment) independent
of the potential outcomes, potential exposure and pre-treatment variables (`Identification.lean`);
the paper's own sampling model for Lemma 2 (`Precision.lean`); finite arithmetic for footnote 7
and Appendix A (`Arithmetic.lean`).

Not formalized: the cost and power numbers of Section 5.3 (recomputed in
`tests/test_exact_johnson_lewis_nubbemeyer.py`).
-/
module

public import ExperimentLib.Papers.JohnsonLewisNubbemeyer.Identification
public import ExperimentLib.Papers.JohnsonLewisNubbemeyer.Precision
public import ExperimentLib.Papers.JohnsonLewisNubbemeyer.Arithmetic
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace JohnsonLewisNubbemeyer
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Ghost Ads: Improving the Economics of Measuring Online Ad Effectiveness"
  authors := ["Garrett A. Johnson", "Randall A. Lewis", "Elmar I. Nubbemeyer"]
  arxiv := ""
  arxivVersion := 0
  venue := some "SSRN working paper 2620078 (version of January 12, 2017)"
  doi := some "10.2139/ssrn.2620078"
  license := "SSRN, all rights reserved (no open licence)"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/johnson-lewis-nubbemeyer-proof-check.md"
  folders := ["ExperimentLib/Papers/JohnsonLewisNubbemeyer"]
  source := .pdfText
  review := .rederivation

/-! ### Section 2.1: the potential-outcomes model -/

/-- Section 2.1: the realized outcome `Y = Y(D)` with `D = D(Z)` and `D(C) = 0` (exclusion
restriction, SUTVA, one-sided noncompliance). Randomization enters each theorem as
`Z ⫫ (potential outcomes, D(T), pre-treatment variables)`, read jointly. -/
@[paper_result "Section 2.1, assumptions" (verdict := asStated) (scope := definition)]
alias sec_2_1_outcome := outcome

/-- Section 2.1: `ATET = E[Y(1) - Y(0) | D = 1]`. -/
@[paper_result "Section 2.1, assumptions" (verdict := asStated) (scope := definition)]
alias sec_2_1_atet := atet

/-! ### The ATET display (p. 9) -/

/-- Display on p. 9: with random assignment,
`ATET = E[Y(1) | Z = T, D(T) = 1] - E[Y(0) | Z = C, D(T) = 1]`. -/
@[paper_result "Display on p. 9" (verdict := asStated)]
alias display_p9 := atet_eq_of_indep

/-! ### Lemma 1 and the placebo design -/

/-- Lemma 1: under randomization, perfect blinding (A1) and no placebo effect (A2),
`ATET = E[Y | Z = T, D = 1] - E[Y | Z = C^P, D = P]`. -/
@[paper_result "Lemma 1" (verdict := asStated)]
alias lemma_1 := atet_eq_placebo_contrast

/-- Equation (1): Lemma 1 with the PSA as the placebo; `ATET_PSA` is the placebo contrast. -/
@[paper_result "Equation (1)" (verdict := specialization)]
alias eq_1 := atet_eq_placebo_contrast

/-- Equation (1): the PSA estimator `E[Y | Z = T, D = 1] - E[Y | Z = C^PSA, D = PSA]`. -/
@[paper_result "Equation (1)" (verdict := specialization)]
alias eq_1_def := placeboContrast

/-- Section 3.1.3: under A1 alone, `ATET_PSA = ATET - E[Y(P) - Y(0) | D(T) = 1]`. -/
@[paper_result "Section 3.1.3, PSA bias" (verdict := asStated)]
alias sec_3_1_3_bias := atetPSA_eq_atet_sub

/-- Section 3.1.3: if competitors pull customers away on net, PSA estimates are too low. -/
@[paper_result "Section 3.1.3, PSA bias" (verdict := asStated)]
alias sec_3_1_3_too_low := atetPSA_lt_atet_iff

/-- Section 3.1.3: if the displaced ads have positive spillovers, PSA estimates are too high. -/
@[paper_result "Section 3.1.3, PSA bias" (verdict := asStated)]
alias sec_3_1_3_too_high := atet_lt_atetPSA_iff

/-! ### ITT and ghost ads: equations (2) to (4) -/

/-- Equation (2): `ITT = E[Y | Z = T, ξ = 1] - E[Y | Z = C, ξ = 1]`. -/
@[paper_result "Equation (2)" (verdict := asStated) (scope := definition)]
alias eq_2 := itt

/-- Equation (3): if exposure requires eligibility (`D(T) = 1 ⇒ ξ = 1`),
`ATET = ITT / Pr[D = 1 | Z = T, ξ = 1]` (Imbens and Angrist 1994; Bloom 1984). -/
@[paper_result "Equation (3)" (verdict := asStated) (severity := minor) (scope := cited)]
alias eq_3 := atet_eq_itt_div

/-- Equation (4): the ghost-ad control group, logged as `D = GA` exactly when `D(T) = 1`,
satisfies A1 and A2, so `ATET = E[Y | Z = T, D = 1] - E[Y | Z = C, D = GA]`. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4 := atet_eq_ghostAd_contrast

/-! ### Lemma 2 -/

/-- Lemma 2 A: in the paper's sampling model, `Var(ATET_ITT hat) > Var(ATET_GA hat)` when
`0 < α < 1` and some unexposed stratum has positive variance. The proof writes `σ_{z,e}` for a
variance and uses `σ²_{z,e}`, and calls the less refined estimator `ITT₂` (p. 51). -/
@[paper_result "Lemma 2" (verdict := asStated) (severity := nit)]
alias lemma_2_A := variance_atetITT_gt_atetGA

/-- Lemma 2 A: the ratio is `1 + ((1 - α)/α) K`. -/
@[paper_result "Lemma 2" (verdict := asStated) (severity := nit)]
alias lemma_2_A_ratio := varianceRatio_atetGA

/-- Lemma 2 A: the ratio is `O(1/α)` as `α → 0⁺`. -/
@[paper_result "Lemma 2" (verdict := asStated) (severity := nit)]
alias lemma_2_A_isBigO := varianceRatio_GA_isBigO

/-- Lemma 2 A: `α` times the ratio tends to `K` (p. 52). -/
@[paper_result "Lemma 2" (verdict := asStated) (severity := nit)]
alias lemma_2_A_limit := tendsto_mul_varianceRatio

/-- Lemma 2 B: with nested criteria, `Var(ATET_ITT₁ hat) > Var(ATET_ITT₂ hat)`. -/
@[paper_result "Lemma 2" (verdict := asStated) (severity := nit)]
alias lemma_2_B := variance_atetITT1_gt_atetITT2

/-- Lemma 2 B: the ratio is `1 + ((1 - α)/α) K`. -/
@[paper_result "Lemma 2" (verdict := asStated) (severity := nit)]
alias lemma_2_B_ratio := varianceRatio_atetITT

/-- Lemma 2 B: the exposure rates of nested criteria satisfy `α₁ = α α₂`. -/
@[paper_result "Lemma 2" (verdict := asStated) (severity := nit)]
alias lemma_2_B_rates := prob_chain

/-- Lemma 2: with equal variances in every stratum, the ratio is `1/α` (p. 52). -/
@[paper_result "Lemma 2" (verdict := asStated) (severity := nit)]
alias lemma_2_equal_variances := varianceRatio_eq_inv_of_eq

/-- Lemma 2, remark: under independent sampling (random stratum counts) the ratio gains the
nonnegative term `(1 - α) M / A₁`, so the paper's exact ratio becomes a lower bound. -/
@[paper_result "Lemma 2" (verdict := asStated) (severity := nit)]
alias lemma_2_iid := varianceRatio_iid_eq

/-! ### Lemmas 3 and 4: predicted ghost ads -/

/-- Lemma 3: `ATET = LATE_PGA · Pr[D̂ = 1 | Z = T, D = 1] + ε`, with A3 read as `Z` independent
of `(Y(1), Y(0), D(T), D̂)` jointly, as the proof uses and "predetermined" implies. A3 as printed
(`D̂ ⫫ Z` alone) is too weak: a 16-atom example with `Z ⫫ D̂` and `Z ⫫ (Y(1), Y(0), D(T))` gives
`ATET = 0` and right side `1/3` (Python). -/
@[paper_result "Lemma 3" (verdict := asStated) (severity := minor)]
alias lemma_3 := atet_eq_latePGA_mul_add

/-- Lemma 4, equation (5): `LATE_PGA = ITT_{D̂} / Pr[D = 1 | Z = T, D̂ = 1]`, under the joint
independence of Lemma 3; the same example gives `LATE_PGA = 1/3` and right side `0`. -/
@[paper_result "Lemma 4" (verdict := asStated) (severity := minor)]
alias lemma_4 := latePGA_eq_wald

/-! ### Footnote 7 and Appendix A -/

/-- Footnote 7: the t-statistic equation is equivalent to `4 p (1 - p) = 0.21`. -/
@[paper_result "Footnote 7" (verdict := asStated) (scope := numerical)]
alias fn_7 := footnote7_iff

/-- Footnote 7: its roots are `(1 ± √0.79)/2`. -/
@[paper_result "Footnote 7" (verdict := asStated) (scope := numerical)]
alias fn_7_roots := footnote7_iff_root

/-- Footnote 7: the root below one half lies in `(0.0555, 0.0556)`, so `p = 5.6%`. -/
@[paper_result "Footnote 7" (verdict := asStated) (scope := numerical)]
alias fn_7_value := footnote7_root_bounds

/-- Appendix A: `N · Var(y) = Σ yᵢ² - (Σ yᵢ)²/N`. -/
@[paper_result "Appendix A" (verdict := asStated)]
alias app_A_identity := appendixA_identity

/-- Appendix A: `Σ yᵢ² - (Σ yᵢ)²/N ≤ Σ yᵢ²`. -/
@[paper_result "Appendix A" (verdict := asStated)]
alias app_A_le := appendixA_le

/-- Appendix A: the sum of squares involves only the nonzero outcomes. -/
@[paper_result "Appendix A" (verdict := asStated)]
alias app_A_nonzero := appendixA_sum_sq_nonzero

/-! ### Not formalized -/

/-- Section 5.3's cost figures are arithmetic on rounded inputs, recomputed in the mirror test:
"save 58%" is `1 - 3/7 = 57.1%`, the "$45,000" PSA cost is `$30,500 × 10/7 = $43,571`, and
"costs fall 83%" uses `p = 6%` (`p = 5.56%` gives 84%). -/
paper_not_formalized "Section 5.3, cost claims" (severity := nit) (scope := numerical)

end Paper
end JohnsonLewisNubbemeyer
end ExperimentLib
