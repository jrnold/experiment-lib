/-
Index of Deng, Knoblich & Lu, "Applying the Delta Method in Metric Analytics: A Practical Guide
with Novel Ideas" (arXiv:1803.06336v4), by the paper's numbering. The paper has no numbered
theorems; its numbered displays are eqs. (1)–(8) and Algorithm 1, and the other labels name the
section of an unnumbered claim. `docs/notes/deng-knoblich-lu-proof-check.md` gives the verdicts.

Not formalized: eq. (1) in general (the ratio case is `ratio_clt`), eq. (7) (the quantile CLT,
cited), the Edgeworth expansion of Section 2.2, the notational slips of Sections 2.1 and 4.2, and
the simulations.
-/
module

public import ExperimentLib.Papers.DengKnoblichLu.Asymptotic
public import ExperimentLib.Papers.DengKnoblichLu.Cluster
public import ExperimentLib.Papers.DengKnoblichLu.Quantile
public import ExperimentLib.Papers.DengKnoblichLu.MissingData
public import ExperimentLib.Papers.DengKnoblichLu.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace DengKnoblichLu
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Applying the Delta Method in Metric Analytics: A Practical Guide with Novel Ideas"
  authors := ["Alex Deng", "Ulf Knoblich", "Jiannan Lu"]
  arxiv := "1803.06336"
  arxivVersion := 4
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := ["JRN-678"]
  note := "docs/notes/deng-knoblich-lu-proof-check.md"
  folders := ["ExperimentLib/Papers/DengKnoblichLu"]

/-! ### §1–2: the Delta method, percent changes and Fieller's interval -/

/-- Eq. (1), the univariate Delta method, is textbook; the case the paper uses, a ratio of means,
is `ratio_clt`. -/
paper_not_formalized "Equation (1)"

/-- §2.1: `Var(Ȳ − X̄) = Var Ȳ + Var X̄ − 2 Cov(X̄, Ȳ)`. -/
@[paper_result "Section 2.1, variance of the difference" (verdict := asStated)]
alias sec_2_1_var := variance_sub_eq
/-- §2.1: for iid pairs the covariance of two sample means is the pair covariance over `n`. -/
@[paper_result "Section 2.1, variance of the difference" (verdict := asStated)]
alias sec_2_1_cov_mean := cov_mean_mean_iid

/-- §2.1's interval `Δ̂ ± z_α V̂ar(Δ̂)` should use `z_{α/2}` and the standard error. -/
paper_not_formalized "Section 2.1, confidence interval" (severity := nit)

/-- Eq. (2), repaired: Fieller's set for the ratio is the interval `c ± (t/|x̄|)√Q/(1 − g)` when
`g < 1`. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := minor)]
alias eq_2_fieller := fieller_mem_iff
/-- Eq. (2): completing the square in Fieller's quadratic. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := minor)]
alias eq_2_quad := fiellerQuad_eq
/-- Eq. (2): the radicand `Q` is nonnegative for a positive semidefinite covariance and `g ≤ 1`. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := minor)]
alias eq_2_Q_nonneg := fiellerQ_nonneg
/-- Eq. (2) as printed subtracts `1/(1 − g)` from the ratio interval instead of `1`. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := minor)]
alias eq_2_printed_shift := printed_center_sub
/-- Eq. (2) as printed is off whenever `g ≠ 0`. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := minor)]
alias eq_2_printed_ne := printed_center_ne
/-- Eq. (2): the printed `g = n s_x² t²/x̄²` is `n²` times Fieller's `g`, so it does not tend to 0.
-/
@[paper_result "Equation (2)" (verdict := corrected) (severity := minor)]
alias eq_2_printed_g := printed_g_eq

/-- Eq. (3), exact: the first-order term is `W(x̄, ȳ)`. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3 := linearized_ratio_eq_ratioW
/-- Eq. (3), exact form of the approximation: `ȳ/x̄ − μy/μx = (μx/x̄) W(x̄, ȳ)`. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3_exact := ratio_sub_eq
/-- Eq. (3): `W` at the sample means is the sample mean of the `Wᵢ`. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3_mean := ratioW_mean

/-- Eq. (4): `Var W = (σy² − 2R σxy + R² σx²)/μx²`. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_var := variance_ratioW
/-- Eq. (4): for iid pairs, `Var W̄ₙ = (σy² − 2R σxy + R² σx²)/(n μx²)` exactly. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_var_mean := variance_mean_ratioW
/-- Eq. (4): `√n (Ȳₙ/X̄ₙ − μy/μx) ⇒ N(0, (σy² − 2R σxy + R² σx²)/μx²)`. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_ratio_clt := ratio_clt
/-- Eq. (4): the percent change `(Ȳₙ − X̄ₙ)/X̄ₙ` has the same normal limit. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_pct_clt := pct_change_clt
/-- Eq. (4): the ratio metric is strongly consistent. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_consistent := ratio_ae_tendsto

/-- §2.2's Edgeworth CDF prints the coefficient `6n^{-1/2}κ` for `κ/(6√n)`; checked numerically
against the exact law of a mean of exponentials. -/
paper_not_formalized "Section 2.2, Edgeworth expansion" (severity := minor)

/-- §2.2's bias correction divides by `(n x̄)²`; Algorithm 1's `n x̄²` is the right magnitude,
and the text's is Algorithm 1's over `n`. Both add the term where it should be subtracted. -/
@[paper_result "Section 2.2, bias correction" (verdict := corrected) (severity := nit)]
alias sec_2_2_bias_text := bias_text_eq
/-- §2.2: with `n = 2` the text's correction is `1/4` and Algorithm 1's `1/2`. -/
@[paper_result "Section 2.2, bias correction" (verdict := corrected) (severity := nit)]
alias sec_2_2_bias_ne := bias_text_ne_alg
/-- §2.2, repaired: the exact second-order expansion of the ratio. -/
@[paper_result "Section 2.2, bias correction" (verdict := corrected) (severity := nit)]
alias sec_2_2_second_order := ratio_sub_second_order

/-- Algorithm 1: `vest` is eq. (4)'s variance (right as printed, apart from the `s_{xt}` typo). -/
@[paper_result "Algorithm 1" (verdict := corrected) (severity := moderate)]
alias alg_1_vest := vestAlg_eq_ratio_variance
/-- Algorithm 1: `bc` is the plug-in of the mean `(R σx² − σxy)/(n μx²)` of the second-order
term, so it estimates the bias of `Ȳ/X̄`; `pest` adds it where it should subtract it. -/
@[paper_result "Algorithm 1" (verdict := corrected) (severity := moderate)]
alias alg_1_bc := E_second_order_term

/-! ### §3: cluster randomization -/

/-- Eq. (5): `(σ² + τ²)(1 + (m − 1)ρ)/(K m) = (σ² + m τ²)/(K m)`. -/
@[paper_result "Equation (5)" (verdict := asStated) (severity := remark)]
alias eq_5_algebra := donner_eq
/-- Eq. (5) from the equal-size compound-symmetric covariance the paper's model implies (the
law-of-total-covariance step is not formalized). -/
@[paper_result "Equation (5)" (verdict := asStated) (severity := remark)]
alias eq_5 := variance_cluster_mean
/-- Eq. (5), first extreme case: `σ = 0` gives `ρ = 1` and `τ²/K`. -/
@[paper_result "Equation (5)" (verdict := asStated) (severity := remark)]
alias eq_5_sigma_zero := donner_sigma_zero
/-- Eq. (5), second extreme case: `τ = 0` gives `σ²/(K m)`. -/
@[paper_result "Equation (5)" (verdict := asStated) (severity := remark)]
alias eq_5_tau_zero := donner_tau_zero

/-- §3.2: the analysis-unit mean is `S̄/N̄`, a ratio of randomization-unit means. -/
@[paper_result "Section 3.2, ratio representation" (verdict := asStated)]
alias sec_3_2_ratio := clusterMean_eq_ratio

/-- Eq. (6), the unit-of-analysis argument: `√K (Ȳ − μS/μN)` has the Delta-method normal limit
with clusters as the iid unit. -/
@[paper_result "Equation (6)" (verdict := asStated)]
alias eq_6 := cluster_clt
/-- Eq. (6) with equal sizes reduces to eq. (5). -/
@[paper_result "Equation (6)" (verdict := asStated)]
alias eq_6_const_size := clusterVar_eq_of_const_size

/-- §3.3, repaired: weighted and plain means of cluster means agree iff sizes and means are
uncorrelated across clusters. -/
@[paper_result "Section 3.3, weighted and unweighted means" (verdict := corrected)
  (severity := minor)]
alias sec_3_3_iff := weighted_eq_unweighted_iff
/-- §3.3: sizes `(1, 2, 3)` and means `(0, 1, 0)` give `1/3` both ways, against the "only if". -/
@[paper_result "Section 3.3, weighted and unweighted means" (verdict := corrected)
  (severity := minor)]
alias sec_3_3_counterexample := weighted_eq_unweighted_counterexample

/-! ### §4: quantile metrics -/

/-- Eq. (7), the quantile CLT (iid and clustered), is cited, not proved; it needs a Bahadur
representation the library lacks. -/
paper_not_formalized "Equation (7)"

/-- §4.2: `x₍ᵣ₎ ≤ q ↔ r ≤ #{i : xᵢ ≤ q}`. -/
@[paper_result "Section 4.2, outer confidence interval" (verdict := asStated) (severity := remark)]
alias sec_4_2_duality := orderStat_le_iff
/-- §4.2: `x₍L₎ ≤ q < x₍U₎ ↔ L ≤ n Ȳ < U`. -/
@[paper_result "Section 4.2, outer confidence interval" (verdict := asStated) (severity := remark)]
alias sec_4_2_outer := outerCI_iff
/-- §4.2: the coverage event is the count event for any joint law, so clustering changes only the
variance of `n Ȳ` (pre-adjustment). -/
@[paper_result "Section 4.2, outer confidence interval" (verdict := asStated) (severity := remark)]
alias sec_4_2_event := outerCI_event_eq

/-- §4.2's pre-adjustment step 5 writes `n(p ± z σ)` for `n(p ± z σ/√n)`. -/
paper_not_formalized "Section 4.2, pre-adjustment step 5" (severity := nit)

/-! ### §5: missing data and within-subject analyses -/

/-- §5.2: after augmentation the mean over present users is `X̄ₜ/Īₜ`. -/
@[paper_result "Section 5.2, data augmentation" (verdict := asStated)]
alias sec_5_2_augment := augmented_mean_eq
/-- §5.2: the covariance of two linearized ratios from the covariance matrix of the four means. -/
@[paper_result "Section 5.2, data augmentation" (verdict := asStated)]
alias sec_5_2_cov := cov_ratioW

/-- Eq. (8) and §5.2: GLS is unbiased, `A M = 1`. -/
@[paper_result "Equation (8)" (verdict := asStated) (severity := remark)]
alias eq_8_unbiased := gls_unbiased
/-- Eq. (8) and §5.2: `Var θ̂ = (Mᵀ Σ⁻¹ M)⁻¹`, the inverse Fisher information. -/
@[paper_result "Equation (8)" (verdict := asStated) (severity := remark)]
alias eq_8_cov := gls_cov
/-- Eq. (8): the cross-over estimate of `Δ` is unbiased. -/
@[paper_result "Equation (8)" (verdict := asStated) (severity := remark)]
alias eq_8_crossover := crossover_unbiased
/-- Eq. (8): its variance is `2(ab − c²)/(a + b + 2c)`; it weights the period contrasts by
`b + c` and `a + c`. -/
@[paper_result "Equation (8)" (verdict := asStated) (severity := remark)]
alias eq_8_crossover_var := crossover_var
/-- Eq. (8): equal weights `(1, −1, −1, 1)/2` only when the period variances agree. -/
@[paper_result "Equation (8)" (verdict := asStated) (severity := remark)]
alias eq_8_equal_var := crossover_equal_var

/-- The simulations of Sections 2.3, 3.3, 4.3 and 5.3 (Tables 1–5) are empirical. -/
paper_not_formalized "Simulations"

/-! ### Witnesses -/

/-- The hypotheses of `cov_mean_mean_iid` are satisfiable. -/
@[paper_witness "Section 2.1, variance of the difference"]
alias witness_cov_mean_mean_iid_applied := WitnessApplied.cov_mean_mean_iid_model
/-- The hypotheses of `ratioW_mean` are satisfiable. -/
@[paper_witness "Equation (3)"]
alias witness_ratioW_mean_applied := WitnessApplied.ratioW_mean_model
/-- The hypotheses of `ratio_clt` are satisfiable. -/
@[paper_witness "Equation (4)"]
alias witness_ratio_clt_applied := WitnessApplied.ratio_clt_model
/-- The hypotheses of `E_second_order_term` are satisfiable. -/
@[paper_witness "Algorithm 1"]
alias witness_E_second_order_term_applied := WitnessApplied.E_second_order_term_model
/-- The hypotheses of `clusterMean_eq_ratio` are satisfiable. -/
@[paper_witness "Section 3.2, ratio representation"]
alias witness_clusterMean_eq_ratio_applied := WitnessApplied.clusterMean_eq_ratio_model
/-- The hypotheses of `cluster_clt` are satisfiable. -/
@[paper_witness "Equation (6)"]
alias witness_cluster_clt_applied := WitnessApplied.cluster_clt_model

end Paper
end DengKnoblichLu
end ExperimentLib
