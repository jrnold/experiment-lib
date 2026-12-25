/-
Index of Su & Duan, "Improving Ego-Cluster for Network Effect Measurement" (arXiv:2308.05945v3),
by the paper's numbering. The paper's only theorem environment is Lemma A.1; the other results
are numbered equations and a worked figure. Each has an alias pointing to the Lean that
formalizes it; where the printed statement is wrong, the alias names the counterexample and the
repair. `docs/notes/su-duan-proof-check.md` gives the verdicts.
-/
module

public import ExperimentLib.Papers.SuDuan.LossRate
public import ExperimentLib.Papers.SuDuan.BiasCorrection
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib.SuDuan.Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Improving Ego-Cluster for Network Effect Measurement"
  authors := ["Wentao Su", "Weitao Duan"]
  arxiv := "2308.05945"
  arxivVersion := 3
  venue := some "KDD '24"
  license := "arXiv-1.0"
  source := .latex
  review := .rederivation
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/su-duan-proof-check.md"
  folders := ["ExperimentLib/Papers/SuDuan"]

/-! ### Clustering: the alter assignment and the loss rate -/

/-- Equation (14): the aggregated edge weight from an alter to the egos of one variant. Its
strict inequality leaves ties open; the text breaks them at random (nit). -/
@[paper_result "Equation (14)" (verdict := asStated) (severity := nit) (scope := definition)]
alias eq_14_aggWeight := aggWeight
/-- Equation (14): each alter takes a variant with the larger aggregated weight, ties either
way. -/
@[paper_result "Equation (14)" (verdict := asStated) (severity := nit) (scope := definition)]
alias eq_14 := IsMajority

/-- Equation (15): an ego's loss rate. The printed denominator sums over egos with the alter
index free; the intended one is the ego's total edge weight `∑_j e_{j,i}` (nit). -/
@[paper_result "Equation (15)" (verdict := asStated) (severity := nit) (scope := definition)]
alias eq_15 := egoLossRate

/-- Equation (16): the solution's loss rate, the simple average of the egos' rates. -/
@[paper_result "Equation (16)" (verdict := asStated) (scope := definition)]
alias eq_16 := lossRate

/-- Equation (6) and Figure 4: the text's loss rate counts alters connected to some ego of the
other variant, which does not depend on the alter assignment and differs from Equation (15). -/
@[paper_result "Equation (6)" (verdict := asStated) (severity := minor) (scope := definition)]
alias eq_6 := connectedLossRate
/-- Figure 4 under the text's definition: ego A's loss rate is the printed `3/8`. -/
@[paper_result "Equation (6)" (verdict := asStated) (severity := minor) (scope := definition)]
alias eq_6_figure4 := figure4_connectedLossRate
/-- Figure 4 under Equation (15): ego A's loss rate is `0` when the ties of D, E and F go to
treatment and `3/8` when they go to control (expected `3/16` under random tie-breaks), so the
printed `3/8` matches (15) for only one tie-break. -/
@[paper_result "Equation (6)" (verdict := asStated) (severity := minor) (scope := definition)]
alias eq_6_figure4_eq15 := figure4_egoLossRate

/-- Lemma A.1 is false for the paper's loss rate (16): the rule of Equation (14) gives `1/2`
where another assignment gives `1/100`. -/
@[paper_result "Lemma A.1" (verdict := corrected) (severity := moderate)]
alias lemma_A_1_counterexample := lossRate_not_minimized_by_majority
/-- Lemma A.1, total-loss reading: the rule minimizes the total misaligned edge weight. -/
@[paper_result "Lemma A.1" (verdict := corrected) (severity := moderate)]
alias lemma_A_1_totalLoss := totalLoss_le_of_isMajority
/-- The proof's step (17): leaving a strict majority raises the total loss strictly. -/
@[paper_result "Lemma A.1" (verdict := corrected) (severity := moderate)]
alias lemma_A_1_step := totalLoss_lt_update
/-- Lemma A.1 repaired for the loss rate: the majority rule on weights normalized by each ego's
total minimizes (16). -/
@[paper_result "Lemma A.1" (verdict := corrected) (severity := moderate)]
alias lemma_A_1_repair := lossRate_le_of_isMajority_normalized

/-- Figure 3: treatment total 6, control total 11, so the alter goes to control, then to the
control ego with weight 6. -/
@[paper_result "Figure 3" (verdict := asStated) (scope := numerical)]
alias figure_3 := figure3_assignment

/-! ### The leftover-traffic correction -/

/-- Equation (8) is unbiased for the population mean if the reserve is a uniformly random sample
of the ego-cluster traffic, which the paper does not say, and is disjoint from the leftover
(Figure 6); the text's "`n_1` now also includes the reserved part" contradicts the latter. -/
@[paper_result "Equation (8)" (verdict := conditional) (severity := minor)]
alias eq_8 := integral_postStratMean_popShare
/-- Equation (8) is unbiased for `w ȳ_E + (1 − w) ȳ_L` for any weight `w`, given uniformly random
reserve and leftover samples. -/
@[paper_result "Equation (8)" (verdict := conditional) (severity := minor)]
alias eq_8_general := integral_postStratMean
/-- Equation (9), the control-arm copy of Equation (8): unbiased under the same reading and the
same added hypothesis of a uniformly random reserve. -/
@[paper_result "Equation (9)" (verdict := conditional) (severity := minor)]
alias eq_9 := integral_postStratMean_popShare

/-- Equation (11): `Var(w X_R + (1 − w) X_L) = w² Var X_R + (1 − w)² Var X_L` for independent
stratum means. -/
@[paper_result "Equation (11)" (verdict := asStated)]
alias eq_11 := variance_postStrat
/-- Equation (12), the control-arm copy of Equation (11). -/
@[paper_result "Equation (12)" (verdict := asStated)]
alias eq_12 := variance_postStrat

/-- Equation (13) understates the variance of the lift with unit-level variances:
`(w² σ_R² + (1 − w)² σ_L²)/(n_R + n_L)` replaces `w² σ_R²/n_R + (1 − w)² σ_L²/n_L`. -/
@[paper_result "Equation (13)" (verdict := corrected) (severity := major)]
alias eq_13_counterexample := paperVarRatio_lt_varRatio
/-- Equation (13) understates the variance when `Var_T`, `Var_C` are variances of the arm means:
it divides by `n_T` and `n_C` a second time. -/
@[paper_result "Equation (13)" (verdict := corrected) (severity := major)]
alias eq_13_counterexample_mean := paperVarRatio_lt_of_varOfMean
/-- The repair: the variance of a post-stratified arm mean is
`w² σ_R²/n_R + (1 − w)² σ_L²/n_L`, to be used in the delta-method formula `varRatio`. -/
@[paper_result "Equation (13)" (verdict := corrected) (severity := major)]
alias eq_13_repair := varPostStrat_eq

end ExperimentLib.SuDuan.Paper
