module

public import ExperimentLib.Papers.SaintJacquesVarshneySimpsonXu.Exposure
public import ExperimentLib.Papers.SaintJacquesVarshneySimpsonXu.TTest
public import ExperimentLib.Meta.ResultsIndex

/-!
# Saint-Jacques, Varshney, Simpson, and Xu (2019): the results index

Index of [saintjacques2019egoclusters], "Using Ego-Clusters to Measure Network Effects at
LinkedIn" (arXiv:1903.08755v1). The paper has no numbered theorems; its formal content is the
one-out assumption and the ego-level comparison of §2, Algorithms 1 and 2, the loss rate of
§3.1, and the exposure and conservativeness argument of §3.3 with equations (1) and (2). Labels
follow `docs/notes/saint-jacques-varshney-simpson-xu-proof-check.md`, which gives the verdicts
and severities.

## References

* [saintjacques2019egoclusters]
-/

@[expose] public section

namespace SaintJacquesVarshneySimpsonXu
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Using Ego-Clusters to Measure Network Effects at LinkedIn"
  authors := ["Guillaume Saint-Jacques", "Maneesh Varshney", "Jeremy Simpson", "Ya Xu"]
  arxiv := "1903.08755"
  arxivVersion := 1
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/saint-jacques-varshney-simpson-xu-proof-check.md"
  folders := ["ExperimentLib/Papers/SaintJacquesVarshneySimpsonXu"]
  source := .latex
  review := .rederivation

/-! ### §2: the one-out assumption, the effects, and Algorithm 1 -/

/-- The one-out assumption as the paper glosses it: neighborhood interference (Core's `NIA`).
The display itself is strictly weaker (`one_out_display_not_nia`). -/
@[paper_result "§2 one-out network effect assumption" (verdict := asStated) (severity := minor)
  (scope := definition)]
alias one_out_assumption := ExperimentLib.NIA
/-- The displayed one-out assumption, read literally. -/
@[paper_result "§2 one-out network effect assumption" (verdict := asStated) (severity := minor)
  (scope := definition)]
alias one_out_display := OneOutDisplay
/-- Neighborhood interference implies the display. -/
@[paper_result "§2 one-out network effect assumption" (verdict := asStated) (severity := minor)
  (scope := definition)]
alias one_out_display_of_nia := oneOutDisplay_of_nia
/-- The display does not imply neighborhood interference: it says nothing about outcomes when
some neighbour is in control, so it does not define `Y_i(Z_i, Z_{-i} = 0)`. -/
@[paper_result "§2 one-out network effect assumption" (verdict := asStated) (severity := minor)
  (scope := definition)]
alias one_out_display_not_nia := oneOutDisplay_not_nia

/-- With egos all treated, a zero-loss ego's contrast between its cluster's two coins is the
pure network effect `Y_i(1, 1) - Y_i(1, 0)`. -/
@[paper_result "§2 pure and total network effects" (verdict := asStated) (severity := nit)]
alias pure_network_effect := EgoClustering.pure_network_effect
/-- Giving egos their alters' treatment, the contrast is the total effect `Y_i(1,1) - Y_i(0,0)`. -/
@[paper_result "§2 pure and total network effects" (verdict := asStated) (severity := nit)]
alias total_network_effect := EgoClustering.total_network_effect
/-- With egos all in control (the paper's "(or control)"), the contrast is
`Y_i(0, 1) - Y_i(0, 0)`, not the displayed `Y_i(1, 1) - Y_i(1, 0)`. -/
@[paper_result "§2 pure and total network effects" (verdict := asStated) (severity := nit)]
alias egos_control_effect := EgoClustering.egos_control_effect

/-- Algorithm 1: egos always treated, each cluster's alters follow its coin. -/
@[paper_result "Algorithm 1" (verdict := asStated) (scope := definition)]
alias algorithm_1 := EgoClustering.algorithm1
/-- The ego-cluster assignment, of which Algorithm 1 is the case `egoZ = true`. -/
@[paper_result "Algorithm 1" (verdict := asStated) (scope := definition)]
alias algorithm_1_assign := EgoClustering.assign
/-- Under neighborhood interference a zero-loss ego has outcome `Y_i(egoZ, coin)`. -/
@[paper_result "Algorithm 1" (verdict := asStated) (scope := definition)]
alias algorithm_1_egoOutcome := EgoClustering.egoOutcome_eq

/-- Under the added hypothesis of zero loss for every ego, the ego-level two-sample comparison
is the classical difference in means for `Y_i(1, 1)` and `Y_i(1, 0)`. -/
@[paper_result "§2 two-sample t-test between egos" (verdict := conditional)]
alias two_sample_egoDiffInMeans_eq := EgoClustering.egoDiffInMeans_eq
/-- Under zero loss for every ego and complete randomization of the clusters (hypotheses the
paper does not state; it states no unbiasedness result), the comparison is unbiased for the
average pure network effect over the egos. -/
@[paper_result "§2 two-sample t-test between egos" (verdict := conditional)]
alias two_sample_unbiased := EgoClustering.E_egoDiffInMeans

/-! ### §3.1 and Algorithm 2: the loss rate -/

/-- The §3.1 loss rate `1 - |cluster alters| / |original alters|`. -/
@[paper_result "§3.1 loss rate" (verdict := asStated) (scope := definition)]
alias loss_rate := EgoClustering.lossRate
/-- The loss rate is the share of lost alters. -/
@[paper_result "§3.1 loss rate" (verdict := asStated) (scope := definition)]
alias loss_rate_eq := EgoClustering.lossRate_eq
/-- The loss rate is nonnegative. -/
@[paper_result "§3.1 loss rate" (verdict := asStated) (scope := definition)]
alias loss_rate_nonneg := EgoClustering.lossRate_nonneg
/-- The loss rate is at most one. -/
@[paper_result "§3.1 loss rate" (verdict := asStated) (scope := definition)]
alias loss_rate_le_one := EgoClustering.lossRate_le_one

/-- Algorithm 2's `egoLossRate = len(clusters[memberId]) / len(alters)` is one minus the loss
rate (the share kept); the loss rate is `1 -` that ratio. Its stopping rule's `lossRates[:-20]`
drops the last 20 entries instead of keeping them (checked in the Python mirror test). -/
@[paper_result "Algorithm 2" (verdict := corrected) (severity := nit) (scope := definition)]
alias algorithm_2_printedLossRate := printedLossRate_eq_one_sub
/-- An ego that keeps both of its two alters has loss rate `0`, but Algorithm 2 records `1`. -/
@[paper_result "Algorithm 2" (verdict := corrected) (severity := nit) (scope := definition)]
alias algorithm_2_counterexample := printedLossRate_ne_lossRateOf

/-! ### §3.3: exposure under loss, equations (1) and (2), conservativeness -/

/-- `E(p_i) = (1 - α) + p α` and `p α` fail when a lost alter is another cluster's ego, which
Algorithm 1 always treats: with `α = 1/2`, `p = 1/2` the expected shares are `1` and `1/2`, not
`3/4` and `1/4`. -/
@[paper_result "§3.3 expected peer exposure" (verdict := corrected) (severity := minor)]
alias expected_exposure_counterexample := expectedExposure_counterexample
/-- In every realization `p_i = (1 - α) · coin + α · q`, with `q` the lost alters' treated
share. -/
@[paper_result "§3.3 expected peer exposure" (verdict := corrected) (severity := minor)]
alias expected_exposure_decomposition := EgoClustering.peerShare_assign
/-- The repair: `E(p_i) = (1 - α) · coin + α · E q`. -/
@[paper_result "§3.3 expected peer exposure" (verdict := corrected) (severity := minor)]
alias expected_exposure := EgoClustering.E_peerShare
/-- The displays hold when every lost alter is treated with probability `p`. -/
@[paper_result "§3.3 expected peer exposure" (verdict := corrected) (severity := minor)]
alias expected_exposure_of_prob := EgoClustering.E_peerShare_of_prob
/-- Under that hypothesis with `p = 1/2`, the two arms' expected shares sum to one. -/
@[paper_result "§3.3 expected peer exposure" (verdict := corrected) (severity := minor)]
alias expected_exposure_symm := EgoClustering.E_peerShare_symm

/-- Equation (1), the ideal effect `Y_i(1, 1) - Y_i(1, 0)` in the treated-share model. -/
@[paper_result "Equation (1)" (verdict := asStated) (scope := definition)]
alias equation_1 := idealEffect

/-- Equation (2) is not what the design estimates when `Y_i(1, ·)` is nonlinear: for
`f x = x³`, `α = p = 1/2`, the target is `1/2` and equation (2) is `13/32`. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := minor)]
alias equation_2_counterexample := feasibleEffect_counterexample
/-- The repair: the design estimates the arm contrast `E f((1 - α) + α q) - E f(α q)`. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := minor)]
alias equation_2_target := EgoClustering.egoContrast_eq_armContrast
/-- Equation (2) is the target when `Y_i(1, ·)` is affine and the lost alters' treated share
has mean `p`. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := minor)]
alias equation_2_of_affine := armContrast_eq_feasibleEffect_of_affine

/-- For monotone `Y_i(1, ·)`, equation (1) is at least as large in absolute value as (2). -/
@[paper_result "§3.3 conservativeness" (verdict := asStated) (severity := remark)]
alias conservative_abs_le := abs_feasibleEffect_le_abs_idealEffect
/-- For strictly increasing `Y_i(1, ·)` and `α > 0`, strictly larger. -/
@[paper_result "§3.3 conservativeness" (verdict := asStated) (severity := remark)]
alias conservative_abs_lt := abs_feasibleEffect_lt_abs_idealEffect
/-- At `α = 0` (1) and (2) coincide, so "always larger" holds only weakly there. -/
@[paper_result "§3.3 conservativeness" (verdict := asStated) (severity := remark)]
alias conservative_eq_of_zero := feasibleEffect_eq_idealEffect_of_zero
/-- The comparison also holds for decreasing outcomes. -/
@[paper_result "§3.3 conservativeness" (verdict := asStated) (severity := remark)]
alias conservative_abs_le_of_antitone := abs_feasibleEffect_le_abs_idealEffect_of_antitone
/-- Sharper: the actual target lies in `[0, (1)]` for every law of the lost alters' treatments. -/
@[paper_result "§3.3 conservativeness" (verdict := asStated) (severity := remark)]
alias conservative_armContrast := armContrast_mem_Icc
/-- In the design: a treated ego's expected outcome contrast lies in `[0, (1)]`, even when lost
alters are other egos. -/
@[paper_result "§3.3 conservativeness" (verdict := asStated) (severity := remark)]
alias conservative_egoContrast := EgoClustering.egoContrast_mem_Icc

/-! ### Not formalized -/

/-- Empirical observations on the LinkedIn graph (Figures 2 to 5): loss rates, collisions, and
ego degree drift under Algorithm 2. No theorem is stated. -/
paper_not_formalized "§3.2 validity trade-offs" (scope := noClaim)

/-- A heuristic whose reattachment rule ("subject to an equalization condition") is not
specified; its "maximum number of egos" and "minimized loss rates" are informal. -/
paper_not_formalized "§4.1 stratified clustering algorithm" (scope := imprecise)

/-- Operational t-tests on LinkedIn data. -/
paper_not_formalized "§4.2 automatic validation" (scope := noClaim)

/-- Empirical comparisons (Table 1, Figure 7). -/
paper_not_formalized "§5 practical considerations" (scope := noClaim)

/-- Reported experiment results. -/
paper_not_formalized "§6 applications" (scope := noClaim)

end Paper
end SaintJacquesVarshneySimpsonXu
