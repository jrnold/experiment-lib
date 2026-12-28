/-
Index of Nickerson, "Scalable Protocols Offer Efficient Design for Field Experiments" (Political
Analysis 13(3):233-252, 2005), by equation and proposition.
`docs/notes/nickerson-2005-proof-check.md` gives the verdicts.

Settings: complete randomization of a fixed population for equations (2) and (4), and a subject
drawn from a population for the placebo comparison (`Identification.lean`); independent samples
with a common variance for equation (5), and algebra on the variance formulas for everything else
(`Variance.lean`).

Not formalized: the group-mean model of equations (1) and (3), and the reported numbers (Table 1,
Figures 1 to 3, and the power figures of Section 7), which `tests/test_exact_nickerson_2005.py`
recomputes in part.
-/
module

public import ExperimentLib.Papers.Nickerson2005.Variance
public import ExperimentLib.Papers.Nickerson2005.Identification
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace Nickerson2005
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Scalable Protocols Offer Efficient Design for Field Experiments"
  authors := ["David W. Nickerson"]
  arxiv := ""
  arxivVersion := 0
  venue := some "Political Analysis 13(3):233-252 (2005)"
  doi := some "10.1093/pan/mpi015"
  license := "Oxford University Press for the Society for Political Methodology, \
    all rights reserved (no open licence)"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/nickerson-2005-proof-check.md"
  folders := ["ExperimentLib/Papers/Nickerson2005"]
  source := .pdfText

/-! ### Section 2: the estimators -/

/-- Equations (1) and (3) write the average outcome of a group as a baseline plus an effect. The
Lean uses fixed potential outcomes for each subject instead. -/
paper_not_formalized "Equations (1) and (3)" (scope := definition)

/-- Equation (2): under complete randomization, the intent-to-treat (ITT) difference is unbiased
for the average effect of assignment. -/
@[paper_result "Equation (2)" (verdict := asStated)]
alias eq_2 := E_itt

/-- Equation (4) is called unbiased for the effect on the treated, and it is not: with two of
three subjects assigned to treatment, its mean is `1/3` when the effect is `0`. -/
@[paper_result "Equation (4)" (verdict := corrected) (severity := minor)]
alias eq_4_counterexample := ratioEst_biased

/-- Equation (4), repaired: with the population application rate in the denominator, in place of
the rate observed in the treatment group, the estimator is unbiased. -/
@[paper_result "Equation (4)" (verdict := corrected) (severity := minor)]
alias eq_4_repaired := E_itt_div_appRate

/-- Footnote 7: the treated share of the treatment group is unbiased for the application rate. -/
@[paper_result "Footnote 7" (verdict := asStated)]
alias fn_7 := E_treated_rate

/-- Equation (5): the variance is `σ² / (A² N T (1 - T))` when the application rate `A` is known.
The paper's estimator divides by an estimated rate, which the formula ignores. -/
@[paper_result "Equation (5)" (verdict := conditional) (severity := minor)]
alias eq_5 := variance_diffMeans_div

/-- Section 2, first conclusion from equation (5): the variance increases as `N` decreases. -/
@[paper_result "Equation (5), conclusions" (verdict := asStated)]
alias eq_5_subjects := varTOT_lt_of_subjects_lt

/-- Section 2, second conclusion: the variance increases as the application rate decreases. -/
@[paper_result "Equation (5), conclusions" (verdict := asStated)]
alias eq_5_rate := varTOT_lt_of_rate_lt

/-- Section 2, third conclusion: the variance increases as the treatment share moves away from
one half. -/
@[paper_result "Equation (5), conclusions" (verdict := asStated)]
alias eq_5_share := varTOT_lt_of_share

/-- Footnote 11: adding subjects to the treatment group always lowers the variance. -/
@[paper_result "Footnote 11" (verdict := asStated)]
alias fn_11_treatment := varTOT_add_treated_lt

/-- Footnote 11: adding subjects to the control group always lowers the variance. -/
@[paper_result "Footnote 11" (verdict := asStated)]
alias fn_11_control := varTOT_add_control_lt

/-- Proposition 1 holds as an equivalence when "decline by more than `√(N/(N+n))`" means that the
rate is *multiplied* by less than that factor, as the proof has it. -/
@[paper_result "Proposition 1" (verdict := asStated) (severity := minor)]
alias prop_1 := varTOT_add_subjects_lt_iff

/-- Proposition 1 read literally, as a drop *of* that proportion, is false: doubling 100 subjects
while the rate halves raises the variance. -/
@[paper_result "Proposition 1" (verdict := asStated) (severity := minor)]
alias prop_1_literal := prop1_literal_counterexample

/-- Proposition 2 holds as an equivalence, with the same reading of "declines by" as
Proposition 1. -/
@[paper_result "Proposition 2" (verdict := asStated) (severity := minor)]
alias prop_2 := varTOT_shift_subjects_lt_iff

/-! ### Sections 3 to 5: the standard, rolling, and matched protocols -/

/-- Equation (6): the standard protocol, equation (5) with application rate `P A`. -/
@[paper_result "Equation (6)" (verdict := asStated) (scope := definition)]
alias eq_6 := varS

/-- Equation (7): the rolling protocol, equation (5) with treatment share `P T`. -/
@[paper_result "Equation (7)" (verdict := asStated) (scope := definition)]
alias eq_7 := varR

/-- Equation (8): the matched protocol, equation (5) with `P N` subjects. -/
@[paper_result "Equation (8)" (verdict := asStated) (scope := definition)]
alias eq_8 := varM

/-- Remark after equation (6): the standard protocol's variance rises as `P` falls. -/
@[paper_result "Equations (6) and (8), remarks" (verdict := asStated)]
alias eq_6_remark := varS_lt_of_lt

/-- Remark after equation (8): the matched protocol's variance rises as `P` falls. -/
@[paper_result "Equations (6) and (8), remarks" (verdict := asStated)]
alias eq_8_remark := varM_lt_of_lt

/-- Remark after equation (7): the rolling protocol's variance is said to rise as `P` falls. It
does not when more than half the subjects are assigned to treatment: stopping at `P = 1/(2T)`
gives a smaller variance than finishing. -/
@[paper_result "Equation (7), remark" (verdict := corrected) (severity := moderate)]
alias eq_7_remark_counterexample := varR_lt_full_of_half_lt

/-- Remark after equation (7), repaired: the variance rises as `P` falls while the share actually
treated is at most one half. -/
@[paper_result "Equation (7), remark" (verdict := corrected) (severity := moderate)]
alias eq_7_remark_repaired := varR_lt_of_lt

/-- Proposition 3: for `0 < P < 1` the rolling protocol has less variance than the standard one.
The printed proof checks only the limits `T → 0` and `T → 1`; the Lean compares directly. -/
@[paper_result "Proposition 3" (verdict := asStated) (severity := nit)]
alias prop_3 := varR_lt_varS

/-- Proposition 4: for `0 < P < 1` the matched protocol has less variance than the standard one. -/
@[paper_result "Proposition 4" (verdict := asStated)]
alias prop_4_standard := varM_lt_varS

/-- Proposition 4: for `0 < P < 1` the matched protocol has more variance than the rolling one. -/
@[paper_result "Proposition 4" (verdict := asStated)]
alias prop_4_rolling := varR_lt_varM

/-! ### Section 6: the placebo-controlled protocol -/

/-- Section 6: if the same subjects complete either regime and the placebo has no effect, the
placebo comparison is the effect on the treated. -/
@[paper_result "Section 6, unbiasedness" (verdict := asStated)]
alias sec_6_unbiased := placeboContrast_eq_tot

/-- Section 6, without the assumptions: the bias is the difference in untreated outcomes between
the two groups of completers, minus the placebo's own effect. -/
@[paper_result "Section 6, unbiasedness" (verdict := asStated)]
alias sec_6_bias := placeboContrast_eq

/-- Section 6: when nothing has an effect, the contrast is the difference between the two groups
of completers, so equal completion rates alone are not enough. -/
@[paper_result "Section 6, unbiasedness" (verdict := asStated)]
alias sec_6_composition := placeboContrast_composition

/-- Equation (9): the placebo-controlled protocol, equation (5) with application rate 1 and
`P N_c` subjects. -/
@[paper_result "Equation (9)" (verdict := asStated) (scope := definition)]
alias eq_9 := varC

/-- Proposition 5: at an equal number of contacts, a low enough application rate makes the
placebo-controlled protocol better than the other three, at every `0 < P ≤ 1`. -/
@[paper_result "Proposition 5" (verdict := asStated) (severity := nit)]
alias prop_5 := exists_threshold_varC_lt

/-- Proposition 5, as proved in the appendix: `A < T` is low enough when `P = 1`. -/
@[paper_result "Proposition 5" (verdict := asStated) (severity := nit)]
alias prop_5_appendix := varC_lt_of_rate_lt_share

/-- Proposition 5: the appendix's condition `A < T` is not enough against the rolling protocol
when `P < 1`, a restriction the proof leaves unsaid. -/
@[paper_result "Proposition 5" (verdict := asStated) (severity := nit)]
alias prop_5_shortfall := rate_lt_share_not_enough

/-- Proposition 5: if "treated" left out placebo contacts, the placebo-controlled protocol would
beat the standard one at every application rate below 1. -/
@[paper_result "Proposition 5" (verdict := asStated) (severity := nit)]
alias prop_5_other_reading := varC_lt_varTOT_of_equal_treatment

/-- Section 6, on Figure 2: at equal contacts and `P = 1` the two designs have equal variance
exactly when the treatment share equals the application rate. -/
@[paper_result "Section 6, equal power" (verdict := asStated)]
alias sec_6_equal_power := varC_eq_varTOT_iff

/-- Proposition 6(1), with its converse: better than the standard protocol exactly when
`T > P A`. -/
@[paper_result "Proposition 6" (verdict := asStated)]
alias prop_6_standard := varC_lt_varS_iff

/-- Proposition 6(2), with its converse: better than the matched protocol exactly when `T > A`. -/
@[paper_result "Proposition 6" (verdict := asStated)]
alias prop_6_matched := varC_lt_varM_iff

/-- Proposition 6(3), with its converse: better than the rolling protocol exactly when
`A (1 - P T) < T (1 - T)`. -/
@[paper_result "Proposition 6" (verdict := asStated)]
alias prop_6_rolling := varC_lt_varR_iff

/-! ### Not formalized -/

/-- Table 1, Figures 1 to 3, and Section 7 report data and computed power. The mirror test
recomputes Section 7's four power figures; with an outcome variance of `1/4`, which the paper does
not state, each comes within a point of the printed value. -/
paper_not_formalized "Table 1, Figures 1 to 3, and Section 7" (scope := numerical)

end Paper
end Nickerson2005
end ExperimentLib
