/-
Index of Feit & Berman, "Test & Roll: Profit-Maximizing A/B Tests" (arXiv:1811.00457v2;
Marketing Science 2019), by the paper's numbering. Main-text equations are (1)–(18); the appendix
numbers its propositions and corollaries by section (A.1–A.5, B.1, C.1) and continues the
equation counter ((43) is the regret display, (51) the hypothesis-test step, (68)–(69) the
incumbent first-order conditions). Each numbered result with mathematical content has an alias
pointing to the Lean result that formalizes it; where the printed statement is wrong, the alias
names the counterexample and, where there is one, the repair.
`docs/notes/feit-berman-proof-check.md` gives the verdicts.

Not formalized:
* Proposition B.1 (Beta-Binomial profit); its finding is checked by exact enumeration in Python.
* Appendix D (Thompson sampling), Section 5 and Appendix E (applications).
-/
module

public import ExperimentLib.Papers.FeitBerman.RollStage
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace FeitBerman
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Test & Roll: Profit-Maximizing A/B Tests"
  authors := ["Elea McDonnell Feit", "Ron Berman"]
  arxiv := "1811.00457"
  arxivVersion := 2
  license := "arXiv-1.0"
  formalPapers := .ineligible
  source := .latex
  review := .rederivation
  linear := ["JRN-682"]
  note := "docs/notes/feit-berman-proof-check.md"
  folders := ["ExperimentLib/Papers/FeitBerman"]

/-! ### Section 1–3: hypothesis-test sizes and the symmetric test -/

/-- Eq. (2): the hypothesis-test sample size `n_HT = z² 2s²/d²`. -/
@[paper_result "Equation (2)" (verdict := asStated) (severity := nit) (scope := definition)]
alias eq_2 := nHT

/-- Footnote 2's `n_FPC` misses its power target: for `{0, 0, 1, 1}` with one unit per arm,
`z² Var(ȳ₁ − ȳ₂) ≠ d²`. The factor `(N − 2n)/(N − 1)` doesn't apply to a difference in means. -/
@[paper_result "Footnote 2, finite population correction" (verdict := falseCounterexample)
  (severity := moderate)]
alias footnote_2_size := fpc_size_counterexample
/-- Footnote 2: in the same population the difference in means has variance `2/3`; the corrected
formula gives `1/3` (`s²` with divisor `N`) or `4/9` (divisor `N − 1`). -/
@[paper_result "Footnote 2, finite population correction" (verdict := falseCounterexample)
  (severity := moderate)]
alias footnote_2_variance := fpc_counterexample
/-- Footnote 2: `n_FPC` solves `z² (2s²/n)(N − 2n)/(N − 1) = d²`. -/
@[paper_result "Footnote 2, finite population correction" (verdict := falseCounterexample)
  (severity := moderate)]
alias footnote_2_spec := nFPC_spec

/-- Section 3 prints `E|m₁ − m₂| = √2 σ/√π`; the correct value `2σ/√π` is `√2` times larger. -/
@[paper_result "Section 3, mean absolute difference" (verdict := corrected) (severity := minor)]
alias sec_3_mean_abs_diff := mean_abs_diff

/-- Eq. (8) prints `ȳ_j/s²` where the posterior mean has `n_j ȳ_j/s²`; at `σ = s = μ = 1`,
`n = (1, 3)`, `ȳ₁ = ȳ₂ = 2` the printed rule deploys the arm with the lower posterior mean. -/
@[paper_result "Equation (8)" (verdict := corrected) (severity := minor)]
alias eq_8_counterexample := printedPost_counterexample
/-- Eq. (8), repaired: with the posterior means, the rule earns at least as much as any other
(possibly randomized) rule based on the test means. -/
@[paper_result "Equation (8)" (verdict := corrected) (severity := minor)]
alias eq_8_repair := postMean_rule_optimal
/-- Eq. (8), repaired: the posterior mean is `(1/σ² + n/s²)⁻¹ (μ/σ² + n ȳ/s²)`. -/
@[paper_result "Equation (8)" (verdict := corrected) (severity := minor)]
alias eq_8_formula := postMean_eq
/-- Eq. (8): `postMean` is the conditional expectation of an arm's mean given its test mean. -/
@[paper_result "Equation (8)" (verdict := corrected) (severity := minor)]
alias eq_8_condExp := condExp_postMean

/-- Eq. (9) is not rule (8)'s expected roll-stage profit when `n₁ ≠ n₂`: a model with
`σ = s = 1`, `n₁ = 1`, `n₂ = 3`. -/
@[paper_result "Equation (9)" (verdict := corrected) (severity := moderate)]
alias eq_9_counterexample := printed_eq9_counterexample
/-- Eq. (9) is strictly below rule (8)'s expected roll-stage profit whenever `n₁ ≠ n₂`. -/
@[paper_result "Equation (9)" (verdict := corrected) (severity := moderate)]
alias eq_9_lt := printed_eq9_lt
/-- Eq. (9) is exact when `n₁ = n₂`. -/
@[paper_result "Equation (9)" (verdict := corrected) (severity := moderate)]
alias eq_9_diag := printed_eq9_diag
/-- Repair of Eq. (9): under rule (8) the expected total profit is `profitSym`, for any
`n₁, n₂ > 0`. -/
@[paper_result "Equation (9)" (verdict := corrected) (severity := moderate)]
alias eq_9_repair := expected_profit_symmetric
/-- What Eq. (9) is: the expected roll-stage profit of "pick the winner", for any `n₁, n₂ > 0`. -/
@[paper_result "Equation (9)" (verdict := corrected) (severity := moderate)]
alias eq_9_pick_winner := pickWinner_roll

/-- Eq. (10) and Proposition A.2: `n*` maximizes the symmetric profit over all `n₁, n₂ ≥ 0` with
`n₁ + n₂ ≤ N`; the proof's unproved steps (equal arms, global optimality) hold. -/
@[paper_result "Proposition A.2" (verdict := asStated) (severity := remark)]
alias prop_A2 := profitSym_le_nStar
/-- Proposition A.2: equalizing the arms never lowers profit (midpoint concavity of `info`). -/
@[paper_result "Proposition A.2" (verdict := asStated) (severity := remark)]
alias prop_A2_equal_arms := profitSym_le_avg
/-- Proposition A.2: `n*` solves the first-order condition `4n²σ² + 6ns² − Ns² = 0`. -/
@[paper_result "Proposition A.2" (verdict := asStated) (severity := remark)]
alias prop_A2_foc := nStar_foc
/-- Eq. (10): `n*` is the global maximizer of the symmetric profit. -/
@[paper_result "Equation (10)" (verdict := asStated)]
alias eq_10 := profitSym_le_nStar
/-- Eq. (10): `n* > 0` for `N > 0`. -/
@[paper_result "Equation (10)" (verdict := asStated)]
alias eq_10_pos := nStar_pos
/-- After Eq. (10): `n* ≤ √N s/(2σ)`, an upper bound of order `√N` and linear in `s`. -/
@[paper_result "Section 3, bound after Equation (10)" (verdict := asStated) (severity := remark)]
alias sec_3_nstar_le := nStar_le
/-- A separate bound: `6 n* < N`, so a profit-maximizing test uses less than a third of the
population. -/
@[paper_result "Section 3, bound after Equation (10)" (verdict := asStated) (severity := remark)]
alias sec_3_nstar_sixth := six_nStar_lt

/-! ### Regret (Section 3.2, Proposition A.4) -/

/-- Eq. (13) and Proposition A.4, part 1: `E[max(m₁, m₂)] = μ + σ/√π`. -/
@[paper_result "Proposition A.4, part 1" (verdict := asStated)]
alias prop_A4_1 := prop_A4_pi
/-- Eq. (13), per customer: `E[max(m₁, m₂)] = μ + σ/√π` (the paper multiplies by `N`). -/
@[paper_result "Equation (13)" (verdict := asStated)]
alias eq_13 := prop_A4_pi

/-- Eq. (14) and display (43): the regret formula of the symmetric design. -/
@[paper_result "Equation (14)" (verdict := asStated) (severity := remark)]
alias eq_14_formula := regret_eq
/-- Eq. (14): regret at `n*` is at most `3 s √N/√π`, for every `N > 0` (the proof covers only
`N > 4s²/σ²`). -/
@[paper_result "Equation (14)" (verdict := asStated) (severity := remark)]
alias eq_14_bound := regret_nStar_le
/-- Proposition A.4, part 2: the regret of the profit-maximizing design is `O(√N)`
(`≤ 3s√N/√π` for every `N > 0`). -/
@[paper_result "Proposition A.4, part 2" (verdict := asStated) (severity := remark)]
alias prop_A4_2 := regret_nStar_le

/-- Proposition A.4, part 3: the regret of any equal-arm design with `0 < n ≤ n̄` units per
arm exceeds
`Nσ/√π · s²/(2(n̄σ² + s²))`, linear in `N`. -/
@[paper_result "Proposition A.4, part 3" (verdict := asStated) (severity := nit)]
alias prop_A4_3 := regret_gt
/-- Proposition A.4, part 3 and Eq. (16): with `n_HT`, regret `> Nσ/√π · d²/(4z²σ² + 2d²)`. -/
@[paper_result "Proposition A.4, part 3" (verdict := asStated) (severity := nit)]
alias prop_A4_3_HT := regret_HT_gt
/-- Proposition A.4, part 3 with the finite-population correction (`N ≥ 2`). -/
@[paper_result "Proposition A.4, part 3" (verdict := asStated) (severity := nit)]
alias prop_A4_3_FPC := regret_FPC_gt
/-- Eq. (16): the hypothesis-test regret bound (printed with `z_{(1−α)/2}` and an unbalanced
parenthesis). -/
@[paper_result "Equation (16)" (verdict := asStated) (severity := nit)]
alias eq_16 := regret_HT_gt

/-- Corollary A.5 is false at `μ = 0`: the relative regret has no maximizer over `σ > 0`. -/
@[paper_result "Corollary A.5" (verdict := corrected) (severity := minor)]
alias cor_A5_counterexample := corA5_no_max
/-- Corollary A.5, repaired: for `μ > 0` some `σ₀ > 0` maximizes the relative regret. -/
@[paper_result "Corollary A.5" (verdict := corrected) (severity := minor)]
alias cor_A5_repair := corA5_exists_max
/-- Corollary A.5 at `μ = 0`: the relative regret lies in `[1 − σ√N/s, 1)`, so it tends to 1. -/
@[paper_result "Corollary A.5" (verdict := corrected) (severity := minor)]
alias cor_A5_bounds := relRegret_zero_bounds

/-- Corollary A.3 prints a joint probability as an error rate: with equal arms, the printed value is
never `P(δ = 1 | m₁ < m₂)`. -/
@[paper_result "Corollary A.3" (verdict := corrected) (severity := moderate)]
alias cor_A3_counterexample := errorRate_ne_printed
/-- Corollary A.3, repaired: for any `n₁, n₂ > 0`, rule (8)'s conditional error rates are both
`1/2 − arcsin(√(info n₁ + info n₂)/(√2 σ))/π`. -/
@[paper_result "Corollary A.3" (verdict := corrected) (severity := moderate)]
alias cor_A3_repair := errorRate_eq
/-- Corollary A.3, repaired for equal arms: the conditional error rates are twice the printed
value. -/
@[paper_result "Corollary A.3" (verdict := corrected) (severity := moderate)]
alias cor_A3_equal_arms := errorRate_equal_arms
/-- What Corollary A.3 prints: with equal arms, the joint probability `P(δ = 1, m₁ < m₂)`. -/
@[paper_result "Corollary A.3" (verdict := corrected) (severity := moderate)]
alias cor_A3_joint := joint_error_equal_arms
/-- Corollary A.3 for `n₁ ≠ n₂`: rule (8)'s error rate is strictly below twice the printed value. -/
@[paper_result "Corollary A.3" (verdict := corrected) (severity := moderate)]
alias cor_A3_lt := errorRate_lt
/-- Corollary A.3: twice the printed value is the error rate of "pick the winner", for any
`n₁, n₂ > 0`. -/
@[paper_result "Corollary A.3" (verdict := corrected) (severity := moderate)]
alias cor_A3_pick_winner := pickWinner_errorRate
/-- Eq. (12) is Corollary A.3's formula: with equal arms it is not the conditional error rate. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := moderate)]
alias eq_12_counterexample := errorRate_ne_printed
/-- Eq. (12), repaired: rule (8)'s conditional error rate for any `n₁, n₂ > 0`. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := moderate)]
alias eq_12_repair := errorRate_eq
/-- Eq. (12), repaired for equal arms: twice the printed value. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := moderate)]
alias eq_12_equal_arms := errorRate_equal_arms

/-! ### Proposition A.1 and Section 4 -/

/-- Proposition A.1 (main text, Eq. (18)): the roll-stage profit per customer under the
posterior-mean rule is `μ₁ + v φ(e/v) + e Φ(e/v)`, proved from the Gaussian model. -/
@[paper_result "Equation (18)" (verdict := asStated)]
alias eq_18 := prop_A1
/-- Proposition A.1: the appendix statement drops the baseline `μ₂`; it equals the true value
minus `μ₂`. -/
@[paper_result "Proposition A.1" (verdict := corrected) (severity := minor)]
alias prop_A1_appendix := appendix_A1_eq
/-- Proposition A.1, repaired: the expected roll-stage profit is Eq. (18). -/
@[paper_result "Proposition A.1" (verdict := corrected) (severity := minor)]
alias prop_A1_repair := prop_A1
/-- Proposition A.1: the Gaussian identity `E[max(Z, 0)] = v φ(e/v) + e Φ(e/v)`. -/
@[paper_result "Proposition A.1" (verdict := corrected) (severity := minor)]
alias prop_A1_relu := integral_max_zero_gaussianReal
/-- Proposition A.1's closed form at symmetric priors, plus Eq. (7), equals `profitSym` (an identity
between formulas; `eq_9_repair` states it about expected profit). -/
@[paper_result "Proposition A.1" (verdict := corrected) (severity := minor)]
alias prop_A1_sym := prop_A1_symmetric

/-- Proposition B.1: the printed Beta-Binomial roll profit omits the `y₂ = 0` term of the outer
sum (and needs `⌈ỹ₁⌉` as the inner lower limit); exact enumeration in Python confirms. -/
paper_not_formalized "Proposition B.1" (severity := minor)

/-- Section 4.2: the pricing model's arm means `p_j (a − m p_j)` share one `m`, so they are not
independent, as the asymmetric model assumes. -/
@[paper_result "Section 4.2, pricing tests" (verdict := falseCounterexample)
  (severity := moderate)]
alias sec_4_2_counterexample := pricing_not_indep

/-- Proposition C.1, item 1 is false for small `N`: at `c = 2`, `s = σ₁ = 1` the printed `n₁*` is
negative for `N = 4`, and the printed `n₂*` exceeds `N = 1/10`. -/
@[paper_result "Proposition C.1" (verdict := corrected) (severity := minor)]
alias prop_C1_counterexample := incumbent_item1_counterexample
/-- Proposition C.1, item 1, repaired: once `N` reaches item 3's threshold, the printed sizes are
feasible and maximize expected profit. -/
@[paper_result "Proposition C.1" (verdict := corrected) (severity := minor)]
alias prop_C1_repair := incumbent_optimal
/-- Proposition C.1 below the threshold: the maximizer has `n₁ = 0` and `n₂ = incCorner`, not the
printed `n₂*`. -/
@[paper_result "Proposition C.1" (verdict := corrected) (severity := minor)]
alias prop_C1_corner := incumbent_corner_optimal
/-- Proposition C.1: the objective `profitEq` is the expected total profit under rule (8), for
`n₁, n₂ > 0`. -/
@[paper_result "Proposition C.1" (verdict := corrected) (severity := minor)]
alias prop_C1_objective := expected_profit_eqMeans
/-- Proposition C.1, item 1: the printed `n₁*, n₂*` solve both first-order conditions (68)–(69). -/
@[paper_result "Proposition C.1" (verdict := corrected) (severity := minor)]
alias prop_C1_foc := incumbent_foc
/-- Proposition C.1, items 1–2: `n₂* − n₁* = (c² − 1)s²/(c²σ₁²)`. -/
@[paper_result "Proposition C.1" (verdict := corrected) (severity := minor)]
alias prop_C1_sub := incumbent_sub
/-- Proposition C.1, item 2: `n₂* > n₁*` for `c > 1`. -/
@[paper_result "Proposition C.1" (verdict := corrected) (severity := minor)]
alias prop_C1_lt := incumbent_lt
/-- Proposition C.1, item 3: `n₂* > 0`. -/
@[paper_result "Proposition C.1" (verdict := corrected) (severity := minor)]
alias prop_C1_n2_pos := incumbent_N₂_pos
/-- Proposition C.1, item 3: `n₁* > 0 ⟺ N > (2c⁴ − c² − 1)s²/(c²σ₁²)`. -/
@[paper_result "Proposition C.1" (verdict := corrected) (severity := minor)]
alias prop_C1_n1_pos := incumbent_N₁_pos_iff

end Paper
end FeitBerman
end ExperimentLib
