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
* Corollary A.3 / Eq. (12), the expected error rate (needs the bivariate normal orthant
  probability); its finding is checked by quadrature in Python.
* Proposition B.1 (Beta-Binomial profit); its finding is checked by exact enumeration in Python.
* Section 4.2 (pricing tests), Appendix D (Thompson sampling), Section 5 and Appendix E
  (applications).
-/
module

public import ExperimentLib.Papers.FeitBerman.Gaussian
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
  linear := ["JRN-682"]
  note := "docs/notes/feit-berman-proof-check.md"
  folders := ["ExperimentLib/Papers/FeitBerman"]

/-! ### Section 1–3: hypothesis-test sizes and the symmetric test -/

/-- Eq. (2): the hypothesis-test sample size `n_HT = z² 2s²/d²`. -/
@[paper_result "Equation (2)" (verdict := asStated) (severity := nit)]
alias eq_2 := nHT

/-- Eq. (9) is the roll-stage gain of rule (8) only when `n₁ = n₂`; for `n₁ ≠ n₂` it is strictly
smaller (it is the gain of "pick the winner"). -/
@[paper_result "Equation (9)" (verdict := corrected) (severity := moderate)]
alias eq_9_counterexample := rollGainPrinted_counterexample
/-- Eq. (9) is strictly below the true symmetric gain whenever `n₁ ≠ n₂`. -/
@[paper_result "Equation (9)" (verdict := corrected) (severity := moderate)]
alias eq_9_lt := rollGainPrinted_lt
/-- Repair of Eq. (9): it is exact on the diagonal `n₁ = n₂`. -/
@[paper_result "Equation (9)" (verdict := corrected) (severity := moderate)]
alias eq_9_diag := rollGainPrinted_diag
/-- Repair of Eq. (9): Proposition A.1 gives the symmetric total profit `profitSym` for any
`n₁, n₂ > 0`. -/
@[paper_result "Equation (9)" (verdict := corrected) (severity := moderate)]
alias eq_9_repair := prop_A1_symmetric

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
/-- After Eq. (10): `n* ≤ √N s/(2σ)`, so the test grows like `√N` and at most linearly in `s`. -/
@[paper_result "Section 3, bound after Equation (10)" (verdict := asStated) (severity := remark)]
alias sec_3_nstar_le := nStar_le
/-- Sharpening: `6 n* < N`, so a profit-maximizing test uses less than a third of the population. -/
@[paper_result "Section 3, bound after Equation (10)" (verdict := asStated) (severity := remark)]
alias sec_3_nstar_sixth := six_nStar_lt

/-! ### Regret (Section 3.2, Proposition A.4) -/

/-- Eq. (13) and Proposition A.4, part 1: `E[max(m₁, m₂)] = μ + σ/√π`. -/
@[paper_result "Proposition A.4, part 1" (verdict := asStated)]
alias prop_A4_1 := prop_A4_pi
/-- Eq. (13): perfect information earns `N(μ + σ/√π)`. -/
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

/-- Proposition A.4, part 3: the regret of any design with `n ≤ n̄` units per arm exceeds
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
@[paper_result "Corollary A.5" (verdict := falseCounterexample) (severity := minor)]
alias cor_A5_counterexample := corA5_no_max
/-- Corollary A.5 at `μ = 0`: the relative regret lies in `[1 − σ√N/s, 1)`, so it tends to 1. -/
@[paper_result "Corollary A.5" (verdict := falseCounterexample) (severity := minor)]
alias cor_A5_bounds := relRegret_zero_bounds

/-- Eq. (12) and Corollary A.3: the printed `1/4 − arctan(·)/(2π)` is the joint probability
`P(δ = 1, m₁ < m₂)`; the conditional error rate it is labelled as is twice that (the website
example's 10.0% uses the doubled value). Checked by quadrature in Python. -/
paper_not_formalized "Corollary A.3" (severity := moderate)
/-- Eq. (12) is Corollary A.3's formula; the same finding. -/
paper_not_formalized "Equation (12)" (severity := moderate)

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
/-- Proposition A.1 in the symmetric case gives the total profit `profitSym`. -/
@[paper_result "Proposition A.1" (verdict := corrected) (severity := minor)]
alias prop_A1_sym := prop_A1_symmetric

/-- Proposition B.1: the printed Beta-Binomial roll profit omits the `y₂ = 0` term of the outer
sum (and needs `⌈ỹ₁⌉` as the inner lower limit); exact enumeration in Python confirms. -/
paper_not_formalized "Proposition B.1" (severity := minor)

/-- Section 4.2: the pricing model's arm means `p_j a − p_j² m` share one `m`, so their priors are
perfectly correlated, not independent as the asymmetric model assumes. Checked by hand. -/
paper_not_formalized "Section 4.2, pricing tests" (severity := moderate)

/-- Proposition C.1, item 1: the printed `n₁*, n₂*` solve both first-order conditions (68)–(69).
Global optimality (log-concavity) and the constrained case below item 3's threshold are by hand. -/
@[paper_result "Proposition C.1" (verdict := partialProof) (severity := remark)]
alias prop_C1_foc := incumbent_foc
/-- Proposition C.1, items 1–2: `n₂* − n₁* = (c² − 1)s²/(c²σ₁²)`. -/
@[paper_result "Proposition C.1" (verdict := partialProof) (severity := remark)]
alias prop_C1_sub := incumbent_sub
/-- Proposition C.1, item 2: `n₂* > n₁*` for `c > 1`. -/
@[paper_result "Proposition C.1" (verdict := partialProof) (severity := remark)]
alias prop_C1_lt := incumbent_lt
/-- Proposition C.1, item 3: `n₂* > 0`. -/
@[paper_result "Proposition C.1" (verdict := partialProof) (severity := remark)]
alias prop_C1_n2_pos := incumbent_N₂_pos
/-- Proposition C.1, item 3: `n₁* > 0 ⟺ N > (2c⁴ − c² − 1)s²/(c²σ₁²)`. -/
@[paper_result "Proposition C.1" (verdict := partialProof) (severity := remark)]
alias prop_C1_n1_pos := incumbent_N₁_pos_iff

end Paper
end FeitBerman
end ExperimentLib
