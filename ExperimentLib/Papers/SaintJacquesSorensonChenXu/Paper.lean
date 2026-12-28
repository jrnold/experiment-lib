module

public import ExperimentLib.Papers.SaintJacquesSorensonChenXu.LiftModel
public import ExperimentLib.Papers.SaintJacquesSorensonChenXu.PerEdge
public import ExperimentLib.Papers.SaintJacquesSorensonChenXu.Relabelling
public import ExperimentLib.Meta.ResultsIndex

/-!
# Saint-Jacques, Sorenson, Chen, and Xu (2019): the results index

Index of [saintjacques2019messaging], "A Method for Measuring Network Effects of One-to-One
Communication Features in Online A/B Tests" (arXiv:1903.08766v1). The paper has two propositions;
its other formal content is the §1 example, the §3 affinity contrast, and the numbered displays
(1) to (25), of which those with mathematical content are tagged here. Labels follow
`docs/notes/saint-jacques-sorenson-chen-xu-proof-check.md`, which gives the verdicts and
severities.

## References

* [saintjacques2019messaging]
-/

@[expose] public section

namespace SaintJacquesSorensonChenXu
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "A Method for Measuring Network Effects of One-to-One Communication Features in \
    Online A/B Tests"
  authors := ["Guillaume Saint-Jacques", "James Eric Sorenson", "Nanyu Chen", "Ya Xu"]
  arxiv := "1903.08766"
  arxivVersion := 1
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/saint-jacques-sorenson-chen-xu-proof-check.md"
  folders := ["ExperimentLib/Papers/SaintJacquesSorensonChenXu"]
  source := .latex
  review := .rederivation

/-! ### §1 and §2 -/

/-- In the §1 example, with both arms nonempty, the difference in means is `0`. -/
@[paper_result "§1 stylized example" (verdict := asStated)]
alias stylized_dim_eq_zero := SaintJacquesSorensonChenXu.stylized_dim_eq_zero
/-- In the §1 example, the effect of treating everyone is `m` per user. -/
@[paper_result "§1 stylized example" (verdict := asStated)]
alias stylized_gate := SaintJacquesSorensonChenXu.stylized_gate

/-- Background claim that the ratio of means is asymptotically unbiased under SUTVA; the paper
neither proves nor uses it. -/
paper_not_formalized "Equation (5)"

/-! ### §3: edge classes -/

/-- The class total `M_ab` over ordered pairs `i ≠ j`. -/
@[paper_result "Equation (6)" (verdict := asStated) (scope := definition)]
alias classTotal := ExperimentLib.Dyadic.classTotal
/-- The class count `N_ab` over ordered pairs `i ≠ j`. -/
@[paper_result "Equation (6)" (verdict := asStated) (scope := definition)]
alias classCount := ExperimentLib.Dyadic.classCount
/-- The class count with the diagonal, as the display `∑_{i,j}` literally reads. -/
@[paper_result "Equation (6)" (verdict := asStated) (scope := definition)]
alias classCountDiag := ExperimentLib.Dyadic.classCountDiag

/-- Under a placebo at `p = 1/2` the four class expectations are equal. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq7_placebo_half := SaintJacquesSorensonChenXu.eq7_placebo_half

/-- At `p = 1/2` the TT count has expectation `n(n-1)/4` off the diagonal and `n(n+1)/4` with
it, never the printed `n^2/4`. -/
@[paper_result "Equation (8)" (verdict := corrected) (severity := minor)]
alias eq8_printed_false := SaintJacquesSorensonChenXu.eq8_printed_false
/-- At `p = 1/2` every class of ordered pairs `i ≠ j` has expected size `n(n-1)/4`. -/
@[paper_result "Equation (8)" (verdict := corrected) (severity := minor)]
alias eq8_corrected := SaintJacquesSorensonChenXu.eq8_corrected

/-- `E(N_TT)/n^2 ≠ p^2` with or without the diagonal; the factor is `n(n-1)`, not `n^2`. -/
@[paper_result "Equation (9)" (verdict := corrected) (severity := minor)]
alias eq9_printed_false := SaintJacquesSorensonChenXu.eq9_printed_false
/-- The class counts have expectations `n(n-1)` times `p^2`, `p(1-p)`, `p(1-p)`, `(1-p)^2`. -/
@[paper_result "Equation (9)" (verdict := corrected) (severity := minor)]
alias eq9_corrected := SaintJacquesSorensonChenXu.eq9_corrected

/-- `M_ab/N_ab` is undefined when a class is empty. Given that the class is nonempty, the expected
messages per edge agree across the four classes at every `p`, for `n ≥ 2`. -/
@[paper_result "Equation (10)" (verdict := asStated) (severity := remark)]
alias eq10_placebo := SaintJacquesSorensonChenXu.eq10_placebo
/-- The common value is `S/(n(n-1))`, the average over ordered pairs `i ≠ j`. -/
@[paper_result "Equation (10)" (verdict := asStated) (severity := remark)]
alias eq10_value := SaintJacquesSorensonChenXu.perEdge_eq

/-- Under a placebo the normalized class expectations agree. -/
@[paper_result "Equation (11)" (verdict := asStated)]
alias eq11_placebo := SaintJacquesSorensonChenXu.eq11_placebo

/-- If control senders are unaffected, `((1-p)/p) E M_CT = E M_CC`. -/
@[paper_result "Equation (12)" (verdict := asStated)]
alias eq12_no_response := SaintJacquesSorensonChenXu.eq12_no_response

/-- In the paper's model with no affinity (`q₁ = q₂ = q`), the §3 affinity contrast equals
`(1-p)^2 C q/(2(1-α))`, not zero. -/
@[paper_result "§3 affinity contrast" (verdict := corrected) (severity := moderate)]
alias affinity_contrast_no_affinity := SaintJacquesSorensonChenXu.affinityContrast_no_affinity
/-- With no affinity and any effect, the printed contrast is nonzero. -/
@[paper_result "§3 affinity contrast" (verdict := corrected) (severity := moderate)]
alias affinity_contrast_no_affinity_ne :=
  SaintJacquesSorensonChenXu.affinityContrast_no_affinity_ne
/-- The four-class contrast, with `+ E M_CC`, equals `(1-p)^2 C (q₁ - q₂)/(1-α)`. -/
@[paper_result "§3 affinity contrast" (verdict := corrected) (severity := moderate)]
alias affinity_contrast4_eq := SaintJacquesSorensonChenXu.affinityContrast4_eq
/-- The four-class contrast is zero exactly under no affinity. -/
@[paper_result "§3 affinity contrast" (verdict := corrected) (severity := moderate)]
alias affinity_contrast4_eq_zero_iff := SaintJacquesSorensonChenXu.affinityContrast4_eq_zero_iff

/-- If messages change only on treated-to-treated pairs, never fall there, and rise on some pair,
the normalized TT expectation exceeds the other three, which agree. -/
@[paper_result "Equation (13)" (verdict := asStated)]
alias eq13_perfect_affinity := SaintJacquesSorensonChenXu.eq13_perfect_affinity

/-! ### §3.1 and §4.1 to §4.2: identification -/

/-- The placebo equalities hold for expected, not realized, totals (the display drops the `E`):
`E M^0_ab = w_a w_b S`. -/
@[paper_result "Equation (14)" (verdict := asStated) (severity := nit)]
alias eq14_placebo := SaintJacquesSorensonChenXu.E_placebo

/-- The first equality of (15): CC totals agree with the placebo world under every assignment. -/
@[paper_result "Equation (15)" (verdict := asStated) (severity := nit) (scope := definition)]
alias eq15_cc_undisturbed := SaintJacquesSorensonChenXu.CCUndisturbed
/-- The second equality of (15) holds for normalized totals only: `E_p M_CC = (1-p)^2 S`. -/
@[paper_result "Equation (15)" (verdict := asStated) (severity := nit) (scope := definition)]
alias eq15_normalized := SaintJacquesSorensonChenXu.E_ccTotal_of_undisturbed

/-- Assumption (16), read for normalized totals: `E_p M_TT = p^2 M_TT(1)` (raw totals vary with
`p`). -/
@[paper_result "Equation (16)" (verdict := asStated) (severity := nit) (scope := definition)]
alias eq16_tt_ramp_invariant := SaintJacquesSorensonChenXu.TTRampInvariant

/-- The total effect is `E_p M_TT/p^2 - E_p M_CC/(1-p)^2`; the text's target `M^0_TT(0)` should
read `M^0_TT(1)`. -/
@[paper_result "Equation (17)" (verdict := asStated) (severity := nit)]
alias eq17_identification := SaintJacquesSorensonChenXu.eq17_identification

/-- The response rate as extra CT over extra TC messages, in expectation. -/
@[paper_result "Equation (18)" (verdict := asStated) (scope := definition)]
alias eq18_alpha := SaintJacquesSorensonChenXu.alphaDef
/-- In the lift model, the ratio (18) is `α`. -/
@[paper_result "Equation (18)" (verdict := asStated) (scope := definition)]
alias eq18_alpha_model := SaintJacquesSorensonChenXu.alpha_model

/-- With undisturbed CC edges, `α` is identified from observed class expectations. -/
@[paper_result "Equation (19)" (verdict := asStated)]
alias eq19_identification := SaintJacquesSorensonChenXu.eq19_identification

/-! ### §4.3 and the appendix: the lift model -/

/-- `q₁ (1 + α + α^2 + ⋯) = q₁/(1-α)` for `|α| < 1`. -/
@[paper_result "Equation (20)" (verdict := asStated)]
alias eq20_geometric := SaintJacquesSorensonChenXu.eq20_geometric
/-- In the model, full rollout over no rollout is a lift of `q₁/(1-α)`. -/
@[paper_result "Equation (20)" (verdict := asStated)]
alias eq20_full_rollout := SaintJacquesSorensonChenXu.fullRolloutLift

/-- Equation (21) fails at `p = 1/2`, `α = 0`, `q₁ = 1`: the model's `M_TT` is `1/2`, the printed
right side `1/12` (missing `1 +`, and `1-p^2` for `(1-p)^2`). -/
@[paper_result "Equation (21)" (verdict := corrected) (severity := moderate)]
alias eq21_printed_counterexample := SaintJacquesSorensonChenXu.eq21_printed_counterexample
/-- `M_TT = (1 + q₁/(1-α)) (p^2/(1-p)^2) M_CC`. -/
@[paper_result "Equation (21)" (verdict := corrected) (severity := moderate)]
alias eq21_corrected := SaintJacquesSorensonChenXu.eq21_corrected
/-- The model's class totals are the Bernoulli expectations of a dyadic outcome with the class
lifts. -/
@[paper_result "Equation (21)" (verdict := corrected) (severity := moderate)]
alias lift_model_E := SaintJacquesSorensonChenXu.liftModel_E

/-- The percentage lift `(A/n_A)/(B/n_B) - 1`. -/
@[paper_result "Equation (22)" (verdict := asStated) (scope := definition)]
alias eq22_pct_lift := SaintJacquesSorensonChenXu.pctLift
/-- The send lift in the model. -/
@[paper_result "Equation (22)" (verdict := asStated) (scope := definition)]
alias eq22_lift_send := SaintJacquesSorensonChenXu.liftSend
/-- With `n_T = pn` and `n_C = (1-p)n`, the population size cancels. -/
@[paper_result "Equation (22)" (verdict := asStated) (scope := definition)]
alias eq22_pct_lift_scale := SaintJacquesSorensonChenXu.pctLift_scale

/-- The receive lift in the model (the second `MR_T` of the display reads `MR_C`). -/
@[paper_result "Equation (23)" (verdict := asStated) (scope := definition)]
alias eq23_lift_recv := SaintJacquesSorensonChenXu.liftRecv

/-- With `q₁ = (1+u) q₂` (the proof's `u`), the sum of lifts is
`(q₁/(1-α)) (1+2pu)/(1+u) + O(q₂^2)`. -/
@[paper_result "Proposition 1" (verdict := corrected) (severity := minor)]
alias prop1 := SaintJacquesSorensonChenXu.prop1_isBigO
/-- With the printed `u = q₂/q₁ - 1`, at `p = 1/4`, `α = 0`, `q₁ = 2 q₂`, the approximation
`3 q₂` misses the sum of lifts `(3/2) q₂ + O(q₂^2)`. -/
@[paper_result "Proposition 1" (verdict := corrected) (severity := minor)]
alias prop1_printed_u_counterexample := SaintJacquesSorensonChenXu.prop1_printed_u_counterexample
/-- In the two cases the proposition recommends, `p = 1/2` or no affinity, the sum of lifts is
`q₁/(1-α) + O(q₂^2)`. -/
@[paper_result "Proposition 1" (verdict := corrected) (severity := minor)]
alias prop1_total_lift := SaintJacquesSorensonChenXu.prop1_total_lift
/-- Exact send lift `q₂ (1 + pu(1+α))/(1 - α^2 + p q₂ α)`. -/
@[paper_result "Proposition 1" (verdict := corrected) (severity := minor)]
alias prop1_lift_send_closed := SaintJacquesSorensonChenXu.liftSend_closed
/-- Exact receive lift `q₂ (α + pu(1+α))/(1 - α^2 + p q₂)`; the appendix prints the denominator
`1 - α^2 + p q₂ α`. -/
@[paper_result "Proposition 1" (verdict := corrected) (severity := minor)]
alias prop1_lift_recv_closed := SaintJacquesSorensonChenXu.liftRecv_closed

/-- At `p = 1/2` the factor `(1+2pu)/(1+u)` is `1`. -/
@[paper_result "Remark after Proposition 1" (verdict := asStated) (severity := remark)]
alias remark_prop1_half := SaintJacquesSorensonChenXu.remark_prop1_half
/-- Under-estimation for `p` below one half with positive affinity, and the reverse above. -/
@[paper_result "Remark after Proposition 1" (verdict := asStated) (severity := remark)]
alias remark_prop1_under := SaintJacquesSorensonChenXu.remark_prop1_under
/-- Over-estimation for `p` below one half with negative affinity, and the reverse above. The paper
says "otherwise", which includes no affinity, where the factor is exactly `1`. -/
@[paper_result "Remark after Proposition 1" (verdict := asStated) (severity := remark)]
alias remark_prop1_over := SaintJacquesSorensonChenXu.remark_prop1_over

/-- The ratio of lifts tends to `(α + pu(1+α))/(1 + pu(1+α))`, not the printed
`(α + puα)/(1 + puα)`. -/
@[paper_result "Proposition 2" (verdict := corrected) (severity := moderate)]
alias prop2 := SaintJacquesSorensonChenXu.prop2_tendsto
/-- At `p = 1/2`, `α = 0`, `u = 1` the limit is `1/3`, not the printed `0`. -/
@[paper_result "Proposition 2" (verdict := corrected) (severity := moderate)]
alias prop2_printed_counterexample := SaintJacquesSorensonChenXu.prop2_printed_counterexample
/-- With no affinity the ratio tends to `α`, the use the paper makes of it. -/
@[paper_result "Proposition 2" (verdict := corrected) (severity := moderate)]
alias prop2_tendsto_alpha := SaintJacquesSorensonChenXu.prop2_tendsto_alpha

/-! ### §5: recipient-side relabelling -/

/-- No level claim is stated or proved in §5. If treated members message everyone and controls no
one, no message depends on its recipient's arm, yet at `p = 1/2` the one-sided recipient-side test
on mean messages received rejects with probability `1 - 2/2^n` at any level from `1/(2^n - 2)` up.
-/
@[paper_result "§5 network-consistent permutation tests" (verdict := notFormalized)
  (severity := remark)]
alias sec5_rejection_prob := SaintJacquesSorensonChenXu.sec5_rejection_prob
/-- In that example, with `n ≥ 3`, the test's rejection probability exceeds the level
`1/(2^n - 2)`. -/
@[paper_result "§5 network-consistent permutation tests" (verdict := notFormalized)
  (severity := remark)]
alias sec5_level_fails := SaintJacquesSorensonChenXu.sec5_level_fails

/-! ### Not formalized -/

/-- Empirical results from 43 iterations of 21 LinkedIn experiments. -/
paper_not_formalized "§7 empirical results" (scope := noClaim)

end Paper
end SaintJacquesSorensonChenXu
