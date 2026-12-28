/-
Index of Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price Pacing
Equilibrium" (arXiv:2402.02303v6), by the paper's numbering.
`docs/notes/liao-kroer-bootstrap-proof-check.md` gives the verdicts.
-/
module

public import ExperimentLib.Economics.Market.ObservedFisher
public import ExperimentLib.Meta.ResultsIndex
public import ExperimentLib.Papers.LiaoKroerBootstrap.EpiConvergence
public import ExperimentLib.Papers.LiaoKroerBootstrap.ExchangeableBootstrap
public import ExperimentLib.Papers.LiaoKroerBootstrap.FeasibleSteps
public import ExperimentLib.Papers.LiaoKroerBootstrap.HessianTheorem
public import ExperimentLib.Papers.LiaoKroerBootstrap.LagrangianWitness
public import ExperimentLib.Papers.LiaoKroerBootstrap.LimitExamples
public import ExperimentLib.Papers.LiaoKroerBootstrap.LocalClaims
public import ExperimentLib.Papers.LiaoKroerBootstrap.NumericalBootstrap
public import ExperimentLib.Papers.LiaoKroerBootstrap.OneBuyerBootstrap
public import ExperimentLib.Papers.LiaoKroerBootstrap.SpikeWeights
public import ExperimentLib.Papers.LiaoKroerBootstrap.Unpaced

@[expose] public section

namespace ExperimentLib
namespace LiaoKroerBootstrap
namespace Paper

open ExperimentLib.ResultsIndex ExperimentLib.Economics ExperimentLib.Optimization
open ExperimentLib.Statistics.Resampling

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Bootstrapping Fisher Market Equilibrium and First-Price Pacing Equilibrium"
  authors := ["Luofeng Liao", "Christian Kroer"]
  arxiv := "2402.02303"
  arxivVersion := 6
  license := "CC BY 4.0"
  formalPapers := .eligible
  linear := []
  note := "docs/notes/liao-kroer-bootstrap-proof-check.md"
  folders := ["ExperimentLib/Papers/LiaoKroerBootstrap"]
  source := .latex
  review := .rederivation

/-! ### Setting -/

/-- Definition 1 (limit LFM), by demands: feasible shares, free unsold items, and bundles that
maximize value over all nonnegative bounded bundles within budget. -/
@[paper_result "Definition 1" (verdict := asStated) (scope := definition)]
alias def_1 := Continuum.IsEquilibrium

/-- For positive budgets this is the form by multipliers used below, with prices `max_k β_k v_k`. -/
@[paper_result "Definition 1" (verdict := asStated) (scope := definition)]
alias def_1_iff := isEquilibrium_iff_isLimitLFM

/-- A limit LFM exists when every buyer has a positive mean value. -/
@[paper_result "Definition 1" (verdict := asStated) (scope := definition)]
alias def_1_exists := exists_isLimitLFM

/-- Definition 2 (finite LFM): demands without a cap, at supply `σ` per item. -/
@[paper_result "Definition 2" (verdict := asStated) (scope := definition)]
alias def_2 := IsObservedLFM

/-- It is the first-order form of Definition 1 (`IsLimitLFM`) for the empirical supply. -/
@[paper_result "Definition 2" (verdict := asStated) (scope := definition)]
alias def_2_iff := isObservedLFM_iff_isLimitLFM

/-- Definition 3 (limit FPPE). -/
@[paper_result "Definition 3" (verdict := asStated) (scope := definition)]
alias def_3 := IsLimitFPPE

/-- A limit FPPE exists. -/
@[paper_result "Definition 3" (verdict := asStated) (scope := definition)]
alias def_3_exists := exists_isLimitFPPE

/-- Its multipliers are unique, which the definition asserts. -/
@[paper_result "Definition 3" (verdict := asStated) (scope := definition)]
alias def_3_unique := IsLimitFPPE.beta_unique

/-- Definition 4 (finite FPPE), at supply `σ` per item. -/
@[paper_result "Definition 4" (verdict := asStated) (scope := definition)]
alias def_4 := IsObservedFPPE

/-- It is Definition 3 for the empirical supply. -/
@[paper_result "Definition 4" (verdict := asStated) (scope := definition)]
alias def_4_iff := isObservedFPPE_iff_isLimitFPPE

/-- Definition 6 (finite observed LFM) as printed, with the cap `x ≤ 1` in the demand set. -/
@[paper_result "Definition 6" (verdict := corrected) (severity := minor) (scope := definition)]
alias def_6_printed := IsCappedLFM

/-- With the cap the equilibrium is not the one of Definition 2: in one market of two buyers and two
items there are two capped equilibria, with different utilities, and the second does not solve
Equation (4). -/
@[paper_result "Definition 6" (verdict := corrected) (severity := minor) (scope := definition)]
alias def_6_counterexample := cappedLFM_counterexample

/-- Definition 6 without the cap, which is Definition 2. -/
@[paper_result "Definition 6" (verdict := corrected) (severity := minor) (scope := definition)]
alias def_6 := IsObservedLFM

/-- Definition 7 (finite observed FPPE). -/
@[paper_result "Definition 7" (verdict := asStated) (scope := definition)]
alias def_7 := IsObservedFPPE

/-- Assumption 1 (strict complementary slackness): `βᵢ* = 1` implies leftover budget. -/
@[paper_result "Assumption 1" (verdict := asStated) (scope := definition)]
alias assumption_1 := StrictSlackness

/-- Assumption 2 (smoothness): the dual objective is twice continuously differentiable near `β*`. -/
@[paper_result "Assumption 2" (verdict := asStated) (scope := definition)]
alias assumption_2 := SmoothDual

/-- At positive multipliers it only concerns the mean highest bid. -/
@[paper_result "Assumption 2" (verdict := asStated) (scope := definition)]
alias assumption_2_iff := smoothDual_iff

/-- Equation (4): the multipliers of an LFM minimize the dual objective over the positive orthant.
The supply is any finite measure, so this covers the population and the sample. -/
@[paper_result "Equation (4)" (verdict := asStated) (scope := cited)]
alias eq_4 := IsLimitLFM.dualObjective_le

/-- Equation (4), uniqueness. -/
@[paper_result "Equation (4)" (verdict := asStated) (scope := cited)]
alias eq_4_unique := IsLimitLFM.eq_of_dualObjective_le

/-- Equation (6): the multipliers of an FPPE minimize the dual objective over `(0, 1]ⁿ`, with a
quadratic lower bound on the excess. -/
@[paper_result "Equation (6)" (verdict := asStated) (scope := cited)]
alias eq_6 := IsLimitFPPE.dualObjective_sub_ge

/-- Equation (6), uniqueness. -/
@[paper_result "Equation (6)" (verdict := asStated) (scope := cited)]
alias eq_6_unique := IsLimitFPPE.eq_of_dualObjective_le

/-- Equation (5): `√t (β^γ - β*)` has a centered normal limit, for sampled multipliers that are
measurable. `eq_5_variance` puts its covariance in the printed form. -/
@[paper_result "Equation (5)" (verdict := asStated) (scope := cited)]
alias eq_5 := IsLimitLFM.tendstoInDistribution_multipliers

/-- The covariance matrix in the form `𝓗⁻¹ Ω 𝓗⁻¹`. -/
@[paper_result "Equation (5)" (verdict := asStated) (scope := cited)]
alias eq_5_variance := multiplierVar_univ

/-- Equation (5) applies to one buyer with value `2 u`, and the limit is not degenerate. -/
@[paper_witness "Equation (5)"]
alias witness_eq_5 := oneBuyer_limit_witness

/-- Equation (8): under strict complementary slackness `√t (β^γ - β*)` is asymptotically normal. -/
@[paper_result "Equation (8)" (verdict := asStated) (scope := cited)]
alias eq_8 := IsLimitFPPE.tendstoInDistribution_pacing

/-- Its covariance is `(P 𝓗 P)⁺ Ω (P 𝓗 P)⁺`, with `(P 𝓗 P)⁺` written as `projInv`. -/
@[paper_result "Equation (8)" (verdict := asStated) (scope := cited)]
alias eq_8_variance := multiplierVar_eq

/-- Equation (8) applies to a market of two buyers, and the limit is not degenerate. -/
@[paper_witness "Equation (8)"]
alias witness_eq_8 := stepMarket_limit_witness

/-- Section 2.3: under Assumption 2 the Hessian at `β*` is positive definite. -/
@[paper_result "Section 2.3 (Hessian positive definite)" (verdict := asStated)]
alias sec_2_3 := posDef_hessian

/-! ### Bootstrap weights -/

/-- Definition 5, conditions (1), (2), and (4), for the laws of the weight vectors. -/
@[paper_result "Definition 5" (verdict := corrected) (severity := minor) (scope := definition)]
alias def_5 := IsExchangeableWeights

/-- Definition 5, condition (3), corrected: the moment of order above two is bounded uniformly in
the sample size. The printed condition only asks that it be finite. -/
@[paper_result "Definition 5" (verdict := corrected) (severity := minor) (scope := definition)]
alias def_5_moment := HasUniformWeightMoment

/-- The reading matters: these weights meet the other conditions and have finite moments of every
order for each sample size. -/
@[paper_result "Definition 5" (verdict := corrected) (severity := minor) (scope := definition)]
alias def_5_spike := isExchangeableWeights_spike

/-- But no moment of order above two is bounded over the sample size. -/
@[paper_result "Definition 5" (verdict := corrected) (severity := minor) (scope := definition)]
alias def_5_spike_moment := not_hasUniformWeightMoment_spike

/-- Example 2: multinomial weights, with `c² = 1` and bounded third moments. -/
@[paper_result "Example 2" (verdict := asStated)]
alias example_2 := isExchangeableWeights_multinomial

/-- Example 3: sampling without replacement, with `c² = α / (1 - α)`. -/
@[paper_result "Example 3" (verdict := asStated)]
alias example_3 := isExchangeableWeights_subsample

/-- Example 4: normalized independent weights, with `c² = Var w / (E w)²`. The weights must be
nonnegative and not constant, which Definition 5 implies. If all `t` draws are zero the weights are
set to one, since `w / w̄` is then undefined. -/
@[paper_result "Example 4" (verdict := asStated) (severity := remark)]
alias example_4 := isExchangeableWeights_independent

/-- The multinomial weights satisfy Definition 5. -/
@[paper_witness "Definition 5" "Example 2"]
alias witness_def_5 := isExchangeableWeights_multinomial

/-- Example 3 with a third of the items left out. -/
@[paper_witness "Example 3"]
alias witness_example_3 := subsample_weights_witness

/-- Example 4 for uniform draws, with `c² = 1/3`. -/
@[paper_witness "Example 4"]
alias witness_example_4 := uniform_weights_witness

/-! ### The limit program -/

/-- Equation (10): the program has a solution `h(ξ)`. -/
@[paper_result "Equation (10)" (verdict := asStated)]
alias eq_10 := isConeArgmin_coneArgmin

/-- The solution is unique. -/
@[paper_result "Equation (10)" (verdict := asStated)]
alias eq_10_unique := IsConeArgmin.unique

/-- The objective is half the squared distance to `-𝓗⁻¹ ξ` in the norm of `𝓗`, up to a constant. -/
@[paper_result "Equation (10)" (verdict := asStated)]
alias eq_10_norm := coneQuad_eq_norm

/-- `h` is continuous. -/
@[paper_result "Equation (10)" (verdict := asStated)]
alias eq_10_continuous := continuous_coneArgmin

/-- `h` is positively homogeneous of degree one. -/
@[paper_result "Equation (10)" (verdict := asStated)]
alias eq_10_homogeneous := coneArgmin_smul

/-- Without sign constraints `h(ξ) = -(P 𝓗 P)⁺ ξ`. -/
@[paper_result "Equation (10)" (verdict := asStated)]
alias eq_10_linear := coneArgmin_empty_right

/-- Section 4.1: buyers who win nothing have `gᵢ = 0` in the limit law; this inclusion holds. -/
@[paper_result "Section 4.1 (support of the limit)" (verdict := corrected) (severity := nit)]
alias sec_4_1_support := IsLimitFPPE.support_subset

/-- The support can be smaller than printed: here both buyers win items, and the covariance is
singular. -/
@[paper_result "Section 4.1 (support of the limit)" (verdict := corrected) (severity := nit)]
alias sec_4_1_support_counterexample := support_counterexample

/-- Example 1, for each value of `G`. -/
@[paper_result "Example 1" (verdict := asStated)]
alias example_1 := coneArgmin_eq_one

/-- Example 5, for each value of `G`. -/
@[paper_result "Example 5" (verdict := asStated)]
alias example_5 := coneArgmin_eq_none

/-- Example 6, for each value of `G`. The formulas are right; two factors in the derivation are not.
-/
@[paper_result "Example 6" (verdict := asStated) (severity := nit)]
alias example_6 := coneArgmin_eq_two

/-- Equation (24), first form: some candidate program is feasible with the smallest value, and each
such candidate gives `h(G)`. -/
@[paper_result "Equation (24)" (verdict := conditional) (severity := remark)]
alias eq_24 := coneArgmin_eq_candidate

/-- The two expressions for `Q_j`. -/
@[paper_result "Equation (24)" (verdict := conditional) (severity := remark)]
alias eq_24_value := candidateValue_eq

/-- Equation (24), second form: the sum is `h(G)` almost surely when the law of `G` gives
probability zero to hyperplanes, which the paper does not state. -/
@[paper_result "Equation (24)" (verdict := conditional) (severity := remark)]
alias eq_24_sum := ae_sum_candidates_eq

/-- When two candidates tie, the sum counts the solution twice. -/
@[paper_result "Equation (24)" (verdict := conditional) (severity := remark)]
alias eq_24_tie := sum_candidates_tie

/-! ### The numerical Hessian -/

/-- Theorem 9: the printed rate `η⁴ + 1/(t η²)` for the mean squared error of `Ȟ` is true as an
upper bound, but not as the exact order: at the step `t^(-1/4)` the error is of smaller order.
Separate lemmas show that the market has atomless supply, mean values one, budgets that sum to one,
both buyers paced, and a smooth objective. -/
@[paper_result "Theorem 9" (verdict := corrected) (severity := moderate)]
alias thm_9_counterexample := stepMarket_printed_rate_fails

/-- In that market the exact order is `η⁴ + 1/(t η)`. -/
@[paper_result "Theorem 9" (verdict := corrected) (severity := moderate)]
alias thm_9_exact := stepMarket_mse_bounds

/-- Theorem 9 corrected: the mean squared error is at most of order `η⁴ + 1/(t η)` in every market.
-/
@[paper_result "Theorem 9" (verdict := corrected) (severity := moderate)]
alias thm_9 := oracle_hessian_mse

/-- Theorem 9, first display, in the pacing market: `Ĥ - Ȟ = o_P(1/(√t η))`. -/
@[paper_result "Theorem 9" (verdict := corrected) (severity := moderate)]
alias thm_9_feasible := feasible_sub_oracle_pacing

/-- Theorem 9, first display, in the Fisher market. -/
@[paper_result "Theorem 9" (verdict := corrected) (severity := moderate)]
alias thm_9_feasible_fisher := feasible_sub_oracle_fisher

/-- Theorem 5: the printed rate `η² + 1/(√t η)` for `Ĥ - 𝓗` is true as an upper bound, but not as
the exact order. At the step `t^(-1/4)` the error is of smaller order in probability, for the
equilibrium multipliers of the samples of a market with atomless supply and normalized values and
budgets. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := moderate)]
alias thm_5_counterexample := stepMarket_feasible_printed_rate_fails

/-- The same holds in every smooth pacing market when `t η³ → ∞` and `√t η³ → 0`. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := moderate)]
alias thm_5_printed_rate := feasible_printed_rate_pacing

/-- And in every smooth Fisher market. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := moderate)]
alias thm_5_printed_rate_fisher := feasible_printed_rate_fisher

/-- Theorem 5 corrected, in the pacing market: `Ĥ - 𝓗 = O_P(η² + 1/√(t η))` when `t η³ → ∞`. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := moderate)]
alias thm_5 := feasible_hessian_rate_pacing

/-- Theorem 5 corrected, in the Fisher market. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := moderate)]
alias thm_5_fisher := feasible_hessian_rate_fisher

/-- Section 4.4: the step `t^(-1/6)` is not optimal for `Ĥ`. In the example the error of `Ĥ` is of
exact order `t^(-1/3)` in probability at `t^(-1/6)`, and of smaller order at `t^(-1/5)`. The printed
order is true as an upper bound at `t^(-1/6)`. -/
@[paper_result "Section 4.4 (optimal differencing step)" (verdict := corrected)
  (severity := moderate)]
alias sec_4_4_counterexample := stepMarket_feasible_step

/-- For the oracle estimate `Ȟ` the mean squared error at `t^(-1/5)` is of smaller order than at
`t^(-1/6)`. -/
@[paper_result "Section 4.4 (optimal differencing step)" (verdict := corrected)
  (severity := moderate)]
alias sec_4_4_oracle := stepMarket_ratio_tendsto_zero

/-- In the example no step has a mean squared error for `Ȟ` below order `t^(-4/5)`, the order at
`t^(-1/5)`. -/
@[paper_result "Section 4.4 (optimal differencing step)" (verdict := corrected)
  (severity := moderate)]
alias sec_4_4 := stepMarket_mse_lower_bound

/-- The step `t^(-1/5)` attains that order in the example. -/
@[paper_result "Section 4.4 (optimal differencing step)" (verdict := corrected)
  (severity := moderate)]
alias sec_4_4_attained := stepMarket_mse_optimal_step

/-- The counterexamples for `Ĥ` apply to equilibria of the sampled step markets. -/
@[paper_witness "Theorem 5" "Section 4.4 (optimal differencing step)"]
alias witness_feasible_step := stepMarket_feasible_witness

/-- The market of the counterexamples has independent samples. -/
@[paper_witness "Theorem 9" "Section 4.4 (optimal differencing step)"]
alias witness_step := stepMarket_step_witness

/-- The corrected theorems apply to that market, for equilibria of the sampled markets and the step
`t^(-1/5)`. -/
@[paper_witness "Theorem 5" "Theorem 9"]
alias witness_hessian := stepMarket_hessian_witness

/-! ### Epi-convergence -/

/-- Definition 8, with the paper's metric on epigraphs. -/
@[paper_result "Definition 8" (verdict := asStated) (scope := definition)]
alias def_8 := EpiTendstoInProbability

/-- A sequence that converges in this sense. -/
@[paper_witness "Definition 8"]
alias witness_def_8 := epiTendsto_movingDip

/-- Definition 9. The paper gives two forms and calls them equivalent; they differ. The form by the
chain of inequalities is taken as the definition. -/
@[paper_result "Definition 9" (verdict := corrected) (severity := minor) (scope := definition)]
alias def_9 := EpiTendstoInDistribution

/-- The other form, by the infima over closed rectangles, is strictly stronger, so the two are not
equivalent. -/
@[paper_result "Definition 9" (verdict := corrected) (severity := minor) (scope := definition)]
alias def_9_counterexample := definition_9_counterexample

/-- Constant sequences converge in this sense. -/
@[paper_witness "Definition 9"]
alias witness_def_9 := epiTendstoInDistribution_const

/-- Lemma 1 is false without a condition such as locally uniform convergence: `Y_t` and `Z_t`
converge and `Z_t + Y_t` does not converge to `Z + Y`. -/
@[paper_result "Lemma 1" (verdict := falseCounterexample) (severity := minor)]
alias lemma_1_counterexample := lemma_1_counterexample

/-- The definition refers to "certain measurability conditions" that it does not state, and no
result here uses it. -/
paper_not_formalized "Definition 10" (scope := definition)

/-! ### Consistency of the bootstrap -/

/-- Claim 3 as printed lacks the factor `1/2` on the quadratic term: with one buyer the error
divided by `ε_t²` tends to `-1/2`. -/
@[paper_result "Claim 3" (verdict := corrected) (severity := minor)]
alias claim_3_counterexample := tendsto_localError_printed

/-- With the factor `1/2` the claim holds, uniformly over bounded sets of directions. -/
@[paper_result "Claim 3" (verdict := corrected) (severity := minor)]
alias claim_3_corrected := claim_3_uniform

/-- `√t (β^γ - β*)` converges to the solution of the quadratic program over the cone, at a normal
gradient. Buyers may be degenerate. -/
@[paper_result "Section 4.1 (limit distribution of FPPE)" (verdict := asStated) (scope := cited)]
alias sec_4_1_limit := IsLimitFPPE.tendstoInDistribution_coneArgmin

/-- One degenerate buyer, with limit `min(-Z, 0)` for `Z ~ N(0, 1/3)`. -/
@[paper_witness "Section 4.1 (limit distribution of FPPE)"]
alias witness_sec_4_1 := oneBuyer_constrainedLimit_witness

/-- For a buyer with `β*ᵢ = 1` and leftover budget, `β^γᵢ - 1 = o_p(1/√t)`, and in fact at every
rate. So the limit distribution of `√t (β^γᵢ - 1)` is a point mass at zero. -/
@[paper_result "Section 4.1 (buyers with leftover budget)" (verdict := asStated)]
alias sec_4_1_unpaced := tendstoInMeasure_unpaced

/-- The reason: the sampled multiplier is exactly one with probability tending to one. -/
@[paper_result "Section 4.1 (buyers with leftover budget)" (verdict := asStated)]
alias sec_4_1_unpaced_exact := IsLimitFPPE.tendsto_prob_unpaced

/-- The coordinate of `J_FPPE` for such a buyer is zero almost surely. -/
@[paper_result "Section 4.1 (buyers with leftover budget)" (verdict := asStated)]
alias sec_4_1_unpaced_limit := limitLawFPPE_unpaced

/-- One buyer with mean value one and budget two. -/
@[paper_witness "Section 4.1 (buyers with leftover budget)"]
alias witness_sec_4_1_unpaced := oneBuyer_unpaced_witness

/-- Given the data, `√t (β^b - β^γ)` converges to `c · J_LFM` for exchangeable weights whose moment
of order `2 + ε` is bounded over `t`. Definition 5 does not state the uniformity. -/
@[paper_result "Theorem 1" (verdict := conditional) (severity := minor)]
alias thm_1 := exchangeable_bootstrap

/-- The same limit when `β^γ` minimizes the sample objective only up to `o_P(1/t)`, as the remark
after the theorem allows. -/
@[paper_result "Theorem 1" (verdict := conditional) (severity := minor)]
alias thm_1_approximate := exchangeable_bootstrap_approx

/-- One buyer with values `2 u` and multinomial weights satisfy the hypotheses. -/
@[paper_witness "Theorem 1"]
alias witness_thm_1 := oneBuyer_exchangeable_witness

/-- For one buyer with budget `1`, mean value `1`, and a value that is not constant (which the paper
does not state), the conditional law of `√t (β^b - β^γ)` does not converge to the limit law of
`√t (β^γ - β*)`. The paper's proof shows only that it fails to converge along a fixed data
sequence. -/
@[paper_result "Theorem 2" (verdict := conditional) (severity := minor)]
alias thm_2 := multinomial_bootstrap_fails

/-- The first display: `√t (β^γ - β*)` converges to `min(Z₁, 0)`. -/
@[paper_result "Section 4.2 (limits in the one-buyer example)" (verdict := corrected)
  (severity := minor)]
alias sec_4_2_sample := tendstoInDistribution_multiplier

/-- The second display holds for the joint law of data and weights, jointly with `√t (1 - v̄)`. -/
@[paper_result "Section 4.2 (limits in the one-buyer example)" (verdict := corrected)
  (severity := minor)]
alias sec_4_2_joint := tendstoInDistribution_joint

/-- As a statement about conditional laws, which is what the paper's arrow means, the second display
is false: the conditional laws converge to no fixed law. -/
@[paper_result "Section 4.2 (limits in the one-buyer example)" (verdict := corrected)
  (severity := minor)]
alias sec_4_2_no_conditional_limit := not_condLawTendsto

/-- Values `2 u` with uniform `u` and multinomial weights satisfy the hypotheses. -/
@[paper_witness "Theorem 2" "Section 4.2 (limits in the one-buyer example)"]
alias one_buyer_bootstrap_witness := oneBuyer_bootstrap_witness

/-- The bound for `P_t - P`, uniformly over bounded sets of directions, for the absolute value of
the difference. -/
@[paper_result "Claim 1" (verdict := asStated)]
alias claim_1_data := claim_1_sample

/-- The bound for `P^b - P_t`, uniformly over bounded sets of directions. -/
@[paper_result "Claim 1" (verdict := asStated)]
alias claim_1_weights := claim_1_bootstrap

/-- The bound for `P_t - P`, uniformly over pairs of directions in a bounded set whose distance
tends to zero. -/
@[paper_result "Claim 2" (verdict := asStated)]
alias claim_2_data := claim_2_sample

/-- The bound for `P^b - P_t`, uniformly over such pairs. -/
@[paper_result "Claim 2" (verdict := asStated)]
alias claim_2_weights := claim_2_bootstrap

/-- Two competing buyers and multinomial weights satisfy the hypotheses. -/
@[paper_witness "Claim 1" "Claim 2" "Claim 3"]
alias witness_local_claims := localClaims_witness

/-- Given the data, the process `X_t` converges in `C(K, ℝ)` with the supremum norm, for every
compact `K`, for a consistent Hessian estimate. -/
@[paper_result "Claim 4" (verdict := asStated)]
alias claim_4 := condLawTendsto_process

/-- At the multipliers of the sampled pacing equilibria, with the numerical Hessian. -/
@[paper_result "Claim 4" (verdict := asStated)]
alias claim_4_pacing := process_pacing

/-- At the multipliers of the sampled Fisher equilibria, with the numerical Hessian. -/
@[paper_result "Claim 4" (verdict := asStated)]
alias claim_4_fisher := process_fisher

/-- Given the data, `(β^b - β^γ) / ε_t` converges to `J_FPPE` for the numerical bootstrap. The
weights `1 + ε_t √t (W - 1)` can be negative, so the objective need not be convex; the proof uses a
maximal inequality uniform over directions instead. Approximate minimizers are allowed. -/
@[paper_result "Theorem 3.1" (verdict := asStated)]
alias thm_3_1 := numerical_pacing

/-- Given the data, `(β^b - β^γ) / ε_t` converges to `J_FPPE` when all buyers exhaust their budgets,
for any consistent Hessian estimate. -/
@[paper_result "Theorem 3.2" (verdict := asStated)]
alias thm_3_2 := proximal_exhausted

/-- The paper's numerical Hessian is consistent for `η_t → 0` and `√t η_t → ∞`. -/
@[paper_result "Theorem 3.2" (verdict := asStated)]
alias thm_3_2_numerical := proximal_exhausted_numerical

/-- One degenerate buyer, where the multinomial bootstrap fails. -/
@[paper_witness "Theorem 3.2"]
alias witness_thm_3_2 := oneBuyer_proximal_exhausted_witness

/-- The same limit without degenerate buyers, with the constraints of the buyers estimated to be
unpaced. -/
@[paper_result "Theorem 4" (verdict := asStated)]
alias thm_4 := proximal_reduced

/-- With the paper's numerical Hessian. -/
@[paper_result "Theorem 4" (verdict := asStated)]
alias thm_4_numerical := proximal_reduced_numerical

/-- One paced buyer with budget `1/2`. -/
@[paper_witness "Theorem 4"]
alias witness_thm_4 := oneBuyer_proximal_reduced_witness

/-- The confidence region has limiting coverage at least `1 - α`, for a consistent Hessian estimate
and a distribution function of the limit that is continuous at the quantile. -/
@[paper_result "Theorem 6" (verdict := asStated)]
alias thm_6 := coverage_confRegion

/-- With the paper's numerical Hessian. -/
@[paper_result "Theorem 6" (verdict := asStated)]
alias thm_6_numerical := coverage_confRegion_numerical

/-- The numerical bootstrap is consistent in a linear Fisher market, again without convexity. -/
@[paper_result "Theorem 7" (verdict := asStated)]
alias thm_7 := numerical_fisher

/-- One buyer with multinomial weights, in a pacing and in a Fisher market. -/
@[paper_witness "Theorem 3.1" "Theorem 7"]
alias witness_numerical := oneBuyer_numerical_witness

/-- The proximal bootstrap is consistent in a linear Fisher market if the Hessian estimate is
consistent, which the statement omits. -/
@[paper_result "Theorem 8" (verdict := conditional) (severity := minor)]
alias thm_8 := proximal_fisher

/-- The added hypothesis holds for the numerical Hessian with `η_t → 0` and `√t η_t → ∞`. -/
@[paper_result "Theorem 8" (verdict := conditional) (severity := minor)]
alias thm_8_numerical := proximal_fisher_numerical

/-- One buyer with values `2 u` and multinomial weights. -/
@[paper_witness "Theorem 8"]
alias witness_thm_8 := oneBuyer_proximal_fisher_witness

/-- Given the data, `T^b` converges to the value of the quadratic program over the whole space. -/
@[paper_result "Theorem 10" (verdict := asStated)]
alias thm_10_bootstrap := condLawTendsto_bootStat

/-- `T^γ(β*, δ*)` converges to its value over the ball of radius `κ`. -/
@[paper_result "Theorem 10" (verdict := asStated)]
alias thm_10_statistic := tendstoInDistribution_lagrangianStat

/-- The second limit is stochastically smaller. -/
@[paper_result "Theorem 10" (verdict := asStated)]
alias thm_10_dominance := quadValue_dominates

/-- The two limits agree for `κ = ∞`. -/
@[paper_result "Theorem 10" (verdict := asStated)]
alias thm_10_equality := quadValue_top

/-- One degenerate buyer, with `T^∞` the law of `Z² / 2` for `Z ~ N(0, 1/3)`. -/
@[paper_witness "Claim 4" "Theorem 6" "Theorem 10"]
alias witness_lagrangian := oneBuyer_lagrangian_witness

end Paper
end LiaoKroerBootstrap
end ExperimentLib
