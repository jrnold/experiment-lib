/-
Index of Wang & Jetsupphasuk, "Causal Inference in Longitudinal Data under Unknown
Interference" (arXiv:2106.15074v5), by the paper's numbering. The main text numbers Assumptions
1–6, Proposition 1, Theorems 1–2, Table 1 and equations (1)–(10); the supplement numbers
Assumptions A.1–A.3 and B.4, Lemmas B.1–B.2, Table C.1 and equation (11) (the
population AMR). "Eq. (A.1)" is our label for the unnumbered structural equations of Appendix A.1.

Theorem 1, Theorem 2, and Lemma B.2 are false as stated (`thm_1_false`, `thm_2_false`,
`lemma_B2_false`). The counterexample to the theorems is a design in which one unit's first-period
treatment is a confounder of every other unit's second treatment. It satisfies the display of
Assumption 1, but not the sentence after it that excludes "any form of diffusion or dependence in
treatment across units"; under that sentence the counterexample does not apply. Proposition 1 holds
under Assumption 1 as displayed (`prop_1`). `docs/notes/wang-jetsupphasuk-proof-check.md` gives the
verdicts.

Each alias carries a `paper_result` or `paper_witness` tag for the results index
(`lake exe results_index`, `docs/notes/results-index.md`); the results without Lean content are
recorded with `paper_not_formalized`.
-/
module

public import ExperimentLib.Papers.WangJetsupphasuk.Witness
public import ExperimentLib.Papers.WangJetsupphasuk.WitnessApplied
public import ExperimentLib.Papers.WangJetsupphasuk.Estimation
public import ExperimentLib.Papers.WangJetsupphasuk.KernelLemma
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace WangJetsupphasuk
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Causal Inference in Longitudinal Data under Unknown Interference"
  authors := ["Ye Wang", "Michael Jetsupphasuk"]
  arxiv := "2106.15074"
  arxivVersion := 5
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-668"]
  source := .latex
  review := .rederivation
  note := "docs/notes/wang-jetsupphasuk-proof-check.md"
  folders := ["ExperimentLib/Papers/WangJetsupphasuk"]

/-! ### §2: estimands -/

/-- Eq. (4): the average marginalized response, with the other units' treatments drawn from their
marginal law. -/
@[paper_result "Eq. (4)" (verdict := asStated) (scope := definition)]
alias eq_4_amr := amr
/-- Eq. (4): with `Ω_j = {j}` the AMR contrast is the EATE of Sävje, Aronow & Hudgens. -/
@[paper_result "Eq. (4)" (verdict := asStated) (scope := definition)]
alias eq_4_self_eate := amr_self_sub_eq_EATE
/-- Eq. (4): with `Ω_j = U` the AMR contrast is the average overall effect over `N`. -/
@[paper_result "Eq. (4)" (verdict := asStated) (scope := definition)]
alias eq_4_univ_aoe := amr_univ_sub_eq_aoe

/-- Eq. (5): a saturated MSM reaches every function of the treatment history, uniquely. -/
@[paper_result "Eq. (5)" (verdict := asStated)]
alias eq_5_saturated := msmEval_bijective

/-- Table 1: the AMRs of the four histories in terms of `β(d)` for `T = 2`. -/
@[paper_result "Table 1" (verdict := asStated)]
alias table_1 := msm2_values
/-- Table 1, inverted: `β(d)` in terms of the AMRs. -/
@[paper_result "Table 1" (verdict := asStated)]
alias table_1_inverse := msm2_eq_iff

/-! ### §3: identification -/

/-- Assumption 1 as displayed, with `A_{-j}` the treatments the other units realize. -/
@[paper_result "Assumption 1" (verdict := asStated) (scope := definition)]
alias assumption_1 := SeqExchangeable
/-- Assumption 2, with one `η` for all units and periods. The printed `1 − η < P < η` has the ends
swapped (it is empty for `η ≤ 1/2`) and lets `η` depend on `j` and `t`. -/
@[paper_result "Assumption 2" (verdict := asStated) (severity := nit) (scope := definition)]
alias assumption_2 := PositivityWith
/-- Assumption 3: period-`t` confounders depend only on earlier treatments. -/
@[paper_result "Assumption 3" (verdict := asStated) (scope := definition)]
alias assumption_3 := NoAnticipation

/-- Proposition 1 for `T` periods under Assumption 1 as displayed, read with the realized `A_{-j}`.
The assumption is what the fifth equality of the paper's proof uses. -/
@[paper_result "Proposition 1" (verdict := asStated) (severity := minor)]
alias prop_1 := ipwAMR_pscore_eq_amr
/-- Proposition 1 under the nested reading of `μ_{i;j}(a)`, one unit at a time: in every sequential
design whose kernels give `a` positive probability,
`E[1{A_j = a} Y/e_j] = E_{do(A_j = a)}[Y]`, where the other units' treatments respond to `a`
through their confounders. -/
@[paper_result "Proposition 1" (verdict := asStated) (severity := minor)]
alias prop_1_g_formula := SeqDesign.E_ipw_seq_eq_E_doSet
/-- The same for a set of units set to given histories. Kernels may read other units' histories. -/
@[paper_result "Proposition 1" (verdict := asStated) (severity := minor)]
alias assumption_A1_g_formula := SeqDesign.E_ipw_eq_E_do
/-- Proposition 1 with `A_{-j}` an independent draw from the policy, one unit at a time: it holds
when no other unit's kernel reads unit `j`'s history. -/
@[paper_result "Proposition 1" (verdict := asStated) (severity := minor)]
alias prop_1_no_feedback := SeqDesign.E_ipw_seq_eq_E_update_of_noFeedback
/-- The AMR level, `T` periods, when every kernel reads only its own unit's past. -/
@[paper_result "Proposition 1" (verdict := asStated) (severity := minor)]
alias prop_1_amr := SeqDesign.E_ipwAMRseq_eq_amr
/-- Proposition 1 under product designs (one draw per unit). -/
@[paper_result "Proposition 1" (verdict := asStated) (severity := minor)]
alias prop_1_product := E_ipwAMR_prod_eq_amr
/-- For one draw per unit, the IPW term is unbiased for `E[Y(a, A_{-j})]` for every function `Y` iff
the other units' assignment is independent of the event `A_j = a`. -/
@[paper_result "Proposition 1" (verdict := asStated) (severity := minor)]
alias prop_1_iff := ipw_identity_iff
/-- With `A_{-j}` an independent draw, the identity fails under confounder spillovers: `3/4` against
`1/2`. The design satisfies the equations of (A.1) but not its independence line, nor Assumption 1
with the realized `A_{-j}` (the last two by hand, not in Lean). -/
@[paper_result "Proposition 1" (verdict := asStated) (severity := minor)]
alias prop_1_spillover_counterexample := ipw_seq_update_fails_diffusion
/-- Under complete randomization of two units the expected IPW estimator at `a = 1` is `0` and
`μ(1; 0) = 1/2`. Assumption 1 fails in this example (by hand, not in Lean). -/
@[paper_result "Proposition 1" (verdict := asStated) (severity := minor)]
alias prop_1_complete_counterexample := ipwAMR_unbiased_fails_complete

/-! ### §3: the estimator -/

/-- Eq. (8), algebra: an `s`-weighted mean minus the plain mean is an `s`-weighted covariance, which
vanishes when `s` is constant across units. -/
@[paper_result "Eq. (8)" (verdict := corrected) (severity := minor) (scope := definition)]
alias eq_8_stab_ratio := stab_ratio_sub_mean
/-- Eq. (8), corrected: under a product design with a numerator common to all units, the ratio of
the expected cell totals is the AMR. The subscript `j` on the printed numerator is ambiguous; the
usual numerator is pooled. -/
@[paper_result "Eq. (8)" (verdict := corrected) (severity := minor) (scope := definition)]
alias eq_8_corrected := stab_ratio_eq_amr_of_const
/-- Eq. (8): with unit-specific numerators the target is `9/10` against the AMR `1/2`. -/
@[paper_result "Eq. (8)" (verdict := corrected) (severity := minor) (scope := definition)]
alias eq_8_counterexample := wj_stabilized_counterexample
/-- Eq. (8): with a saturated MSM the WLS fit is the cell-wise weighted means. -/
@[paper_result "Eq. (8)" (verdict := corrected) (severity := minor) (scope := definition)]
alias eq_8_wls_saturated := wls_saturated

/-! ### §4: large-sample theory -/

/-- Assumption 4, approximate neighborhood interference, at one `N`. The text says it makes
`Z_i(d)Y_i` ψ-dependent; it does not, since the weights in `Z_i(d)` may depend on treatments far
away (`thm_1_false`). -/
@[paper_result "Assumption 4" (verdict := asStated) (severity := moderate) (scope := definition)]
alias assumption_4 := ANI
/-- Assumption 5: potential outcomes bounded by one constant. -/
@[paper_result "Assumption 5" (verdict := asStated) (scope := definition)]
alias assumption_5 := BoundedPO

/-- Theorem 1 is false. In the hub design Assumptions 1 to 5 hold as displayed, the propensity is
known, and the theorem's conditions hold for `Σ_N` the variance of the contrast `m(1, 1)'β̂(0)`, yet
that standardized contrast is not asymptotically normal. The design has treatment dependence through
confounders, which the prose after Assumption 1 excludes. -/
@[paper_result "Theorem 1" (verdict := falseCounterexample) (severity := major)]
alias thm_1_false := thm1_false
/-- Theorem 1, vector form: for any `S_N` with `S_N Σ_N S_N' = I`, the probability that
`S_N √N (β̂ − β)` lies in the ball of radius `1/8` tends to zero. -/
@[paper_result "Theorem 1" (verdict := falseCounterexample) (severity := major)]
alias thm_1_false_vector := hub_not_normal_vector
/-- In the same design the fitted AMR `m(1, 1)'β̂(0)` is within `1/8` of its target with probability
at most `10000/n`, so the estimator is not consistent. -/
@[paper_result "Theorem 1" (verdict := falseCounterexample) (severity := major)]
alias thm_1_inconsistent := hub_near_prob
/-- In the same design the WLS estimate is defined with probability tending to one. -/
@[paper_result "Theorem 1" (verdict := falseCounterexample) (severity := major)]
alias thm_1_false_gram_invertible := hub_gram_invertible
/-- Centering: with unstabilized weights the expected Gram matrix is `∑_h m(h)m(h)'`. The paper's
proof uses this value for stabilized weights too, where it does not hold. -/
@[paper_result "Theorem 1" (verdict := falseCounterexample) (severity := major)]
alias thm_1_gram := SeqDesign.E_gram_seq
/-- Centering: with unstabilized weights and own-past kernels, the expected outcome term is
`∑_h m(h) μ(h; d)`. -/
@[paper_result "Theorem 1" (verdict := falseCounterexample) (severity := major)]
alias thm_1_numerator := SeqDesign.E_num_seq
/-- Algebra: coefficients that reproduce a function `μ` of the history solve the normal equations
with Gram matrix `∑_h m(h)m(h)'`. -/
@[paper_result "Theorem 1" (verdict := falseCounterexample) (severity := major)]
alias thm_1_normal_eq := SeqDesign.msm_normal_eq_of_saturated
/-- `T = 2`: the two 4 by 4 matrices displayed in the proof are inverse to each other. -/
@[paper_result "Theorem 1" (verdict := falseCounterexample) (severity := major)]
alias thm_1_gram_inv := wj_gram_inv
/-- `T = 2`: the displayed inverse matrix times the displayed limit vector is Table 1's `β(d)`. -/
@[paper_result "Theorem 1" (verdict := falseCounterexample) (severity := major)]
alias thm_1_limit_T2 := msm2_limit_mulVec_eq
/-- The appendix's displayed `β(d)` swaps `β₁` and `β₂`. -/
@[paper_result "Theorem 1" (verdict := falseCounterexample) (severity := major)]
alias thm_1_appendix_swap := appendix_beta_swapped

/-- Lemma B.1 under sequential designs with within-period conditional independence. -/
@[paper_result "Lemma B.1" (verdict := corrected) (severity := minor)]
alias lemma_B1_seq := SeqDesign.E_div_prop_mul_prop_seq
/-- Lemma B.1, one unit: `E[f(A_i)/e_i] = ∑_h f(h)`. -/
@[paper_result "Lemma B.1" (verdict := corrected) (severity := minor)]
alias lemma_B1_one_unit := SeqDesign.E_div_prop_seq
/-- Lemma B.1 under product designs. -/
@[paper_result "Lemma B.1" (verdict := corrected) (severity := minor)]
alias lemma_B1_product := E_mul_div_ownProb_prod
/-- Lemma B.1 does not follow from Assumption 1: complete randomization, constant outcomes. It
holds when units draw independently within a period given the past (`lemma_B1_seq`). -/
@[paper_result "Lemma B.1" (verdict := corrected) (severity := minor)]
alias lemma_B1_counterexample := ipw_pair_factor_fails_complete

/-- Lemma B.2 is false: for independent fair coins on a star, bandwidth 1, and weights equal to the
indicator of the center, the statistic does not converge to zero in probability. -/
@[paper_result "Lemma B.2" (verdict := falseCounterexample) (severity := moderate)]
alias lemma_B2_false := star_not_tendsto
/-- In that example the statistic is at least `1/2` in absolute value with probability one for every
`N`, while `M_N(1, 1) ≤ 3` and `M_N(1, 2) ≤ N + 4`. -/
@[paper_result "Lemma B.2" (verdict := falseCounterexample) (severity := moderate)]
alias lemma_B2_false_star := star_stat
/-- With `n` blocks of `n` units, weights 1, and any bandwidth from 1 to `N − 1`, the statistic has
variance `1/4` for every `n`, and `M_N(d̄, 1) = √N`. -/
@[paper_result "Lemma B.2" (verdict := falseCounterexample) (severity := moderate)]
alias lemma_B2_false_block := block_var
/-- Both examples satisfy Assumptions 1 to 5, with units assigned independently. -/
@[paper_result "Lemma B.2" (verdict := falseCounterexample) (severity := moderate)]
alias lemma_B2_false_assumptions := fair_assumptions
/-- The covariance step, corrected: under a product design, with `Ω_k` inside the `d`-ball of `k`,
the assignment weights satisfy `Cov[Qᵢ, Q_j] = 0` when `d_ij > 2d`. -/
@[paper_result "Lemma B.2" (verdict := falseCounterexample) (severity := moderate)]
alias lemma_B2_cov_zero := wj_cov_Q_zero
/-- At `d_ij = 2d` that covariance can be `1/36`. -/
@[paper_result "Lemma B.2" (verdict := falseCounterexample) (severity := moderate)]
alias lemma_B2_counterexample := wj_covQ_counterexample
/-- The IPW AMR estimator is `∑ᵢ Yᵢ Qᵢ`. -/
@[paper_result "Lemma B.2" (verdict := falseCounterexample) (severity := moderate)]
alias lemma_B2_linear := ipwAMR_eq_sum_qWeight

/-- Eq. (9): the HAC estimator with the uniform kernel `1{d_ij ≤ d̄_N}`. -/
@[paper_result "Eq. (9)" (verdict := asStated) (scope := definition)]
alias eq_9_hac := hacUnif
/-- Eq. (10): the HAC estimator with the positive part of that kernel. -/
@[paper_result "Eq. (10)" (verdict := asStated) (scope := definition)]
alias eq_10_hac_pos := hacUnifPos

/-- Theorem 2 is false. In the hub design, for every bandwidth from 2 to `N − 1`, the theorem's
conditions hold and `K⁻ = 0`, yet the estimated variance of `m(1, 1)'β̂(0)` is below the true one by
more than any constant with probability tending to one. The caveat of `thm_1_false` applies. -/
@[paper_result "Theorem 2" (verdict := falseCounterexample) (severity := major)]
alias thm_2_false := thm2_false
/-- Finite core: if a symmetric `K` equals 1 on every correlated pair, the quadratic form with `K⁺`
has expectation at least the variance of the sum. -/
@[paper_result "Theorem 2" (verdict := falseCounterexample) (severity := major)]
alias thm_2_finite := hacEst_posPart_conservative
/-- The same for any `K'` with `K'` and `K' − K` positive semidefinite, for `K` equal to 1 on every
correlated pair. -/
@[paper_result "Theorem 2" (verdict := falseCounterexample) (severity := major)]
alias thm_2_conservative := hac_conservative
/-- `K⁺` is positive semidefinite. -/
@[paper_result "Theorem 2" (verdict := falseCounterexample) (severity := major)]
alias thm_2_posPart_psd := posPart_posSemidef
/-- `K⁺ − K` is positive semidefinite. -/
@[paper_result "Theorem 2" (verdict := falseCounterexample) (severity := major)]
alias thm_2_posPart_sub_psd := posPart_sub_posSemidef
/-- The expectation of the HAC quadratic form: kernel-weighted covariances plus `μ'Kμ`. -/
@[paper_result "Theorem 2" (verdict := falseCounterexample) (severity := major)]
alias thm_2_bias := E_hacEst
/-- Why `K⁺` is needed: with the uniform kernel of a three-unit path and terms with nonzero means,
the plain quadratic form has expectation 0 against variance 1. -/
@[paper_result "Theorem 2" (verdict := falseCounterexample) (severity := major)]
alias eq_9_anticonservative := hac_plain_anticonservative

/-! ### Appendix A.2: welfare -/

/-- Appendix A.2, `T = 1`: `∂E[Yᵢ]/∂π_j = μ_{i;j}(1) − μ_{i;j}(0)`. -/
@[paper_result "Appendix A.2" (verdict := partialProof) (severity := minor)]
alias app_A2_partial := wj_welfare_partial
/-- Appendix A.2, `T = 1`: the welfare gradient is a sphere-size-weighted sum of AMR contrasts. -/
@[paper_result "Appendix A.2" (verdict := partialProof) (severity := minor)]
alias app_A2_T1 := wj_welfare_T1
/-- Appendix A.2, `T = 1`, constant sphere sizes. -/
@[paper_result "Appendix A.2" (verdict := partialProof) (severity := minor)]
alias app_A2_T1_const := wj_welfare_T1_const

/-! ### Witnesses -/

/-- Proposition 1 applied to the hub design: the IPW mean is the AMR `1/2` for every history. -/
@[paper_witness "Proposition 1"]
alias witness_prop_1_hub := hub_prop_1
/-- The hub design satisfies Assumption 4 with `θ_p = 1{p = 0}`, and the other assumptions. -/
@[paper_witness "Assumption 4"]
alias witness_assumption_4 := hub_assumptions
/-- An own-past design with history-dependent kernels (`1/2`, then `3/4` or `1/4`) satisfies
positivity and no feedback, and Proposition 1 and the Theorem 1 centering hold. -/
@[paper_witness "Proposition 1"]
alias witness_prop_1 := WangJetsupphasukWitness.witness_ownPastSeq_ipwAMR
/-- The confounder-spillover design is positive and Lemma B.1 holds in it. -/
@[paper_witness "Lemma B.1"]
alias witness_lemma_B1 := WangJetsupphasukWitness.witness_diffDesign_E_div_prop
/-- Three fair coins with correlated terms and the indefinite kernel `hacCexK` satisfy the
hypotheses of the Theorem 2 core. -/
@[paper_witness "Theorem 2"]
alias witness_thm_2 := WangJetsupphasukWitness.witness_hacEst_conservative
/-- On the path `0–1–2–3` with `d = 1`, units `0` and `3` satisfy the hypotheses of the corrected
covariance step. -/
@[paper_witness "Lemma B.2"]
alias witness_lemma_B2 := WangJetsupphasukWitness.witness_cov_qWeight_far_zero
/-- A two-unit WLS fit with positive weights and distinct histories. -/
@[paper_witness "Eq. (8)"]
alias witness_eq_8 := WangJetsupphasukWitness.witness_wls
/-- The two-period MSM with `β = (0, 0, 0, 1)` fits a pure interaction. -/
@[paper_witness "Table 1"]
alias witness_table_1 := WangJetsupphasukWitness.witness_msm2_interaction
/-- Table 1 evaluated at `β = (0, 0, 0, 1)`: AMRs `0, 0, 0, 1`. -/
@[paper_witness "Table 1"]
alias witness_table_1_applied := WitnessApplied.msm2_values_model

/-! ### Not formalized -/

/-- Assumption 6 (root-`N` propensity estimation): the counterexamples use
the known propensity, the assumption's first alternative. -/
paper_not_formalized "Assumption 6" (severity := none) (scope := definition)
/-- Assumption A.1 (exchangeability with treatment diffusion): no theorem of ours uses it. The
g-formula identity `assumption_A1_g_formula` allows kernels that read other units' histories. The
printed conditioning set stops at `L^{(1:(t-1))}` and drops the current `L_j^{(t)}`. -/
paper_not_formalized "Assumption A.1" (severity := nit) (scope := definition)
/-- Assumption A.2 (design mixing): an asymptotic condition. The paper says complete randomization
satisfies it (not checked); at finite `N` the IPW term then targets something other than the AMR
(`ipwAMR_unbiased_fails_complete`). -/
paper_not_formalized "Assumption A.2" (severity := remark) (scope := definition)
/-- Assumption A.3 (two-dimensional approximate neighborhood interference): asymptotic. -/
paper_not_formalized "Assumption A.3" (severity := none) (scope := definition)
/-- Assumption B.4 (strong mixing of the stochastic factors): asymptotic. -/
paper_not_formalized "Assumption B.4" (severity := none) (scope := definition)
/-- The structural equations (A.1): the independence condition, read with `i = j`, asks that
`A_j^{(1:T)}` be independent of `ε_{Aj}^{(t)}` given unit `j`'s past, which
`A_j^{(t)} = f_A(…, ε_{Aj}^{(t)})` contradicts unless `f_A` ignores the noise. The
intended condition excludes `i = j` or drops `A_i` from the left side. For `i ≠ j` it also
rules out the confounder spillovers that the equations allow. -/
paper_not_formalized "Eq. (A.1)" (severity := minor) (scope := definition)
/-- Eq. (11), the population AMR marginalized over the non-treatment factors: needs a law over
those factors, which the design-based formalization conditions on. -/
paper_not_formalized "Eq. (11)" (severity := none) (scope := definition)
/-- `Σ_adj`, the correction for an estimated propensity score. By hand: `Σ_γ` is the information
instead of its inverse, one term of `H_t` has the wrong sign, the product over `s ≠ t` uses
`P(A = 1)` where the probability of the received treatment is needed, and `V'm` does not conform. -/
paper_not_formalized "Appendix B.2 Sigma_adj" (severity := moderate)
/-- Appendix A.3 (MSMs in a summary statistic of the history): `Y_{i;j}(𝒯)` sets a summary of
unit `j`'s history without saying which history in the class, so it needs a law over histories
within the class, which the text does not give. -/
paper_not_formalized "Appendix A.3" (severity := remark) (scope := definition)
/-- Table C.1 (examples of `d_ij` and `Ω_j(d)`): descriptive. -/
paper_not_formalized "Table C.1" (scope := definition)

end Paper
end WangJetsupphasuk
end ExperimentLib
