/-
Index of Wang & Jetsupphasuk, "Causal Inference in Longitudinal Data under Unknown
Interference" (arXiv:2106.15074v5), by the paper's numbering. The main text numbers Assumptions
1–6, Proposition 1, Theorems 1–2, Table 1 and equations (1)–(10); the supplement numbers
Assumptions A.1–A.3 and B.4, Lemmas B.1–B.2, Table C.1 and equations (A.1) and (11) (the
structural equations and the population AMR).

The exact results are formalized conditional on the non-treatment factors, as the paper does:
Proposition 1 as a change of measure for sequential designs, Lemma B.1, the saturated MSM and
the WLS fit, the centering of Theorem 1, the covariance step of Lemma B.2 and the finite core of
Theorem 2. The asymptotics (the ψ-dependence CLT behind Theorem 1, the LLN of Lemma B.2 and the
limit in Theorem 2) are not formalized. `docs/notes/wang-jetsupphasuk-proof-check.md` gives the
verdicts.

Each alias carries a `paper_result` or `paper_witness` tag for the results index
(`lake exe results_index`, `docs/notes/results-index.md`); the results without Lean content are
recorded with `paper_not_formalized`.
-/
module

public import ExperimentLib.Papers.WangJetsupphasuk.Witness
public import ExperimentLib.Papers.WangJetsupphasuk.WitnessApplied
public import ExperimentLib.Papers.WangJetsupphasuk.Estimation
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
  note := "docs/notes/wang-jetsupphasuk-proof-check.md"
  folders := ["ExperimentLib/Papers/WangJetsupphasuk"]

/-! ### §2: estimands -/

/-- Eq. (4): with `Ω_j = {j}` the AMR contrast is the EATE of Sävje, Aronow & Hudgens. -/
@[paper_result "Eq. (4)" (verdict := asStated)]
alias eq_4_self_eate := amr_self_sub_eq_EATE
/-- Eq. (4): with `Ω_j = U` the AMR contrast is the average overall effect over `N`. -/
@[paper_result "Eq. (4)" (verdict := asStated)]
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

/-- Proposition 1, g-formula form: `E[1{A_j = a} Y/e_j] = E_{do(A_j = a)}[Y]` in every
sequential design. This is `μ_{i;j}(a)` read as a nested potential outcome, which the paper's
"generated independently from the policy" also admits. The step that fails for the literal
reading is the fifth equality of the proof in the supplement (`app:id`): it drops the
conditioning on `A_j = a` inside `E[Yᵢ(a, A_{-j}) | V_j, A_j = a]`, which needs
`A_{-j} ⊥ A_j | V_j`. Assumption 1 is about potential outcomes and does not give it. -/
@[paper_result "Proposition 1" (verdict := conditional) (severity := moderate)]
alias prop_1_g_formula := SeqDesign.E_ipw_seq_eq_E_doSet
/-- Proposition 1, literal form: equal to `E[Y_i(a, A_{-j})]` when no other unit's kernel reads
unit `j`'s history, which gives the `A_{-j} ⊥ A_j | V_j` that the fifth equality uses. -/
@[paper_result "Proposition 1" (verdict := conditional) (severity := moderate)]
alias prop_1_no_feedback := SeqDesign.E_ipw_seq_eq_E_update_of_noFeedback
/-- Proposition 1 at the AMR level, `T` periods, without feedback. -/
@[paper_result "Proposition 1" (verdict := conditional) (severity := moderate)]
alias prop_1_amr := SeqDesign.E_ipwAMRseq_eq_amr
/-- Proposition 1 under product designs (one draw per unit). -/
@[paper_result "Proposition 1" (verdict := conditional) (severity := moderate)]
alias prop_1_product := E_ipwAMR_prod_eq_amr
/-- Proposition 1: the IPW term is unbiased for `μ_{i;j}(a)` for every outcome schedule iff the
other units' assignment is independent of unit `j`'s. -/
@[paper_result "Proposition 1" (verdict := conditional) (severity := moderate)]
alias prop_1_iff := ipw_identity_iff
/-- Proposition 1: the two readings of `μ_{i;j}` differ under confounder spillovers allowed by the
structural equations (A.1): `3/4` against `1/2`. -/
@[paper_result "Proposition 1" (verdict := conditional) (severity := moderate)]
alias prop_1_spillover_counterexample := ipw_seq_update_fails_diffusion
/-- Proposition 1 needs Assumption 1: under complete randomization the IPW target is `0` and the
AMR contrast `1/2`. -/
@[paper_result "Proposition 1" (verdict := conditional) (severity := moderate)]
alias prop_1_complete_counterexample := ipwAMR_unbiased_fails_complete

/-- Assumption A.1 (treatment diffusion): kernels may read other units' histories, and the IPW
term still identifies the g-formula; Lemma B.1 survives (`E_div_prop_mul_prop_seq`). -/
@[paper_result "Assumption A.1" (verdict := conditional)]
alias assumption_A1_g_formula := SeqDesign.E_ipw_eq_E_do

/-! ### §3: the estimator -/

/-- Eq. (8), stabilized weights: the cell ratio targets an `s`-weighted mean of the `μ_j(a; d)`.
The subscript `j` on the numerator is a notational ambiguity: the usual numerator is pooled. -/
@[paper_result "Eq. (8)" (verdict := corrected) (severity := minor)]
alias eq_8_stab_ratio := stab_ratio_sub_mean
/-- Eq. (8), corrected: with numerators common to all units the ratio is the AMR. -/
@[paper_result "Eq. (8)" (verdict := corrected) (severity := minor)]
alias eq_8_corrected := stab_ratio_eq_amr_of_const
/-- Eq. (8): with unit-specific numerators the target is `9/10` against the AMR `1/2`. -/
@[paper_result "Eq. (8)" (verdict := corrected) (severity := minor)]
alias eq_8_counterexample := wj_stabilized_counterexample
/-- Eq. (8): with a saturated MSM the WLS fit is the cell-wise weighted means. -/
@[paper_result "Eq. (8)" (verdict := corrected) (severity := minor)]
alias eq_8_wls_saturated := wls_saturated

/-! ### §4: large-sample theory -/

/-- Theorem 1, centering: the expected Gram matrix with unstabilized weights is `∑_h m(h)m(h)'`.
The proof uses `E[w m m'] = ∑_h m(h)m(h)'`, which holds only for `w = 1/e`; with stabilized
weights the limit has the numerators in it. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := moderate)]
alias thm_1_gram := SeqDesign.E_gram_seq
/-- Theorem 1, centering: the expected outcome term is `∑_h m(h) μ(h; d)`. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := moderate)]
alias thm_1_numerator := SeqDesign.E_num_seq
/-- Theorem 1, algebra: coefficients that reproduce the AMRs solve the normal equations built
from the centered Gram and outcome terms (`E_gram_seq`, `E_num_seq` carry the centering). -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := moderate)]
alias thm_1_normal_eq := SeqDesign.msm_normal_eq_of_saturated
/-- Theorem 1, `T = 2`: the inverse Gram matrix in the proof. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := moderate)]
alias thm_1_gram_inv := wj_gram_inv
/-- Theorem 1, `T = 2`: the limit is Table 1's `β(d)`. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := moderate)]
alias thm_1_limit_T2 := msm2_limit_mulVec_eq
/-- Theorem 1: the appendix's displayed `β(d)` swaps `β₁` and `β₂`. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := moderate)]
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
holds under the structural equations (A.1), whose noise terms are independent across units
(`lemma_B1_seq`). -/
@[paper_result "Lemma B.1" (verdict := corrected) (severity := minor)]
alias lemma_B1_counterexample := ipw_pair_factor_fails_complete

/-- Lemma B.2, covariance step, corrected: `Cov[Qᵢ, Q_j] = 0` when `d_ij > 2d`. -/
@[paper_result "Lemma B.2" (verdict := partialProof) (severity := nit)]
alias lemma_B2_cov_zero := wj_cov_Q_zero
/-- Lemma B.2: at `d_ij = 2d` the covariance can be `1/36`. -/
@[paper_result "Lemma B.2" (verdict := partialProof) (severity := nit)]
alias lemma_B2_counterexample := wj_covQ_counterexample
/-- Lemma B.2: the IPW AMR estimator is `∑ᵢ Yᵢ Qᵢ`. -/
@[paper_result "Lemma B.2" (verdict := partialProof) (severity := nit)]
alias lemma_B2_linear := ipwAMR_eq_sum_qWeight

/-- Eq. (9): the plain HAC estimator can be anticonservative, as the paper says. -/
@[paper_result "Eq. (9)" (verdict := asStated)]
alias eq_9_anticonservative := hac_plain_anticonservative

/-- Theorem 2, finite core: `K⁺` gives a conservative estimator when it covers every correlated
pair. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2_finite := hacEst_posPart_conservative
/-- Theorem 2: any `K'` with `K'` and `K' − K` PSD is conservative. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2_conservative := hac_conservative
/-- Theorem 2: `K⁺` is PSD. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2_posPart_psd := posPart_posSemidef
/-- Theorem 2: `K⁺ − K` is PSD. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2_posPart_sub_psd := posPart_sub_posSemidef
/-- Theorem 2: the exact bias of the HAC quadratic form. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2_bias := E_hacEst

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

/-- Assumption 1 (sequential exchangeability) is encoded as `SeqDesign`: given the past, units
draw their period-`t` treatments independently, each from a kernel of the whole past history.
That is stronger than the printed assumption, which does not make treatments independent across
units (the gap is the Lemma B.1 finding). -/
paper_not_formalized "Assumption 1" (severity := none)
/-- Assumption 2 (positivity) is `SeqDesign.Positive`. The printed bound `1 − η < P < η` has the
ends swapped relative to the usual `η < P < 1 − η`, and `η` may depend on `j` and `t`, so it is not
the uniform bound the asymptotics need. -/
paper_not_formalized "Assumption 2" (severity := nit)
/-- Assumption 3 (no anticipation) is `SeqDesign.adapted`: period-`t` kernels read only the first
`t` periods. -/
paper_not_formalized "Assumption 3" (severity := none)
/-- Assumption 4 (approximate neighborhood interference): an asymptotic condition on a sequence of
populations. The text says it implies ψ-dependence of `Zᵢ(d)Yᵢ`, but `Zᵢ(d)` is built from the
weights and confounders, about which Assumption 4 says nothing. -/
paper_not_formalized "Assumption 4" (severity := moderate)
/-- Assumption 5 (bounded potential outcomes): used only in the asymptotics. -/
paper_not_formalized "Assumption 5" (severity := none)
/-- Assumption 6 (root-`N` propensity estimation): used only in the asymptotics. -/
paper_not_formalized "Assumption 6" (severity := none)
/-- Assumption A.2 (design mixing): an asymptotic condition. Complete randomization satisfies it,
but at finite `N` the IPW term then targets something other than the AMR
(`ipwAMR_unbiased_fails_complete`), so it supports Theorem 1 only in the limit. -/
paper_not_formalized "Assumption A.2" (severity := remark)
/-- Assumption A.3 (two-dimensional approximate neighborhood interference): asymptotic. -/
paper_not_formalized "Assumption A.3" (severity := none)
/-- Assumption B.4 (strong mixing of the stochastic factors): asymptotic. -/
paper_not_formalized "Assumption B.4" (severity := none)
/-- The structural equations (A.1): the independence condition, read with `i = j`, asks that
`A_j^{(1:T)}` be independent of `ε_{Aj}^{(t)}`, which `A_j^{(t)} = f_A(…, ε_{Aj}^{(t)})`
contradicts unless `f_A` ignores the noise. The intended condition excludes `i = j` or drops
`A_i` from the left side. -/
paper_not_formalized "Eq. (A.1)" (severity := minor)
/-- Eq. (11), the population AMR marginalized over the non-treatment factors: needs a law over
those factors, which the design-based formalization conditions on. -/
paper_not_formalized "Eq. (11)" (severity := none)
/-- Eq. (10), the `K⁺` HAC estimator with plug-in residuals: its finite core is Theorem 2's; the
plug-in residuals depend on `β̂(d)` and are asymptotic. -/
paper_not_formalized "Eq. (10)" (severity := none)
/-- Appendix A.3 (MSMs in a summary statistic of the history): `Y_{i;j}(𝒯)` sets a summary of
unit `j`'s history without saying which history in the class, so it needs a law over histories
within the class, which the text does not give. -/
paper_not_formalized "Appendix A.3" (severity := remark)
/-- Table C.1 (examples of `d_ij` and `Ω_j(d)`): descriptive. -/
paper_not_formalized "Table C.1"

end Paper
end WangJetsupphasuk
end ExperimentLib
