/-
Index of Jia, Kallus & Yu, "Clustered switchback designs for experimentation under spatio-temporal
interference" (arXiv:2312.15574v6), by the paper's numbering. Each numbered result with
mathematical content has an alias pointing to the Lean result that formalizes it. Where the
printed statement is false, the alias names the counterexample and, where there is one, the
repair. `docs/notes/jia-kallus-yu-proof-check.md` gives the verdicts and the severities.

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`).

Not formalized:
* Corollary 3.4 and the choice `r*`, Corollaries 3.5, 3.7 and 3.8, the lower bound (Theorem 3.10
  and the minimax discussion), the Hájek estimator, the exposure-mapping extensions and the
  simulations.
* Corollary 3.9, which relies on Ugander and Yin's Lemma B.6.
-/
module

public import ExperimentLib.Papers.JiaKallusYu.Witness
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace JiaKallusYu
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Clustered Switchback Designs for Experimentation Under Spatio-temporal Interference"
  authors := ["Su Jia", "Nathan Kallus", "Christina Lee Yu"]
  arxiv := "2312.15574"
  arxivVersion := 6
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := ["JRN-620"]
  note := "docs/notes/jia-kallus-yu-proof-check.md"
  folders := ["ExperimentLib/Papers/JiaKallusYu"]

/-! ### Section 2: the model and its assumptions -/

/-- Assumption 2.1: the conditional means lie in `[0, 1]`; derived in the full Markov model. -/
@[paper_result "Assumption 2.1" (verdict := asStated)]
alias assumption_2_1 := JiaKallusYu.Markov.full_meanBounded

/-- Assumption 2.2: the proofs use independent mean-zero noise, but the paper only asks
`E[ε ε'] ≤ 0` off the diagonal; the second-moment bound `1 + σ²` follows from the model. -/
@[paper_result "Assumption 2.2" (verdict := conditional) (severity := minor)]
alias assumption_2_2_second_moment := JiaKallusYu.Markov.full_secondMoment

/-- Assumption 2.2: the conditional covariances decay, given independent noise and independent
initial states. -/
@[paper_result "Assumption 2.2" (verdict := conditional) (severity := minor)]
alias assumption_2_2_cond_cov := JiaKallusYu.Markov.full_condCov

/-- Assumption 2.3: locality and no anticipation; derived in the full Markov model. -/
@[paper_result "Assumption 2.3" (verdict := asStated) (severity := nit)]
alias assumption_2_3 := JiaKallusYu.Markov.full_causal

/-- Assumption 2.4 (rapid mixing): the conditional means forget old treatments at rate `ρ`. -/
@[paper_result "Assumption 2.4" (verdict := asStated)]
alias assumption_2_4 := JiaKallusYu.Markov.full_mixing

/-- Proposition 2.2, part 1: two initial laws give state laws within `ρ^{t+1} TV(D, D')`. -/
@[paper_result "Proposition 2.2 (part 1)" (verdict := asStated)]
alias prop_2_2_part_1 := JiaKallusYu.Markov.tv_law_init_le

/-- Proposition 2.2, part 1: the same bound for conditional means. -/
@[paper_result "Proposition 2.2 (part 1)" (verdict := asStated)]
alias prop_2_2_part_1_mean := JiaKallusYu.Markov.abs_mean_init_le

/-- Proposition 2.2, part 2 is false: the effect of the initial law on the GATE is `Θ(t_mix/T)`,
with no `1/N`. -/
@[paper_result "Proposition 2.2 (part 2)" (verdict := falseCounterexample) (severity := moderate)]
alias prop_2_2_part_2_counterexample := JiaKallusYu.Ex22.abs_sub_gate_eq

/-- Lemma 2.8 needs independent initial states; with a shared start non-adjacent units are
correlated. -/
@[paper_result "Lemma 2.8" (verdict := corrected) (severity := moderate)]
alias lemma_2_8_counterexample := JiaKallusYu.Ex28.shared_state_dep_counterexample

/-- Lemma 2.8 under independent initial states: HT terms of non-dependent units are
uncorrelated. -/
@[paper_result "Lemma 2.8" (verdict := corrected) (severity := moderate)]
alias lemma_2_8_independent := JiaKallusYu.Model.cov_hD_eq_zero_of_not_dep

/-! ### Section 3: the estimator, bias, variance and MSE -/

/-- Equation `p_min`: the exposure probability is `q_a^{|cells|} ≥ q_a^{d(1 + ⌈r/ℓ⌉)}`, with
equality only for untruncated windows. -/
@[paper_result "Equation (p_min)" (verdict := corrected) (severity := minor)]
alias eq_p_min_ge := JiaKallusYu.Setup.expProb_ge

/-- Equation `p_min`: the exposure probability is `q_a^{|cells|}`. -/
@[paper_result "Equation (p_min)" (verdict := corrected) (severity := minor)]
alias eq_p_min_eq := JiaKallusYu.Setup.expProb_eq

/-- Equation `p_min` is not an equality when the exposure window is truncated at round 0. -/
@[paper_result "Equation (p_min)" (verdict := corrected) (severity := minor)]
alias eq_p_min_counterexample := JiaKallusYu.ExPmin.pmin_ne

/-- Proposition 3.2: the truncated HT estimator has bias at most `2ρ^r = 2e^{-r/t_mix}`. -/
@[paper_result "Proposition 3.2" (verdict := asStated)]
alias prop_3_2 := JiaKallusYu.Model.bias_le

/-- Proposition 3.2 in the `e^{-r/t_mix}` form. -/
@[paper_result "Proposition 3.2" (verdict := asStated)]
alias prop_3_2_exp := JiaKallusYu.Model.bias_le_exp

/-- Proposition 3.2 on the non-vacuity witness. -/
@[paper_witness "Proposition 3.2"]
alias witness_prop_3_2 := JiaKallusYu.W.bias

/-- Proposition 3.3 as printed is false for `N ≥ 755` units with a shared initial state. -/
@[paper_result "Proposition 3.3" (verdict := corrected) (severity := major)]
alias prop_3_3_counterexample := JiaKallusYu.ExShared.var_bound_lt_var_est

/-- Proposition 3.3, corrected: the number of rounds within `r + ℓ` is `2(r + ℓ) + 1`, and
the far-pair term is explicit. Needs independent initial states. -/
@[paper_result "Proposition 3.3" (verdict := corrected) (severity := major)]
alias prop_3_3_corrected := JiaKallusYu.Model.var_le

/-- Proposition 3.3, proof: the count of rounds `t'` within distance `r + ℓ` of `t`. -/
@[paper_result "Proposition 3.3" (verdict := corrected) (severity := major)]
alias prop_3_3_card_gap := JiaKallusYu.card_gap_le

/-- Theorem 3.1 as printed is false for `r = 5` and `N ≥ 1624` units with a shared initial
state. -/
@[paper_result "Theorem 3.1" (verdict := corrected) (severity := major)]
alias thm_3_1_counterexample := JiaKallusYu.ExShared.mse_bound_lt_mse_est

/-- Theorem 3.1, corrected: the MSE bound with the corrected variance term and independent
initial states. -/
@[paper_result "Theorem 3.1" (verdict := corrected) (severity := major)]
alias thm_3_1_corrected := JiaKallusYu.Model.mse_le

/-- Theorem 3.1, corrected, in the minimum-exposure form. -/
@[paper_result "Theorem 3.1" (verdict := corrected) (severity := major)]
alias thm_3_1_pmin := JiaKallusYu.Model.mse_le_pmin

/-- Theorem 3.1 on the non-vacuity witness. -/
@[paper_witness "Theorem 3.1"]
alias witness_thm_3_1 := JiaKallusYu.W.mse

/-- Corollary 3.6 counts with `D` where it needs `D + 1`: with no interference the printed count
is 0. -/
@[paper_result "Corollary 3.6" (verdict := corrected) (severity := minor)]
alias cor_3_6_counterexample := JiaKallusYu.card_dep_bound_counterexample

/-- Corollary 3.6, corrected: `|{i' : i ≁ i'}| ≤ d_Π(i) N_c (D + 1)`. -/
@[paper_result "Corollary 3.6" (verdict := corrected) (severity := minor)]
alias cor_3_6_corrected := JiaKallusYu.Setup.card_dep_le

/-! ### Section 6 and 7: lemmas -/

/-- Lemma 6.1: treatment paths that agree on `[n − m, n]` give laws within TV `ρ^m`. -/
@[paper_result "Lemma 6.1" (verdict := asStated)]
alias lemma_6_1 := JiaKallusYu.Markov.tv_law_le

/-- Lemma 6.2: `|E[gHT·Y] − m(a·1)| ≤ ρ^r`. -/
@[paper_result "Lemma 6.2" (verdict := asStated)]
alias lemma_6_2 := JiaKallusYu.Model.perUnit_bias

/-- Lemma 7.1, with the constant halved: `|Cov| ≤ M₂ √(v v')`. -/
@[paper_result "Lemma 7.1" (verdict := asStated) (severity := remark)]
alias lemma_7_1 := JiaKallusYu.Model.abs_cov_hD_le_close

/-- Lemma 7.3 is false: the conditioning event leaves the shared block random. -/
@[paper_result "Lemma 7.3" (verdict := corrected) (severity := moderate)]
alias lemma_7_3_counterexample := JiaKallusYu.Ex73.cov_exceeds_mixing_bound

/-- Lemma 7.3 holds for a single assignment, which is the form the conditional-covariance
hypothesis takes and the full model derives. -/
@[paper_result "Lemma 7.3" (verdict := corrected) (severity := moderate)]
alias lemma_7_3_single_assignment := JiaKallusYu.Markov.full_condCov

/-- Lemma 7.4 is false: the covariance decays only from the end of the block. -/
@[paper_result "Lemma 7.4" (verdict := corrected) (severity := moderate)]
alias lemma_7_4_counterexample := JiaKallusYu.Ex74.cov_hD_exceeds_block_bound

/-- Lemma 7.4: the counterexample's conditional-mean part, `127/2048`, in the mean model. -/
@[paper_result "Lemma 7.4" (verdict := corrected) (severity := moderate)]
alias lemma_7_4_mean_model := JiaKallusYu.Ex74.meanModel_cov_hD_eq

/-- Lemma 7.4, corrected: `|Cov| ≤ 4ρ^{t'−t}[i = i'] + 8ρ^{t'−t−ℓ}` for `t + ℓ + r ≤ t'`. -/
@[paper_result "Lemma 7.4" (verdict := corrected) (severity := moderate)]
alias lemma_7_4_corrected := JiaKallusYu.Model.abs_cov_hD_le_far

/-! ### Not formalized -/

/-- Corollary 3.4 and the choice `r*` optimize the bound over `r`: calculus on top of the
minimum-exposure MSE bound, whose constants change after the corrections. -/
paper_not_formalized "Corollary 3.4"

/-- Corollary 3.5 is a rate for `κ`-growth graphs with a 3-net clustering and needs
graph-specific counting. -/
paper_not_formalized "Corollary 3.5"

/-- Corollary 3.7 is a rate for a specific graph and needs graph-specific counting, which
inherits the `D + 1` correction. -/
paper_not_formalized "Corollary 3.7"

/-- Corollary 3.8 is a rate for a spatial grid and needs graph-specific counting, which inherits
the `D + 1` correction. -/
paper_not_formalized "Corollary 3.8"

/-- Corollary 3.9 (randomized graph cluster randomization) relies on Ugander and Yin's
Lemma B.6, which `ugander-yin-proof-check.md` shows is false for paired complete
randomization. -/
paper_not_formalized "Corollary 3.9" (severity := remark)

/-- Theorem 3.10 and the minimax discussion are heavy probability results, out of scope. -/
paper_not_formalized "Theorem 3.10"

/-- The Hájek estimator, the exposure-mapping extensions and the simulations are out of scope. -/
paper_not_formalized "Extensions and simulations"
