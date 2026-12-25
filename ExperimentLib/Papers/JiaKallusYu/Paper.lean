/-
Index of Jia, Kallus & Yu, "Clustered switchback designs for experimentation under spatio-temporal
interference" (arXiv:2312.15574v6), by the numbering of v6. Each numbered result with
mathematical content has an alias pointing to the Lean result that formalizes it. Where the
printed statement is false, the aliases name the counterexample and, where there is one, the
repair. `docs/notes/jia-kallus-yu-proof-check.md` gives the verdicts, the severities and a table
of the labels used here before 2026-12-24, which matched no arXiv version.

Proposition 3 and Theorem 1 are proved with the printed constants for the paper's own model
(`Realization`): an arbitrary measurable state space, Markov states that are independent across
units, and noise with conditional mean zero, no cross-correlation and bounded second moment. The
printed proof does not work, because Lemmas 6 and 7 are false.

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`).

Not formalized: Corollaries 1 to 7 (the count in the proof of Corollary 4 is), the Hájek
estimator, the extensions and the simulations.
-/
module

public import ExperimentLib.Papers.JiaKallusYu.Witness
public import ExperimentLib.Papers.JiaKallusYu.GeneralWitness
public import ExperimentLib.Meta.ResultsIndex
public import PaperLib.Probability.Moments.TvCovariance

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
  source := .latex
  review := .rederivation

/-! ### Section 2: the model, its assumptions and the design -/

/-- Assumption 1: `Y_{it} = μ_{it}(S_{it}, W_{N(i),t}) + ε_{it}` with `μ_{it}` valued in `[0, 1]`
(a field of `StateModel`) and mean-zero noise (a field of `Realization`). -/
@[paper_result "Assumption 1" (verdict := asStated) (scope := definition)]
alias assumption_1 := JiaKallusYu.Realization.model

/-- Assumption 2: given the states, the noise has mean zero, no cross-correlation and second
moment at most `σ²`. The display prints `≤ 0` off the diagonal; the text says zero
cross-correlation, and that is what the proofs use and what is formalized here. -/
@[paper_result "Assumption 2" (verdict := asStated) (severity := nit) (scope := definition)]
alias assumption_2 := JiaKallusYu.Realization

/-- Assumption 3: given the treatments, each unit's state path is Markov with its own kernels, and
the paths of different units are pairwise independent (which mutual independence implies). The
paper's two displays disagree on which round `W_t` drives; here it drives the transition into
`S_t`. The same structure holds the noise conditions of Assumption 2. -/
@[paper_result "Assumption 3" (verdict := asStated) (severity := nit) (scope := definition)]
alias assumption_3 := JiaKallusYu.Realization

/-- The data of Assumption 3: initial laws, and transition kernels that depend on the current
treatments only through the neighbourhood. -/
@[paper_result "Assumption 3" (verdict := asStated) (severity := nit) (scope := definition)]
alias assumption_3_kernels := JiaKallusYu.StateModel

/-- Assumption 4 (rapid mixing): one transition contracts the total variation distance by
`e^{−1/t_mix}`. -/
@[paper_result "Assumption 4" (verdict := asStated) (scope := definition)]
alias assumption_4 := JiaKallusYu.StateModel.Contraction

/-- Proposition 1, first display: changing the initial law moves `E[Y_{it}]` by at most
`e^{−t/t_mix}` in the paper's 1-indexed rounds. -/
@[paper_result "Proposition 1 (part 1)" (verdict := asStated)]
alias prop_1_part_1 := JiaKallusYu.StateModel.abs_E_mean_init_le

/-- Proposition 1, first display, for state laws: after `n` transitions the two laws are within
`ρⁿ d_TV(D_i, D'_i)`. -/
@[paper_result "Proposition 1 (part 1)" (verdict := asStated)]
alias prop_1_part_1_state_laws := JiaKallusYu.StateModel.dTV_law_init_le

/-- Proposition 1, second display, is false: with one round and copy chains the effect of the
initial law on the GATE is exactly `ρ` for every number of units, so it has no factor `1/N`. -/
@[paper_result "Proposition 1 (part 2)" (verdict := falseCounterexample) (severity := moderate)]
alias prop_1_part_2_counterexample := JiaKallusYu.Ex22.abs_sub_gate_eq

/-- Lemma 1: the HT terms of units with no common cluster are independent. It uses the
independence of outcomes across units given `W`, which the paper states in its remark on Leung
(2022) but which Definition 2 ("any initial state distribution") leaves out. -/
@[paper_result "Lemma 1" (verdict := asStated) (severity := nit)]
alias lemma_1 := JiaKallusYu.Realization.indepFun_hD

/-- With a shared initial state, which the paper's independence across units excludes, the HT
terms of two units with no common cluster have covariance `1/16`. -/
@[paper_result "Lemma 1" (verdict := asStated) (severity := nit)]
alias lemma_1_needs_independent_starts := JiaKallusYu.Ex28.shared_state_dep_counterexample

/-! ### Section 3: the MSE bound -/

/-- The formula `p_i^min = 2^{−d_Π(i)(1 + ⌈r/ℓ⌉)}` holds for a horizon `T ≥ r + ℓ`; the paper
states no condition on `T`. -/
@[paper_result "Equation (p_min)" (verdict := conditional) (severity := minor)]
alias eq_p_min := JiaKallusYu.Setup.pmin_eq

/-- The formula is a lower bound for every horizon, which is the direction the MSE bounds need. -/
@[paper_result "Equation (p_min)" (verdict := conditional) (severity := minor)]
alias eq_p_min_ge := JiaKallusYu.Setup.pmin_ge

/-- The exposure probability is the arm probability to the number of cluster-by-block cells that
the window meets. -/
@[paper_result "Equation (p_min)" (verdict := conditional) (severity := minor)]
alias eq_p_min_cells := JiaKallusYu.Setup.expProb_eq

/-- With `T = ℓ = r = 1` the window is longer than the horizon and `p_i^min = 1/2`, not `1/4`. -/
@[paper_result "Equation (p_min)" (verdict := conditional) (severity := minor)]
alias eq_p_min_short_horizon := JiaKallusYu.ExPmin.pmin_ne

/-- Theorem 1 with the printed constants, for the paper's model. The printed proof fails: it rests
on Lemmas 6 and 7, which are false, and it counts `r + ℓ` near rounds where there can be
`2(r + ℓ) + 1`. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := moderate)]
alias thm_1 := JiaKallusYu.Realization.mse_le

/-- A bound with explicit terms, for a finite environment, any radius `r` and any design
probability; Theorem 1 is derived from the same pairwise bounds. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := moderate)]
alias thm_1_explicit := JiaKallusYu.Model.mse_le

/-- The explicit bound with the exposure probabilities replaced by their lower bounds. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := moderate)]
alias thm_1_explicit_pmin := JiaKallusYu.Model.mse_le_pmin

/-- With a shared initial state, which the paper's independence across units excludes, the bound
of Theorem 1 fails for `r = 5` and `N ≥ 1624`. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := moderate)]
alias thm_1_needs_independent_starts := JiaKallusYu.ExShared.mse_bound_lt_mse_est

/-- Theorem 1 applied to a two-unit instance with global effect 1 and noise. -/
@[paper_witness "Theorem 1"]
alias witness_thm_1 := JiaKallusYu.GW.mse

/-- The explicit bound applied to a two-unit copy chain with serially correlated states and noise.
-/
@[paper_witness "Theorem 1"]
alias witness_thm_1_explicit := JiaKallusYu.W.mse

/-- Proposition 2: the truncated HT estimator has bias at most `2e^{−r/t_mix}`. -/
@[paper_result "Proposition 2" (verdict := asStated)]
alias prop_2 := JiaKallusYu.Realization.bias_le

/-- Proposition 2 applied to a two-unit instance. -/
@[paper_witness "Proposition 2"]
alias witness_prop_2 := JiaKallusYu.GW.bias

/-- Proposition 3 with the printed constants, for the paper's model. The printed proof fails for
the reasons given at Theorem 1. -/
@[paper_result "Proposition 3" (verdict := asStated) (severity := moderate)]
alias prop_3 := JiaKallusYu.Realization.var_le

/-- A bound with explicit near and far terms, for a finite environment, any radius `r` and any
design probability. -/
@[paper_result "Proposition 3" (verdict := asStated) (severity := moderate)]
alias prop_3_explicit := JiaKallusYu.Model.var_le

/-- Proof step: at most `2(r + ℓ) + 1` rounds lie within `r + ℓ` of a given round. The paper
counts `r + ℓ`. -/
@[paper_result "Proposition 3" (verdict := asStated) (severity := moderate)]
alias prop_3_round_count := JiaKallusYu.card_gap_le

/-- With a shared initial state, which the paper's independence across units excludes, the bound
of Proposition 3 fails for `r = 2` and `N ≥ 755`. -/
@[paper_result "Proposition 3" (verdict := asStated) (severity := moderate)]
alias prop_3_needs_independent_starts := JiaKallusYu.ExShared.var_bound_lt_var_est

/-- Proposition 3 applied to a two-unit instance. -/
@[paper_witness "Proposition 3"]
alias witness_prop_3 := JiaKallusYu.GW.var

/-- The rate of Corollary 4 is not formalized. This is the count its proof uses, with the factor
`D + 1` in place of the printed `D`: `|{i' : i ≁ i'}| ≤ d_Π(i) N_c (D + 1)`. -/
@[paper_result "Corollary 4" (verdict := notFormalized) (severity := nit)]
alias cor_4_count := JiaKallusYu.Setup.card_dep_le

/-- The count with the printed `D` fails at `D = 0`, where every unit still depends on itself. For
`D ≥ 1` the rate is unaffected. -/
@[paper_result "Corollary 4" (verdict := notFormalized) (severity := nit)]
alias cor_4_count_counterexample := JiaKallusYu.card_dep_bound_counterexample

/-! ### Appendices A and B: lemmas -/

/-- Lemma 2: if two treatment paths agree on the neighbourhood over the last `m` rounds, the laws
of `Y_{it}` are within `e^{−m/t_mix}` in total variation. -/
@[paper_result "Lemma 2" (verdict := asStated)]
alias lemma_2 := JiaKallusYu.StateModel.dTV_outcome_le

/-- Lemma 3: `|E[Ŷ^r_{ita}] − E[Y_{it} | W = a·1]| ≤ e^{−r/t_mix}` for each arm. -/
@[paper_result "Lemma 3" (verdict := asStated)]
alias lemma_3 := JiaKallusYu.Realization.perUnit_bias

/-- Lemma 4 with half the printed constant, because no unit is exposed to both arms at once. -/
@[paper_result "Lemma 4" (verdict := asStated) (severity := remark)]
alias lemma_4 := JiaKallusYu.Realization.abs_cov_hD_le

/-- Lemma 5, which is PaperLib's covariance bound: if the conditional law of `U` given `V` is
within `δ` of its marginal law, then `|Cov(g(U), h(V))| ≤ 2δ ‖h(V)‖₁ ‖g(U)‖_∞`. PaperLib's
`tvDist` is twice the paper's distance. -/
@[paper_result "Lemma 5" (verdict := specialization)]
alias lemma_5 := ProbabilityTheory.abs_covariance_comp_le_of_ae_probTvDist_le

/-- Lemma 6 is false: conditioning on `W ∈ A` leaves a shared block's treatment random, and it
moves both outcomes. The covariance is `1/4` against a bound of `1/8`. -/
@[paper_result "Lemma 6" (verdict := corrected) (severity := moderate)]
alias lemma_6_counterexample := JiaKallusYu.Ex73.cov_exceeds_mixing_bound

/-- Lemma 6 also fails at `(i, t) = (i', t')` for a single assignment: noise `±2` gives variance 4
against a bound of 1. -/
@[paper_result "Lemma 6" (verdict := corrected) (severity := moderate)]
alias lemma_6_diagonal_counterexample := JiaKallusYu.Ex73.var_exceeds_diagonal_bound

/-- Lemma 6, repaired: the bound holds given a single assignment, for distinct unit-rounds, and
the covariance is zero across units. -/
@[paper_result "Lemma 6" (verdict := corrected) (severity := moderate)]
alias lemma_6_repaired := JiaKallusYu.Realization.abs_cc_le

/-- Lemma 7 is false: the covariance decays only from the end of the first term's block. It is
`129/2048` against a bound of `64/2048`. -/
@[paper_result "Lemma 7" (verdict := corrected) (severity := moderate)]
alias lemma_7_counterexample := JiaKallusYu.Ex74.cov_hD_exceeds_block_bound

/-- The part of that covariance due to the conditional means is `127/2048`. -/
@[paper_result "Lemma 7" (verdict := corrected) (severity := moderate)]
alias lemma_7_mean_model := JiaKallusYu.Ex74.meanModel_cov_hD_eq

/-- Lemma 7, repaired: `|Cov| ≤ 4ρ^{t'−t}[i = i'] + 8ρ^{t'−t−ℓ}` for `t + ℓ + r ≤ t'`. -/
@[paper_result "Lemma 7" (verdict := corrected) (severity := moderate)]
alias lemma_7_repaired := JiaKallusYu.Realization.abs_cov_hD_le_far

/-! ### Not formalized -/

/-- Corollary 1 and the choice `r*` optimize the bound of Theorem 1 over `r`. This is calculus on
top of `thm_1` and is not formalized. -/
paper_not_formalized "Corollary 1"

/-- Corollary 2 (no interference) is a rate that follows from Corollary 1 by counting dependent
pairs. -/
paper_not_formalized "Corollary 2"

/-- Corollary 3 (pure switchback) is a rate that follows from Corollary 1 with one cluster. -/
paper_not_formalized "Corollary 3"

/-- Corollary 5 is a rate for `κ`-restricted growth graphs with a 3-net clustering. It needs
counts that the paper cites from Ugander et al. (2013), which are not formalized here. -/
paper_not_formalized "Corollary 5"

/-- Corollary 6 is a rate for a spatial grid and needs the grid's dependent-pair count. -/
paper_not_formalized "Corollary 6"

/-- Corollary 7 (a clustering redrawn for each time block) needs the 1-hop-max exposure
probabilities and the independence of far-apart units under that design. The `UganderYin` folder
has versions of both for one period; the switchback version is not formalized here. -/
paper_not_formalized "Corollary 7"

/-- The Hájek estimator, the extensions and the simulations are not formalized. As printed, the
simulation's competition term `min{0.25, max(0.75, x)}` is always `0.25`, so the simulated model
would have no interference; the text describes `max{0.25, min(0.75, x)}`. -/
paper_not_formalized "Extensions and simulations" (severity := minor)

end Paper
end JiaKallusYu
