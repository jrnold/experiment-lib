/-
Index of Shirani, Luo, Overman, Xiong & Bayati, "Can we validate counterfactual estimations in the
presence of general network interference?" (arXiv:2502.01106v2), restricted to the scoped result:
the variance that random spillover strengths add to the difference in means at one step, with no
state evolution and no causal message passing (decision 2026-12-05). Labels follow v2, which numbers
theorems and equations by section; two equations are also indexed by their LaTeX labels,
`var_endogenous_noise` (4.6) and `var_inflation_DM` (4.7).
`docs/notes/spillover-heterogeneity-proof-check.md` gives the verdicts. In short: (4.7) is exact
when the messages and direct terms of the period do not depend on the interference matrix, and
otherwise leaves out noise carried over from earlier periods; Proposition 3.1, which is not
formalized, fails as printed in three ways, checked by exact computation in the mirror test.

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`).

Not tagged: the extensions that have no counterpart in the paper (sparse-graph variances,
reweighting, order bounds, consistency, the conditional and joint CLTs, outcome noise and
unit-level random strengths, and the witnesses `clt_bounded_witness` and `clt_mix_witness` for the
CLTs).
-/
module

public import ExperimentLib.Papers.SpilloverHeterogeneity.SpilloverHeterogeneity
public import ExperimentLib.Papers.SpilloverHeterogeneity.SpilloverHeterogeneityCLT
public import ExperimentLib.Papers.SpilloverHeterogeneity.Dynamic
public import ExperimentLib.Papers.SpilloverHeterogeneity.Witness
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace SpilloverHeterogeneity
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title :=
    "Can we validate counterfactual estimations in the presence of general network interference?"
  authors := ["Sadegh Shirani", "Yuwei Luo", "William Overman", "Ruoxuan Xiong", "Mohsen Bayati"]
  arxiv := "2502.01106"
  arxivVersion := 2
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/spillover-heterogeneity-proof-check.md"
  folders := ["ExperimentLib/Papers/SpilloverHeterogeneity"]
  source := .latex
  review := .rederivation

/-! ### §3: outcome model and assumption -/

/-- Eq. (3.2): the recursion
`Y_{t+1} = (A + B_t) g_t(Y_t, W_{t+1}, X) + h_t(Y_t, W_{t+1}, X) + ε_t` from given initial
outcomes, for treatments of any type. -/
@[paper_result "Outcome model" (verdict := asStated) (scope := definition)]
alias outcomeModel := outcomePath
/-- One period of eq. (3.2) is `spillOutcome`, the form the one-step results use, with the
realized messages and direct terms. -/
@[paper_result "Outcome model" (verdict := asStated) (scope := definition)]
alias outcomeModel_period := outcomePath_succ
/-- For fixed estimator weights `w`, uncorrelated entries with variances `s²`, messages free of
the entries, and no outcome noise, `∑ᵢ wᵢ Yᵢ` has variance `∑ₖ gₖ² ∑ᵢ wᵢ² s²ᵢₖ`. -/
@[paper_result "Outcome model" (verdict := asStated) (scope := definition)]
alias outcome_model_linEst := var_linEst_spill
/-- Assumption 3.1 is not stated in Lean. The results here use only the first two moments of the
weights, and independent two-point weights realize any means and any nonnegative variances. -/
@[paper_result "Assumption (Gaussian interference structure)" (verdict := notFormalized)
  (scope := definition)]
alias assumption_gaussian := twoPoint_moments

/-! ### §4.2: variance of the difference in means -/

/-- Eq. (4.6): unit `i`'s centred spillover has variance `(σ²/N)‖g_t‖²` at any period whose
messages `g_t` do not depend on the interference matrix, so always at `t = 0`. For other periods
the paper's claim is approximate and rests on Theorem 4.2, which is not formalized. -/
@[paper_result "Eq. var_endogenous_noise" (verdict := conditional)]
alias eq_var_endogenous_noise := var_networkNoise
/-- One unit's outcome at one step has variance `∑ₖ gₖ² s²ᵢₖ` over uncorrelated weights with
variances `s²`. -/
@[paper_result "Eq. var_endogenous_noise" (verdict := conditional)]
alias eq_var_endogenous_noise_outcome := var_unit_spill
/-- When weights in different rows are uncorrelated, each unit's spillover enters a linear
estimator like independent unit noise: the variance is `∑ᵢ wᵢ² Var(∑ₖ Mᵢₖ gₖ)`. -/
@[paper_result "Eq. var_endogenous_noise" (verdict := conditional)]
alias eq_var_endogenous_noise_rows := var_linEst_spill_rows
/-- An identity for the formula `hetVar`: when `∑ₖ gₖ² s²ᵢₖ = r₀` for every unit and both arms are
nonempty, it equals `r₀ (1/n_T + 1/n_C)`. -/
@[paper_result "Eq. var_endogenous_noise" (verdict := conditional)]
alias eq_var_endogenous_noise_rowConst := hetVar_of_rowConst
/-- Eq. (4.7) holds exactly, given the assignment, at any period whose messages `g_t` and direct
terms `h_t` do not depend on the interference matrix. The printed formula, which the paper calls
approximate, omits the noise carried in through `h_t(Y_t)` at later periods. -/
@[paper_result "Eq. var_inflation_DM" (verdict := conditional) (severity := moderate)]
alias eq_var_inflation_DM := var_dim_outcomePath
/-- Eq. (4.7) at `t = 0`, where the condition always holds, so the paper's approximation is exact.
-/
@[paper_result "Eq. var_inflation_DM" (verdict := conditional) (severity := moderate)]
alias eq_var_inflation_DM_first := var_dim_outcomePath_one
/-- The condition is needed. With a persistent matrix, `N = 4`, `σ² = 3`, `g_t = W_{t+1}`, and
`h_t = Y_t`, the difference in means at time 2 has variance `9/2`, and eq. (4.7) gives `3/2`. -/
@[paper_result "Eq. var_inflation_DM" (verdict := conditional) (severity := moderate)]
alias eq_var_inflation_DM_counterexample := var_inflation_DM_counterexample
/-- In the same model with equal treatments in both periods, the variance is four times eq. (4.7)
for every `N`, so the omission is not a small-sample effect. -/
@[paper_result "Eq. var_inflation_DM" (verdict := conditional) (severity := moderate)]
alias eq_var_inflation_DM_carried_const := var_dim_carried_const
/-- Eq. (4.7) over a design, for one step and any weight variances:
`Var = E_z[hetVar] + Var_z(DM under the mean weights)`. -/
@[paper_result "Eq. var_inflation_DM" (verdict := conditional) (severity := moderate)]
alias eq_var_inflation_DM_design := var_dim_spill
/-- One step under balanced cluster randomization: `(σ²/N)(1/n_T + 1/n_C)` times the design
average of `‖g‖²`, plus the variance of the difference in means under the mean weights. -/
@[paper_result "Eq. var_inflation_DM" (verdict := conditional) (severity := moderate)]
alias eq_var_inflation_DM_balanced := var_dim_spill_dense_balanced
/-- One step under complete randomization of units: `(σ²/N)(1/n_T + 1/n_C)` times the design
average of `‖g‖²`, plus the variance of the difference in means under the mean weights. -/
@[paper_result "Eq. var_inflation_DM" (verdict := conditional) (severity := moderate)]
alias eq_var_inflation_DM_complete := var_dim_spill_dense_complete
/-- The weights of the difference in means sum to zero. -/
@[paper_result "Cancellation of the mean spillover" (verdict := asStated)]
alias cancellation_weights := sum_dimWeight_eq_zero
/-- A term common to all units cancels from the difference in means. -/
@[paper_result "Cancellation of the mean spillover" (verdict := asStated)]
alias cancellation_common := dim_add_common
/-- The mean spillover cancels when `∑ₖ mᵢₖ gₖ` is the same for every unit, which the paper's
`μ^{ij} ≡ μ` gives. -/
@[paper_result "Cancellation of the mean spillover" (verdict := asStated)]
alias cancellation_rowConstMean := dim_spill_rowConstMean
/-- At one step the bias for the global effect is the bias under the mean weights: the weight
variances do not enter. -/
@[paper_result "Mean drives bias, variance drives variance" (verdict := conditional)]
alias bias_means := bias_dim_spill
/-- The same for the contrast of any two treatment vectors. -/
@[paper_result "Mean drives bias, variance drives variance" (verdict := conditional)]
alias bias_tte := bias_dim_tte
/-- With a common mean spillover `b(d)` (the paper's `μ Ḡ`), ignoring it costs the change in `b`
between the two treatment vectors. -/
@[paper_result "Mean drives bias, variance drives variance" (verdict := conditional)]
alias bias_rowConst := bias_dim_tte_rowConst
/-- Given the assignment, the mean over the weights is the difference in means under the mean
weights. -/
@[paper_result "Mean drives bias, variance drives variance" (verdict := conditional)]
alias bias_E_cond := E_dim_spill_cond
/-- At one step the variance added to that under the mean weights is `E_z[hetVar]`, in which the
mean weights do not appear. -/
@[paper_result "Mean drives bias, variance drives variance" (verdict := conditional)]
alias variance_added := var_dim_added
/-- The variance under the mean weights is at most the total variance. -/
@[paper_result "Mean drives bias, variance drives variance" (verdict := conditional)]
alias variance_only := var_dim_spill_ge
/-- Subtracting a term common to all units, such as `μ Ḡ_t`, leaves the variance of the difference
in means unchanged at every period, whatever the outcomes depend on. -/
@[paper_result "Subtracting the mean spillover" (verdict := asStated) (severity := remark)]
alias subtract_common := var_dim_sub_common
/-- It leaves the difference in means itself unchanged, so it cannot reduce that estimator's bias.
The paper says that subtracting reduces bias without naming an estimator. -/
@[paper_result "Subtracting the mean spillover" (verdict := asStated) (severity := remark)]
alias subtract_common_estimate := dim_sub_common
/-- At one step with general means, the variance over the weights given the assignment is
`hetVar`, which involves neither the means nor the weight-free part of the outcomes. -/
@[paper_result "Subtracting the mean spillover" (verdict := asStated) (severity := remark)]
alias subtract_mean_no_help := var_dim_spill_cond
/-- The per-unit noise `(σ²/N)‖g‖²` tends to `σ² c > 0` when `σ² > 0` and `‖g‖²/N → c > 0`. The
claim is about one unit's outcome; the inflation of the difference in means is of order `1/N`. -/
@[paper_result "Variance does not vanish" (verdict := asStated) (severity := remark)]
alias variance_not_vanishing := tendsto_unit_noise
/-- The same limit for the variance of one unit's outcome over the weights at one step. -/
@[paper_result "Variance does not vanish" (verdict := asStated) (severity := remark)]
alias variance_not_vanishing_unit := tendsto_var_unit_spill
/-- The difference-in-means term is of order `1/N` with both arms a fixed share of `N`:
`4σ²‖g‖²/N² ≤ hetVar ≤ 2σ²‖g‖²/(aN)` for arms of size at least `a`. -/
@[paper_result "Variance does not vanish" (verdict := asStated) (severity := remark)]
alias variance_dim_bounds := hetVar_dense_bounds
/-- The same for any weight variances: `(∑ᵢ rᵢ)/N² ≤ hetVar ≤ (∑ᵢ rᵢ)/a²`, `rᵢ = ∑ₖ gₖ² s²ᵢₖ`. -/
@[paper_result "Variance does not vanish" (verdict := asStated) (severity := remark)]
alias variance_order_bounds := ExperimentLib.hetVar_bounds

/-! ### Witnesses -/

/-- A path of eq. (3.2) with two units, always treated, in which every outcome grows by one each
period. -/
@[paper_witness "Outcome model"]
alias witness_outcomePath := Witness.SpilloverHeterogeneity.outcomePath_example
/-- The paper's simulated messages `g_t = W_{t+1}` meet the condition for eq. (4.6) at every
period. -/
@[paper_witness "Eq. var_endogenous_noise"]
alias witness_networkNoise := Witness.SpilloverHeterogeneity.networkNoise_simulation
/-- The paper's simulated model (`g_t = W_{t+1}`, `h_t = 1 − 1.2 W_{t+1}`) meets the condition for
eq. (4.7) at every period, for any `N`, `μ`, and `σ² ≥ 0`. -/
@[paper_witness "Eq. var_inflation_DM"]
alias witness_simulation := Witness.SpilloverHeterogeneity.var_dim_simulation
/-- Messages `1` and `σ² = 1` on `2(n + 1)` units. -/
@[paper_witness "Variance does not vanish"]
alias witness_unit_noise := Witness.SpilloverHeterogeneity.unit_noise_witness
/-- The same units with independent two-point weights of variance `1/N`. -/
@[paper_witness "Variance does not vanish"]
alias witness_var_unit := Witness.SpilloverHeterogeneity.var_unit_spill_witness

/-! ### Not formalized -/

/-- Outside the scope, and false as printed; checked by exact computation in the mirror test and
by hand, not in Lean. (i) Eq. (3.6) puts the factor `M + M_t` in the coefficient `λ` of the
interaction term, but that term belongs to `h_t`, which eq. (3.2) does not multiply by the
interference matrix. (ii) Eq. (3.7) replaces the average of `Y_t W_{t+1}` by the product of
averages, which fails under staggered rollout (`1/4` against `3/16`). (iii) Two distinct treatment
probabilities do not identify the four coefficients of Algorithm 1. -/
paper_not_formalized "Proposition 3.1" (severity := moderate)

/-- State evolution and the Wasserstein bound `c√(t log N / N)` for `t ≥ 1`: these need
approximate message passing, which the scope decision excludes. -/
paper_not_formalized "Theorem 4.2 (Unit-level decomposition rule)"

/-- `FiniteDesign` has finite support, so a Gaussian weight matrix is not an instance. Every exact
result uses only means, variances and zero covariances, so the same algebra applies to any law
with those moments; the CLTs use bounded weights. -/
paper_not_formalized "Gaussian weights as such" (scope := definition)

/-- The paper states no such theorem. It would need a design CLT for the difference in means under
the mean weights; PaperLib has one for complete randomization with fixed potential outcomes, not
with spillovers or for the balanced cluster design. `clt_dim_spill_mix` standardizes by the
conditional mean and standard deviation instead. -/
paper_not_formalized "CLT for DM around its overall mean" (scope := noClaim)

/-- The simulation (Figure `dm_simulation`) and the batching and cross-validation methods are
outside the scoped result. -/
paper_not_formalized "§4.2 simulation and §4.3 to §5 methods" (scope := noClaim)

/-- `asmp:Stable Interference Pattern`, convergent interference pattern. Outside the scoped
result; not checked. -/
paper_not_formalized "Assumption 3.2" (scope := definition)

/-- `thm:consistency_informal`, the informal consistency statement. Outside the scoped result; not
checked. -/
paper_not_formalized "Theorem 3.1" (scope := imprecise)

/-- `asmp:SE_decomposition`, weakly additive time trend. Outside the scoped result; not checked.
-/
paper_not_formalized "Assumption 3.3" (scope := definition)

/-- State evolution for subpopulations. Outside the scoped result; not checked. -/
paper_not_formalized "Theorem 4.1"

/-- `crl:SampleMean_decomposition`, the subpopulation-level decomposition rule. Outside the scoped
result; not checked. -/
paper_not_formalized "Corollary 4.1"

/-- `asmp:apndx_Gaussian Interference Matrice`, Assumption 3.1 with the means moved out. Outside
the scoped result; not checked. -/
paper_not_formalized "Assumption B.1" (scope := definition)

/-- `asmp:BL`, regularity conditions for state evolution. Outside the scoped result; not checked.
-/
paper_not_formalized "Assumption B.2" (scope := definition)

/-- `asmp:weak_limits`, weak limits of the model's inputs. Outside the scoped result; not checked.
-/
paper_not_formalized "Assumption B.3" (scope := definition)

/-- `lm:outcome_decomposition`, a step in the proof of Theorem 4.2. Outside the scoped result; not
checked. -/
paper_not_formalized "Lemma B.1"

/-- `lm:new_IM_distribution`, a step in the proof of Theorem 4.2. Outside the scoped result; not
checked. -/
paper_not_formalized "Lemma B.2"

/-- `lm:apndx_outcome_decomposition`, a step in the proof of Theorem 4.2. Outside the scoped
result; not checked. -/
paper_not_formalized "Lemma B.3"

/-- `thm:Batch_SE`, the formal state evolution for subpopulations. Outside the scoped result; not
checked. -/
paper_not_formalized "Theorem B.1"

/-- `lm:conditional dist of IM`, a step in the proof of Theorem B.1. Outside the scoped result;
not checked. -/
paper_not_formalized "Lemma B.4"

/-- `lm:conditional dist of outcome`, a step in the proof of Theorem B.1. Outside the scoped
result; not checked. -/
paper_not_formalized "Lemma B.5"

/-- `lm:Big lemma`, the main induction for Theorem B.1. Outside the scoped result; not checked. -/
paper_not_formalized "Lemma B.6"

/-- `cl:alpha is bounded`, a step in the proof of Theorem B.1. Outside the scoped result; not
checked. -/
paper_not_formalized "Corollary B.1"

/-- `lm:finite variance`, a step in the proof of Theorem B.1. Outside the scoped result; not
checked. -/
paper_not_formalized "Lemma B.7"

/-- `asmp:independent_interference_mean`. Outside the scoped result; not checked. -/
paper_not_formalized "Assumption C.1" (scope := definition)

/-- `asmp:continuous_parameterization`. Outside the scoped result; not checked. -/
paper_not_formalized "Assumption C.2" (scope := definition)

/-- `asmp:affine_functions`. Outside the scoped result; not checked. -/
paper_not_formalized "Assumption C.3" (scope := definition)

/-- `asmp:consistent_parameter_estimation`. Outside the scoped result; not checked. -/
paper_not_formalized "Assumption C.4" (scope := definition)

/-- `asmp:all_control_initialization`. Outside the scoped result; not checked. -/
paper_not_formalized "Assumption C.5" (scope := definition)

/-- `thm:consistency`, the formal consistency theorem. Outside the scoped result; not checked. -/
paper_not_formalized "Theorem C.1"

/-- `prp:BRD_consistency`, consistency of least squares when `X'X` is invertible. Outside the
scoped result; not checked. -/
paper_not_formalized "Proposition C.1"

/-- `asmp:additive_baseline`. Outside the scoped result; not checked. -/
paper_not_formalized "Assumption D.1" (scope := definition)

/-- `thm:SLLN`, a strong law used in the appendix proofs. Outside the scoped result; not checked.
-/
paper_not_formalized "Theorem E.1"

/-- `thm:SLLN-2`, a strong law used in the appendix proofs. Outside the scoped result; not
checked. -/
paper_not_formalized "Theorem E.2"

/-- `lm:Gap_with_Gaussian_vector`, an auxiliary bound. Outside the scoped result; not checked. -/
paper_not_formalized "Lemma E.1"

/-- `lm:Gap_with_Gaussian`, an auxiliary bound. Outside the scoped result; not checked. -/
paper_not_formalized "Lemma E.2"

end Paper
end SpilloverHeterogeneity
end ExperimentLib
