/-
Index of Shirani, Luo, Overman, Xiong & Bayati, "Can we validate counterfactual estimations in the
presence of general network interference?" (arXiv:2502.01106v2), restricted to the scoped result:
the variance that random spillover strengths add to the difference in means at one step, with no
state evolution and no causal message passing (decision 2026-12-05). The paper's equations are
labelled in LaTeX, not numbered, so they are indexed by those names (`var_endogenous_noise`,
`var_inflation_DM`); the unit-level decomposition rule is Theorem 3. Each result with Lean content
has an alias pointing to the Lean result that formalizes it, in a general form (any weight law with
the given first two moments, any design, any clustering, sparse graphs).
`docs/notes/spillover-heterogeneity-proof-check.md` gives the verdicts. The note finds no error in
the paper's mathematics for the scoped result; the one typo is in §4.2, where eq.
`var_inflation_DM` is called the variance inflation of `τ̂^DM_t` and should be `τ̂^DM_{t+1}`.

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

/-! ### §3: outcome model and assumption -/

/-- §3.2: the outcome model `Y = (A + A_t) g + h + ε` at one step, with `g` independent of the
weights, in general form. -/
@[paper_result "Outcome model" (verdict := asStated)]
alias outcomeModel := spillOutcome
/-- §3.2: any linear estimator has variance of the form `∑ₖ gₖ² ∑ᵢ wᵢ² s²ᵢₖ`. -/
@[paper_result "Outcome model" (verdict := asStated)]
alias outcome_model_linEst := var_linEst_spill
/-- §3.3, the Gaussian interference structure: only the first two moments are used, and every mean
and variance is realized by independent two-point weights. -/
@[paper_result "Assumption (Gaussian interference structure)" (verdict := asStated)]
alias assumption_gaussian := twoPoint_moments

/-! ### §4.2: variance of the difference in means -/

/-- Eq. `var_endogenous_noise`: the per-unit noise `(σ²/N)‖g‖²`, exact at `t = 0`. -/
@[paper_result "Eq. var_endogenous_noise" (verdict := asStated)]
alias eq_var_endogenous_noise := var_linEst_spill_rows
/-- Eq. `var_endogenous_noise`: with constant row variance the DM variance is the noise times
`∑ cᵢ²`. -/
@[paper_result "Eq. var_endogenous_noise" (verdict := asStated)]
alias eq_var_endogenous_noise_rowConst := hetVar_of_rowConst
/-- Eq. `var_inflation_DM`: given the assignment, `(σ²/N)‖g‖²(1/n_T + 1/n_C)`; exact at `t = 0`,
where the paper approximates. -/
@[paper_result "Eq. var_inflation_DM" (verdict := asStated) (severity := remark)]
alias eq_var_inflation_DM := hetVar_dense
/-- Eq. `var_inflation_DM` over the design: `Var = E_z[hetVar] + Var_z(DM under the means)`. -/
@[paper_result "Eq. var_inflation_DM" (verdict := asStated) (severity := remark)]
alias eq_var_inflation_DM_design := var_dim_spill
/-- Eq. `var_inflation_DM` under balanced randomization. -/
@[paper_result "Eq. var_inflation_DM" (verdict := asStated) (severity := remark)]
alias eq_var_inflation_DM_balanced := var_dim_spill_dense_balanced
/-- Eq. `var_inflation_DM` under complete randomization. -/
@[paper_result "Eq. var_inflation_DM" (verdict := asStated) (severity := remark)]
alias eq_var_inflation_DM_complete := var_dim_spill_dense_complete
/-- The weights of the difference in means sum to zero, so a term common to all units cancels. -/
@[paper_result "Cancellation of the mean spillover" (verdict := asStated) (severity := remark)]
alias cancellation_weights := sum_dimWeight_eq_zero
/-- A common term cancels from the difference in means. -/
@[paper_result "Cancellation of the mean spillover" (verdict := asStated) (severity := remark)]
alias cancellation_common := dim_add_common
/-- The mean spillover `μ Ḡ` cancels when `∑ₖ mᵢₖ gₖ` is the same for every unit; with general
`μ^{ij}` it does not. -/
@[paper_result "Cancellation of the mean spillover" (verdict := asStated) (severity := remark)]
alias cancellation_rowConstMean := dim_spill_rowConstMean
/-- `μ` drives the bias: it depends on the mean weights only. -/
@[paper_result "Mean drives bias, variance drives variance" (verdict := asStated)]
alias bias_means := bias_dim_spill
/-- Given the assignment, the mean is the difference in means under the mean weights. -/
@[paper_result "Mean drives bias, variance drives variance" (verdict := asStated)]
alias bias_E_cond := E_dim_spill_cond
/-- The inflation is nonnegative and depends on the variances only. -/
@[paper_result "Mean drives bias, variance drives variance" (verdict := asStated)]
alias variance_only := var_dim_spill_ge
/-- Subtracting `μ Ḡ` does not reduce the variance contribution: `hetVar` does not involve the
means. -/
@[paper_result "Subtracting the mean spillover" (verdict := asStated)]
alias subtract_mean_no_help := var_dim_spill_cond
/-- The per-unit noise `(σ²/N)‖g‖²` does not vanish as `N → ∞`, but the DM inflation is
`Θ(1/N)`: `4σ²‖g‖²/N² ≤ hetVar ≤ 2σ²‖g‖²/(aN)`. -/
@[paper_result "Variance does not vanish" (verdict := asStated) (severity := remark)]
alias variance_not_vanishing := hetVar_dense_bounds
/-- The general order bounds `(∑ᵢ rᵢ)/N² ≤ hetVar ≤ (∑ᵢ rᵢ)/a²` for arms of size at least `a`. -/
@[paper_result "Variance does not vanish" (verdict := asStated) (severity := remark)]
alias variance_order_bounds := ExperimentLib.hetVar_bounds

/-! ### Not formalized -/

/-- State evolution and the Wasserstein bound `c√(t log N / N)` for `t ≥ 1`: these need
approximate message passing, which the scope decision excludes. -/
paper_not_formalized "Theorem 3 (Unit-level decomposition rule)"

/-- `FiniteDesign` has finite support, so a Gaussian weight matrix is not an instance. Every exact
result uses only means, variances and zero covariances, so it applies to any law with those moments;
the CLTs use bounded weights. -/
paper_not_formalized "Gaussian weights as such"

/-- A CLT for DM around its overall mean needs a design CLT for the difference in means under the
mean weights, which the library lacks for the balanced cluster design. `clt_dim_spill_mix`
standardizes by the conditional mean and standard deviation instead. -/
paper_not_formalized "CLT for DM around its overall mean"

/-- The simulation (Figure `dm_simulation`) and the batching and cross-validation methods of
§§4.3 to 5 are outside the scoped result. -/
paper_not_formalized "§4.3 to §5 methods and simulation"

end Paper
end SpilloverHeterogeneity
end ExperimentLib
