# Proof check: variance inflation from random spillover strengths (M34)

**Date:** 2026-12-06
**Source:** Shirani, Luo, Overman, Xiong & Bayati, "Can we validate counterfactual estimations in
the presence of general network interference?", arXiv:2502.01106. I read the LaTeX of §3.2
(outcome specification, eq. `outcome_function_matrix`), §3.3 (Assumption "Gaussian interference
structure"), and §4.2 (Theorem "Unit-level decomposition rule", eqs. `obs_simplified_decomp`,
`var_endogenous_noise`, `var_inflation_DM`, and the discussion after them).

**Scope (decision 2026-12-05).** Only the one-step result: the variance that random spillover
strengths add to the difference in means, generalized from the paper's dense Gaussian matrix to
any weight law with given first two moments, any design, any clustering, and sparse graphs. No
state evolution and no causal message passing.

**Lean files.**

- `ExperimentLib/Papers/SpilloverHeterogeneity/SpilloverHeterogeneity.lean`: exact finite second-moment results.
- `ExperimentLib/Papers/SpilloverHeterogeneity/SpilloverHeterogeneityCLT.lean`: order bounds, consistency, and CLTs.
- `ExperimentLib/Papers/SpilloverHeterogeneity/Witness.lean` (new): a model satisfying every
  hypothesis of the two growing-`N` CLTs.

## Method

- I re-read every definition and theorem statement in the two files against the paper. The files
  had been written by provers that were stopped before review.
- I checked that each hypothesis set is satisfiable. The moment hypotheses already had a witness
  (`twoPoint_moments`). The CLT hypotheses had none, so I added one.
- No file contains `sorry`. I ran `#print axioms` on all 105 declarations in the three files. Every
  one depends on at most `propext`, `Classical.choice`, and `Quot.sound`.
- `lake build ExperimentLib.Papers.SpilloverHeterogeneity.Witness` (which builds both M34 modules)
  succeeds.

## Summary

| Paper result | Verdict | Lean |
|---|---|---|
| Outcome model `Y = (A + A_t) g + h + ε`, one step, `g` independent of `A` | Formalized in general form (any weight law with given means, variances, and zero covariances) | `spillOutcome`, `var_linEst_spill`, `var_dim_spill_cond` |
| Assumption "Gaussian interference structure" (`A_ij ~ N(μ^{ij}/N, σ²/N)`, independent) | Only the first two moments are used; satisfiable for every mean and variance | `twoPoint_moments` |
| Eq. `var_endogenous_noise`: per-unit noise `(σ²/N)‖g‖²` | Correct, and exact (not approximate) at `t = 0` | `var_linEst_spill_rows`, `hetVar_of_rowConst` |
| Eq. `var_inflation_DM`: DM inflation `(σ²/N)‖g‖²(1/n_T + 1/n_C)` | Correct; exact given the assignment at `t = 0` | `hetVar_dense`; over designs: `var_dim_spill`, `var_dim_spill_dense_balanced`, `var_dim_spill_dense_complete` |
| "The global interference term `μ Ḡ_t` cancels in the difference" | Correct when `μ^{ij} ≡ μ` (more generally, when `∑ₖ mᵢₖ gₖ` is the same for every unit) | `dim_spill_rowConstMean`, `dim_add_common`, `sum_dimWeight_eq_zero` (new) |
| "`μ` drives bias, `σ` drives variance" | Correct: the bias depends on the mean weights only, and the inflation on the variances only | `bias_dim_spill`, `E_dim_spill_cond`, `var_dim_spill_ge` |
| "Subtracting `μ Ḡ` does not reduce the variance contribution" | Correct: `hetVar` does not involve the means | `var_dim_spill_cond` |
| "The term `(σ²/N)‖g‖²` does not vanish as `N → ∞`" | Correct for per-unit noise; the DM inflation itself is `Θ(1/N)` | `hetVar_dense_bounds`, `hetVar_bounds` |
| Index in "variance inflation of `τ̂^DM_t`" | Typo: should be `t + 1` | none |
| Theorem "Unit-level decomposition rule" (Wasserstein bound `c√(t log N / N)`) | Not formalized (needs AMP) | none |
| Sparse graph generalization | Extension, not in the paper | `hetVar_graph`, `hetVar_graph_arms`, `E_hetVar_graph_balanced`, `E_hetVar_graph_balanced_split`, `E_hetVar_graph_balanced_half`, `E_hetVar_graph_balanced_sameMsg`, `hetVar_graph_bounds` |
| Reweighting | Extension: no reweighting beats DM when `rᵢ` is constant (dense case), but on a sparse graph a reweighting can remove the term | `reweight_hetVar_ge`, `hetVar_le_reweight`, `reweight_sparse_removes` |
| Asymptotics | Extension: order bounds, Chebyshev consistency, conditional CLT, joint CLT for the conditionally standardized DM | `hetVar_bounds`, `pr_dev_dim_spill_le`, `tendsto_pr_dev_dim_spill`, `E_hetVar_balanced_le`, `clt_dim_spill_cond`, `clt_dim_spill_bounded`, `clt_dim_spill_mix` (new) |
| Outcome noise and unit-level random strengths | Extensions | `var_dim_spill_noise_cond`, `var_dim_unitCoef_cond` |

## Findings

### 1. The paper's derivation is exact at the first step

The paper reaches eq. `var_inflation_DM` by approximating `ξᵢ` as `N(0, 1/N)`. At `t = 0`, with
`Y_0` independent of `A`, no approximation is needed. Given the assignment, rows of `A` are
independent, so `(A g)ᵢ` has variance `(σ²/N)‖g‖²` exactly and the rows are uncorrelated. The
formula then follows from `Var(∑ cᵢ Yᵢ) = ∑ cᵢ² Var(Yᵢ)` and `∑ cᵢ² = 1/n_T + 1/n_C`. The
approximation matters only for `t ≥ 1`, where `g_t` depends on `Y_t` and hence on the same `A`.

### 2. The cancellation of `μ Ḡ` needs row-constant means

The paper states the cancellation for `μ^{ij} ≡ μ`. With general `μ^{ij}`, unit `i`'s mean
spillover is `(1/N)∑ⱼ μ^{ij} gⱼ`, which differs across units and does not cancel. The Lean
statement `dim_spill_rowConstMean` takes the weakest form of the condition: `∑ₖ mᵢₖ gₖ(d)` is the
same for every unit. `bias_dim_spill` covers the general case: the bias is that of DM under the
mean weights, whatever they are.

### 3. "Does not vanish" refers to per-unit noise

Since `‖g‖² ≍ N`, the per-unit noise `(σ²/N)‖g‖²` stays of order one, as the paper says. The
DM inflation multiplies it by `1/n_T + 1/n_C`, so it is `Θ(1/N)` when both arms are a fixed share
of `N`. That is the same order as the observation-noise contribution. `hetVar_dense_bounds` gives
`4σ²‖g‖²/N² ≤ hetVar ≤ 2σ²‖g‖²/(aN)` for arms of size at least `a`.

### 4. Typo

Section 4.2 calls eq. `var_inflation_DM` "the interference-induced variance inflation of
`τ̂^DM_t`". The estimator just defined is `τ̂^DM_{t+1}`.

No errors in the paper's mathematics for the scoped result.

## Changes in this review

- **Header fixes.** The main file's docstring cited a nonexistent `exists_spillWeights`; it now
  cites `twoPoint_moments`. Both files cited a nonexistent `docs/notes/spillover-heterogeneity.md`;
  they now cite this note. The main docstring now states the scope (one step, messages independent
  of the weights) explicitly.
- **New: cancellation.** `sum_dimWeight_eq_zero`, `dim_add_common`, and `dim_spill_rowConstMean`
  formalize the paper's claim that `μ Ḡ` cancels in DM.
- **New: joint CLT.** `clt_dim_spill_mix` lifts the conditional CLT to the joint law of the
  assignment and the weights, for the statistic standardized by its conditional mean and standard
  deviation (`studDim`). The proof applies `clt_dim_spill_bounded` along a worst-case sequence of
  assignments in the design's support, so the convergence is uniform over that support.
- **New: witness.** `Papers/SpilloverHeterogeneity/Witness.lean` gives a model for
  `clt_dim_spill_bounded` (`clt_bounded_witness`) and `clt_dim_spill_mix` (`clt_mix_witness`):
  `N = 2(n + 1)` units, half treated, messages `1`, and independent `±1` diagonal weights. Since
  `clt_dim_spill_bounded` calls `clt_dim_spill_cond`, this covers its hypotheses too.
- **Dependency CLT.** The task suggested `Core/Probability/GrowingDegreeCLT.lean`. The weight entries are
  independent, so the dependency graph has degree 1. Causalean's fixed-degree
  `stein_cdf_clt_of_depGraph` suffices, and the existing proof uses it.

## Not formalized, and why

- **State evolution and the Wasserstein bound** of the decomposition theorem (`t ≥ 1`). These need
  approximate message passing; the scope decision excludes them.
- **Gaussian weights as such.** `FiniteDesign` has finite support, so a Gaussian matrix is not an
  instance. Every exact result uses only means, variances, and zero covariances, so it applies to
  any law with those moments. The CLT results use bounded weights.
- **A CLT for DM around its overall mean.** That needs a design CLT for `E_M[DM | z]`, the
  difference in means under the mean weights. The library has none for the balanced cluster design,
  which is not a product design. `clt_dim_spill_mix` standardizes by the conditional mean and
  standard deviation instead.
- **The paper's simulation (Figure `dm_simulation`)** and the batching and cross-validation
  methods of §§4.3 to 5. These are outside the scoped result.

## Open items

- The parent should add `ExperimentLib.Papers.SpilloverHeterogeneity.Witness` to
  `ExperimentLib.lean` along with the two M34 modules.
- `var_dim_spill_noise_cond` has no nontrivial witness for the joint weight and noise hypotheses;
  zero noise satisfies them, and a product design over weights and noise would give a nontrivial one.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Eq. `var_inflation_DM` | asStated | remark | Not an error: the paper approximates `ξᵢ` as `N(0, 1/N)`, but the formula is exact at `t = 0` (finding 1). The typo `τ̂^DM_t` for `τ̂^DM_{t+1}` in the discussion (finding 4) is a `nit` and is not tagged separately. |
| Cancellation of the mean spillover | asStated | remark | The cancellation needs row-constant means; with general `μ^{ij}` it does not hold (finding 2). |
| Variance does not vanish | asStated | remark | "Does not vanish" holds for the per-unit noise; the DM inflation is `Θ(1/N)` (finding 3). |
