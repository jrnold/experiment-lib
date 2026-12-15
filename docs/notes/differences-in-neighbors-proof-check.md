# Proof check: Peng, Ye & Zheng, "Differences-in-Neighbors for Network Interference in Experiments"

**Date:** 2026-12-06
**Source:** arXiv:2503.02271. I read the LaTeX (main text and the appendix proofs of the
variance theorem and the cluster bias theorem) with the arXiv MCP tools.

**Method.**

- **Read by hand:** Sections 2 to 5 and the appendix proofs.
- **Exact enumeration:** `cluster-randomization/tests/test_exact_differences_in_neighbors.py`
  (12 tests, `fractions.Fraction`). It is not in this worktree; it was committed on the
  `cluster-randomization` branch in 6474a692. All 12 tests pass. Its docstring names a
  `DifferencesInNeighborsCluster.lean` that never existed; the cluster results are in
  `DifferencesInNeighbors.lean`. Two extra checks were run in the scratchpad with the same
  helpers: `E[DN]` against the AOE at `p = 1/3`, and the covariance of two adjacent units.
- **Lean (M36):**
  - `ExperimentLib/Papers/DifferencesInNeighbors/DifferencesInNeighbors.lean`: estimators, the first-order expansion,
    the bias bounds, the block lemma, the cluster estimator, Horvitz–Thompson, and the
    multiplicative model.
  - `ExperimentLib/Papers/DifferencesInNeighbors/DifferencesInNeighborsCLT.lean`: the variance bound, the dependency
    counterexample, and a CLT.
  - `ExperimentLib/Papers/DifferencesInNeighbors/Witness.lean`: witnesses for the main theorems.
  - All three build sorry-free. `#print axioms` on all 140 declarations gives only `propext`,
    `Classical.choice` and `Quot.sound` (one, `lift`, uses none).
  - Not yet imported by `ExperimentLib.lean` or listed in `README.md`.

**Conventions.** Bernoulli(`p`) designs with a common `p ∈ (0, 1)`; potential outcomes
`y i z` indexed by the full assignment; the ATE is `gate y`. The paper's `f_i^b` is
`condOut y i b`, the outcome with `z_i` overwritten by `b`. Smoothness is stated per unit
(`εᵢ`) and only on distinct neighbor pairs, which is weaker than the paper's hypothesis (all
pairs in `[N]`), so the Lean theorems are stronger.

## Summary

  | Result | Verdict | Lean |
  | --- | --- | --- |
  | Eq. DN-p-probability = eq. DN-assignment-view (credit assignment) | Correct | `dn_eq_dnNbr` |
  | Eq. DN-equal-probability (`p = 1/2`) | Correct. It is the HT direct estimator plus Hu–Li–Wager's HT AIE, so `E[DN] = AOE` | `dn_half_eq_ht_add_htAIE`, `dn_half_unbiased_aoe` |
  | Eq. basic-property (moments of `η`, `ξ`) | Correct | `coin_eta`, `coin_abs_eta`, `coin_xi`, `coin_eta_sq`, `coin_xi_sq`, `xi_eq` |
  | §3.3, DN is unbiased for the first-order expansion | Correct, and needs no interference assumption | `E_dn`, `E_dnWeight_mul`, `E_fd_eq_margEffect` |
  | Theorem 1 (`\|ATE − E DN\| ≤ d²ε`) | Correct but loose. Sharp bound `((1−p)² + p²) C(dᵢ, 2) εᵢ`, attained on every graph | `dn_bias_le`, `dn_bias_le_d_sq`, `dn_bias_eq`, `dn_bias_tight`, `abs_taylorRem_le` |
  | Corollary `dn-bias` (`d²δ²L`) | Correct (FTC step checked by hand) | Not formalized; the discrete `ε` form is |
  | Multiplicative model, "`L = O(δ²)`" | **Wrong in the `g(x)` parameterization**; `L = O(1/d²)` and `ε = O(δ²/d²)` | `sdiff_multModel`, `multModel_eps_le` |
  | Low-order polynomial model, bound on `L` | Correct up to missing absolute values and a `≤`/`=` slip in `S_i^k` | Not formalized |
  | HT estimator (§3.1) | **Biased as printed**: the products run over `Nᵢ`, not `Nᵢ ∪ {i}` | `htPrinted_counterexample`; repaired: `htClosed_unbiased`, `E_htEstS` |
  | Theorem `dn-variance` | Rate `O(d⁴/N)` at fixed `p` holds; **the proof's independence claim is false** | `var_dn_le`, `cov_adjacent_counterexample`, `card_depSet_le` |
  | Appendix lemma (cluster block lemma) | Correct, also in absolute value and with weights | `abs_blockDiff_le`, `abs_blockDiff_le_const` |
  | §4, definition of `N_i^C` | **Main text and appendix disagree**; the main-text version is biased | `dnCluster_mainText_bias` |
  | Theorem `thm:dn-cluster-bias` | Correct with the appendix's `N_i^C`; sharper constant | `dnCluster_bias_le`, `dnCluster_bias_le_cut_sq`, `dnCluster_bias_eq`, `abs_sdiff_clusOut_le` |
  | Theorem `thm:dn-cluster-variance` | Not checked in detail | Not formalized |
  | Tables 1 and 2, `Θ` entries | **Only upper bounds are proved.** The DN bias row has a matching worst-case lower bound in `ε` terms | `dn_bias_tight` (DN row only) |
  | §5 small-world rates and optimal cluster sizes | Arithmetic correct (`m* ∝ (δ²N)^{1/3}` for DM, `(δ⁴N)^{1/3}` for DN) | Not formalized |
  | Asymptotic normality | Not in the paper | `dn_clt` (added) |

## Findings

### 1. The printed HT estimator is biased (confirmed)

The paper writes `(1/N) ∑ᵢ (∏_{j ∈ Nᵢ} zⱼ/p − ∏_{j ∈ Nᵢ} (1 − zⱼ)/(1 − p)) Yᵢ`. Under
neighborhood interference its expectation is `(1/N) ∑ᵢ (E[yᵢ(z^{Nᵢ=1})] − E[yᵢ(z^{Nᵢ=0})])`
(`E_htEstS`), which leaves `zᵢ` random. With `yᵢ = zᵢ` on any graph the expectation is `0`
and the ATE is `1` (`htPrinted_counterexample`). With the products over `Nᵢ ∪ {i}` the
estimator is unbiased (`htClosed_unbiased`, through `E_prod_ipw_mul`). Table 1's "bias 0"
holds only for the repaired estimator.

### 2. The main-text `N_i^C` includes the own cluster (confirmed)

§4 defines `N_i^C` as "the set of clusters containing at least one neighbor of node `i`",
which includes `C_i` whenever a neighbor shares `i`'s cluster. The appendix proof says
"we adopt the definition of `N_i^C` such that `C_i ∉ N_i^C`". The two give different
estimators. With the main-text set, `ξᵢ ηᵢ` multiplies the same cluster coin twice, and the
estimator is biased without interference: two adjacent units in one cluster, `yᵢ = zᵢ`, give
`E = 1/p` against `ATE = 1` (`dnCluster_mainText_bias`). The appendix version gives `1`. The
theorem holds with the appendix definition (`nbrClusters`).

### 3. The multiplicative-model claim (confirmed)

The paper's model is `f(z) = c₀ ∏_{j ∈ Nᵢ} (1 + (δ/|Nᵢ|) cᵢⱼ zⱼ)`, and it says `L = O(δ²)`.
In the paper's parameterization `f = g(δz)`, `g(x) = c₀ ∏ (1 + cᵢⱼ xⱼ/|Nᵢ|)`, so
`∂²g/∂xⱼ∂xₖ = c₀ cᵢⱼ cᵢₖ/|Nᵢ|² ∏_{l ≠ j,k} (1 + cᵢₗ xₗ/|Nᵢ|)` (by hand). On `[0, δ]^N` this is
`O(c²e^{δc}/d²)`: it does not shrink with `δ`. The `δ²` enters through Corollary `dn-bias`.
The correct statement is `ε = δ²L = O(δ²/d²)`. Lean proves the exact second difference
`Δⱼₖ f = c₀ aⱼ aₖ ∏_{l ≠ j,k} (1 + aₗ zₗ)` (`sdiff_multModel`) and, for `|aₗ| ≤ δc/d`,
`|Δⱼₖ f| ≤ |c₀| (δc/d)² e^{δc}` (`multModel_eps_le`). So `d²ε ≤ |c₀|(δc)² e^{δc}` and the
bias bound does not grow with the degree. The continuous `L` is not formalized.

### 4. The `Θ` entries of Tables 1 and 2 are upper bounds only (confirmed)

Theorem 1, Theorem `dn-variance`, and Theorems `thm:dn-cluster-bias` and
`thm:dn-cluster-variance` are all `≤` or `O` statements. Nothing in the paper proves a lower
bound for any `Θ` entry (DM bias `Θ(dδ)`, DN bias `Θ(d²δ²)`, HT variance `Θ(2^d/N)`, and the
cluster rows). Lean supplies one: for the outcome `fᵢ¹ = ε C(Tᵢ, 2)`, `fᵢ⁰ = −ε C(Tᵢ, 2)`
(`Tᵢ` the number of treated neighbors), which satisfies neighborhood interference and
`|Δⱼₖ fᵢᵇ| = |ε|`, the bias is exactly `(1/N) ∑ᵢ ((1 − p)² + p²) C(dᵢ, 2) ε` on every graph
(`dn_bias_tight`). So the worst-case DN bias over `ε`-smooth outcomes is `Θ(d²ε)` for regular
graphs. Its `δ` form needs `ε = Θ(δ²)`, which depends on the outcome class. The other `Θ`
entries are not formalized.

### 5. Theorem 1 is loose by a factor of at least 2

The proof bounds the Taylor remainder by `(a − p)ᵀ H(p′)(a − p)`. The Lagrange remainder is
`½ (a − p)ᵀ H(p′)(a − p)`, and the sum over ordered pairs `j ≠ k` double-counts. The sharp
bound is `((1 − p)² + p²) C(dᵢ, 2) εᵢ` (`dn_bias_le`), at most `d²ε/2`; at `p = 1/2` it is
`d(d − 1)ε/4`. The Lean proof avoids the mean-value step: `F^b` is multilinear, and inserting
one coordinate at a time gives an exact identity (`taylorRem_insert`): the remainder grows by
`(b − p)² ∑_{j ∈ S} E[Δⱼₖ f]`. This is harmless for the paper's conclusion.

### 6. The variance proof's dependency claim is false (new)

The proof of Theorem `dn-variance` says the covariance of the terms of `i` and `j` vanishes
"if `i` and `j` do not share any neighbor nodes", and counts `|Mᵢ| ≤ d²`. Term `i` depends on
the coins of `{i} ∪ Nᵢ`, so adjacent units are dependent even with no common neighbor. On one
edge (`N₀ ∩ N₁ = ∅`) with `yᵢ = zᵢ` and `p = 1/2`, `Cov(term₀, term₁) = 3`
(`cov_adjacent_counterexample`; also `8` at `p = 1/3` by enumeration). The correct condition is
that the closed neighborhoods meet, and there are at most `(d + 1)²` such `j`
(`card_depSet_le`). With that count and `|termᵢ| ≤ (d + 1)κ²Y`, `κ = 1/p + 1/(1 − p)`, Lean
proves `Var(DN) ≤ (d + 1)⁴ κ⁴ Y²/N` (`var_dn_le`). That is the paper's order in `d` and `N` at
fixed `p`. The paper's finer `p` dependence (`d³/(p(1 − p)) + d/(p(1 − p))²`) is not
reproduced, because the proof sketch does not give enough detail to check it.

### 7. `E[DN]` equals the AOE only at `p = 1/2` (observation)

At `p = 1/2`, DN is the sum of two HT estimators and is unbiased for Hu, Li &
Wager's `τ_AOE = τ_INF` (`dn_half_unbiased_aoe`). For other `p` the first-order terms have
weights `(1 − p, p)` on `(∂f¹, ∂f⁰)`, while the AOE has `(p, 1 − p)`. Exact enumeration at
`p = 1/3` found `E[DN] ≠ AOE` in 15 of 20 random graphs. For `yᵢ = zᵢ zⱼ` on one edge,
`E[DN] = 1 = ATE` while `AOE = 2p`. This is not an error in the paper, which targets the ATE.

### 8. Minor

- The low-order polynomial bound `L ≤ ∑ₖ δ^{k−2} ∑_S c_{k,S}` needs `|c_{k,S}|`, and
  `S_i^k` is defined with `|S| ≤ k` but described as "size `k` subsets".
- Theorem 1 asks for smoothness on all pairs `j, k ∈ [N]`; only distinct neighbor pairs of
  `i` are used. The Lean hypothesis is the weaker one.
- The appendix lemma is stated one-sided (`≤ mn·Lδ²`); its induction works in absolute value,
  and Lean proves that version with arbitrary pair weights (`abs_blockDiff_le`).

## Asymptotics

The paper states no limit theorem; its asymptotic content is the `O(·)` rates, which the
finite-sample bounds above cover. `dn_clt` adds asymptotic normality: for `N = n + 1` units,
fixed `p`, outcomes bounded by `Y` with neighborhood interference, degrees `dₙ` with
`(dₙ + 1)¹⁴/N → 0`, and `sd(√N · DN) ≥ σ_min > 0`, the CDF of `(DN − E DN)/sd(DN)` converges
to `Φ`. The proof uses the growing-degree dependency-graph CLT of `Core/Probability/GrowingDegreeCLT.lean`
with dependency neighborhoods of size `(dₙ + 1)²` and summands of size `(dₙ + 1)κ²Y/(σ_min√N)`.
The exponent 14 comes from the second Stein rate `m²NB³ ∝ (d + 1)⁷/√N` and is not tuned.

## Witnesses

`Papers/DifferencesInNeighbors/Witness.lean`:

- The triangle with the extremal outcome satisfies the hypotheses of `dn_bias_le_d_sq`
  (`dn_bias_le_d_sq_witness`), and its bias is `((1 − p)² + p²) ε ≠ 0` (`dn_bias_k3`).
- Singleton clusters on the triangle (cut degree 2) satisfy `dnCluster_bias_le_cut_sq`
  (`dnCluster_bias_witness`), and the corrected HT estimator is unbiased there
  (`htClosed_witness`).
- `dn_clt_witness`: `n + 1` units, no edges, `yᵢ = zᵢ`; `Var(√N · DN) = (1 − p)/p` at every
  `n` (`var_sqrt_dn_empty`). It has no interference, so it shows only that the hypotheses are
  jointly satisfiable, not that they hold with growing degree.

## Not formalized, and why

- **Corollary `dn-bias`** (from a bound `L` on continuous second derivatives to `ε = δ²L`).
  It needs calculus on `g : [0, δ]^N → ℝ`; the hand check is two lines of the FTC. The
  discrete `ε` statements carry the content.
- **Theorem `thm:dn-cluster-variance`.** The `var_dn_le` argument transfers to cluster coins,
  with dependency sets built from cluster neighborhoods; not done in this milestone.
- **The other `Θ` lower bounds** (DM bias, HT variance, cluster rows). The paper proves none of
  them.
- **§5, small-world networks.** The rates are `Õ` statements about a random graph model
  (Watts–Strogatz rewiring); there is no random-graph layer here. The RMSE-optimal cluster
  sizes were checked by hand.
- **The sharper `p` dependence of Theorem `dn-variance`.**
- **§6 experiments.**

## Open items

- Wire the three modules into `ExperimentLib.lean` and `README.md` (parent).
- Cluster variance bound and a cluster CLT.
- A CLT witness with growing degree and interference (needs a variance lower bound for a
  growing family, as in `Papers/JiangWang/Witness.lean`).
- Copy the Python mirror into this project's tests if the mirrors move here.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| HT estimator | corrected | major | The printed estimator (products over `Nᵢ`) is biased: with `yᵢ = zᵢ` its expectation is `0` and the ATE is `1`. Table 1's "bias 0" holds only for the repaired estimator, so a reader who implements the printed formula gets a biased estimate. |
| Multiplicative outcome model | corrected | moderate | The claim `L = O(δ²)` is wrong in the `g(x)` parameterization (`L = O(1/d²)`, `ε = O(δ²/d²)`). The conclusion that the bias bound does not grow with the degree survives, and is stronger. |
| Theorem 2 | partialProof | moderate | The proof's independence claim is false (`cov_adjacent_counterexample`), so the dependency count is `(d + 1)²`, not `d²`. The rate in `d` and `N` at fixed `p` holds; the paper's finer `p` dependence is not reproduced. |
| §4 definition of `N_i^C` | corrected | moderate | The main text and the appendix define `N_i^C` differently, and the main-text version is biased even without interference (`dnCluster_mainText_bias`). Theorem 3 holds with the appendix's. |
| Tables 1 and 2 | partialProof | minor | The `Θ` entries are only upper bounds in the paper; Lean supplies the lower bound for the DN bias row (`dn_bias_tight`). An overclaim, not a wrong bound. |
| Low-order polynomial model | notFormalized | nit | Missing absolute values and a `≤`/`=` slip in `S_i^k`. |
| Lemma 1 | asStated | nit | Stated one-sided; the induction works in absolute value, which is what Lean proves. |
| Theorem 1, Theorem 3 | asStated | remark | Not errors: Theorem 1 is loose by a factor of at least 2 (finding 5), Theorem 3 has a sharper constant. |
