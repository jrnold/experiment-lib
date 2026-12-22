# Proof check: Harshaw, Sävje, Eisenstat, Mirrokni & Pouget-Abadie, "Design and analysis of bipartite experiments under a linear exposure-response model" (arXiv:2103.06392)

Lean: `ExperimentLib/Papers/Harshaw/` (namespaces `ExperimentLib.Harshaw` and, for the
B-series files moved from the bipex repository, `Bipartite`). JRN-696 moved the B-series from
`Papers/Bipartite/` into this folder, and its paper-independent model (`BGraph`, ERL, the
pairwise variance estimator, cluster-design exposure moments) to `Core/Model/Bipartite.lean`,
`Core/Model/BipartiteERL.lean`, `Core/Model/BipartiteVarianceEst.lean` and
`Core/Exposure/BipartiteCluster.lean`; qualified names did not change. Sorry-free; `#print axioms` on the 70 aliases shows only
`propext`, `Classical.choice` and `Quot.sound`. Built by the `ExperimentLib.Papers.Harshaw.+`
glob in `lakefile.toml`; `ExperimentLib.lean` does not import it. `Paper.lean` indexes the
numbered results, Assumption 4 and the remarks with Lean content by the paper's numbering
(`Paper.thm_4_3`, `Paper.lemma_B_4`, ...). Python mirror: `tests/test_exact_harshaw.py` (exact `Fraction` enumeration of
independent cluster designs on random small graphs).

Source: arXiv v3 (submitted 2021-12-01), LaTeX source, licence CC BY 4.0. Section and result
numbers below are v3's. Theorem environments are numbered within sections (`macros.tex`:
`\newtheorem{thm}{Theorem}[section]`, with `prop` and `lemma` sharing the counter); Appendix C
restates Prop 7.1 with the separate `manualprop` environment, so its own two propositions are
Prop C.1 (Exposure-Spread) and Prop C.2 (the CS reformulation). There is no Prop C.3. The B-series files call Thm 5.3 "Thm 5.2" in places; this note uses v3's
numbers throughout.

## Summary

The estimator theory is sound in its main lines. ERL is unbiased (Thm 4.1, and Thm 6.1 for
arbitrary responses), its MSE bound (Thm 4.2) holds as printed and sharpens by a factor
`d_out`, and the CLT (Thm 4.3) holds under the printed growth condition. Here it gets an explicit
finite-sample Kolmogorov bound from Rinott's dependency-graph theorem, uniform in the threshold,
and the paper's own Wasserstein argument through Lemma A.4 is proved beside it. The design results (Prop 7.1, Prop C.1) hold, and
elementary guarantees for an abstraction of Algorithm 1 (move test, monotonicity, no infinite
chain of improving moves) are proved.

The variance-estimation section has several errors, most of them found in the B-series and
re-indexed here. Thm 5.1 is false for general designs and true for independent cluster designs;
the printed diagonal coefficient `b_ii` has the wrong sign; Prop 5.2 holds with its
printed `O(|𝓔|/n)` rate once a slip in the definition of `𝓔` is read as intended, but the argument
for it is wrong, since the off-diagonal fallback is not conservative term by term; the Thm 5.3 rate is false as printed;
and the growth conditions of Cor 5.4 and Lemma B.5 have `d_div` and `d_out` transposed. Each is
repaired in Lean. New in this pass: Lemma B.2's bound holds but its counting argument does not
count the right pairs, and, for exposures in `[0, 1]`, Lemma B.3's coefficients satisfy
`|a| + |b| + |c| ≤ 1/(2Δ)`.

## Setting as formalized

`Core/Model/Bipartite.lean` and `Core/Exposure/BipartiteCluster.lean`.

- **Graph.** `BGraph O D`: weights `wᵢⱼ ≥ 0` from outcome units `O` to diversion units `D` with
  row sums 1; exposures `xᵢ(z) = ∑ⱼ wᵢⱼ zⱼ`. Linear responses `linY x α β`, `yᵢ = αᵢ + βᵢ xᵢ`.
- **Design.** `cdesign p`: independent Bernoulli(`p`) treatments of the clusters `clus : D → C`;
  `G.xc clus` is the exposure under it. It is definitionally the product design that PaperLib's
  dependency-graph machinery uses.
- **Estimator.** `tauI P X Y i = yᵢ (xᵢ − E xᵢ)/Var xᵢ`, `erl` its mean over `O`.
- **Dependency.** `G.dep clus i`: the outcome units sharing a cluster with `i`; `G.supp clus i`:
  the clusters `i` touches. Degrees `outdeg`, `divdeg`; cluster size bound `κ`.
- **Asymptotics.** `BipSeq`: a sequence of graphs, clusterings, `p`, `α`, `β`, with `P`, `X`,
  `Y`, `est`, `tau`, `V`, `vhat`. Convergence in probability is Causalean's `TendstoInProb`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Prop 3.1 | ATTE = mean slope under linearity | Holds | `Bipartite.atte_linear` |
| Thm 4.1 | ERL unbiased | Holds | `Bipartite.erl_unbiased`, `E_erl_linear` |
| Lemma A.1 | dependency degree `≤ κ d_div d_out` | Holds | `Bipartite.card_dep_le` |
| Lemma A.2 | `Var xᵢ ≥ p(1−p)/d_out` if assignments are non-negatively correlated | Holds, any design | `Var_x_ge_of_cov_nonneg`, `Var_x_ge_paper`; cluster form `Bipartite.Var_xc_ge` |
| Lemma A.3 | `|τ̂ᵢ − βᵢ| ≤ M(2 + d_out/(p(1−p)))`, moment bound | Holds | `moment_le`, `Bipartite.abs_tauI_sub_le` |
| Thm 4.2 | MSE `≤ κ d_div d_out (M(2+d_out/pq))²/n` | Holds as printed; sharpens to `κ d_div d_out M² d_out/(pq n)` | `mse_le_paper`, `Bipartite.mse_le` |
| Thm 4.2 (asymptotic) | consistent if `d_div d_out³ = o(n)` | Holds; `d_div d_out² = o(n)` suffices | `erl_consistent_paper`, `erl_consistent` |
| Thm 4.3 | CLT under `d_div⁴ d_out¹⁰ = o(n)` | Holds, with an explicit uniform rate | `erl_clt_rate`; finite `erl_kolmogorov`, `erl_kolmogorov_floor`; limit `Bipartite.erl_clt` (a corollary of `erl_clt_rate`, `CLTLimit.lean`) |
| Thm 4.3 (proof) | Wasserstein bound and limit | Holds | `erl_wasserstein`, `erl_wasserstein_tendsto`; variance floor `erl_wasserstein_var_floor` |
| Remark after 4.3 | `d_div⁴ d_out⁴ = o(n)` suffices if `Var xᵢ ≥ v > 0` | Holds | `erl_clt_var_floor` |
| Lemma A.4 | Ross's Wasserstein bound | Holds under pairwise dependency neighbourhoods (finding 10) | `Bipartite.ross_wasserstein_le`; alternative: Rinott's Kolmogorov bound (alias `Paper.lemma_A_4_replacement`) |
| Assumption 4 | `det Σᵢᵢ > 0` | Characterized | `detD_eq_zero_iff`: `= 0` iff `xᵢ` takes at most two values; `detDiag_eq_zero_of_single` (aliases `Paper.assumption_4_diag`, `Paper.assumption_4_single`) |
| App B.1 | closed-form coefficients | `b_ii` sign is wrong | `Bipartite.paper_diag_solves_iff`, `solves_C` |
| Prop B.1 | `ĉᵢⱼ` unbiased for `Cov(τ̂ᵢ, τ̂ⱼ)` | Holds | `Bipartite.E_covHat` |
| Thm 5.1 | `V̂` unbiased | False for general designs; holds for cluster designs | `Bipartite.Thm51.varHatZ_biased_of_uncorrelated`, `Bipartite.varHatZ_unbiased_cluster` |
| Prop 5.2 | fallback estimator conservative, excess `O(|𝓔|/n)` | Holds under cluster designs with `𝓔` read as `det Σᵢⱼ = 0`, excess `≤ 4M²|𝓔|/n`; the term-by-term argument is false (finding 9) | `Bipartite.fallback_excess_le_cluster`, `fallback_asymp_unbiased`, `fallback_conservative_cluster`, `paper_fallback_anticonservative`; repaired fallback `varHat'_excess_le_cluster`, `excess_tight` |
| Lemma B.2 | `D_V ≤ 4(κ d_div d_out)²` | Counting step holds; printed argument miscounts | `card_touchPairs_le` (counting only) |
| Lemma B.3 | `|a|, |b|, |c| ≤ 2/Δ` | Holds for exposures in `[0, 1]`, with `|a| + |b| + |c| ≤ 1/(2Δ)` | `abs_coef_le_paper`, `abs_coef_le`, `Bipartite.coef_sum_le` |
| Lemma B.4 | `Var ĉᵢⱼ ≤ C M⁴((d_out/pq)⁴ + 1/Δ²)` | Holds with `C = 2` | `Var_covHat_le_paper`, `Var_covHat_le` |
| Thm 5.3 | `E(nV − nV̂)² = O((d_div³ d_out⁷ + Δ⁻²)/n)` | Printed rate false; consistent under `d_div³ d_out³/(Δ² n) → 0` | `Bipartite.varHat_mse_le`, `varHat_consistent`; counterexample family in `harshaw-thm53-rate.md` (Python) |
| Lemma B.5 | `Var τ̂/V̂ → 1` under `d_out³ d_div⁷ = o(n)` | Exponents transposed relative to Thm 5.3; formalized conditionally: given consistency of `n V̂` and `n Var τ̂ ≥ c`, `V̂/Var τ̂ → 1` (both tails) | `Bipartite.vhat_ratio` (hypothesis `hcons`, supplied by `varHat_consistent`) |
| Cor 5.4 | Wald interval covers at `1 − α` under `d_out⁴ d_div¹⁰ = o(n)` | Exponents transposed relative to Thm 4.3; holds under the corrected conditions | `Bipartite.ci_valid` |
| Thm 6.1 | `E τ̂` under arbitrary responses | Holds | `Bipartite.E_erl` |
| §5.1 rule | `Cov(xᵢ, xⱼ) = 0` implies `Cov(τ̂ᵢ, τ̂ⱼ) = 0` | False for general designs | `Bipartite.ZeroCov.zero_cov_rule_fails` |
| §6 remark | Bernoulli-design statement | False | `Bipartite.Sec6.erl_bern_ne_atte` |
| §7.1 remark | all-or-nothing exposure variance | Is `1/4`, not `1` | `Bipartite.Var_x_allOrNothing` |
| Prop 7.1 | Exposure-Design ≡ Corr-Clust | Holds, with the factor `p(1−p)`; same maximizers for `0 < p < 1` | `Bipartite.exposureDesign_eq_corrClust`, `exposureDesign_le_iff`, `exposureDesign_isMax_iff` |
| §7.2 | at `φ = 0` the optimum is often one cluster | One cluster is always optimal at `φ = 0` | `phi_zero_single_cluster` |
| §7.2 | penalty term under cluster designs | `≤ 0`, zero iff exposures uncorrelated | `edObj_le_sum_var`, `edObj_eq_sum_var_iff` |
| Algorithm 1 | local search | For the abstraction `AcceptedMove`: move test, monotone, no infinite chain of improving moves | `corrClust_update_sub`, `localSearch_mono`, `localSearch_wellFounded` |
| Prop C.1 | Exposure-Spread ∝ Exposure-Design at `φ = 1/(n−1)` | Holds (`±1` assignments: factor `4(n−1)/n`) | `E_spreadPM_cluster`, `exposureSpread_le_iff`; `{0,1}` form `Bipartite.E_spread_cluster` |
| Prop C.2 | Corr-Clust as CS problem | Printed signs wrong; corrected identity holds | `Bipartite.corrClust_cs`, `corrClust_cs_paper_false` |

Witnesses:

- `Witness.lean` instantiates `erl_consistent`, `erl_clt_rate`, `erl_clt_var_floor`,
  `erl_kolmogorov_floor` and `Var_covHat_le_paper` (diagonal) on `Bipartite.NonVacuity.W` (`n`
  outcome units, each with two private diversion units of weight `1/2`, `p = 1/2`, `y = 1 + x`;
  `κ = d_div = 1`, `d_out = 2`, `M = 2`, `Var xᵢ = 1/8`, `n Var τ̂ = 19`, `det Σᵢᵢ = 1/512`). Its
  summands are independent. `Bipartite.NonVacuity` already witnesses `erl_clt`,
  `varHat_consistent` and `ci_valid`.
- `WitnessSmall.lean` covers dependent cases. On the graph `G2` (two outcome units both linked to
  two diversion units, `x₀ = (z₀ + z₁)/2`, `x₁ = (2z₀ + z₁)/3`, `p = 1/2`, so `d_div = 2` and
  `Cov(x₀, x₁) = 1/8`, `det Σ₀₁ = 1/36864`): off-diagonal Lemma B.4 (`Var_covHat_offdiag_le`) and
  Lemma B.3 (`abs_coef_offdiag_le`), Lemma B.2, Lemma A.2, Thm 4.2's finite bound
  (`witness_mse_paper`), an accepted move of Algorithm 1 and its monotonicity
  (`witness_accepted_move`, `corrClust_le_update`) and Prop 7.1's order equivalence
  (`edObj_le_merged`). On the cycle sequence `Cyc` (`n + 1` units, `wᵢᵢ = wᵢ,ᵢ₊₁ = 1/2`,
  clusters `{2k, 2k+1}`, so clusters of size two and `d_div = 2`, `cyc_cluster_two`,
  `cyc_divdeg_two`): `erl_consistent` (`witness_cycle_consistent`).

## Findings

1. **Thm 4.3 gets a finite-sample, uniform rate.** For every independent cluster design with
   `0 < p < 1`, every `s`,
   `|Pr[(τ̂ − τ)/√Var τ̂ ≤ s] − Φ(s)| ≤ rinottErr(m, n, K/(n√Var τ̂))`, where
   `rinottErr(k, N, B) = (2π)^{-1/2} k B + 16 √N k^{3/2} B² + 10 N k² B³`, `m = κ d_div d_out` and
   `K = M(2 + d_out/(p(1−p)))` (`erl_kolmogorov`). Under Assumption 3 (`n Var τ̂ ≥ c`) this is
   `O((mK + m^{3/2}K² + m²K³)/√n)`, which tends to zero when `m²K²/n → 0` and `m⁴K⁶/n → 0`
   (`tendsto_rinottErr`); `d_div⁴ d_out¹⁰ = o(n)` implies both. The constants are large: on the
   witness `W` the bound is about `4820/√n`, below 1 only for `n > 2.3 × 10⁷` (arithmetic on
   the bound, `test_witness_rate_size`; `test_witness_kolmogorov_exact` checks the bound against
   the exact Kolmogorov distance for small `n`). The paper states only the limit, via a
   Wasserstein bound (finding 10); Kolmogorov and Wasserstein distances are not ordered, so this is a rate in a
   different metric, uniform in `s`, not a strengthening of the paper's bound.

2. **Thm 4.2 sharpens by `d_out`.** The paper squares the pointwise bound of Lemma A.3. Using
   `E(τ̂ᵢ − βᵢ)² ≤ M² d_out/(p(1−p))` for the covariance terms gives MSE
   `≤ κ M²/q · d_div d_out²/n`, so `d_div d_out² = o(n)` suffices for consistency
   (`erl_consistent`); the printed `d_div d_out³ = o(n)` is a special case
   (`erl_consistent_paper`, via `growth_two_le_three`).

3. **Lemma B.2's counting argument miscounts; the bound survives.** The proof counts the outcome
   units incident to the clusters of `i` and `j` (at most `2κ d_div d_out = 2m`) and bounds the
   dependent pairs by `C(2m, 2)`. But a pair `(k, l)` is dependent on `(i, j)` when only one of
   `k`, `l` shares a cluster with `i` or `j`; the other coordinate ranges over a dependency
   neighbourhood that need not meet those clusters, so the pairs are not pairs from a `2m`-set.
   Counting `k` in the `2m`-set and `l ∈ 𝒩ₖ` (and symmetrically) gives `2m·m + 2m·m = 4m²`, the
   printed bound (`card_touchPairs_le`). The proof also writes `S(i) ∪ S(i)` for `S(i) ∪ S(j)`.

4. **Lemma B.3 under the `{0,1}` convention.** The Lean exposures are `xᵢ = ∑ⱼ wᵢⱼ zⱼ` with
   `zⱼ ∈ {0, 1}`, so `xᵢ ∈ [0, 1]`; every covariance entry is then at most `1/4` in absolute value,
   and the Cramer numerators give `|a| + |b| + |c| ≤ 1/(2Δ)` (`Bipartite.coef_sum_le`,
   `abs_coef_le`), which implies the printed `2/Δ` per coefficient (`abs_coef_le_paper`). The
   paper's proof mixes conventions (it cites exposures "supported on `[−1, 1]`" and variances of
   variables "on `[0, 1]`"), and `Δ` scales with the convention (`±1` exposures are `2x − 1`, which
   multiplies `det Σᵢᵢ` by `2⁶` and the off-diagonal `det Σᵢⱼ` by `2⁸`), so the constant `1/(2Δ)` is not directly
   comparable to the paper's `2/Δ`. Lemma B.4 then holds with `C = 2` (`Var_covHat_le_paper`).

5. **Exponent transpositions.** Thm 4.3 needs `d_div⁴ d_out¹⁰ = o(n)`, but Cor 5.4 restates it as
   `d_out⁴ d_div¹⁰`. Thm 5.3 has `d_div³ d_out⁷`, but Lemma B.5 restates it as `d_out³ d_div⁷`.
   The Lean versions use the corrected conditions. Lemma B.5 (`app-var-and-intervals.tex`, l. 379) states
   `Var τ̂/V̂ → 1` in probability, but its Chebyshev step bounds `|V̂ − Var τ̂|/Var τ̂`, which is
   the `V̂/Var τ̂` form; `Bipartite.vhat_ratio` states that form, as two tail bounds.

6. **Assumption 4 on the diagonal, proved as an iff.** The paper remarks (§5.1) that the
   diagonal condition holds when `xᵢ` takes at least three values and fails for a unit with a
   single incident diversion unit. The Lean proves the characterization: for a full-support
   design, `det Σᵢᵢ = Var xᵢ Var xᵢ² − Cov(xᵢ, xᵢ²)² = 0` exactly when `xᵢ` takes at most two
   values (`detD_eq_zero_iff`), with the single-diversion-unit case as a corollary
   (`detDiag_eq_zero_of_single`). Under a cluster design with `0 < p < 1` the same holds for any
   unit that touches a single cluster.

7. **Prop 7.1 and the `φ = 0` remark.** Prop 7.1 is an identity up to the positive factor
   `p(1−p)`, so the problems have the same maximizers for `0 < p < 1`. In Lean a clustering is a
   map `D → C` into a fixed label type, so `exposureDesign_isMax_iff` ranges over all partitions
   of the diversion units only when `card C ≥ card D`. At `φ = 0` every weight
   `ω_{jj'} = ∑ᵢ wᵢⱼ wᵢⱼ'` is non-negative, so a single cluster is always optimal, not just often.

8. **Prop C.1 is stated for `z ∈ {±1}ᵐ`.** With `±1` assignments, `x^± = 2x − 1` and the expected
   spread is `4(n−1)/n` times the Exposure-Design objective at `φ = 1/(n−1)`
   (`E_spreadPM_cluster`); the B-series proves the `{0,1}` form.

9. **Prop 5.2 holds with the printed rate; an earlier version of this note said otherwise.** Under
   Assumptions 1 and 2 the printed estimator satisfies
   `0 ≤ E[n V̂'] − n Var τ̂ ≤ 4M² |𝓔|/n` (`Bipartite.fallback_excess_le_cluster`), so it is
   asymptotically unbiased when `|𝓔| = o(n)` (`fallback_asymp_unbiased`). Under a cluster design a
   degenerate off-diagonal pair has identical exposures, and each pair in `𝓔` then contributes
   `βᵢ βⱼ` (if `det Σᵢᵢ = 0`) or nothing to the excess, with `|βᵢ| ≤ 2M`. The factor `d_out` this note used to call missing
   belongs to a different estimator, the repair `½(ĉ'ᵢᵢ + ĉ'ⱼⱼ)`: its excess is at most
   `(2M² d_out/(p(1−p))) |𝓔|/n` (`varHat'_excess_le_cluster`) and can be `2M²/Var xᵢ` for one pair
   (`excess_tight`). In return the repair is conservative under any design
   (`varHat'_conservative`), while the printed estimator is not (`fallback_needs_cluster`, complete
   randomization). What is wrong in the paper is the term-by-term argument before the proposition
   (`paper_fallback_anticonservative`); no separate proof is given. The Lean estimator includes
   §5.1's rule `Rᵢⱼ = 0` for uncorrelated exposures, which is valid under cluster designs
   (`Cov_tauI_zero`).

   Two slips in the statement matter to a reader who implements it. The paper defines
   `𝓔 = {(i, j) : det Σᵢᵢ = 0}`, where `det Σᵢⱼ = 0` is meant ("pairs for which Assumption 4 is not
   satisfied"). Read literally, the claim is false: for two independent binary exposures, one
   cluster each, `p = 1/2`, `y₀ = 1` and `y₁ = −1`, all four pairs are in the literal `𝓔`, so
   `E[V̂'] = 0 < 2 = Var τ̂` (checked by hand, not in Lean). It also prints `R'ⱼⱼ(xᵢ, xⱼ)` for
   `R'ⱼⱼ(xⱼ, xⱼ)`.

10. **Thm 4.3 by the paper's own route.** Lemma A.4 is proved with the paper's constant `√28` and
    normalization (`Bipartite.ross_wasserstein_le`), and the errors `τ̂ᵢ − βᵢ` satisfy its
    hypotheses with the neighbourhoods "shares a cluster with `i`" (`erl_errors_lemma_A_4`). This
    gives the display in the proof of Thm 4.3 (`erl_wasserstein`) and its limit under
    `d_div⁴ d_out¹⁰ = o(n)` (`erl_wasserstein_tendsto`). The Lean lemma asks for more than Ross's
    definition: each pair `(eᵢ, eⱼ)`, not only each `eᵢ`, must be independent of the errors outside
    the neighbourhoods, and the neighbourhoods must be symmetric. Any family with a dependency graph has this, but it is an extra hypothesis,
    so the lemma is tagged `conditional`.

11. **Positivity hypotheses.** Thm 6.1 (`E_erl`) assumes `Var xᵢ > 0` for every unit, without which
    the estimator divides by zero, and the consistency theorems assume that each experiment
    eventually has at least one outcome unit, as do the asymptotic forms of Prop 5.2; `varHat_mse_le`
    is stated for the experiments that have one. In Lean division by zero is zero, so earlier versions
    were provable without these hypotheses, but said nothing the paper means.

Findings already recorded with the B-series (`docs/superpowers/plans/2026-09-29-harshaw-lean-formalization.md`):
the `b_ii` sign error, Thm 5.1 false for general designs, the zero-covariance rule
(`zero_cov_rule_fails`), Prop 5.2's anti-conservative fallback, the Thm
5.3 rate (`harshaw-thm53-rate.md`), the factor `p(1−p)` in Prop 7.1, Prop C.2's signs, the §6
Bernoulli remark and the §7.1 all-or-nothing variance.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Thm 5.3 (and the Python rate counterexample) | corrected | major | Both the printed rate and the consistency conclusion fail under the paper's assumptions: on the family in `harshaw-thm53-rate.md`, `d_div³ d_out⁷ = o(n)` and `Δ√n → ∞` while the MSE of `n V̂` tends to infinity. The corrected condition `d_div³ d_out³/(Δ² n) → 0` is proved. |
| Thm 5.1 | corrected | major | The main unbiasedness claim for the variance estimator is false for general designs (`Thm51.varHatZ_biased_of_uncorrelated`); it holds for independent cluster designs. |
| App B.1 (`b_ii`) | corrected | moderate | The printed diagonal coefficient feeds the diagonal terms of `V̂`, so a reader who implements the estimator from App B.1 gets a biased variance estimate. Not `major`: the error is one sign in a closed form, and the main theorems (Thm 5.1 under cluster designs, Thm 5.3) hold for coefficients that solve the normal equations (`diag_solves`). |
| Prop 5.2 | asStated | moderate | The conclusion and the printed `O(|𝓔|/n)` rate hold under the paper's Assumptions 1 and 2 (`fallback_excess_le_cluster`). The argument before the proposition claims conservativeness term by term, which is false (`paper_fallback_anticonservative`: one fair coin, a single-cluster design). `fallback_needs_cluster` needs complete randomization, outside the paper's design class. A wrong step with the conclusion intact is `moderate`. `𝓔` is read as `det Σᵢⱼ = 0` (finding 9). |
| Lemma B.2 | partialProof | moderate | The bound holds, but the printed counting argument miscounts the dependent pairs (finding 3): a wrong proof step. |
| §5.1 zero-covariance rule | falseCounterexample | moderate | A secondary claim, false for general designs (`Bipartite.ZeroCov.zero_cov_rule_fails`). |
| Cor 5.4 | corrected | minor | The growth condition transposes `d_div` and `d_out` relative to Thm 4.3 (finding 5). |
| Lemma B.5 | conditional | minor | The same transposition relative to Thm 5.3, and the printed ratio is the reciprocal of what the proof bounds (finding 5). |
| Lemma A.4 | conditional | remark | The Lean asks for symmetric, pairwise dependency neighbourhoods (finding 10). Whether the lemma holds under Ross's weaker definition was not checked. |
| Prop C.2 | corrected | minor | Sign errors in a reformulation; the corrected identity holds. |
| §6 Bernoulli-design remark | falseCounterexample | minor | A remark, false as stated. |
| §7.1 all-or-nothing variance | corrected | minor | The variance is `1/4`, not `1`. The paragraph writes the two assignments as `𝟏` and `𝟎`; the value `1` belongs to the `±1` convention of the appendix proofs. |
| §7.1 A/A-test MSE | asStated | nit | The first sum is printed to `m`; it runs over the `n` outcome units. |
| Prop 7.1 | asStated | nit | The identity holds up to the positive factor `p(1−p)`, which does not change the maximizers. |
| Thm 4.2, Thm 4.3, Lemma B.3, Prop C.1, Assumption 4, §7.2 at `φ = 0` | asStated | remark | Not errors: the sharpening by `d_out` (finding 2), the finite-sample Kolmogorov rate (finding 1), the `{0,1}` convention (finding 4), the `±1` form (finding 8), the iff characterization (finding 6), and "always" for "often" (finding 7). |

## Not formalized

- **Lemma B.2 beyond counting.** `card_touchPairs_le` bounds the number of pairs `(k, l)` that
  touch `𝒩ᵢ ∪ 𝒩ⱼ`; the link from this count to the dependency structure of the errors
  `ĉₖₗ − Cov(τ̂ₖ, τ̂ₗ)` (independence of non-touching pairs) is not formalized. Thm 5.3's Lean
  proof (`Bipartite.mse_varHatZ_le`) bounds the variance directly through vanishing covariances
  instead.
- **Lemma B.5 unconditionally.** `Bipartite.vhat_ratio` takes consistency of `n V̂` as a
  hypothesis; combined with `varHat_consistent` it gives the lemma under the corrected growth
  condition. The reciprocal form `Var τ̂/V̂ → 1` (the printed direction) is not stated separately.
- **Prop 7.1's maximizer statement over all partitions** when the label type has fewer elements
  than `D` (see finding 7).
- **Algorithm 1 as written.** `AcceptedMove` abstracts it: any unit may move to any cluster, and
  wedge sampling and the permutation loop are dropped. Its guarantees hold for every run of the
  algorithm, since each run is a chain of accepted moves.
- **The Thm 5.3 rate counterexample family.** It needs closed forms for Walsh sums over growing
  graphs; it is checked in Python (`harshaw-thm53-rate.md`). The corrected consistency theorem is
  in Lean.
- **Running times and the NP-hardness remark** for Corr-Clust (§7, App C), and the quality of
  Algorithm 1's local optimum beyond monotonicity: the paper claims no approximation ratio.
- **Simulations** (§8).

## Upstream search

- **Ross's local-dependence Wasserstein bound (Lemma A.4): present.** PaperLib's
  `ProbabilityTheory.IsPairDependencyNeighborhood.wassersteinEDist_one_sum_div_gaussianReal_le_ross`
  (`PaperLib/Probability/SteinMethod/DependencyGraph.lean`). That module does not build on this
  repository's Lean ("Numeric projections are disallowed"), so
  `ExperimentLib/Probability/CentralLimitTheorem/PairDependencyW1.lean` holds an attributed copy,
  to be removed once upstream builds.

## Modules

- `ExposureVariance.lean`: Lemma A.2 for general designs; `detD_eq_zero_iff`.
- `Consistency.lean`: Lemma A.3, Thm 4.2 (printed and sharpened), `growth_of_sparse`.
- `Kolmogorov.lean`: `rinottErr`, `erl_kolmogorov_of_bound`, `erl_kolmogorov`,
  `erl_kolmogorov_floor`, `tendsto_rinottErr`, `erl_kolmogorov_tendsto`, `erl_clt_rate`,
  `erl_clt_var_floor`.
- `Ross.lean`: Lemma A.4. `Wasserstein.lean`: the Wasserstein form of Thm 4.3.
- `VarianceLemmas.lean`: Lemmas B.2–B.4.
- `Conservative.lean`, `FallbackAggregate.lean`, `FallbackAsymptotic.lean`: Prop 5.2, repaired and
  printed fallbacks, finite-sample and asymptotic.
- `Design.lean`: Prop 7.1 argmax form, `φ = 0`, penalty sign, Algorithm 1, Prop C.1 with `±1`.
- `Witness.lean`: witnesses on `Bipartite.NonVacuity.W`.
- `WitnessWasserstein.lean`: witnesses for Lemma A.4 and the Wasserstein limit, on the same `W`.
- `WitnessFallback.lean`: witnesses for Prop 5.2's asymptotic forms.
- `WitnessSmall.lean`: witnesses on the dependent graph `G2` and the cycle sequence `Cyc`.
- `Paper.lean`: aliases by paper numbering.

## Verification

- `lake build` (full) succeeds; logs in `~/data/experiment-lib/harshaw-review-edits/`.
- `scripts/axcheck.sh Harshaw`: all 70 aliases use only `propext`, `Classical.choice` and
  `Quot.sound`; none is flagged vacuous, and every sequence label has a witness.
- `uv run --with pytest pytest tests/test_exact_harshaw.py`: 21 passed.
