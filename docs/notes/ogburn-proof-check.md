# Proof check: Ogburn, Sofrygin, Díaz & van der Laan, "Causal inference for social network data" (arXiv:1705.08527)

Lean: `ExperimentLib/Papers/Ogburn/` (namespace `ExperimentLib.Ogburn`; the index is
`ExperimentLib.Ogburn.Paper`). It has no `sorry`. `#print axioms` on all 63 `Paper.lean`
aliases and witnesses shows only `propext`, `Classical.choice` and `Quot.sound` (two use none).
The `ExperimentLib.Papers.Ogburn.+` glob in `lakefile.toml` builds it. Python mirror:
`tests/test_exact_ogburn.py` (exact `Fraction` enumeration of every finite counterexample, random
checks of the influence-function identity and the variance bound, and a floating-point
illustration of the Lemma 3 gap).

Source: arXiv v6 (submitted 2022-06-01; JASA 119(545), 597–611, 2024), LaTeX source, arXiv
non-exclusive distribution licence 1.0, so the paper is ineligible for formal-papers. A copy and
`SOURCE.md` are in `~/data/experiment-lib/papers/1705.08527/`. The paper numbers one
theorem (Theorem 1, in bold inline text), four appendix lemmas (Lemma 1 `lem:Steins`, Lemma 2
`lem:lowerbound`, Lemma 3 `lem:marginalCLT`, Lemma 4 `lem:sumCLT`), assumptions (A1)–(A7) and
equations (1)–(8). (A1*) appears only inside a `comment` environment and is not part of the paper.
The index labels unnumbered displays by section: §3.3 (TMLE steps), §3.4 (rate of convergence),
§3.5, §4.1–§4.4, and the appendix variance estimator and regularity conditions.

## Summary

The identification theory and the efficient influence function hold up; the asymptotic theory
does not, as written. I found three moderate findings, three minor ones, two nits and two
remarks.

The most consequential is Lemma 1, the Stein CLT that the proof of Theorem 1 rests on. It is false
as stated: telescoping summands on a cycle meet every hypothesis, yet their sum is a single fair
sign for every `n` (`not_tendsto_cdf_telescope`). The proof asserts that `Var(∑ Uᵢ)` grows like the number of
summands, which nothing in the hypotheses ensures. With a variance floor added, Lean proves the
CLT from the library's dependency-graph Rinott bound (`tendsto_cdf_depSum_of_var_floor`), at the rate
`maxᵢ|Dᵢ|⁴/n → 0`. Second, the dependency neighbourhoods of radius two are too small under the
latent dependence that (A3b) allows: the influence-function components of units four ties apart
are correlated (a Lean example with covariance `1/4`). The neighbourhoods have up to `(K + 1)⁴`
members, not `K²`, and the appendix variance estimator, which sums pairs within two ties, is
biased. The same happens under the stochastic interventions of §4 even with i.i.d. covariates, an
extension caveat since the paper states no theorem there. Third, Lemmas 3 and 4 move from a
conditional CLT given `C` to a marginal one by integrating with the wrong normalization.

The minor findings: (A2b) and (A3b) are pairwise conditions, which do not give dependency
neighbourhoods (subset products of fair signs are pairwise independent with no CLT,
`pairwise_not_clt`), and they print `∃!` where `∄` is meant (a nit). TMLE step 1 prints `V*ᵢ`
where eq. (5) has `Vᵢ`, a typo-level slip; read literally it loses double robustness
(`printedClever_counterexample`).

The identification displays (eqs. 2 and 3, §4.1) use one regression `m` for every unit. That is
right only when the units' outcome regressions agree; the paper lets `f_X` and `f_Y` depend on the
degree, which `W` need not record, and then the pooled formula is off (`5/3` vs `2` in
`pooled_counterexample`). The per-unit formula is proved.

Theorem 1 itself is not formalized; with the corrections above it would need (A2b) and (A3b) in
joint form, neighbourhoods of radius four, a variance floor and a regularity condition for
Lemma 3. Its conclusion likely survives under those conditions, with `(K + 1)¹⁶/n → 0` in place
of `K²/n → 0` from the library's Rinott bound (`mₙ ≤ (K + 1)⁴`, `mₙ⁴/n → 0`); a sharper Stein
bound would improve the exponent.

## Setting as formalized

- **Finite laws.** Every exact result is on a `FiniteDesign` (a finite probability space). The
  network SEM `NetSEM` has unit-indexed `f_C`, `f_X`, `f_Y` and summaries `s_W`, `s_X` into fixed
  finite types (A6). Interventions replace the treatment summary `V*ᵢ` by a known function of the
  covariates, the observed treatments and the intervention's own randomization `ζ`.
- **(A1)** is formalized as its consequence `BlockIndep`: the joint law of `(ε_C, ε_X, ζ)` and
  `ε_Y` is a product. Identification uses nothing else.
- **Regressions.** `mReg` is unit `i`'s regression `mᵢ(v, w) = E[Yᵢ | Vᵢ = v, Wᵢ = w]`; `mPool`
  is the pooled regression `q̄/h̄` that a single `m` fitted on `(Vᵢ, Wᵢ, Yᵢ)` estimates.
- **Dependence.** A node design is a product of per-node laws (`prodDesign`). Summands that depend
  on node inputs within `r` hops form a Causalean `DepGraph` with neighbourhoods `B_{2r}(i)`
  (`ballDepGraph`), the measure-theoretic object that the CLT consumes. `Graph.ball` uses closed
  neighbourhoods, matching the paper's `A_ii = 1`.
- **Asymptotics.** Lemma 1 is stated for triangular arrays of finite dependency graphs with the
  CDF of the standardized sum converging pointwise to `Φ`, as in
  `ExperimentLib.Deps.stein_cdf_clt_of_depGraph_growing`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. 1 | Network SEM | asStated | `NetSEM` |
| (A1) | Independent error vectors | asStated | `BlockIndep`, `gFormula_ne_of_shared_latent` (needed) |
| (A2a) | Identically distributed errors | asStated | `NetSEM.homogeneous_of_identical` |
| (A2b) | Independence beyond two ties | corrected (minor) | `UniqueContactIndep`, `uniqueContactIndep_allows_dependence`, `FarPairIndep`, `mem_ball_two_iff`, `farPairIndep_counterexample`, `pairwise_not_clt` |
| (A3a) | Identically distributed `ε_C` | notFormalized | |
| (A3b) | As (A2b), for `ε_C` | corrected (moderate) | `latent_indep_of_far`, `latent_radius_counterexample`, the (A2b) counterexamples |
| (A4), (A5) | i.i.d. errors | asStated | `ballDepGraph`, `nbhd_ballDepGraph` |
| (A6) | Fixed-dimension summaries | asStated | `NetSEM` |
| (A7) | Positivity | asStated | hypothesis of `NetSEM.ogburn_identification` |
| Eq. 2 | `E[Ȳ*] = (1/n)∑ᵢ∑_c m(s_X,i(x*), s_C,i(c)) p(c)` | corrected (minor) | `NetSEM.ogburn_identification_static`, `pooled_counterexample` |
| Eq. 3 | `E[Ȳ*] = (1/n)∑ᵢ∑_w m(v*ᵢ, w) h*ᵢ(v*ᵢ, w)` | corrected (minor) | `gFormula`, `gFormula_unit`, `NetSEM.ogburn_identification`, `gFormula_pooled`, `mReg_eq_mPool`, `pooled_counterexample`, `pooled_counterexample_unit` |
| Eq. 4 | Likelihood factorization | notFormalized | |
| Eq. 5 | Efficient influence function | asStated | `E_eif`, `eif_doubleRobust_h`, `eif_doubleRobust_m`, `psiPool_eq_causal` |
| §3.3, TMLE step 1 | Clever covariate | corrected (minor) | `printedClever`, `printedClever_counterexample`, `cleverPool` |
| §3.3, TMLE steps 3–5 | Logistic fluctuation | asStated (remark) | `tmle_exists_unique`, `tmle_isMax`, `tmle_solves_eif`, `tmle_one_step` |
| Theorem 1 | CLT for the TMLE | notFormalized (moderate) | substitutes: `tendsto_cdf_depSum_of_var_floor`, `var_sum_le_ball` |
| §3.4: rate of convergence | `n/K² ≤ C_n ≤ n` | partialProof (remark) | `var_sum_le_ball`, `var_sum_eq_ball`, `var_sum_telescopeU` |
| Lemma 1 | Stein CLT with dependency neighbourhoods | corrected (moderate) | `not_tendsto_cdf_telescope`, `telescope_clt_counterexample`, `tendsto_cdf_depSum_of_var_floor` |
| Lemma 1, dependency-neighbourhood size | `|Dᵢ| ≤ K²` | corrected (nit) | `card_ball_le`, `c5_ball_two` |
| Lemma 2 | Removing ties | corrected (moderate) | `tendsto_cdf_depSum_of_var_floor`, `not_tendsto_cdf_telescope` |
| Lemma 3 | Conditional CLT to marginal CLT | notFormalized (moderate) | |
| Lemma 4 | CLT for a sum of three processes | notFormalized (moderate) | |
| Eq. 6 | Stochastic-intervention SEM | asStated | `NetSEM.stochasticIntervention` |
| Eq. 7 | Stein bound (cited from Ross) | notFormalized | |
| Eq. 8 | Ratio to show | notFormalized (moderate) | |
| §3.5 | Bootstrap variance | notFormalized | |
| §4.1 | Stochastic and dynamic interventions | corrected (minor) | `NetSEM.ogburn_identification`, `NetSEM.dynamicIntervention`, `pooled_counterexample` |
| §4.2 | Peer effects | notFormalized | |
| §4.3 | Interventions on ties | asStated | `NetSEM.tieIntervention`, `NetSEM.randomTieIntervention` |
| §4.4 | Targeting hubs | notFormalized | |
| Appendix: variance estimation | Pairs within two ties | corrected (moderate) | `var_sum_eq_ball`, `radius_counterexample`, `latent_radius_counterexample` |
| Appendix: regularity conditions | Nuisance rates | notFormalized | |

Witnesses: `Witness.witness_identification` and `Witness.witness_identification_pooled` (Eq. 3:
two units with latent dependence inside each block, (A1), positivity and homogeneity at once),
`Witness.witness_tmle` (§3.3), and two witnesses for `tendsto_cdf_depSum_of_var_floor`:
`Witness.tendsto_cdf_depSum_signs` (i.i.d. signs, `Dᵢ = {i}`) and `Witness.tendsto_cdf_depSum_cycle`
(`U_k = ξ_k + ξ_{k+1}` on a cycle, overlapping neighbourhoods `D_k = B₂(k)` with `m = 9`, bound
`2` and variance exactly `4n`).

## Findings

1. **Lemma 1 needs a variance floor (moderate).** The lemma assumes bounded, mean-zero summands
   with friends-of-friends dependency neighbourhoods, a regular graph and `K²/n → 0`, and
   concludes `∑ Uᵢ/√Var(∑ Uᵢ) → N(0, 1)`. On the cycle with `n + 3` units (`K = 2`), take i.i.d.
   signs `ξ_k` and `U_k = ξ_k − ξ_{k+1} + 1{k = 0}ξ_0`. Each `U_k` is bounded by `3`, has mean zero
   and depends on two adjacent signs, so `D_k = B₂(k)` is a valid dependency neighbourhood. The sum
   telescopes to `ξ_0`, so its variance is `1` and `P(∑U/√Var ≤ −1/2) = 1/2` for every `n`, while
   `Φ(−1/2) < 1/2` (`telescope_clt_counterexample`, `not_tendsto_cdf_telescope`). The proof says "by the
   assumption of bounded 4th moments, `var(∑Uᵢ)^{3/2} = O([∑ᵢⱼR(i, j)]^{3/2})`, that is,
   `var(∑Uᵢ)` stabilizes to a constant when scaled by `∑ᵢⱼR(i, j)`", and then divides by
   `var(∑Uᵢ)^{3/2}`. Dividing needs a lower bound on the variance; bounded moments give only the
   upper one, and covariances can cancel. The repair adds
   `E(∑ U)² ≥ c·n` (`tendsto_cdf_depSum_of_var_floor`). With the library's Rinott bound
   (`stein_cdf_clt_of_depGraph_growing`, rates `m³nB⁴ → 0` and `m²nB³ → 0` with `B = M/σ`), the
   growth condition becomes `mₙ⁴/n → 0` for neighbourhood size `mₙ`; I did not try to recover
   the paper's `K²/n`, which needs the stronger floor `Var ≍ ∑|Dᵢ|` and a sharper bound. The
   regularity assumption is not unusual: Theorem 1 effectively needs it anyway, since `C_n` is
   defined through the variance. Lemma 2 inherits the gap, and its proof (removing ties) also
   ignores that the normalization `Var(∑ U)` changes when ties are removed; the corrected lemma
   only uses `maxᵢ|Dᵢ| ≤ mₙ`, so irregular graphs are covered.

2. **Dependency radius two is too small under (A3b) (moderate).** The proof of Theorem 1 takes
   `Dᵢ = B₂(i)` for the influence-function components `f_C,i`, `f_X,i`, `f_Y,i`. Under (A3b),
   covariates `C_j` and `C_k` with `j, k` two ties apart may share a latent trait, and
   `W_i = s_C(C)ᵢ` reads covariates one tie away. On the path `0 – 1 – 2 – 3 – 4` with `C₃ = C₁`
   (allowed by (A3b): `latent_indep_of_far` proves the joint form) and `Wᵢ = ∑_{l ∈ N[i]} C_l`,
   `Cov(W₀, W₄) = 1/4` though `4 ∉ B₂(0)` (`latent_radius_counterexample`). The dependency
   radius is four, the neighbourhood size bound is `mₙ ≤ (K + 1)⁴` (`card_ball_le`), and with the
   corrected Lemma 1 the growth condition becomes `mₙ⁴/n = (K + 1)¹⁶/n → 0`. The appendix variance
   estimator sums `f̂ᵢf̂ⱼ` only over pairs within two ties, so it omits these covariances and is
   biased (`var_sum_eq_ball` gives the full set of pairs). Under (A5) with a static intervention
   radius two is right.

   Extension caveat (not counted as an error, since the paper proves no theorem for the §4
   interventions): under a stochastic intervention the radius is four even with i.i.d.
   covariates. With `X*_k ~ Bernoulli(W_k/3)`, `V*ᵢ = ∑_{k ∈ N[i]} X*_k` and `m(v, w) = v`,
   `f_C,i = ∑_{k ∈ N[i]} W_k/3` depends on covariates two hops out, and
   `Cov(f_C,0, f_C,4) = 1/36` (`radius_counterexample`). Anyone extending Theorem 1 or the
   variance estimator to §4 needs the larger neighbourhoods.

3. **(A2b) and (A3b): pairwise independence (minor) and `∃!` (nit).** As printed, independence is
   required only for pairs with no tie and exactly one mutual contact. On a graph with no ties
   this is vacuous, so every unit may share one coin and the sample mean has variance `1/4` for
   every `n` (`uniqueContactIndep_allows_dependence`). The surrounding text ("latent variable dependence up
   to a distance of two network ties") makes clear `∄` is meant; I formalize that as `j ∉ B₂(i)`
   (`mem_ball_two_iff`). The quantifier is a typo (nit). The second problem is minor: even with `∄`,
   the assumption is pairwise, and the proof needs the set `{Uⱼ : j ∉ Dᵢ}` jointly independent of
   `Uᵢ`. On `2ᵏ − 1` units with no ties, the errors `ε_S = ∏_{i ∈ S} ξᵢ` over nonempty subsets `S`
   of `k` fair signs are pairwise independent, identically distributed, bounded and mean zero
   (`farPairIndep_counterexample`). Their sum is `∏(1 + ξᵢ) − 1`, which is `−1` with probability
   `1 − 2⁻ᵏ`, so the standardized sum puts no mass below `−1/2` for `k ≥ 3`
   (`pairwise_not_clt`). §3.5 itself writes `{C_I} ⊥ {C_J}` for sets, so the joint form is the
   intended one, and the repair is to state both assumptions for sets of units more than two ties
   apart. The (A3b) label carries moderate in the index because finding 2 is attached to it.

4. **TMLE step 1: `V*ᵢ` for `Vᵢ` (minor).** Step 1 defines the weight as
   `h̄*(V*ᵢ, Wᵢ)/h̄(Vᵢ, Wᵢ)`; eq. (5), the surrounding text and standard implementations use
   `h̄*(Vᵢ, Wᵢ)/h̄(Vᵢ, Wᵢ)`, so this is typo-level: `V*ᵢ` should be `Vᵢ`. The literal reading
   loses double robustness. With one unit, `V` a fair coin, `V* ≡ 1`, `Y = V` and the misspecified
   working regression `m' ≡ 1`, the estimating function has mean `0` with eq. (5)'s weight and
   `−1` with the literal one (`printedClever_counterexample`). The fix is eq. (5)'s weight.

5. **Lemmas 3 and 4 conflate normalizations (moderate).** Lemma 3 writes
   `P(Z_nX ≤ x) = ∫ P(Z'_nX ≤ x | C) dP(C)` where `Z'_nX` is standardized by the conditional
   standard deviation `σ_nX(C)` and `Z_nX` by the marginal one. Then `P(Z_nX ≤ x | C) =
   Φ(x σ_nX/σ_nX(C)) + o(1)`, and the integral is a scale mixture of normals unless
   `σ_nX(C)/σ_nX → 1` in probability. With `σ(C) ∈ {1, 3}` equally likely the mixture CDF at `1/2`
   differs from `Φ(1/2)` by more than `0.01` (`test_lemma3_scale_mixture`). The repair is that
   condition as a hypothesis, which holds when the conditional variance concentrates (true for the
   paper's components under the corrected assumptions, but it needs proof). Lemma 4 repeats the
   step and prints `Φ(x₂)` where `Φ(x₁)` is meant. Eq. (8) depends on both. Not formalized: the
   library has no conditional CLT.

6. **The common regression `m` needs homogeneity (minor).** Eqs. (2), (3) and the §4.1 display use
   one `m(v, w) = E[Y | V = v, W = w]` for every unit. With (A1) and positivity, but `f_X` and `f_Y`
   that depend on the unit (the paper allows dependence on `Kᵢ`, which `W` need not include), two
   units with effects `1` and `3`, one always treated and one treated by a fair coin, give
   `E[Ȳ*] = 2` for treat-everyone while the pooled formula gives `5/3`
   (`pooled_counterexample`). Each unit's own regression is right (`gFormula`,
   `NetSEM.ogburn_identification`), and the pooled one is right when the units' outcome means
   agree (`gFormula_pooled`), which (A2a) gives when `f_Y` is common
   (`NetSEM.homogeneous_of_identical`). The paper's estimators fit one `m`, so the fix is to put
   `Kᵢ` (or whatever makes `f` unit-specific) into `W`, or to state homogeneity as an assumption.

7. **`|Dᵢ| ≤ K²` is off by one (nit).** Lemma 1 says the dependency neighbourhood (self, friends,
   friends of friends) has at most `K²_max` members, with `Kᵢ` "the degree". On the 5-cycle every
   degree is `2` and `|B₂(i)| = 5 > 4` (`c5_ball_two`). The right bound is `(K + 1)²`
   (`card_ball_le`), which changes nothing asymptotically.

8. **The TMLE root needs nondegenerate outcomes (remark).** Step 3's fluctuation has a unique
   finite root when `∑ Hᵢ Yᵢ > 0` and `∑ Hᵢ(1 − Yᵢ) > 0` with nonnegative weights
   (`tmle_exists_unique`); otherwise the weighted MLE is at `±∞`. The paper's bounding of `Y` to
   `(0, 1)` makes this a finite-sample caveat. The update solves the influence-function equation
   (`tmle_solves_eif`) and equals a one-step estimator (`tmle_one_step`).

9. **The rate `C_n ≤ n` (remark).** §3.4 says `n/K² ≤ C_n ≤ n`. The lower bound follows from
   `Var(∑ Uᵢ) ≤ B² n (K + 1)^{2r}` (`var_sum_le_ball`). The upper bound is a statement about
   which normalization gives a nondegenerate limit; the telescoping example has `Var(∑ U) = 1`, so
   at `C_n = n` the limit is `N(0, 0)`. That is allowed by "some finite `σ²`" but shows the rate
   claim is not informative without the variance floor of finding 1.

## Severities

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Lemma 1, Lemma 2 | corrected | moderate | False without a variance floor; repaired with a slower growth rate (finding 1). |
| Appendix: variance estimation | corrected | moderate | Misses dependent pairs at distance three and four under (A3b); the §4 case is a caveat (finding 2). |
| Theorem 1 | notFormalized | moderate | Rests on findings 1, 2, 3 and 5; the conclusion likely survives under the repairs. |
| (A3b) | corrected | moderate | Radius four under latent dependence (finding 2); also the pairwise and `∃!` points of finding 3. |
| (A2b) | corrected | minor | Pairwise conditions do not give the CLT (minor); the `∃!` is a typo (nit) (finding 3). |
| §3.3, TMLE step 1 | corrected | minor | `V*ᵢ` for `Vᵢ`, typo-level; the literal reading loses double robustness (finding 4). |
| Lemma 3, Lemma 4, Eq. 8 | notFormalized | moderate | Normalization gap (finding 5). |
| Eq. 2, Eq. 3, §4.1 | corrected | minor | Common `m` needs homogeneity (finding 6). |
| Lemma 1, dependency-neighbourhood size | corrected | nit | `(K + 1)²` for `K²` (finding 7). |
| §3.3, TMLE steps 3–5 | asStated | remark | Existence of the root (finding 8). |
| §3.4: rate of convergence | partialProof | remark | Lower bound proved; upper bound degenerate (finding 9). |

## Hypotheses added

- **Lemma 1 (corrected).** `E(∑ Uᵢ)² ≥ c·n` with `c > 0`, `|Uᵢ| ≤ M`, mean zero, neighbourhood
  size at most `mₙ` and `mₙ⁴/n → 0`. No regularity of the graph is needed.
- **Eq. 2, Eq. 3 (pooled).** Equal outcome-error means across units for every `(v, w)`
  (`gFormula_pooled`); (A2a) with a common `f_Y` gives it.
- **Eq. 5 (double robustness in `h̄`).** Pooled positivity: `h̄*(v, w) > 0 → h̄(v, w) > 0`.
- **TMLE.** Nonnegative weights and nondegenerate weighted outcomes.

## Not formalized

- **Theorem 1 and Lemmas 3, 4.** The second-order terms need empirical-process bounds for
  dependent data (the paper extends van der Vaart and Wellner (1996) following van der Laan's
  earlier proof), which the library lacks, and Lemma 3 needs a conditional CLT and the concentration of the conditional variance.
  `tendsto_cdf_depSum_of_var_floor` is the CLT the first-order part would use.
- **Eq. 4, Eq. 7, §3.5, §4.2, §4.4, regularity conditions.** Eq. 4 holds by construction of the
  finite SEM. Eq. 7 is Ross's bound, cited; the library's Rinott bound replaces it. §3.5 (bootstrap)
  and the regularity conditions serve the asymptotics. §4.2 and §4.4 are discussion; §4.2's peer
  effects are contrasts of the formalized interventions.
- **(A3a).** Only the asymptotics use it.

## Modules

| File | Contents |
|---|---|
| `Moments.lean` | `hJoint`, `qJoint`, `mReg`, cell-sum lemmas, `coin`, `pointMass` |
| `Identification.lean` | `BlockIndep`, `gFormula_unit`, `gFormula`, pooled regression, `gFormula_pooled` |
| `NetSEM.lean` | Eq. 1, (A6), interventions (static, dynamic, stochastic, ties), `ogburn_identification` |
| `IdCounterexamples.lean` | `pooled_counterexample`, `gFormula_ne_of_shared_latent` |
| `DoubleRobust.lean` | Eq. 5, double robustness, `printedClever_counterexample` |
| `TMLE.lean` | TMLE steps 3–5 |
| `Dependence.lean` | variance of sums, `ballDepGraph`, `var_sum_le_ball`, radius-four counterexamples |
| `Lemma1.lean` | cycle, telescoping counterexample, `not_tendsto_cdf_telescope`, `tendsto_cdf_depSum_of_var_floor` |
| `Assumptions.lean` | (A2b)/(A3b) printed and pairwise, subset-product counterexample |
| `Witness.lean` | non-vacuity witnesses |
| `Paper.lean` | the index, by the paper's numbering |

The WIP file `Ogburn.lean` (M39) is split into these, with its statements checked against the
paper. It had no asymptotic results, no index and no witnesses, and its TMLE header claimed an
"iff" for the existence of the root where only one direction is proved; the header is rewritten.

## Verification

- `lake build ExperimentLib.Papers.Ogburn.Paper` succeeds with 35 linter warnings in
  the folder, all unused `simp` arguments or unused section variables; none affects a statement.
- `#print axioms` on the 63 aliases: 61 use `propext`, `Classical.choice` and `Quot.sound`; two
  use none.
- `uv run --with pytest pytest tests/test_exact_ogburn.py`: 166 passed.
