# Proof check: Weinstein & Nevo, "Causal inference with misspecified network interference structure" (arXiv:2302.11322)

Lean: `ExperimentLib/Papers/WeinsteinNevo/` (namespace `ExperimentLib`), sorry-free,
standard axioms only. Built by the `ExperimentLib.Papers.WeinsteinNevo.+` glob in
`lakefile.toml`; `ExperimentLib.lean` does not import it. Python mirror:
`tests/test_exact_weinstein_nevo.py` (exact `Fraction` enumeration; 517 passed, 18 skipped).

Source: the arXiv version of December 2025 (`CI_MNIT.tex`). The published version is Biometrics
82(1), ujag023 (doi:10.1093/biomtc/ujag023). It appeared with four invited discussions
(doi:10.1093/biomtc/ujag024, ujag025, ujag026, ujag027) and a rejoinder
(doi:10.1093/biomtc/ujag028). None of these was consulted. The published version or the
rejoinder may already address some of the findings below.

## Summary

The paper's finite-sample core is sound. Theorem 1 (the bias bound for a misspecified network)
holds and is sharp, and it does not need positivity of either network. Corollary 1, the exact
bias of Web Appendix A, the variance of the NMR estimator, Proposition C.1 (the conservative
variance estimator) and Propositions A.1 and A.2 (uniqueness of the correct network) all hold.

The NMR estimator's unbiasedness (Theorem 2) needs one more hypothesis than the paper states.
The proof divides by the joint probability `p_i^{(𝒜)}(c)` that every network gives unit `i`
exposure `c`, but the theorem assumes only that each network separately satisfies positivity. A
small example shows the gap is real, and joint positivity is both the natural repair and
necessary. The same gap carries over to Theorem 2(M) of Web Appendix E and to the asymptotic
results.

The asymptotic theorems of Web Appendix D (consistency, CLT, confidence intervals) are false as
stated, with short counterexamples that satisfy every stated hypothesis in networks of the
paper's form (symmetric, no self-loops, exposure depending on neighbours' treatments). The
failures differ in kind. Theorem 3 has one real error (Assumption 5 is a signed sum, where the
proof needs absolute values) and one omitted standing condition (uniform overlap, which the
proof's constant `κ₂` assumes). Theorem 4's proof has a gap (it needs a variance lower bound and
a genuine dependency graph). Theorem 5 fails through the same degenerate example as Theorem 4,
not through an independent flaw. Each theorem holds under standard added conditions (uniform
joint positivity, absolute covariance sums, a dependency graph and a variance floor), proved in
Lean; for Theorem 5 the repair still assumes that the variance estimator does not undershoot,
which is the open part. These repairs are sufficient conditions, not shown to be necessary;
only the Theorem 2 repair is shown to be both.

Web Appendix B's Hájek bound is false as printed; the Hartley–Ross form of the bound holds.

## Setting as formalized

`WeinsteinNevo.lean`.

- **Networks as trait maps.** As in Causalean's exposure-mapping framework, a network is a trait
  map `θ : ι → Θ` (unit `i`'s trait is its row `Aᵢ`) under a common exposure mapping
  `f : Ω → Θ → C`, so `expo f θ i ω = f(ω, Aᵢ)`. Taking `Θ := Ω → C` and `f ω t := t ω` turns any
  family of exposure maps into networks, so sharing `f` loses nothing.
- **Designs.** `FiniteDesign Ω` is any finite assignment distribution. Division by zero is `0`,
  so every estimator is defined for every design.
- **Definitions.** `NetPositive` (Definition 1); `CorrectlySpecifies` (Definition 2: positivity
  together with Causalean's `ProperlySpecified`, `Yᵢ(z) = Ỹᵢ(f(z, Aᵢ))`); `consistency`
  (Assumption 1).
- **Estimators.** `htMeanObs` (eq. (3)); `nmrInd`, `nmrProp`, `nmrTotal`, `nmrMean`,
  `nmrEffect` (eq. (7)); `nmrHajek` (the NMR Hájek estimator); `emrMean` (Web Appendix E).
- **Asymptotics.** A sequence of populations is a family indexed by `n : ℕ` of designs, unit
  types, networks and outcomes. Convergence in probability is Causalean's `TendstoInProb`; the CLT
  is stated as convergence of the CDF at every point.

- **Conforming networks.** The paper's network is a symmetric adjacency matrix with `Aᵢᵢ = 0`,
  and its exposure mapping depends on the neighbours' treatments. Encoding exposure as a unit's
  own treatment (trait = the unit) amounts to a self-loop, so the sharing argument above runs in
  one direction only: our framework contains the paper's, not conversely. Some counterexamples
  are first built with own-treatment exposure, and `Conforming.lean` re-embeds each of them in a
  conforming network: a perfect matching `Aᵢⱼ = 1{j = σ(i)}` and exposure "some neighbour
  treated" (`nbrAny`), with treatments chosen so that every exposure is unchanged. Congruence
  lemmas (`nmrInd_congr`, `nmrEffect_congr`, `Yobs_congr`, ...) transfer every conclusion. The
  `*_conforming` theorems are the counterexamples cited below. The witnesses for the repaired
  theorems still use own-treatment exposure; they show that our (more general) theorems are not
  vacuous.

No definition was found unfaithful to the paper. Two statements in the Lean files were more
general than the paper's (Theorem 1 without positivity, Theorem 2 with joint positivity in place
of per-network positivity), so versions with exactly the paper's hypotheses were added:
`abs_E_htMeanObs_sub_muTrue_le_of_correct` and `E_nmrMean_eq_muTrue_of_correct`.

## Claims

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Def. 1, Def. 2, Ass. 1 | positivity, correct specification, consistency | Definitions | `NetPositive`, `CorrectlySpecifies`, `consistency`, `correct_obs_eq` |
| Thm 1 (`thm:ht_bias`) | `\|E μ̂_{A^sp}(c) − μ(c)\| ≤ (2κ/n) Σᵢ (1 − pᵢ(c; A* \| c; A^sp))`, sharp | Holds; positivity not needed; sharp for every design and pair of networks (finding 2) | `abs_E_htMeanObs_sub_muTrue_le`, `abs_E_htMeanObs_sub_muTrue_le_of_correct`, `E_htMeanObs_sharpOutcome_sub_muTrue`, `exists_htMeanObs_bias_eq_bound`, `abs_E_htMeanObs_sub_muTrue_lt` |
| Web App. A, effect bound | the same bound for `τ̂_{A^sp}` | Holds | `abs_E_htEffectObs_sub_tauTrue_le` |
| Web App. A, exact bias | `E μ̂_{A^sp}` and `B(c_l, c_k)` as weighted sums of potential outcomes | Holds; the same for every correct `A*` | `E_htMeanObs_misspec`, `E_htEffectObs_misspec`, `biasWeight`, `misspec_bias_indep` |
| Cor. 1 | `A^sp` correct gives `E μ̂ = μ` | Holds | `E_htMeanObs_eq_muTrue`, `condProp_self` |
| Thm 2 (`thm:unbiased_of_multiple_robust_HT`) | per-network positivity and one correct network give `E μ̂_𝒜(c) = μ(c)` | **False as stated**; holds with joint positivity, which is necessary (finding 1) | counterexamples `nmr_joint_pos_counterexample`, `nmr_joint_pos_counterexample_strict`, `nmr_joint_pos_counterexample_blind`; repairs `E_nmrMean_eq_muTrue`, `E_nmrEffect_eq_tauTrue`, `E_nmrMean_eq_muTrue_of_correct`, `E_nmrEffect_eq_tauTrue_of_correct`; necessity `nmr_unbiased_iff`; `E_nmrMean` (no positivity) |
| Web App. B, eq. (`hajek_bounds`) | printed as `\|μ̂ᴴ_𝒜 − μ\| ≤ √(Var V₁ · Var V₂)`; the text calls it a bias bound | **False** under either reading (the random `\|μ̂ᴴ − μ\|` or the bias `\|E μ̂ᴴ − μ\|`); the Hartley–Ross bound holds (finding 3) | `wn_hajek_bound_counterexample_conforming`, `wn_hajek_bound_counterexample`, `nmr_hajek_bias_le`, `nmrHajek_eq_hajekMean` |
| Web App. C, eqs. (`var_NMR_HT`), (`cov_NMR_ht`) | variance and covariance of the NMR estimator | Holds | `Var_nmrTotal`, `Cov_nmrTotal`, `Var_nmrTotal_paper`, `Cov_nmrTotal_paper` (via `nmrTotal_eq_htTotal`) |
| Web App. C, `Var̂` | the Young-inequality variance estimator | Typo in the second term (finding 4) | Causalean's `htEffectVarEstA` for the intersected mapping `nmrExpo` |
| Prop. C.1 (`prop:conserv_ce_estimator`) | `E Var̂ ≥ Var τ̂_𝒜` | Holds | `var_nmrEffect_le_E_varEst` |
| Ass. A.3, A.4, Prop. A.1 (`prop:network_unique`) | at most one correct network | Holds | `Distinguishable`, `DistinguishesNetworks`, `eq_of_properlySpecified_of_injective`, `eq_of_correctlySpecifies` |
| Prop. A.2 | the threshold mapping (10) satisfies A.3 | Holds; proof simplified (finding 8) | `exists_threshold_split`, `thresholdExpo`, `distinguishable_nbrTraits`, `wn_threshold_unique` |
| Ass. 5 (`ass:exposure_dependence`) | `Σᵢ Σ_{j≠i} Cov(Iᵢ, Iⱼ) = o(n²)` | A signed sum; too weak for Thm 3 (finding 5) | `nmrCov` |
| Thm 3 (`thm:consistency`) | `τ̂_𝒜 − τ →ᵖ 0` | **False as stated**: a real error (signed Assumption 5) and an omitted standing condition (uniform overlap). Holds under uniform joint positivity and `Σ\|Cov\| = o(n²)`, a sufficient condition (finding 5) | counterexamples `nmr_signed_cov_counterexample_conforming`, `nmr_positivity_counterexample_conforming` (own-treatment versions without the suffix); repairs `tendstoInProb_nmrMean`, `tendstoInProb_nmrEffect`; finite bounds `Var_nmrTotal_le`, `nmrMean_tail_le` |
| Ass. 6 (`ass:bound_deg`), Thm 4 (`thm:clt`) | `(τ̂_𝒜 − τ)/√Var →ᵈ N(0, 1)` | **False as stated**, a proof gap: no variance lower bound, and pairwise dependence is not a dependency graph. Holds with a dependency graph and a variance floor, a sufficient condition (finding 6) | counterexample `nmr_clt_counterexample_conforming` (Lean) and the pairwise-dependence example (Python only); repair `tendsto_cdf_std_nmrEffect` |
| Thm 5 (`thm:valid_ci`) | coverage `→ c ≥ 1 − α` | **False as stated**, through Theorem 4's degenerate example (finding 7). The repair only reduces the theorem to the claim that `Var̂` does not asymptotically undershoot `Var τ̂_𝒜`; that concentration claim is assumed, not proved, and remains open. The witness uses the oracle variance as `Var̂`, so it checks only that the hypotheses are consistent | counterexamples `nmr_ci_counterexample_conforming`, `nmr_ci_liminf_counterexample_conforming`; repair `le_liminf_nmr_ci_coverage` (conditional); witness `witness_le_liminf_nmr_ci_coverage` (oracle variance) |
| Web App. E.1 | `E τ̂_𝒜 = τ̄` (expected exposure effects) | Holds with no specification or positivity assumption | `eeeOutcome`, `E_nmrMean_eee`, `E_nmrEffect_eee`, `eeeOutcome_of_spec` |
| Thm 2(M) (Web App. E.2) | EMR estimator unbiased under Def. 1(M) | The paper presents this as a sketch (main text, near line 677: "a sketch of the proof"). **False as stated**, same gap as Thm 2; holds with joint positivity | `E_emrMean_eq_muTrue`, `emr_positivity_counterexample`, `emrMean_eq_nmrMean` |

Witnesses (`Witness.lean`) show that every repaired theorem applies to a non-trivial instance:
`witness_nmr_unbiased`, `witness_tendstoInProb_nmrEffect`, `witness_tendsto_cdf_std_nmrEffect`, `witness_le_liminf_nmr_ci_coverage`.
`witness_le_liminf_nmr_ci_coverage` takes the oracle variance as `Var̂`, which never undershoots, so it shows
only that the hypotheses of `le_liminf_nmr_ci_coverage` are consistent. A witness with a real
estimator would need the concentration result that is not formalized (see "Not formalized").

## Findings

1. **Theorem 2 needs joint positivity.** Theorem 2 assumes that each network in `𝒜` satisfies
   positivity (Definition 1), but the proof divides by `p_i^{(𝒜)}(c)`, the probability that
   *every* network gives unit `i` exposure `c`. Per-network positivity does not make this
   positive.
   - **Counterexample** (`nmr_joint_pos_counterexample_strict`). Three units `i, j, k` with
     treatments `(Z_i, Z_j, Z_k) = (B₁, B₂, 1 − B₂)` for two fair coins `B₁, B₂`, exposure "at
     least one neighbour treated", `A1 = {i–j, j–k}` and `A2 = {i–k, j–k}`. Each network satisfies
     Definition 1, `A1` correctly specifies the outcomes `Ỹᵤ(c) = 1{c}`, and `A2` does not. Unit
     `i`'s exposures under the two networks never agree, so `p_i^{(𝒜)}(c) = 0` for both exposures
     and unit `i` is never selected. Then `E τ̂_𝒜 = 2/3`, while `τ = 1`. The simpler
     `nmr_joint_pos_counterexample` uses `Ỹ ≡ 1`, under which both networks are correct.
   - The failure does not depend on the convention for `0/0`: unit `i`'s term is identically
     zero, so the estimator ignores `Ỹᵢ` whatever value the convention gives
     (`nmr_joint_pos_counterexample_blind`).
   - **Repair, keeping every hypothesis of the paper.** Add `p_i^{(𝒜)}(c) > 0` for every `i`
     (`E_nmrMean_eq_muTrue_of_correct`, `E_nmrEffect_eq_tauTrue_of_correct`). The condition is also necessary:
     `μ̂_𝒜(c)` is unbiased for every outcome table exactly when it holds (`nmr_unbiased_iff`).
     Under full-support designs it holds exactly when some assignment gives exposure `c` under
     every network (`nmrProp_pos_iff_of_full_support`).
   - Without it, `E μ̂_𝒜(c)` is the average of `Ỹᵢ(c)` over the units with positive joint
     probability, divided by `n` (`E_nmrMean`).
   - The same gap affects Theorem 2(M) (`emr_positivity_counterexample`) and Theorems 3 to 5,
     whose proofs cite Theorem 2.
2. **Theorem 1 needs no positivity.** The bound holds when `A^sp` or `A*` fails positivity
   (`abs_E_htMeanObs_sub_muTrue_le`, under the `0/0 = 0` convention for the conditional probabilities). The
   paper's proof is correct; `abs_E_htMeanObs_sub_muTrue_le_of_correct` states the theorem with the paper's
   hypotheses.
   - Sharpness holds for every design, mapping and pair of networks once `A^sp` satisfies
     positivity (`exists_htMeanObs_bias_eq_bound`).
   - Without positivity of `A^sp` the bound need not be sharp (`abs_E_htMeanObs_sub_muTrue_lt`). This is
     consistent with the paper, which assumes positivity.
3. **The Hájek bound of Web Appendix B is false.** The display is
   `|μ̂ᴴ_𝒜(c) − μ(c)| ≤ √(Var V₁ · Var V₂)`, with `V₁ = Σᵢ Iᵢ Yᵢ/pᵢ` and `V₂ = Σᵢ Iᵢ/pᵢ`. As
   printed it bounds the random error `|μ̂ᴴ − μ|`; the surrounding text calls it a bias bound,
   `|E μ̂ᴴ − μ|`. It is false under both readings.
   - **Counterexample** (`wn_hajek_bound_counterexample_conforming`). Two matched units, exactly
     one treated, exposure "some neighbour treated", so unit 0 is exposed with probability `1/4`,
     and `Ỹᵢ(1) = P(unit i exposed)`, `Ỹᵢ(0) = 0`. Then `V₁` is constant, so the bound is `0`, yet
     the bias is `1/8` and `|μ̂ᴴ − μ| = 1/4` at every assignment. (`wn_hajek_bound_counterexample`
     is the same example with own-treatment exposure.)
   - **Repair.** The Hartley–Ross identity gives `|E μ̂ᴴ − μ| ≤ √(Var(V₂/n) · Var(μ̂ᴴ))`
     (`nmr_hajek_bias_le`). The paper's display has `Var V₁` where `Var μ̂ᴴ` belongs, and drops
     the factor `1/n`.
4. **Typo in `Var̂`.** In the second term of the variance estimator the indicator filter is
   written `p_ij(c_k, c_ℓ)`; the estimator is conservative with `p_ij(c_ℓ)` (the same-exposure
   joint probability). Lean uses the latter, through Causalean's `propPairSame`.
5. **Theorem 3 (consistency) is false as stated.** The two counterexamples are of different
   kinds: (a) is an error in the argument, (b) is a standing condition the proof uses but the
   theorem omits.
   - **(a) Assumption 5 is a signed sum; this is a real error.** The proof bounds `Σ Cov · w` by
     a constant times `Σ Cov`, which needs absolute values. Counterexample
     (`nmr_signed_cov_counterexample_conforming`): `2(n + 1)` units in two groups, each unit
     matched to a partner in the other group, one fair coin treating every unit of one group,
     exposure "some neighbour treated" (so a unit is exposed exactly when its own group is the
     one not treated), outcomes `Ỹᵢ(1) = ±1` by group and `Ỹᵢ(0) = 0`. Positivity holds with
     probability `1/2`, the single network is correct, and the signed covariance sum is
     `∓(n + 1)/2 = o(n²)` for every pair of exposures. Yet `|τ̂_𝒜 − τ| = 1` at every assignment.
     The absolute covariance sum is of order `n²`.
   - **(b) Uniform overlap is an omitted standing condition.** The proof's constant `κ₂` with
     `1/p ≤ κ₂` presumes that exposure probabilities are bounded away from zero uniformly in `n`,
     a standard overlap condition the theorem does not state. Definition 1 gives positivity at
     each `n` only. This is an omitted assumption, not an error in the method. Counterexample
     (`nmr_positivity_counterexample_conforming`): `2(n + 1)` units in matched pairs,
     exactly one unit treated, uniformly, exposure "some neighbour treated", the same outcomes. Positivity
     holds, `Σᵢ Σ_{j≠i} |Cov| ≤ 1` (so Assumption 5 holds even with absolute values), and still
     `|τ̂_𝒜 − τ| = 1` at every assignment, since `pᵢ(1) = 1/(2(n + 1)) → 0`.
   - Smaller slips: `κ/κ₂` should be `κκ₂`, and `p(1 − p) ≤ 1/4`, not `1/2`. Neither matters for
     an `O(·)` bound.
   - **Repair, sufficient conditions** (`tendstoInProb_nmrMean`, `tendstoInProb_nmrEffect`):
     a correct network in
     `𝒜`, joint probabilities `p_i^{(𝒜)}(c) ≥ δ > 0` for all `n` and `i`, `|Ỹ| ≤ κ`, `n → ∞`, and
     `Σᵢ Σ_{j≠i} |Cov(Iᵢ(c), Iⱼ(c))| = o(n²)`. The finite-sample bound behind it is
     `Var(n μ̂_𝒜(c)) ≤ n κ²/δ + (κ/δ)² Σᵢ Σ_{j≠i} |Cov_ij|` (`Var_nmrTotal_le`), with the
     Chebyshev rate `nmrMean_tail_le`.
6. **Theorem 4 (CLT) is false as stated; the proof has a gap.**
   - **(G1) No variance lower bound.** The proof shows `Var(n τ̂) = O(n)`, an upper bound, and
     concludes `n / Var^{3/2} → 0`, which does not follow: it needs a *lower* bound. A variance
     floor is a standard condition in dependency-graph CLTs, and the paper omits it.
     Counterexample (`nmr_clt_counterexample_conforming`): `2n + 2` units in
     matched pairs, independent fair-coin treatments, exposure "some neighbour treated" (the
     partner's treatment), one correct network, `Ỹ_0(1) = 1` and every other potential outcome
     `0`. Every stated hypothesis holds: the network is symmetric without self-loops, positivity
     is `1/2`, outcomes are bounded, and different units' exposures are independent (degree `0`
     in the paper's graph; the Lean statement also exhibits a dependency graph of degree `1`).
     But `(2n + 2)² Var τ̂ = 1`, and the standardized estimator equals `±1` with probability
     `1/2` each for every `n`, so it does not converge to `N(0, 1)`.
   - **(G2) Pairwise dependence is not a dependency graph.** The paper joins `i` and `j` when
     `Iᵢ` and `Iⱼ` are dependent. Baldi and Rinott's CLT needs a graph in which non-adjacent
     *sets* of variables are independent. Counterexample (exact enumeration in Python,
     `test_clt_counterexample_pairwise`): `k` fair coins; units are the nonempty subsets `S` of
     `[k]`, with exposure the parity of the coins in `S`. The exposures are pairwise independent,
     so the paper's graph has no edges, and `Var(N τ̂) = N` with `N = 2ᵏ − 1`. Yet
     `P(T ≤ 0) = 2^{−k} → 0`, not `1/2`.
   - **Repair, sufficient conditions** (`tendsto_cdf_std_nmrEffect`): uniform joint positivity, bounded outcomes, a
     dependency graph for the unit contributions `nmrSummand` (Causalean's `DepGraph`: disjoint
     non-adjacent blocks are independent) with bounded degree, and a variance floor
     `n Var τ̂_𝒜 ≥ c₀ > 0` eventually. The proof applies Causalean's
     `dependency_studentized_cdf` (Rinott's bound).
7. **Theorem 5 (confidence intervals) is false as stated.** The failure comes from the same
   degenerate example as Theorem 4, not from an independent flaw.
   - **Counterexample** (`nmr_ci_counterexample_conforming`): the example of finding 6
     (G1). When unit 0's partner is untreated, every observed outcome is `0`, so `τ̂ = 0` and
     `Var̂ = 0` (it is a quadratic form in the observed outcomes). The interval is then `{0}`,
     which misses `τ = 1/(2n + 2)`. Coverage is at most `1/2` for every `z` and every `n`
     (`nmr_ci_liminf_counterexample_conforming`: the liminf is below `1 − α` for every
     `α < 1/2`). In Python the coverage is exactly `1/2` for `z ≥ 1/2` and `0` for `z < 1/2`.
   - **Scale of the proof's bound.** The proof shows `Var(Var̂) = O(n⁻² D²)` and concludes that
     `Var̂` concentrates. But `Var τ̂` is itself of order `1/n`, so concentration relative to it
     needs `Var(Var̂) = o(n⁻²)`. With a bounded-degree dependency graph, the correct count of the
     quadruple sum gives `O(D³/n³)`, which suffices, but the proof does not give it.
   - Boundedness of the `φ_ij` needs `p_ij ∈ {0} ∪ [δ₂, 1]`; otherwise `(p_ij − pᵢpⱼ)/p_ij` is
     unbounded.
   - The conclusion "coverage `→ c ≥ 1 − α`" assumes the limit exists. The correct conclusion is
     `liminf ≥ 1 − α`.
   - **Repair, conditional** (`le_liminf_nmr_ci_coverage`): the hypotheses of the repaired CLT (with
     the variance floor at every `n`) plus "`Var̂` does not undershoot": for every `η > 0`,
     `P(Var̂ < (1 − η) Var τ̂_𝒜) → 0`. Then the Wald interval has liminf coverage at least
     `1 − α`. This reduces Theorem 5 to that concentration claim for the paper's `Var̂`, which is
     the substance of the theorem and remains open here.
8. **Proposition A.2's proof is correct but longer than needed.** The case analysis is replaced
   by one minimal-count argument (`exists_threshold_split`). Positivity of both networks implies
   `0 ≤ νᵢ < 1`, and positivity is used only on the side with the larger neighbourhood.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Thm 2 | corrected | major | The main unbiasedness claim of the NMR estimator is false under the stated per-network positivity (`nmr_joint_pos_counterexample_strict`: `E τ̂ = 2/3`, `τ = 1`). Joint positivity repairs it and is necessary. The gap carries over to Theorem 2(M) and to the asymptotic results. |
| Thm 3 | corrected | major | The consistency theorem is false as stated, from a real error (Assumption 5 is a signed sum where the proof needs absolute values) and an omitted standing condition (uniform overlap). A reader would conclude consistency in settings where `\|τ̂ − τ\| = 1` at every assignment. |
| Thm 4 | corrected | moderate | False as stated through a degenerate example (no variance floor) and a pairwise-versus-dependency-graph gap in the proof; both are standard conditions in dependency-graph CLTs, so the repair is routine. |
| Thm 5 | falseCounterexample | moderate | False as stated through the same degenerate example as Theorem 4, not through an independent flaw. The repair only reduces the theorem to the open claim that `Var̂` does not undershoot, so no unconditional repair is proved, hence the verdict. |
| Web App. B Hájek bound | corrected | moderate | The printed bound is false under both readings (`wn_hajek_bound_counterexample_conforming`: the bound is `0`, the bias `1/8`); the Hartley–Ross bound holds. A secondary, appendix claim. |
| Thm 2(M) | corrected | moderate | The same joint-positivity gap as Theorem 2, in a result the paper presents as a sketch (Web Appendix E.2). |
| Assumption 5 | corrected | moderate | The signed covariance sum is too weak for Theorem 3 (finding 5a); the error is in the assumption, and `tendstoInProb_nmrMean` uses `Σ\|Cov\|` instead. |
| Thm 4 pairwise dependence (G2) | not formalized | none | Pairwise dependence is not a dependency graph; the same flaw as the Theorem 4 finding (counted there), checked by exact enumeration in Python only. |
| Prop. C.1 | asStated | nit | A typo in the indicator filter of the second term of `Var̂` (`p_ij(c_k, c_ℓ)` for `p_ij(c_ℓ)`); the conservative claim holds with the corrected estimator. |
| Thm 1 | asStated | remark | Holds without positivity and is sharp; Lean states it more generally and also with the paper's hypotheses. |
| Prop. A.2 | asStated | remark | The proof is correct; a minimal-count argument replaces the case analysis. |

## Not formalized

- **Concentration of `Var̂` (Theorem 5).** `le_liminf_nmr_ci_coverage` takes the undershoot condition
  as a hypothesis. Proving it for the paper's estimator needs a fourth-moment count over the
  dependency graph and the bound `p_ij ∈ {0} ∪ [δ₂, 1]` (finding 7). Causalean's
  `var_edge_sum_le` would supply the counting step.
- **The pairwise-dependence counterexample (G2) in Lean.** It is checked by exact enumeration in
  Python for small `k`. A Lean proof needs the parity design's pairwise independence and the exact
  tail probability `2^{−k}`; G1 already shows Theorem 4 is false as stated.
- **The growing-degree relaxation** after Assumption 6 ("`κ₃` may grow at a sub-linear rate").
  It is a remark without a precise rate.
- **Covariate adjustment** (§5.1) makes no formal claim.
- **Simulations and data analysis** (§6, §7, Web Appendix F).

## Modules

| File | Lines | Content |
|---|---|---|
| `WeinsteinNevo.lean` | 756 | Definitions 1–2, Assumption 1; Theorem 1 with exact bias and sharpness; Corollary 1; the NMR estimator; Theorem 2, its counterexamples and repairs; `nmr_unbiased_iff` |
| `Variance.lean` | 403 | NMR as HT for the intersected mapping (`nmrExpo`); variance and covariance; Proposition C.1; NMR Hájek, `nmr_hajek_bias_le`, `wn_hajek_bound_counterexample` |
| `Uniqueness.lean` | 247 | Assumption A.3, Propositions A.1 and A.2, `wn_threshold_unique` |
| `ExposureRobust.lean` | 161 | Web Appendix E: expected exposure effects, the EMR estimator, Theorem 2(M) and its counterexample |
| `WeinsteinNevoAsymptotic.lean` | 722 | `nmrCov`, `Var_nmrTotal_le`, `nmrMean_tail_le`; repaired Theorem 3; both Theorem 3 counterexamples; `nmrSummand` and repaired Theorem 4 |
| `CLTCounterexample.lean` | 308 | the G1 example; Theorem 4 and Theorem 5 counterexamples; `wnOwnDep` (dependency graph for own-treatment exposure) |
| `Confidence.lean` | 77 | repaired Theorem 5 (conditional) via `conservative_wald_liminf_of_feasible_studentized_cdf` |
| `Conforming.lean` | 477 | `matchAdj`, `nbrAny`, the congruence lemmas, `DepGraph.ofEq`; the counterexamples to Theorems 3, 4, 5 and the Hájek bound in paper-conforming networks |
| `Witness.lean` | 264 | non-vacuity: two networks (one misspecified) with joint positivity for Theorems 1–2; the constant-effect sequence (`δ = 1/2`, `κ = 1`, zero covariances, degree 1, `n Var τ̂ = 1`) for Theorems 3–5 |

## Verification

- `lake build` (all default targets): `Build completed successfully (7831 jobs)`.
  Log: `~/data/experiment-lib/nevo-13.log`.
- `grep -w 'sorry\|admit\|axiom\|native_decide'` finds nothing in `Papers/WeinsteinNevo/`.
- `#print axioms` on 46 main, counterexample and witness theorems: each depends on
  `[propext, Classical.choice, Quot.sound]` only. Log:
  `~/data/experiment-lib/nevo-axioms.log`.
- `typos` is clean on `Papers/WeinsteinNevo/` and the test file.
- `uv run --no-project --with pytest python -m pytest tests/test_exact_weinstein_nevo.py`:
  517 passed, 18 skipped (the skips are carried over from the older mirror in the
  cluster-randomization worktree). The checks cover Theorem 1 and its sharpness, the exact bias,
  Theorem 2 and every counterexample above, Propositions A.1, A.2 and C.1, the Hájek bound and
  its Hartley–Ross repair, Web Appendix E, the variance bound behind repaired Theorem 3, the
  Theorem 3, 4 and 5 counterexamples (including G2), their matching (conforming) versions, and
  the witnesses.
