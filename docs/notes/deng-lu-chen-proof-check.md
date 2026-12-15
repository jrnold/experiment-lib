# Proof check: Deng, Lu & Chen, "Continuous Monitoring of A/B Tests without Pain: Optional Stopping in Bayesian Testing" (arXiv:1602.05549)

Lean: `ExperimentLib/Papers/DengLuChen/` (namespace `ExperimentLib.DengLuChen`).
Sorry-free; `#print axioms` on all 24 aliases in `Paper.lean` shows only `propext`,
`Classical.choice` and `Quot.sound`. Built by the `ExperimentLib.Papers.DengLuChen.+` glob
in `lakefile.toml`. Python mirror: `tests/test_exact_deng_lu_chen.py` (exact `Fraction`
enumeration of random non-i.i.d. laws on `{0,1}³` with random hitting times, the two-flip
examples, and float checks of the normal-mean formulas; 110 tests pass).

Source: arXiv v1 (the only version, checked 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/1602.05549/src/KDD2015-Submission.tex`, licence arXiv
non-exclusive distribution 1.0 (so `formalPapers := .ineligible`). Published at IEEE DSAA 2016
(doi 10.1109/DSAA.2016.33). The paper has one theorem, four examples and fourteen numbered
equations in order of appearance: (1) Bayes rule, (2) the main identity, (3) the normal Bayes
factor, (4) the composite Bayes factor, (5)–(8) the proof, (9)–(10) the NHST and Bayesian
rejection boundaries, (11)–(14) Appendices A and B.

## Summary

Theorem 1 is true, and more general than the paper's proof shows. If `τ` is a stopping time and
the `H₁` law is absolutely continuous with respect to the `H₀` law on what has been observed, then
`BF_τ` is the likelihood ratio on `ℱ_τ`: `E₁[f] = E₀[f BF_τ]` for every `ℱ_τ`-measurable `f`. The
posterior odds at `τ` are therefore calibrated, and stopping when they reach `K` keeps the false
discovery rate at most `1/(1 + K)`, whatever the stopping rule. I prove this on any finite sample
space with arbitrary observation maps, so with no i.i.d. assumption, as the paper's "Important
Remark" says. The bad practices of Section 5 fail as the paper says (Lean counterexamples).

I found one minor proof gap and two minor display errors, plus nits:

1. **The proof covers only atoms (minor).** The proof conditions on `{PostOdds_τ = K}` with
   `P > 0`. For the paper's own examples (normal data) such events have probability zero, so the
   proof as written proves nothing there. The general form above repairs it in one line.
2. **The Bayesian boundary (10) is one-sided, not `|√n x̄|` (minor).** For `δ > 0`, `BF > K`
   iff `√N x̄ > (δ/2)√N + log K/(δ√N)`. The printed absolute value would reject `H₀` at large
   negative `x̄`, where `BF → 0`.
3. **Eq. (11) has a spurious `σ` (minor).** With `δ = Δ/σ`, `Z = δ√N_E`, not `δ/√(σ²/N_E)`.
4. **Nits:** "rejecting `H₁`" for "rejecting `H₀`" (twice), "BF > 1/K" for "BF > K", a sign slip
   in Appendix A, and "variances" for standard deviations.

## Setting as formalized

- `Ω` is a finite type of whole data paths. `μ₀`, `μ₁ : Ω → ℝ` are the laws under `H₀` and `H₁`
  (only `μ₀ ≥ 0` and `μ₀ ω = 0 → μ₁ ω = 0` are assumed; neither need sum to one). What has been
  observed by time `t` is `obs t ω : β t`, any map; on a path space `Fin N → α` the natural choice
  is `prefixObs`.
- `cyl obs μ t ω` is the mass of the observed data, `bf` is `BF_t = P(𝐗_t | H₁)/P(𝐗_t | H₀)`, and
  `bfStop` is `BF_τ`. `IsStoppingTime obs τ` says `{τ = t}` is decided by `obs t`; `ObsAt obs τ f`
  says `f` is a function of what was seen at `τ` (`ℱ_τ`-measurability).
- A finite `Ω` covers every finite-horizon test with discrete data (the paper's "all practical
  cases"). Continuous data and unbounded `τ` are not formalized; see below.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (1) | posterior odds = prior odds × BF | definition | `postOdds` |
| Example 1 | optional stopping is a hitting time | correct; hitting times are stopping times | `hitTime_isStoppingTime` |
| Theorem 1 | `P(H₁ \| PostOdds_τ)/P(H₀ \| PostOdds_τ) = PostOdds_τ` | true; proof covers atoms only (finding 1); finite `Ω` | `calib`, `post_cond` |
| Eq. (2) | the same, as an identity | as Theorem 1 | `post_atom`, `post_calib` |
| Eq. (3) | `BF = exp(N δ(2x̄ − δ)/2)` | correct | `eq_bf1` |
| Eq. (4) | composite BF as a ratio of normal densities | correct; closed form proved | `bfComp_eq` |
| §3.2 | stopping at `PostOdds ≥ K` gives FDR `≤ 1/(1+K)` | correct, for any stopping rule | `fdr_bound` |
| Eq. (5) | `P(BF_τ = K \| H₁) = K P(BF_τ = K \| H₀)` | as Theorem 1 | `calib_atom` |
| Eq. (6) | fixed-horizon likelihood-ratio identity | correct | `calib_fixed` |
| Eqs. (7)–(8) | per-time identity on `{τ = t}` | correct | `calib_time` |
| §4 Important Remark | no i.i.d. needed | correct | `calib` (any `obs`) |
| Example 2 | re-analysis after a failed test is invalid | correct; two flips, any `3/4 < K < 9/4`, both `BF ≥ K` and `BF > K` rejection | `Coin.reanalysis_counterexample` |
| Example 3 | choosing the stopping point after seeing all data is invalid | correct; the argmax-BF rule on two flips | `Coin.peek_counterexample`, `Coin.peek_argmax` |
| Eq. (10) | Bayesian boundary `\|√n x̄\| > C₂√n + C₃/√n` | one-sided (finding 2) | `bf1_boundary`, `bf1_boundary_abs_false` |
| §6 | composite boundary is `O(√log n)` | correct; exact threshold and explicit two-sided `log` bounds proved, no limit statement | `bfComp_boundary`, `bfComp_threshold_bounds` |
| Eq. (11) | `Z = δ/√(σ²/N_E)` | `Z = δ√N_E` (finding 3) | `z_formula`, `z_formula_printed`, `z_formula_counterexample` |
| Eqs. (13)–(14) | EM steps | correct by hand | not formalized |

Non-vacuity: `Coin.witness_calib` (two flips, `H₀` fair, `H₁` a `3/4`-coin; stopping at the first
heads is a stopping time and `P(BF_τ = 3/2 | H₁) = 3/4 = (3/2) · 1/2`).

## Findings

### 1. The proof of Theorem 1 covers only atoms (minor)

The proof (Section 4) rewrites the claim as `P(BF_τ = K' | H₁) = K' P(BF_τ = K' | H₀)` "for any
`K` where `P(PostOdds_τ = K) > 0`". In the paper's setting the observations have Lebesgue densities
and, in the simulations, `BF_t` is a continuous function of `x̄`; then every such event has
probability zero and the conditional in eq. (2) must be read as a conditional expectation. The
argument extends directly: apply the likelihood-ratio identity to `A = {τ = t} ∩ {BF_t ∈ B}` for a
Borel `B`, giving `P₁(BF_τ ∈ B, τ < ∞) = E₀[BF_τ; BF_τ ∈ B, τ < ∞]`, which is
`P(H₁ | PostOdds_τ) = PostOdds_τ/(1 + PostOdds_τ)` almost surely on `{τ < ∞}`. `calib` is this form
on a finite space (for every `ℱ_τ`-measurable `f`, not only indicators of `{BF_τ ∈ B}`); `calib_atom`
and `post_cond` are the paper's atom form. Severity minor: the theorem is true, and the gap is a
step the paper's own change-of-measure argument fills.

Two related remarks. The theorem assumes `τ < ∞` almost surely but does not need it: every
identity holds on `{τ < ∞}`, and under `H₁` a futility-only rule may never stop with probability
at least `8/9` (`1/BF_t` is a nonnegative `H₁`-martingale, so `P₁(BF_t ≤ 1/9 ever) ≤ 1/9`). This is
a hand argument, not a Lean result. Two Python tests check truncated cases on an i.i.d. coin
(`H₀` rate `1/2`, `H₁` rate `2/3`): `test_unbounded_tau_needs_no_finiteness` checks
`P₁(τ ≤ 8) ≤ ¼ P₀(τ ≤ 8)` for the rule "stop when `BF_t ≤ 1/4`", and
`test_futility_rule_never_stops_with_prob_8_9` checks `0 < P₁(τ ≤ n) ≤ (1/9) P₀(τ ≤ n)`, hence
`P₁(τ > n) ≥ 8/9`, for "stop when `BF_t ≤ 1/9`" at horizons `n = 6, 10, 14`. The theorem also needs
`P(·|H₁) ≪ P(·|H₀)` on each `ℱ_t` for `BF_t` to be finite; the paper's densities give this.

### 2. The Bayesian boundary in eq. (10) is one-sided (minor)

Eq. (10) states the Bayesian rejection region for `H₀ : μ = 0` against `H₁ : μ = δ` as
`|√n x̄| > C₂√n + C₃/√n`. From eq. (3), for `δ > 0`, `BF > K` iff
`√N x̄ > (δ/2)√N + log K/(δ√N)` (`bf1_boundary`), with no absolute value. With `N = δ = K = 1` and
`x̄ = −1` the printed condition holds but `BF = e^{−3/2} < 1` (`bf1_boundary_abs_false`). The
paper's point, a boundary of order `√n`, is unaffected.

### 3. Eq. (11) has a spurious `σ` (minor)

Appendix A defines `N_E = 1/(1/N_T + 1/N_C)`, `σ²/N_E = σ_T²/N_T + σ_C²/N_C` and `δ = Δ/σ`, then
prints `Z = δ/√(σ²/N_E)`. Substituting `Δ = δσ` into `Z = Δ/√(σ²/N_E)` gives `Z = δ√N_E`
(`z_formula`); the printed form is `Z/σ` (`z_formula_printed`) and differs at `σ = 2`
(`z_formula_counterexample`). Appendix B uses the correct `δ ~ N(μ, 1/N_E)`, so nothing downstream
changes.

### 4. Nits

- The introduction and the paragraph after Theorem 1 say "rejecting `H₁` will expose us to a risk
  of a false rejection/discovery probability of `1/(K + 1)`"; it is rejecting `H₀` (accepting
  `H₁`) whose error probability is `P(H₀ | Data) = 1/(K + 1)`.
- Section 3.2: "still using the same rejection criteria of BF > 1/K" should be `BF > K`.
- Appendix A takes `Y` as treatment and `X` as control, then defines `Δ = x̄ − ȳ` and
  `μ = E(Δ)/σ = (τ_T − τ_C)/σ`; the sign is reversed. It also calls `σ_T`, `σ_C` "variances" while
  using `σ²` as the variance.
- Section 3.2 states the rejection rule as "posterior odds no less than `K`" and, two paragraphs
  later, as "BF>9" (also in the caption of the Section 3.4 figure). With continuous data the two
  agree almost surely. On
  discrete data they differ when a Bayes factor can equal `K`, so the Lean version of Example 2
  is stated for both.
- Section 3.4 says "under this `H₁`, `X_i ~ N(0, σ₀² + 1)`": true marginally, but the `X_i` are not
  independent under the mixture; eq. (4) correctly uses `x̄ ~ N(0, σ₀² + 1/N)`.

### Checked and correct

Eq. (3) (`eq_bf1`); eq. (4) and its closed form
`exp(z² a/(2(1 + a)))/√(1 + a)` with `a = N σ₀²` (`bfComp_eq`), and its exact boundary
`z² > (1 + a)/a (2 log K + log(1 + a))` (`bfComp_boundary`); the FDR reading of Section 3.2 for any
stopping rule (`fdr_bound`); the hitting-time construction of Example 1 (`hitTime_isStoppingTime`,
which needs the observation sets to grow). Eq. (13) and the
moment identity `E δ² = V² + 1/N_E` behind eq. (14) are correct by hand. The law-of-the-iterated-
logarithm argument in Section 6 is a heuristic and I did not check it.

**Section 6, `O(√log n)`.** Section 6 says the composite test has "an asymptotic rejection
boundary of `O(√log(n))`". Lean proves the exact threshold and, for `K ≥ 1` and `a = N σ₀² ≥ 1`,
the bounds `log a ≤ (1 + a)/a (2 log K + log(1 + a)) ≤ 2(2 log K + log 2 + log a)`
(`bfComp_threshold_bounds`). Since `log a = log N + log σ₀²`, the threshold is of order `log N` in
`z²` and `√log N` in `|z|`. No limit statement (`threshold/log N → 1`) is formalized.

**Example 2.** The paper gives no numbers. The Lean instance: two flips, the fixed-horizon test at
`N = 2` with threshold `K`, then the proper rule `stop` (stop after a first heads) applied only to
the paths where the test failed. For every `3/4 < K < 9/4` the test rejects exactly two heads
(`BF₂ = 9/4`), whether it rejects on `BF₂ ≥ K` or `BF₂ > K`, and on the remaining paths
`P(BF_τ = 3/2, H₁) = 3/16` but `(3/2) P(BF_τ = 3/2, H₀) = 3/8` (`Coin.reanalysis_counterexample`,
stated for both conventions). For `3/4 < K < 3/2` (`K = 1`, say) `stop` is continuous monitoring at
the same `K` under either convention (`Coin.stop_eq_one_iff`). The bounds on `K` matter: at
`K = 9/4` with strict rejection the test rejects nothing, no path is dropped, and calibration holds
(`3/4 = (3/2) · 1/2`; Python `test_reanalysis_boundary_thresholds`).

**Example 3.** The paper's rule is "collect all the data up to `N`, then find the best checkpoint
`t`". On two flips with checkpoints `t ∈ {1, 2}`, the checkpoint with the largest Bayes factor is
`t = 1` exactly when the second flip is tails, with no ties (`Coin.peek_argmax`), so the Lean rule
`peek` is that rule and not a stand-in. It is not a stopping time, and
`P(BF_τ = 3/2 | H₁) = 3/16 ≠ 3/8 = (3/2) P(BF_τ = 3/2 | H₀)` (`Coin.peek_counterexample`). This is
one two-flip instance; nothing is proved for general `N` or other laws.

## Not formalized

- Theorem 1 for continuous data and unbounded `τ`. This needs a measure-theoretic statement
  (restrictions of `P₁`, `P₀` to `ℱ_τ` and their Radon–Nikodym derivative); the finite form is the
  same argument and covers every discrete finite-horizon test.
- Eqs. (12)–(14) and the EM algorithm of Appendix B (checked by hand), Example 4 (a multiple-testing
  caveat), Table 1 and the figures (simulation output), and the law-of-the-iterated-logarithm
  argument.
