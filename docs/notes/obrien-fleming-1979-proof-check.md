# Proof check: O'Brien and Fleming, "A Multiple Testing Procedure for Clinical Trials" (doi:10.2307/2530245)

Lean: `ExperimentLib/Papers/OBrienFleming1979/` (namespace `ExperimentLib.OBrienFleming1979`):
`Basic.lean`, `Paper.lean`, on the shared group-sequential model in
`ExperimentLib/Statistics/Sequential/GroupSequential/` (`Canonical.lean`, `Boundary.lean`,
`Law.lean`).
Sorry-free; `scripts/axcheck.sh OBrienFleming1979` passes for all 9 aliases (`propext`,
`Classical.choice`, `Quot.sound` only). Python mirror: `tests/test_exact_obrien_fleming_1979.py`
(33 tests). Linear: JRN-706.

Source: Biometrics 35(3), 549–556 (1979), JSTOR scan in
`~/data/experiment-lib/papers/obrien-fleming-1979/`, licence International Biometric Society
copyright (no open licence), so `formalPapers := .ineligible`.

Read from: PDF text extraction (the PDF's text layer is OCR of a scan). Statements were
transcribed from the page images of pages 550 and 554; Tables 1, 2, 4 and 7 were read from the
images of pages 551, 552 and 554. The text layer misreads two Table 1 entries (`α = 0.09`,
`N = 4` is `3.147`, not `3.447`; `α = 0.005`, `N = 2` is `7.818`, not `7.848`).

## Summary

The procedure is sound and its normal-theory description is exact: rejecting at test `n` when
`(n/N) χ²(n) ≥ P(N, α)` is the boundary `|Z_n| ≥ √P √(N/n)`, the same as the flat boundary
`|B(n/N)| ≥ √P` for Brownian motion, and `P(N, α)` exists and is unique for every
`α ∈ (0, 1)`. Table 1 is a Monte Carlo estimate (10,000 samples), and its noise changes one
claim:

1. **The worked example's rejection at `α = 0.01` depends on Monte Carlo error** (moderate).
   Section 5 rejects at test 3 because `χ²(3) = 5.507 ≥ P(3, 0.02) = 5.462` (one-sided
   `α = 0.01`). The exact value is `P(3, 0.02) = 5.539`, so the procedure as defined does not
   reject. The example is the paper's illustration that the procedure keeps the single-sample
   decision while Pocock's does not; with exact constants both fail to reject at `0.01`. The claim
   is false, and the cause is Monte Carlo noise: the printed `5.462` is only 0.65 standard errors
   below the exact `5.5394`. Reading the example as
   two-sided `α = 0.01` does not rescue it: `P(3, 0.01)` is `6.503` printed and `6.734` exact,
   both above `5.507`. Verified in the mirror (`test_section_5_procedures`).
2. **Table 1 departs from the bound only by Monte Carlo noise** (remark). The final test alone
   has size `P(χ²₁ ≥ P(N, α))`, which is at most `α`, so `P(N, α) ≥ χ²_{1,1-α}` (Lean:
   `obf_nominal_le`). Twelve printed entries fall below this, including the whole `α = 0.001` row
   except `N = 4`, and the `N = 1` column is not exactly the `χ²₁` quantiles. With 10,000 samples
   every printed entry is within 2.04 standard errors of the exact value (largest: `α = 0.005`,
   `N = 3`, `7.442` against `7.955`; `α = 0.001`, `N = 1` is `1.31` standard errors). This is
   what a Monte Carlo table of this size gives; the paper calls the values approximate.
3. **Table 2's entries below `α` are noise; the sizes do rise with `N`** (remark). Six entries
   are below `α`, which the bound rules out for exact sizes, but all are within 1.6 Monte Carlo
   standard errors (`0.0976` at `N = 1`, `α = 0.10`, is 0.8 standard errors low). The exact sizes at `N = 5` are `0.1267`, `0.0610`
   and `0.0115` for `α = 0.10, 0.05, 0.01`, 15–27% above nominal, which "nearly equal to `α`"
   understates for `α = 0.10` and `0.05`.

The large-`N` remark (size tends to "nearly `2α`") is right: the limit is
`P(sup_{t≤1} |W(t)| ≥ z_{α/2})`, within `2·10⁻⁶` of `2α` for `α ≤ 0.1`.

## Paper outline

```yaml
estimand: "the size of the multiple testing procedure, P_0(max_n (n/N) chi^2(n) >= P(N, alpha)) = alpha"
settings:
  binomial-trial:
    random: "successes y_kn on treatment k between tests n - 1 and n, binomial(m_k, pi_k), independent"
    fixed: "N, m_1, m_2, alpha"
    law: "H_0: pi_1 = pi_2 = pi"
    results: ["Section 2", "Section 3, Pearson statistic", "Tables 3, 5 and 6", "Section 5"]
  normal-approximation:
    random: "U_1, ..., U_N independent N(0, 1)"
    fixed: "N, alpha"
    law: "Z_n* = (U_1 + ... + U_n)/sqrt n, T_n = (U_1 + ... + U_n)^2 / N"
    results: ["Section 3, normal approximation", "Section 3, Brownian motion", "Section 3, P(N, α)", "Table 1", "Table 2", "Section 3, large N", "Table 4"]
results:
  - label: "Section 2"
    kind: definition
    source: own
    statement: |
      In general, for the nth test, the study is terminated and the null hypothesis rejected if
      (n/N)\chi^2(n) \ge P(N, \alpha), where \chi^2(n) is the usual Pearson chi-square based on all
      data collected up to the nth test.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 3, Pearson statistic"
    kind: result
    source: own
    statement: |
      With this notation, \chi^2(n) may be represented as \chi^2(n) = Z_n^2, where
      Z_n = (p_{1n} - p_{2n})/[\hat{V}ar(p_{1n} - p_{2n})]^{1/2} and where
      \hat{V}ar(p_{1n} - p_{2n}) = \frac{S_{1n} + S_{2n}}{n^2 m_1 m_2}
      \left(1 - \frac{S_{1n} + S_{2n}}{n(m_1 + m_2)}\right) is the pooled estimate of variance.
    inherits: ["Section 2"]
    depends_on: []
    readings: []
  - label: "Section 3, normal approximation"
    kind: assumption
    source: own
    statement: |
      An approximate expression for Z_n, obtained by replacing the estimate of variance with its
      expectation, is given by Z_n^* = \sum_{i=1}^n U_i/\sqrt n where U_i \sim NID(0, 1).
    inherits: []
    depends_on: ["Section 3, Pearson statistic"]
    readings:
      - choice: "what P(N, alpha) is computed for"
        reading: "the percentile of max_n T_n under the normal approximation, T_n = (n/N) Z_n*^2"
        evidence: "the next sentence: approximate values for P(N, alpha) may be obtained ... evaluating the percentiles of max T_n"
  - label: "Section 3, Brownian motion"
    kind: result
    source: own
    statement: |
      Note that max\{T_n\} has the same distribution as max\{[W(n/N)]^2\}, 1 \le n \le N, where
      \{W(t) | 0 \le t \le 1\} represents Brownian motion.
    inherits: ["Section 3, normal approximation"]
    depends_on: []
    readings: []
  - label: "Section 3, P(N, α)"
    kind: definition
    source: own
    statement: |
      Thus approximate values for P(N, \alpha) may be obtained by generating standard normal
      variates (U_1, ..., U_N) and evaluating the percentiles of max\{T_n\}, 1 \le n \le N.
    inherits: ["Section 3, normal approximation"]
    depends_on: ["Section 2"]
    readings:
      - choice: "which percentile"
        reading: "the 1 - alpha percentile, so that P_0(max_n T_n >= P(N, alpha)) = alpha"
        evidence: "alpha is the size of the test (Section 2)"
  - label: "Table 1"
    kind: result
    source: own
    statement: |
      Table 1. Approximate Values of P(N, \alpha)
    inherits: ["Section 3, normal approximation"]
    depends_on: ["Section 3, P(N, α)"]
    readings: []
  - label: "Table 2"
    kind: result
    source: own
    statement: |
      In fact, the proportion of times that max\{T_n\}, 1 \le n \le N, exceeded
      \chi^2_{1,1-\alpha} (Table 2) in the 10,000 samples alluded to previously was nearly equal
      to \alpha in all cases, indicating that for practical purposes the approximation of
      P(N, \alpha) by \chi^2_{1,1-\alpha} is suitable for N \le 5.
    inherits: ["Section 3, normal approximation"]
    depends_on: ["Table 1"]
    readings: []
  - label: "Section 3, large N"
    kind: result
    source: "cited: a well-known property of Brownian motion"
    statement: |
      by a well-known property of Brownian motion, the proportion of times that max\{T_n\},
      1 \le n \le N, exceeds \chi^2_{1,1-\alpha} when N is large is no longer approximately
      \alpha but instead is nearly 2\alpha, for \alpha \le 0.5.
    inherits: ["Section 3, normal approximation"]
    depends_on: ["Section 3, Brownian motion"]
    readings:
      - choice: "N large"
        reading: "the limit N to infinity, P(sup_{t in [0,1]} |W(t)| >= z_{alpha/2})"
        evidence: "the Brownian motion representation two sentences earlier"
  - label: "Table 4"
    kind: result
    source: own
    statement: |
      Table 4. Percent of Rejections of H_0 Occurring at Test n, \alpha = .05 (.01).
    inherits: ["Section 3, normal approximation"]
    depends_on: ["Table 1"]
    readings: []
  - label: "Tables 3, 5 and 6"
    kind: result
    source: own
    statement: |
      Table 3. Comparison of Type I Error Rate for Multiple Testing (MT) and Single Sample (SS)
      Procedures. Table 5. Power of Multiple Testing (MT) versus Single Sample (SS) Procedures.
      Table 6. Average Sample Size.
    inherits: []
    depends_on: ["Section 2"]
    readings: []
  - label: "Section 5"
    kind: result
    source: own
    statement: |
      Using single sample methodology the observed difference is statistically significant at the
      P = .010 level. Using the multiple testing procedure with \alpha = .01, the same result would
      have occurred: termination upon completion of the third stage with the null hypothesis
      rejected. (Note that if a maximum of N = 4 tests had been planned with \alpha = .05, the trial
      would have terminated after the third test.) Conversely, using Pocock's sequential procedure,
      rejection would not have occurred at the .01 level; the highest level of significance
      achieved (after three tests) would have been approximately .025.
    inherits: ["Section 2"]
    depends_on: ["Table 1"]
    readings:
      - choice: "the one-sided modification of the procedure"
        reading: "reject at test n if Z_n is positive and (n/N) chi^2(n) >= P(N, 2 alpha)"
        evidence: "all tests are one-sided (page 554); the exact one-sided constant equals P(N, 2 alpha) to 1e-6, because crossing both sides has negligible probability"
symbols:
  - name: "P(N, alpha)"
    meaning: "the squared constant c^2 of the boundary |Z_n| >= c sqrt(N/n) (obrienFlemingConstant N alpha squared)"
  - name: "T_n"
    meaning: "(U_1 + ... + U_n)^2 / N = (n/N) Z_n*^2 = B(n/N)^2"
```

## Findings

### Section 5: the rejection at `α = 0.01` (moderate)

The example has `χ²(3) = 5.507` (reproduced exactly from Table 7's counts: cumulative
`14/21` against `38/42`). With `N = 3` and one-sided `α = 0.01` the procedure rejects at test 3
when `χ²(3) ≥ P(3, 0.02)`. Table 1 prints `5.462`, so the paper rejects; the exact constant is
`5.5394` (computed one-sided at `0.01` and two-sided at `0.02`, which agree to `10⁻⁶`), so the
procedure does not reject. The single-sample test does reject (`P = 0.0095`, printed `.010`). The
example's contrast between the procedures therefore rests on the Monte Carlo error of Table 1.
The other two claims hold: with `N = 4` and one-sided `α = 0.05` the statistics are
`0.15`, `1.89`, `4.13` against `P = 3.004`, so it stops at test 3; Pocock's one-sided level at
the observed maximum `Z = 2.347` is `0.0217`, printed "approximately `.025`" (a remark). Severity
moderate: a secondary claim, but the one the example is there to make. Mirror:
`test_table_7`, `test_section_5_procedures`.

### Table 1 and the bound `P(N, α) ≥ χ²_{1,1-α}` (remark)

`obf_nominal_le` proves that the nominal level of the final look, `P(|N(0,1)| ≥ √P(N, α))`, is at
most `α`. So no exact value can be below `χ²_{1,1-α}`. Printed entries below it: `α = 0.10, 0.09` at
`N = 1`; `0.03` at `N = 3`; `0.02` at `N = 2`; `0.01` and `0.005` at `N = 2, 3`; `0.001` at
`N = 1, 2, 3, 5`. The exact values (mirror, `test_table_1`) differ from the printed ones by up to
`0.77` (`α = 0.001`, `N = 1`) and `0.51` (`α = 0.005`, `N = 3`). In Monte Carlo standard errors
(10,000 samples, delta method through the density of `max T_n`) the violations are at most 2.04
(`α = 0.005`, `N = 3`), then `1.65` (`α = 0.03`, `N = 3`), `1.33` (`α = 0.01`, `N = 3`) and
`1.31` (`α = 0.001`, `N = 1`). Twelve of 65 entries below the bound is what noise of this size
gives near the bound, since the exact values sit only slightly above `χ²_{1,1-α}`. Severity
remark: the paper says the values are approximate. Mirror: `test_table_1`,
`test_monte_carlo_z_scores`.

### Table 2 (remark)

The exact size of rejecting when `max T_n ≥ χ²_{1,1-α}` increases with `N`: at `N = 5` it is
`0.1267`, `0.0610`, `0.0296`, `0.0235`, `0.0115`, `0.0056` for the six `α`. All printed entries are
within four binomial standard errors of these. Six printed entries (`N = 2` at `α = 0.02, 0.01,
0.005`; `N = 3` at `α = 0.01, 0.005`; and `N = 1` at `α = 0.10`) are below `α`, which the bound
rules out for exact sizes; they are within 1.6 Monte Carlo standard errors (`0.0976` at `N = 1`,
`α = 0.10`, is 0.8 below), so they are noise. The conclusion "nearly equal to `α` in all cases" is a judgment; an excess of 22% at
`α = 0.05`, `N = 5` is what a reader should know. Mirror: `test_table_2`,
`test_table_2_entries_below_alpha`.

### Remarks

* Table 4: printed shares agree with the exact ones within three Monte Carlo standard errors; the
  least likely is `N = 3`, `α = 0.05`, test 1 (printed `0.0`, exact `1.04` percent).
* Section 3, large `N`: the limit is `0.19999` (`α = 0.1`), `0.09999999` (`α = 0.05`) and
  `0.915` at `α = 0.5`; "nearly `2α` for `α ≤ 0.5`" holds, loosely at `0.5`.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Section 2 | `0 ≤ P` | `√P` in the boundary | regularity |
| Section 3, P(N, α) | `0 < N`, `0 < α < 1` | as for any size | implied by the setting |
| Section 3, normal approximation | `0 < N` in `zStat_equalTimes` | the look times `n/N` need `N ≠ 0` | regularity |
| Section 3, normal approximation | data reduction: `T_n = (n/N) χ²(n) = (n/N) Z_n²`, with `Z_n` replaced by `Z_n*`, and rejection `T_n ≥ P` is `|Z_n| ≥ √(PN/n)` | Lean works on the canonical `Z_n`; the step from the binomial data is the paper's approximation, not a Lean theorem | modelling reading |
| Section 3, Brownian motion | `0 < N`; `W` has the finite-dimensional laws of Brownian motion (`IsPreBrownianReal`) | only the values at `n/N` enter, so path continuity is not used | regularity |

## What is formalized

| Result | Lean | Verdict |
|---|---|---|
| Section 2 | `sec_2` (`obf_rule_iff`), normal-theory form only | partialProof |
| Section 3, normal approximation | `sec_3_normal` (`zStat_equalTimes`) | asStated |
| Section 3, Brownian motion | `sec_3_max` (`max_T_eq_max_brownian`); `sec_3_T` (`T_eq`) and `sec_3_partialSum` are the pointwise steps | asStated |
| Section 3, P(N, α) | `sec_3_size`, `sec_3_unique`, `sec_3_pos` | asStated |
| (untagged supporting lemma) | `sec_3_strictAnti` | none |
| Table 1 | `table_1_lower_bound` (`obf_nominal_le`), substitute | notFormalized, remark |

In the model `T_n` is the square of `(U_1 + ⋯ + U_n)/√N` exactly (`T_eq`), and the vector of these
partial sums has the law of `(W(n/N))_n` for any Brownian motion `W` (`map_brownian_eq`, in
`Statistics/Sequential/GroupSequential/Law.lean`). `max_T_eq_max_brownian` combines the two: `max T_n`
and `max W(n/N)²` have the same law, as the paper says. The outline's normal approximation is taken as the model; the
binomial procedure itself is not formalized.

## What is not formalized, and why

The Pearson identity `χ²(n) = Z_n²` with the pooled variance is algebra on a `2 × 2` table; the
mirror checks it in exact rational arithmetic on 300 random tables and on Table 7. Tables 1, 2
and 4 are recomputed exactly in the mirror. The extension to unequal group sizes (pages 551–552)
is not formalized. Tables 3, 5 and 6 are Monte Carlo with binomial data
and are not reproduced.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-13-group-sequential.txt` and `-2.txt`
to `-4.txt`.

* The O'Brien–Fleming boundary, multiple testing in this sense: absent (`O.?Brien`, `Fleming`,
  `group.?sequential`, `repeated significance`: only unrelated hits, such as extreme value
  theory and Kan extensions).
* Pearson chi-square: partial. `PaperLib/Statistics/GoodnessOfFit/PearsonChiSquared.lean` has the
  goodness-of-fit statistic `pearsonChiSquaredStat` and its limit law, and
  `PaperLib/Statistics/GoodnessOfFit/ContingencyTable.lean` a `2 × 2` table type, but neither has
  the two-sample identity `χ² = Z²` with pooled variance.
* Running maximum of Brownian motion and `P(sup |W| ≥ a)`: partial. PaperLib has the one-sided
  reflection law `IsFilteredPreBrownianReal.measure_le_processRunningMax_eq_two_mul`
  (`PaperLib/Probability/BrownianMotion/ReflectionHitting/ReflectionLaw.lean`) and the two-barrier
  series `stdWienerMeasure_norm_le_and_abs_eval_one_le`
  (`PaperLib/Probability/BrownianMotion/TwoBarrierReflection.lean`) for
  `P(‖γ‖ ≤ x, |γ(1)| ≤ ε)`, `0 < ε < x`; the law of `sup |W|` needs the limit `ε → x`, and
  PaperLib's Brownian chain is not built here, so the large-`N` limit is checked numerically.
* Pointers from the review search (log
  `~/data/experiment-lib/logs/upstream-search/2026-12-14-gsd-review1b.txt`), all partial:
  `PaperLib/Probability/BrownianMotion/ReflectionHitting/FirstPassage.lean` (running maximum and
  first-passage times of Brownian motion, continuous time only),
  `PaperLib/Probability/RandomWalk/ReflectionPrinciple/RunningMax.lean` (reflection principle for
  the simple random walk, not Gaussian increments),
  `PaperLib/Statistics/Sequential/SiegmundNu.lean` (Siegmund's overshoot function for one-sided
  boundaries, an approximation rather than the exact discrete-look probability) and
  `PaperLib/Probability/Concentration/BirnbaumTingey.lean` (exact linear-boundary crossing for
  the empirical distribution function). None gives the crossing probability of a Gaussian random
  walk at finitely many looks.
* `PaperLib/Statistics/MultipleTesting/ChiSquaredMax.lean` (maxima of independent `χ²` variables)
  does not apply: the `T_n` here are dependent.
* Other ingredients as in `docs/notes/pocock-1977-proof-check.md`.

## Statement grades

```yaml
- alias: "sec_2"
  label: "Section 2"
  grade: "weaker"
  back_translation: |
    For all N, k in {0, ..., N-1}, real P ≥ 0, and real z: P ≤ ((k+1)/N) z^2 if and only if
    sqrt(P) sqrt(N/(k+1)) ≤ |z|. Pure algebra: no data, Pearson statistic, or stopping rule.
- alias: "sec_3_normal"
  label: "Section 3, normal approximation"
  grade: "matched"
  back_translation: |
    For K ≥ 1 and times t_k = (k+1)/K, every k and every real sequence w: (sum_{i≤k} sqrt(t_i -
    t_{i-1}) w_i)/sqrt(t_k) = (w_0 + ... + w_k)/sqrt(k+1). The statement is pointwise; the standard
    normal law of the w_i comes from the model measure, not from this identity.
- alias: "sec_3_max"
  label: "Section 3, Brownian motion"
  grade: "regularity"
  back_translation: |
    For N ≥ 1, i.i.d. N(0,1) variables w_i, and any process W indexed by [0,inf) whose finite-
    dimensional laws are those of standard Brownian motion: max over n = 1..N of (w_1 + ... +
    w_n)^2/N has the same law as max over n = 1..N of W(n/N)^2. (Path continuity is not assumed, so
    this covers Brownian motion.)
- alias: "sec_3_T"
  label: "Section 3, Brownian motion"
  grade: "side result"
  back_translation: |
    For every N, k and real sequence w: (w_0 + ... + w_k)^2 / N = B_k(w)^2, where B_k(w) =
    sum_{i≤k} sqrt(t_i - t_{i-1}) w_i with t_i = (i+1)/N and t_{-1} = 0. Pointwise algebra: no
    maximum, no law, and no Brownian motion.
- alias: "sec_3_partialSum"
  label: "Section 3, Brownian motion"
  grade: "side result"
  back_translation: |
    For k < N, P ≥ 0, and every real sequence w: P ≤ ((k+1)/N) Z_k(w)^2 if and only if sqrt(P) ≤
    |B_k(w)|, where B_k is the partial sum at times (i+1)/N and Z_k = B_k/sqrt((k+1)/N). Pointwise;
    no probability statement.
- alias: "sec_3_size"
  label: "Section 3, P(N, α)"
  grade: "regularity"
  back_translation: |
    With Z_k = (w_0 + ... + w_k)/sqrt(k+1) for i.i.d. N(0,1) w_i (looks k = 0, ..., N-1), N ≥ 1,
    and 0 < alpha < 1, a chosen real c* with P(c* sqrt(N/(k+1)) ≤ |Z_k| for some k < N) = alpha
    does satisfy that equation, so it exists. P(N, alpha) is c*^2.
- alias: "sec_3_unique"
  label: "Section 3, P(N, α)"
  grade: "regularity"
  back_translation: |
    With Z_k = (w_0 + ... + w_k)/sqrt(k+1) for i.i.d. N(0,1) w_i (looks k = 0, ..., N-1), N ≥ 1,
    and 0 < alpha < 1, every real c with P(c sqrt(N/(k+1)) ≤ |Z_k| for some k < N) = alpha equals
    the chosen solution c*.
- alias: "sec_3_pos"
  label: "Section 3, P(N, α)"
  grade: "side result"
  back_translation: |
    With Z_k = (w_0 + ... + w_k)/sqrt(k+1) for i.i.d. N(0,1) w_i (looks k = 0, ..., N-1), N ≥ 1,
    and 0 < alpha < 1, the constant c* with P(c* sqrt(N/(k+1)) ≤ |Z_k| for some k < N) = alpha is
    strictly positive.
- alias: "table_1_lower_bound"
  label: "Table 1"
  grade: "substitute"
  back_translation: |
    With Z_k = (w_0 + ... + w_k)/sqrt(k+1) for i.i.d. N(0,1) w_i (looks k = 0, ..., N-1), N ≥ 1, 0
    < alpha < 1, and c* the size-alpha constant above: for a standard normal X, P(c* ≤ |X|) ≤
    alpha. No table entry is stated.
```

## Proof sketches

```yaml
- label: "Section 2"
  sketch: |
    Only the normal-theory form of the rule is proved. For `c ≥ 0`,
    `obfShape_le_iff_sq` says `c √(N / n) ≤ |z|` iff `c² ≤ (n / N) z²`, by squaring both nonnegative
    sides. `obf_rule_iff` applies it with `c = √P` and `Real.sq_sqrt`, so the printed rule
    `(n / N) Z_n² ≥ P` is the boundary `√P · obfShape N k` on `|Z_n|`. The Pearson identity
    `χ²(n) = Z_n²` and the binomial procedure are not formalized (hence `partialProof`).
- label: "Section 3, normal approximation"
  sketch: |
    This is a model identity, not a probabilistic argument. `zStat_equalTimes` unfolds `zStat`
    and `partialSum_equalTimes` and uses `Real.sqrt_div'` and `field_simp`, giving
    `Z_k = (ω 0 + ⋯ + ω k) / √(k + 1)` at the equally spaced times `equalTimes N`. This is the
    paper's `(U_1 + ⋯ + U_n) / √n` with the coordinates of the canonical sequence as the `U_i`.
- label: "Section 3, Brownian motion"
  sketch: |
    `T_eq` rewrites the partial sum at the equally spaced look with `partialSum_equalTimes`,
    `div_pow` and `Real.sq_sqrt`, so `(U_1 + ⋯ + U_n)² / N = partialSum (equalTimes N) k ω ^ 2`.
    `map_brownian_eq` shows that, for a process `W` with the finite-dimensional laws of Brownian
    motion, `(W(n / N))_n` has the law of the partial sums: the increments of `W` over the looks,
    divided by the square roots of their lengths, are independent standard normals, and summing
    them back telescopes to `W(n / N)`. Taking the maximum of the squares, a measurable function
    of the vector, gives `max_T_eq_max_brownian`. `obf_rule_iff_partialSum` combines `obf_rule_iff` with
    `obfShape_le_iff` to show the rule is the flat boundary `√P` on `|B(n / N)|`.
- label: "Section 3, P(N, α)"
  sketch: |
    `obf_size`, `obf_unique` and `obf_pos` specialize the general
    `crossingProb_boundaryConstant`, `boundaryConstant_unique` and `boundaryConstant_pos` to
    `equalTimes N` and `obfShape N`. These rest on `exists_unique_crossingProb_eq`. The size is a
    continuous function of the constant (`continuous_crossingProb`, because the largest ratio
    `maxRatio` has no atoms by `stdNormalSeq_maxRatio_eq`). It tends to `0` at infinity
    (`tendsto_crossingProb_atTop`) and equals `1` for nonpositive constants
    (`crossingProb_of_nonpos`), so the intermediate value theorem (`exists_upperTail_eq`) gives a
    root and positivity. Strict decrease on `[0, ∞)` (`crossingProb_strictAntiOn`, the supporting
    alias `sec_3_strictAnti`) holds because the joint law of the looks charges every open set of
    ratios, and gives uniqueness.
```

## Verification

* `scripts/axcheck.sh OBrienFleming1979`: 9/9 aliases, standard axioms only.
* `uv run -q --with pytest --with scipy --with numpy --with mpmath pytest
  tests/test_exact_obrien_fleming_1979.py -q`: 33 passed. The `N = 1` constants come from the
  same root-finding engine as the rest and are checked against `χ²₁` quantiles;
  `test_monte_carlo_z_scores` records the Monte Carlo z-scores of Tables 1 and 2.
* Independent Sonnet review (back-translation, upstream re-search): no drift. Following it,
  `sec_2` became `partialProof` (normal-theory form only), `sec_3_normal` was tagged, and the
  upstream entry now cites PaperLib's two-barrier series.
* Second review: Table 1 and Table 2 were lowered to remarks once measured in Monte Carlo
  standard errors (at most 2.04 and 1.6); Section 5 stays moderate as a false claim caused by
  noise; `sec_3_strictAnti` was untagged as a supporting lemma; the Brownian-motion verdict was
  tied to the model construction (and later proved, see the next item); the unequal-group-size extension was listed as not formalized;
  upstream pointers from the review search were added.
* Third review (statement grades, 2026-12-25): the aliases for "Section 3, Brownian motion" were
  pointwise identities with no law, so `asStated` was not supported. `max_T_eq_max_brownian` now
  states and proves the equality in law; the verdict is unchanged. Docstrings that credited Lean
  with `P(N, α) ≥ χ²_{1,1-α}` now say that only the size of the final test is proved.

## Upstream results used

As in the Pocock note, plus `map_measureReal_apply` and `Real.sqrt_le_sqrt_iff` (Mathlib).
