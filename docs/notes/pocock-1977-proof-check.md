# Proof check: Pocock, "Group sequential methods in the design and analysis of clinical trials" (doi:10.1093/biomet/64.2.191)

Lean: `ExperimentLib/Papers/Pocock1977/` (namespace `ExperimentLib.Pocock1977`): `Basic.lean`,
`Paper.lean`, on the shared group-sequential model in
`ExperimentLib/Statistics/Sequential/GroupSequential/` (`Tail.lean`, `Canonical.lean`,
`Boundary.lean`, `Law.lean`). Sorry-free; `scripts/axcheck.sh Pocock1977` passes for all 11 aliases
(`propext`, `Classical.choice`, `Quot.sound` only). Python mirror:
`tests/test_exact_pocock_1977.py` (94 tests, numerical integration). Linear: JRN-705.

Source: Biometrika 64(2), 191–199 (1977), scanned PDF in
`~/data/experiment-lib/papers/pocock-1977/`, licence Biometrika Trust copyright (no open licence),
so `formalPapers := .ineligible`.

Read from: PDF text extraction (the PDF's text layer is OCR of a scan). Statements were
transcribed from the page images of pages 192–194; Tables 1–4 were read from the images of
pages 193–194, not from the text layer, which garbles several digits.

## Summary

The theory of Section 2 holds. For every number of groups `N` and every `α ∈ (0, 1)` there is
exactly one nominal critical value `z` whose repeated two-sided test has size `α` (the paper
assumes this; it is proved here from continuity, strict monotonicity and the limits of the size),
its nominal level `α'` is at most `α`, and `α'` does not depend on `n` or `σ`: on normal data with any
`n` and `σ`, the repeated test has size `α` exactly at that constant (`stop_prob_null_iff`). The
probability of stopping under `μ_A - μ_B = δ` depends on `(n, δ, σ)` only through
`Δ = √n δ / (√2 σ)` (`stop_prob_eq_power`). The tables are mostly right. What is wrong:

1. **Table 2 has two wrong entries** (minor). For `N = 1`, `α = 0.01` and power `0.99`, `Δ` is
   `z_{0.005} + z_{0.01} = 4.902`, not `4.920`; for `N = 12`, `α = 0.01`, power `0.99` it is
   `1.545`, not `1.502` (at `1.502` the power is `0.985`). Verified in the mirror. A reader
   sizing a trial from these cells gets `n` wrong by 0.73% and 6%.
2. **Table 3 inherits the second error** (minor): its `N = 12`, `α = 0.01`, power `0.99` entry
   (`5.03`) is the expected number of groups at the wrong `Δ = 1.502`; at the right `Δ` it is
   `4.80`. Separately, `N = 20`, `α = 0.01`, power `0.99` is `7.70`, printed `7.67`.
3. Nits: Table 1, `N = 12`, `α = 0.05` has deviate `2.588`, printed `2.585`; `N = 7`,
   `α = 0.05` has `α' = 0.01294`, printed `0.0130`; Table 4's `nN` row is off in the last digit at
   `N = 2, 3, 5, 10` (exact `Δ`); the example's `n = 20.276` is printed `20.27`; the `P_i` display lacks
   absolute value bars.

All findings are verified in the mirror test by recursive numerical integration, cross-checked
against scipy's Genz integration (`K = 2, 3`) and closed forms.

## Paper outline

```yaml
estimand: "the overall significance level alpha of the repeated two-sided test, and its power at mu_A - mu_B = delta"
settings:
  normal-known-variance:
    random: "patient responses, normal with known variance sigma^2, means mu_A and mu_B; each group of 2n patients has n on each treatment"
    fixed: "n, N, sigma, alpha, alpha'"
    law: "group mean differences xbar_Aj - xbar_Bj independent N(mu_A - mu_B, 2 sigma^2 / n), j = 1, ..., N"
    results: ["Section 2, test statistic", "Section 2, nominal level", "Section 2, independence of n", "Section 2, N = 11", "Section 2, power depends on Δ", "Table 1", "Table 2", "Table 3", "Table 4", "Section 2, example", "Section 2, McPherson design", "Section 4.1"]
  other-responses:
    random: "t, exponential, binary, Wilcoxon and stratified responses (Section 3, Section 4.2)"
    fixed: "n, N, alpha'"
    law: "approximated by the normal design; justified by simulation"
    results: ["Section 3", "Tables 5–7"]
results:
  - label: "Section 2, test statistic"
    kind: definition
    source: own
    statement: |
      \bar d_i = \sum_{j=1}^i (\bar x_{Aj} - \bar x_{Bj})/i is normal with mean \delta = \mu_A - \mu_B
      and variance 2\sigma^2/(in) so that a two-sided significance test of the null hypothesis
      \mu_A = \mu_B applied after i groups has significance level
      P_i = 2[1 - \Phi\{\sqrt{(in)} \bar d_i / (\sqrt 2 \sigma)\}].
    inherits: []
    depends_on: []
    readings:
      - choice: "P_i is printed without absolute value bars on \\bar d_i"
        reading: "P_i = 2[1 - \\Phi(|Z_i|)] with Z_i = \\sqrt{in}\\, \\bar d_i / (\\sqrt 2 \\sigma)"
        evidence: "the test is called two-sided, and without bars P_i exceeds 1 for negative differences (page 192 image)"
      - choice: "how the data statistic maps to the canonical model used in Lean"
        reading: "d_i-bar ~ N(delta, 2 sigma^2/(i n)) with independent group differences, so under the null Z_i = (xi_1 + ... + xi_i)/sqrt(i) with xi_j iid N(0, 1); P_i = 2[1 - Phi(|Z_i|)], hence P_i is below alpha' iff |Z_i| exceeds z, with alpha' = 2[1 - Phi(z)] = nominalLevel z"
        evidence: "the paper's own description of d_i-bar (page 192); Phi is continuous and strictly increasing; sec_2_null gives the algebra"
  - label: "Section 2, nominal level"
    kind: result
    source: own
    statement: |
      a group sequential design requires that if P_i < \alpha', some nominal significance level,
      one would stop the trial ... Here \alpha' and N are chosen so that the overall
      significance level \alpha for the null hypothesis \mu_A = \mu_B has some desired value.
    inherits: ["Section 2, test statistic"]
    depends_on: []
    readings:
      - choice: "whether a suitable alpha' exists and is unique"
        reading: "for each N and each alpha in (0, 1) there is exactly one critical value z with P_0(some |Z_i| >= z, i <= N) = alpha"
        evidence: "Table 1 tabulates one alpha' per (N, alpha); the paper does not argue existence"
      - choice: "stop when P_i is strictly below alpha', against the weak boundary |Z_i| at least z"
        reading: "the boundary event |Z_i| = z is null, so both give the same size"
        evidence: "Z_i has a continuous law"
  - label: "Section 2, independence of n"
    kind: result
    source: own
    statement: |
      given N and \alpha the value of \alpha' does not depend on n since
      \{\bar x_{Aj} - \bar x_{Bj}\} (j = 1, ..., N) are identically distributed normal mean
      differences with known variance 2\sigma^2/n.
    inherits: ["Section 2, test statistic"]
    depends_on: ["Section 2, nominal level"]
    readings: []
  - label: "Section 2, N = 11"
    kind: result
    source: own
    statement: |
      It is interesting that for \alpha = 0.05 and N = 11 the nominal significance level
      \alpha' = 0.01.
    inherits: []
    depends_on: ["Table 1"]
    readings: []
  - label: "Section 2, power depends on Δ"
    kind: result
    source: own
    statement: |
      Hence, the power of detecting a difference \delta = \mu_A - \mu_B is a function of
      (\sqrt n \delta)/(\sqrt 2 \sigma) = \Delta, say.
    inherits: ["Section 2, test statistic"]
    depends_on: []
    readings:
      - choice: "a function of Delta given what"
        reading: "for fixed N, alpha and alpha', the power is a function of Delta alone"
        evidence: "the next sentence: Given Delta, N, alpha and alpha', one can ... compute 1 - beta"
  - label: "Table 1"
    kind: result
    source: own
    statement: |
      Table 1. The nominal significance level \alpha' and its corresponding standardized
      normal deviate z for use in normal group sequential testing, with known variance, for
      various values of number of groups N and overall significance level \alpha
    inherits: ["Section 2, test statistic"]
    depends_on: ["Section 2, nominal level"]
    readings: []
  - label: "Table 2"
    kind: result
    source: own
    statement: |
      Table 2. Values of \Delta = (\sqrt n \delta)/(\sqrt 2 \sigma) for normal group-sequential
      tests with various values of overall significance level, \alpha, power, 1 - \beta, and
      maximum number of groups, N
    inherits: ["Section 2, test statistic"]
    depends_on: ["Table 1", "Section 2, power depends on Δ"]
    readings: []
  - label: "Table 3"
    kind: result
    source: own
    statement: |
      Table 3. The average number of groups to termination of trial under the hypothesis
      \mu_A - \mu_B = \sqrt 2 \Delta \sigma / \sqrt n, where \Delta is obtained from Table 2 as a
      function of the maximum number of groups, N, overall significance level, \alpha, and
      power, 1 - \beta
    inherits: ["Section 2, test statistic"]
    depends_on: ["Table 2"]
    readings: []
  - label: "Table 4"
    kind: result
    source: own
    statement: |
      Table 4. Maximum and average number of patients under H_A for several values of N in a
      normal group sequential design with \alpha = 0.05, \delta = 0.5\sigma and 1 - \beta = 0.90.
    inherits: []
    depends_on: ["Table 2", "Table 3"]
    readings: []
  - label: "Section 2, example"
    kind: result
    source: own
    statement: |
      Then for N = 5 groups, \Delta = 1.592 from Table 2, so that n = 2 \times (1.592/0.5)^2 =
      20.27. From Table 3 ... the average number of patients on the inferior treatment =
      2.838 \times 20.27 = 57.5.
    inherits: []
    depends_on: ["Table 2", "Table 3"]
    readings: []
  - label: "Section 2, McPherson design"
    kind: result
    source: "cited: McPherson and Armitage (1971), program by C. K. McPherson"
    statement: |
      the equivalent sequential design based on repeated significance tests ... has a maximum
      of 121 patients on each treatment with an average number of 58.3 patients if
      \delta = 0.5\sigma.
    inherits: []
    depends_on: []
    readings:
      - choice: "which design"
        reading: "the Pocock test with n = 1, N = 121, alpha = 0.05, power 0.9 at delta = 0.5 sigma"
        evidence: "the sentence that follows: This result for n = 1 and N = 121"
  - label: "Section 3"
    kind: result
    source: own
    statement: |
      For example, if N = 5, n = 20, \alpha = 0.05 and 1 - \beta = 0.5 then, from Table 2,
      \Delta = 0.994 so that \lambda_A/\lambda_B = 1.37. (Also: \pi_B = 0.6552 or 0.3448 for
      \pi_A = 0.5; a difference of 0.467\sigma for N = 2, n = 20.)
    inherits: []
    depends_on: ["Table 2"]
    readings: []
  - label: "Tables 5–7"
    kind: result
    source: own
    statement: |
      Tables 5-7: estimates of overall significance level and power from 5000 simulations for
      group sequential t, Wilcoxon and stratified tests.
    inherits: []
    depends_on: ["Table 1", "Table 2"]
    readings: []
  - label: "Section 4.1"
    kind: result
    source: own
    statement: |
      For \alpha = 0.05 the regular group sequential t test should have \alpha' = 0.0158 from
      Table 1 and with power 1 - \beta = 0.5 or 0.9 one should have \Delta = 0.994 or 1.592
      respectively from Table 2.
    inherits: []
    depends_on: ["Table 1", "Table 2"]
    readings: []
symbols:
  - name: "n"
    meaning: "patients per treatment in each group (a group has 2n patients)"
  - name: "Delta"
    meaning: "sqrt(n) delta / (sqrt 2 sigma), the drift per group of Z on the sum scale: E Z_i = Delta sqrt(i)"
```

## Findings

### Table 2, two wrong cells (minor)

`N = 1` is the fixed-sample test, so `Δ = z_{α/2} + z_β` in closed form: for `α = 0.01` and power
`0.99` this is `2.5758 + 2.3263 = 4.902`; the table prints `4.920`. For `N = 12`, `α = 0.01`,
power `0.99` the exact `Δ` is `1.5454`; the table prints `1.502`, at which the power is `0.985`.
The neighbouring entries (`1.373` at `α = 0.05`, `1.389` for `N = 15`) show the printed value is
out of line. Severity minor: two cells, but a reader sizing a trial from them is off by 6% in
`n` at `N = 12`. Mirror: `test_table_2`, `test_table_2_mismatch_values`.

### Table 3, one cell computed at the wrong `Δ` (minor)

The `N = 12`, `α = 0.01`, power `0.99` entry `5.03` is the average number of groups at
`Δ = 1.502` (`5.033`), so it was computed from the wrong Table 2 value; at `Δ = 1.545` it is
`4.80`. `N = 20`, `α = 0.01`, power `0.99`: exact `7.700` (at either `Δ`), printed `7.67`.
Every other entry agrees with the value at the printed or the exact `Δ` to within `0.006`.
Mirror: `test_table_3`, `test_table_3_wrong_delta`.

### Table 1, `N = 12`, `α = 0.05` (nit)

The constant is `2.5880`; the table prints `2.585`, so the deviate is wrong. The printed
`α' = 0.0097` does not settle which digit is the misprint: `2.588` gives `0.009653` and `2.585`
gives `0.009738`, and both round to `0.0097`. The 25 other deviates agree to within half a unit in the last digit plus `0.0002` (`N = 20`,
`α = 0.01` is `3.2247`, printed `3.224`). Mirror: `test_table_1`.

### Nits

* `N = 7`, `α = 0.05`: `α' = 0.012937`, printed `0.0130`.
* Several Table 2 cells differ from the exact value by `0.0005`–`0.001`, within the bracket the
  mirror allows (half a unit plus `0.0007`).
* Table 4: `nN` from the exact `Δ` is `92.47`, `96.72`, `101.42`, `106.82`, `111.41` for
  `N = 2, 3, 5, 10, 20`, printed `92.4`, `96.6`, `101.5`, `106.9`, `111.4`; so `N = 2, 3, 5, 10`
  are off in the last digit and `N = 20` is right. From the printed (rounded) `Δ`, `N = 20` would
  give `111.6` and `N = 10` would give `106.9`, which is why the first pass flagged a different
  set.
* The example's `n = 2(1.592/0.5)² = 20.276` is printed `20.27`.
* The display of `P_i` omits the absolute value; checked on the page 192 image.

### Remarks

* `α = 0.05`, `N = 11`: `α' = 0.0101`, so "`α' = 0.01`" is right to two decimals.
* The McPherson–Armitage design (`N = 121`, `n = 1`): with Pocock's constant for `N = 121`
  (`2.894`) the power at `δ = 0.5σ` is `0.900` and the average number of patients per treatment
  is `58.2`, against the printed `58.3`. Consistent; the program may differ slightly.
* Section 3's worked conversions (`λ_A/λ_B = exp(0.994 √2/√20) = 1.369`, `π_B = 0.6552` or
  `0.3448`, `1.477 √(2/20) = 0.467`) and Section 4.1's `α' = 0.0158`, `Δ = 0.994`, `1.592` are
  reproduced.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Section 2, nominal level | `0 < N` | a design has at least one group | implied by the setting |
| Section 2, nominal level | `0 < α < 1` | a size `α ∉ (0, 1)` has no finite constant | implied by the setting |
| Section 2, test statistic | `0 < N` in `zStat_equalTimes` | the look times `i/N` need `N ≠ 0` | regularity |
| Section 2, all | `IsNormalDesign`: the group differences `d_j` are independent `N(δ, 2σ²/n)` | the paper's model, stated for the group mean differences rather than for single patients | implied by the setting |
| Section 2, test statistic | `P_i = 2[1 - Φ(|Z_i|)]`, and `P_i < α' ⇔ |Z_i| > z` with `α' = nominalLevel z` | Lean states the test through the critical value `z` | modelling reading |
| Section 2, independence of n | `0 < n`, `0 < σ` | standardization divides by `σ√(2/n)` | regularity |
| Section 2, power depends on Δ | `0 < n`, `0 < σ` | the same | regularity |

## What is formalized

The model is `Z_i = (ξ₁ + ⋯ + ξ_i) / √i` with independent standard normal `ξ_j`
(`zStat (equalTimes N)` in `Canonical.lean`, identified by `zStat_equalTimes`); the test rejects
when `|Z_i| ≥ c` for some `i ≤ N` (`crossingProb` in `Boundary.lean`).

| Result | Lean | Verdict |
|---|---|---|
| Section 2, nominal level | `sec_2_size`, `sec_2_unique` | asStated |
| Section 2, nominal level | `sec_2_nominal_le` (supporting fact the paper does not state; tagged under the label) | asStated |
| (untagged supporting lemmas) | `sec_2_pos`, `sec_2_strictAnti` | none |
| Section 2, independence of n | `sec_2_size_data` (`stop_prob_null_iff`); `sec_2_null` is the pointwise step | asStated |
| Section 2, test statistic | `sec_2_dbar` (`hasLaw_dbar`), `sec_2_level` (`single_look_level`); `sec_2_stat` is the canonical form | asStated, nit |
| Section 2, power depends on Δ | `sec_2_power` (`stop_prob_eq_power`); `sec_2_alt`, `sec_2_delta` are the pointwise steps | asStated |

The existence and uniqueness proof: the size `c ↦ P(max_i |Z_i| ≥ c)` is the upper tail of the
continuous random variable `max_i |Z_i|`, hence continuous; it is `1` for `c ≤ 0` and tends to
`0`; it is strictly decreasing on `[0, ∞)` because the canonical law has full support on
`ℝ^N` (any open set of values of `(Z_1, …, Z_N)` has positive probability), so
`P(c < max_i |Z_i| < c')` is positive.

## What is not formalized, and why

Tables 1–4 and the numerical examples are numerical quadrature; they are recomputed in the
mirror. Section 3 and Tables 5–7 are Monte Carlo studies of approximations for other responses;
the closed-form conversions in Section 3 are checked, the simulation estimates are not
reproduced.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-13-group-sequential.txt`,
`-2.txt`, `-3.txt`, `-4.txt` (copies of the first two in
`~/data/experiment-lib/logs/group-sequential/`).

* Group-sequential boundaries, Pocock's constant, repeated significance tests: absent. Terms
  `group.?sequential`, `Pocock`, `repeated significance`, `Armitage`, `boundary crossing`,
  `alpha.?spending`: no matches in Mathlib, PaperLib, TauCeti, cslib, cslib-frontier, or
  ExperimentLib (`ExperimentLib/Statistics/Sequential/` has always-valid and mixture martingale
  tests only).
* Joint law of `(Z_1, …, Z_N)`: partial. Mathlib has `Measure.infinitePi`, `stdGaussian`,
  `IsGaussian.map_eq_gaussianReal` and Brownian motion (`Mathlib/Probability/BrownianMotion/`),
  but no discrete partial-sum process with standardized marginals; built in `Canonical.lean`.
* Continuity of a cdf without atoms and upper tails: present,
  `MeasureTheory.Measure.continuous_cdf_of_noAtoms` and `measureReal_Ioi_eq_one_sub_cdf`
  (`TauCeti/Probability/Cdf.lean`); intermediate value theorem, `intermediate_value_Icc'`
  (`Mathlib/Topology/Order/IntermediateValue.lean`).
* Full support of a product of Gaussians: partial. `Measure.pi.isOpenPosMeasure` and
  `gaussianReal_absolutelyContinuous'` combine to it; the lemma on the canonical statistics is
  new (`stdNormalSeq_pos_of_isOpen`).
* Standard normal cdf facts: present, `TauCeti.Probability.strictMono_cdf_gaussianReal`,
  `cdf_gaussianReal_self`, `cdf_gaussianReal_zero_one_neg`
  (`TauCeti/Probability/Distributions/Gaussian/Cdf.lean`).

## Statement grades

```yaml
- alias: "sec_2_dbar"
  label: "Section 2, test statistic"
  grade: "regularity"
  back_translation: |
    Let D_0, D_1, ... be independent N(delta, 2 sigma^2/n) variables on a probability space, n,
    sigma > 0, and dbar_k = (D_0 + ... + D_k)/(k+1), T_k = sqrt((k+1) n) dbar_k/(sqrt 2 sigma). Then
    dbar_k has law N(delta, 2 sigma^2/((k+1) n)) for every k.
- alias: "sec_2_level"
  label: "Section 2, test statistic"
  grade: "regularity"
  back_translation: |
    Let D_0, D_1, ... be independent N(delta, 2 sigma^2/n) variables on a probability space, n,
    sigma > 0, and dbar_k = (D_0 + ... + D_k)/(k+1), T_k = sqrt((k+1) n) dbar_k/(sqrt 2 sigma). If
    delta = 0, then for every k and real c, P(c ≤ |T_k|) = P(c ≤ |X|) with X standard normal, the
    level of the two-sided test with critical value c.
- alias: "sec_2_stat"
  label: "Section 2, test statistic"
  grade: "side result"
  back_translation: |
    For K ≥ 1 and times t_k = (k+1)/K, every k and every real sequence w: (sum_{i≤k} sqrt(t_i -
    t_{i-1}) w_i)/sqrt(t_k) = (w_0 + ... + w_k)/sqrt(k+1). Pointwise algebra: no group means, n,
    sigma, delta, law, or significance level.
- alias: "sec_2_size"
  label: "Section 2, nominal level"
  grade: "regularity"
  back_translation: |
    With Z_k = (w_0 + ... + w_k)/sqrt(k+1) for i.i.d. N(0,1) w_i (looks k = 0, ..., N-1), N ≥ 1,
    and 0 < alpha < 1, a chosen real c* with P(c* ≤ |Z_k| for some k < N) = alpha does satisfy that
    equation, so it exists.
- alias: "sec_2_unique"
  label: "Section 2, nominal level"
  grade: "regularity"
  back_translation: |
    With Z_k = (w_0 + ... + w_k)/sqrt(k+1) for i.i.d. N(0,1) w_i (looks k = 0, ..., N-1), N ≥ 1,
    and 0 < alpha < 1, every real c with P(c ≤ |Z_k| for some k < N) = alpha equals the chosen
    solution c*.
- alias: "sec_2_nominal_le"
  label: "Section 2, nominal level"
  grade: "side result"
  back_translation: |
    With Z_k = (w_0 + ... + w_k)/sqrt(k+1) for i.i.d. N(0,1) w_i (looks k = 0, ..., N-1), N ≥ 1, 0
    < alpha < 1, and c* the size-alpha constant: for a standard normal X, P(c* ≤ |X|) ≤ alpha.
- alias: "sec_2_size_data"
  label: "Section 2, independence of n"
  grade: "regularity"
  back_translation: |
    Let D_0, D_1, ... be independent N(delta, 2 sigma^2/n) variables on a probability space, n,
    sigma > 0, and dbar_k = (D_0 + ... + D_k)/(k+1), T_k = sqrt((k+1) n) dbar_k/(sqrt 2 sigma). If
    delta = 0, N ≥ 1, and 0 < alpha < 1, then for real c: P(c ≤ |T_k| for some k < N) = alpha if
    and only if c = c*(N, alpha), where the constant c*(N, alpha) is defined from i.i.d. N(0,1)
    variables and involves neither n nor sigma.
- alias: "sec_2_null"
  label: "Section 2, independence of n"
  grade: "side result"
  back_translation: |
    For N ≥ 1, s > 0, every k and real sequence w: (sum_{j≤k} s w_j)/(s sqrt(k+1)) equals the
    canonical statistic Z_k(w) at N equally spaced looks, (w_0 + ... + w_k)/sqrt(k+1). Pointwise
    cancellation of s; no n, sigma, nominal level, or probability.
- alias: "sec_2_power"
  label: "Section 2, power depends on Δ"
  grade: "regularity"
  back_translation: |
    Let D_0, D_1, ... be independent N(delta, 2 sigma^2/n) variables on a probability space, n,
    sigma > 0, and dbar_k = (D_0 + ... + D_k)/(k+1), T_k = sqrt((k+1) n) dbar_k/(sqrt 2 sigma). For
    N ≥ 1 and real c, P(c ≤ |T_k| for some k < N) = pi(N, c, Delta), where Delta = sqrt(n)
    delta/(sqrt 2 sigma) and pi(N, c, x) = P(c ≤ |((k+1) x + w_0 + ... + w_k)/sqrt(k+1)| for some k
    < N) for i.i.d. N(0,1) w_i.
- alias: "sec_2_alt"
  label: "Section 2, power depends on Δ"
  grade: "side result"
  back_translation: |
    For s > 0, real delta, every k and real sequence w: (sum_{j≤k} (delta + s w_j))/(s sqrt(k+1)) =
    ((k+1)(delta/s) + sum_{j≤k} w_j)/sqrt(k+1). Pointwise algebra; no rejection probability.
- alias: "sec_2_delta"
  label: "Section 2, power depends on Δ"
  grade: "side result"
  back_translation: |
    For real n > 0, sigma > 0, and delta: delta/(sigma sqrt(2/n)) = sqrt(n) delta/(sqrt(2) sigma).
```

## Proof sketches

```yaml
- label: "Section 2, test statistic"
  sketch: |
    Dividing the group differences by their standard deviation `σ √(2 / n)` gives independent
    standard normals (`hasLaw_stdDiff`), whose joint law is the canonical sequence
    (`map_stdDiff`). The mean `d̄_i` is then an affine function of a sum of independent normals,
    so it is `N(δ, 2σ²/(in))` (`hasLaw_dbar`), and under the null the statistic
    `√(in) d̄_i / (√2 σ)` is the canonical `Z_i`, a standard normal, which gives the level of one
    test (`single_look_level`). The alias `sec_2_stat` is `zStat_equalTimes`. At `K` equally spaced looks the partial sum
    `partialSum (equalTimes K) k ω` equals `(ω₀ + ⋯ + ω_k) / √K` (`partialSum_equalTimes`, from
    the increment `1/K`), and dividing by `√(t_k)` with `t_k = (k + 1)/K` and cancelling `√K`
    (`field_simp`) gives `Z_k = (ω₀ + ⋯ + ω_k) / √(k + 1)`. This part is pure algebra.
- label: "Section 2, nominal level"
  sketch: |
    Write `crossingProb` for the null probability that some `|Z_k| ≥ c` among the `N` looks. It
    equals the upper tail of `maxRatio`, the largest `|Z_k|`. That tail is continuous in `c`
    because the maximum has no atoms (`stdNormalSeq_maxRatio_eq`, each `Z_k` being atomless),
    tends to 0 as `c` grows, and equals 1 for `c ≤ 0` (`crossingProb_of_nonpos`), so the
    intermediate value argument (`exists_upperTail_eq`) gives a root for each `α ∈ (0, 1)`, which
    is `pocock_size`. Strict decrease on `[0, ∞)` (`crossingProb_strictAntiOn`) holds because the
    joint law of `(Z_0, …, Z_{N-1})` charges every open set; the proof exhibits a path with
    `|Z_k| = m` at every look for `m` between the two constants (`exists_zStat_eq`). Strict
    decrease with positivity of any root gives `pocock_unique` and `pocock_pos`. For
    `pocock_nominal_le`, the single-look tail `P(|N(0, 1)| ≥ c)` at look 0 is at most the
    crossing probability (`nominalLevel_le_crossingProb`), which is `α` at the Pocock constant.
    The paper takes existence and uniqueness of `c` for granted; the Lean route proves them.
- label: "Section 2, independence of n"
  sketch: |
    The alias `sec_2_null` is `standardized_null`. Under the null the group mean differences
    are `s ξ_j` with `s = σ √(2 / n)`, so the standardized cumulative sum is
    `(∑ s ω_j) / (s √(k + 1))`. Pulling `s` out of the sum (`mul_sum`) and cancelling it
    (`mul_div_mul_left`) gives `zStat (equalTimes N) k ω` by `zStat_equalTimes`, which involves
    neither `n` nor `σ`. For the statement about the level, `stop_prob_null` moves the
    probability of stopping on the data to the canonical sequence (`map_stdDiff`, `testStat_eq`),
    where it is `crossingProb`. `stop_prob_null_iff` then follows from `pocock_size` and
    `pocock_unique`: the size is `α` exactly at `pocockConstant N α`, for every `n` and `σ`.
- label: "Section 2, power depends on Δ"
  sketch: |
    Under the alternative the group mean differences are `δ + s ξ_j` with `s = σ √(2 / n)`.
    `standardized_alt` splits the sum (`sum_add_distrib`, `sum_const`) and rewrites the
    standardized statistic as `((k + 1) (δ / s) + ∑ ω_j) / √(k + 1)`, the null statistic shifted
    by a function of `δ / s` alone (`field_simp`, `ring`). `delta_eq` shows `δ / (σ √(2 / n))`
    equals `√n δ / (√2 σ) = Δ` using `Real.sqrt_div'`. Then
    `stop_prob_eq_power` moves the probability of stopping on the data to the canonical sequence,
    where it is `power N c Δ`, a function of `N`, `c`, and `Δ` only.
```

## Verification

* `scripts/lake-locked.sh build` of the three modules and `scripts/axcheck.sh Pocock1977`:
  11/11 aliases, standard axioms only.
* `uv run -q --with pytest --with scipy --with numpy --with mpmath pytest
  tests/test_exact_pocock_1977.py -q`: 94 passed. The engine (`tests/gsd_numerics.py`) is
  checked against scipy's multivariate normal cdf (`K = 2, 3`), the single-look closed form, a
  drifted two-look case, and grid convergence (`201` against `801` nodes, `10⁻⁸`).
* Independent Sonnet review (back-translation, upstream re-search): no drift. Following it,
  "power depends on Δ" became `partialProof` (a pointwise identity, not a statement about power)
  and "Section 2, test statistic" was tagged.
* Second review: "independence of n" became `partialProof` (pointwise algebra); the data-to-model
  reduction was written into the readings and ledger; `sec_2_pos` and `sec_2_strictAnti` were
  untagged as supporting lemmas; Table 1 `N = 12` was lowered to a nit (the printed `α'` fits
  both `2.588` and `2.585`); the Table 2 `N = 1` effect on `n` was corrected to 0.73%; and Table
  4's `nN` was rechecked at the exact `Δ` (off at `N = 2, 3, 5, 10`, right at `N = 20`).
* Third review (statement grades, 2026-12-25): the alias for "test statistic" had no `d̄_i`, law, or
  level, so `asStated` was not supported. `hasLaw_dbar` and `single_look_level` now prove what the
  paper says, and `stop_prob_null_iff` and `stop_prob_eq_power` prove the two statements that were
  only pointwise. "Independence of n" and "power depends on Δ" went from `partialProof` to
  `asStated`.

## Upstream results used

`Measure.infinitePi`, `Measure.infinitePi_map_restrict`, `Measure.pi.isOpenPosMeasure`,
`stdGaussian`, `IsGaussian.map_eq_gaussianReal`, `gaussianReal_absolutelyContinuous'`,
`intermediate_value_Icc'` (Mathlib); `Measure.continuous_cdf_of_noAtoms`,
`Measure.measureReal_Ioi_eq_one_sub_cdf`, `strictMono_cdf_gaussianReal`,
`cdf_gaussianReal_self` (TauCeti).
