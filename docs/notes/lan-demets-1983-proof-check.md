# Proof check: Lan and DeMets, "Discrete sequential boundaries for clinical trials" (doi:10.2307/2336502)

Lean: `ExperimentLib/Papers/LanDeMets1983/` (namespace `ExperimentLib.LanDeMets1983`):
`Basic.lean`, `Paper.lean`, on the shared code in
`ExperimentLib/Statistics/Sequential/GroupSequential/`: `Spending.lean` (the spending recursion
for any sequence of statistics with atomless laws) and `AlphaSpending.lean` (its specialization
to `Z_i = B(t_i)/√t_i`, and the three spending functions). Sorry-free;
`scripts/axcheck.sh LanDeMets1983` passes for all 13 aliases (`propext`, `Classical.choice`,
`Quot.sound` only). Python mirror: `tests/test_exact_lan_demets_1983.py` (20 tests). Linear:
JRN-704.

Source: Biometrika 70(3), 659–663 (1983), JSTOR scan in
`~/data/experiment-lib/papers/lan-demets-1983/`, licence Biometrika Trust copyright (no open
licence), so `formalPapers := .ineligible`.

Read from: PDF text extraction (the PDF's text layer is OCR of a scan). Statements and Table 1
were transcribed from the page images of pages 660–662.

## Summary

The paper's main claims hold, and the main one is proved in more generality than stated. For
any nondecreasing `α*` with `α*(0) = 0` and `α*(1) = α < 1`, and any information times, the
recursively defined boundaries exist, are unique, and give a null probability of crossing by
`t_i` of exactly `α*(t_i)`; the boundary at look `i` depends only on `α*` and `t_1, …, t_i`, not
on `K` or later times (`ldBoundary_congr`). The first boundary has the stated closed form, and
`α₁*`, `α₂*` and `α₃*` are valid spending functions. What is off:

1. **Table 1, `α₁*` at `α = 0.025`** (minor): `c₁ = 4.877`, printed `4.90`; the paper's own
   formula for `b₁` gives `4.877`. This is the finding. `c₂ = 3.357`, printed `3.35`, is a
   last-digit rounding nit. The other 48 entries agree to the printed two decimals. Verified in
   the mirror.
2. **"Intermediate"** (remark): `α₃*(t) = αt` lies below `α₂*` for every `α` (proved:
   `linearSpending_le_pocockSpending`), and above `α₁*` for conventional `α`, but not for large
   `α` (`α = 0.5`, `t = 0.5`: `α₁* = 0.340 > 0.25`).
3. **Two-sided tests** (remark): "replace `α` by `α/2` and apply symmetrically" gives size at most
   `α`, and below `α` by less than `10⁻⁵` for the Table 1 functions; it is not exact. The Lean
   library also proves an exact two-sided version that spends `α*` on `|Z_i|`.
4. Equation (1) is proved as a spending function (monotone, strictly increasing for
   `z_{α/2} > 0`, endpoints), not as the first-passage probability `pr(τ ≤ t)`, which needs the
   reflection principle; checked numerically.

## Paper outline

```yaml
estimand: "boundaries b_1, ..., b_K with null crossing probabilities alpha*(t_i) - alpha*(t_(i-1)) at each look"
settings:
  brownian-motion:
    random: "standard Brownian motion B(t), 0 to 1, observed at decision times t_i"
    fixed: "alpha*, the decision times 0 < t_1 < ... < t_K = 1"
    law: "B(t_1), ..., B(t_K) jointly normal with independent increments, Var B(t) = t"
    results: ["Equation (1)", "Section 2, construction", "Section 2, first boundary", "Section 2, dependence on past times", "Section 1, two-sided tests", "Equation (2)", "Section 3, case (ii)", "Section 3, case (iii)", "Section 3, numerical claims", "Section 3, iterated logarithm", "Table 1", "Section 3, capped boundary"]
  general-process:
    random: "a continuous stochastic process S(t), 0 to 1"
    fixed: "alpha*, the decision times"
    law: "not necessarily Brownian motion"
    results: ["Section 2, general processes", "Section 2, Slud and Wei"]
results:
  - label: "Equation (1)"
    kind: result
    source: "cited: well known (first passage of Brownian motion across a horizontal boundary)"
    statement: |
      Let \tau be the first exit time across the boundary. If \alpha^*(t) = pr(\tau \le t)
      (0 \le t \le 1) it is well known that \alpha^*(t) = 0 (t = 0),
      2 - 2\Phi(z_{\frac12\alpha}/\sqrt t) (0 \lt t \le 1). ... The function \alpha^*(t) is
      strictly increasing in t and \alpha^*(1) = \alpha, the predetermined significance level.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 2, construction"
    kind: result
    source: own
    statement: |
      Assume that B(t) be observed only at time t_i (i = 1, ..., K) with
      0 \lt t_1 \lt ... \lt t_K = 1. ... by defining b_1 to satisfy
      pr\{B(t_1) \gt b_1\} = pr\{\tau \in [0, t_1]\} = \alpha^*(t_1). Similarly, we can find
      constants b_2, ..., b_K such that for i = 2, ..., K
      pr\{B(t_j) \lt b_j, j = 1, ..., i-1; B(t_i) \gt b_i\} = pr\{\tau \in (t_{i-1}, t_i]\}
      = \alpha^*(t_i) - \alpha^*(t_{i-1}).
    inherits: []
    depends_on: ["Equation (1)"]
    readings:
      - choice: "which alpha*"
        reading: "any nondecreasing alpha* on [0, 1] with alpha*(0) = 0 and alpha*(1) = alpha in (0, 1)"
        evidence: "Section 2 later says one could choose any increasing function alpha* with alpha*(1) = alpha"
      - choice: "strict inequalities B(t_i) above b_i and B(t_j) below b_j"
        reading: "crossing is B(t_i) at least b_i; the events differ by null sets"
        evidence: "B(t_i) has a continuous law"
      - choice: "scale of the boundary"
        reading: "the Lean boundary c_i is on the Z scale, c_i = b_i / sqrt(t_i), as in Table 1"
        evidence: "Table 1 reports c_i = b_i / sqrt(t_i)"
  - label: "Section 2, first boundary"
    kind: result
    source: own
    statement: |
      It can be shown that b_1 = \sqrt{t_1}\, \Phi^{-1}\{2\Phi(z_{\frac12\alpha}/\sqrt{t_1}) - 1\}
    inherits: []
    depends_on: ["Equation (1)", "Section 2, construction"]
    readings: []
  - label: "Section 2, dependence on past times"
    kind: result
    source: own
    statement: |
      Note that the evaluation of b_i depends only on \alpha^*(t) and t_1, ..., t_i, but, in
      contrast to the procedures of Pocock and O'Brien & Fleming, we do not need to know the
      values of K or t_{i+1}, ..., t_K.
    inherits: []
    depends_on: ["Section 2, construction"]
    readings:
      - choice: "what depends only on means"
        reading: "two sequences of times agreeing at t_1, ..., t_i give the same b_1, ..., b_i"
        evidence: "the contrast drawn with Pocock and O'Brien-Fleming, whose constants change with K"
  - label: "Section 2, general processes"
    kind: result
    source: own
    statement: |
      Suppose we have a continuous stochastic process \{S(t); 0 \le t \le 1\}, which is not
      necessarily Brownian motion ... Applying the idea just described for Brownian motion, one
      can again compute the boundary points b_i consecutively by using up the accumulated
      probabilities.
    inherits: []
    depends_on: ["Section 2, construction"]
    readings:
      - choice: "what continuous guarantees"
        reading: "each S(t_i) has a law without atoms"
        evidence: "needed for a boundary that spends an exact amount; path continuity does not give it (a constant process is continuous)"
  - label: "Section 2, Slud and Wei"
    kind: definition
    source: "cited: Slud and Wei (1982)"
    statement: |
      Slud & Wei (1982) suggested the construction of a discrete sequential boundary
      (b_1, ..., b_K) by choosing positive constants \alpha_1, ..., \alpha_K, so that
      \sum \alpha_i = \alpha, pr\{S(t_1) \ge b_1\} = \alpha_1 and, for i = 2, ..., K,
      pr\{S(t_i) \ge b_i, S(t_j) \lt b_j, j = 1, ..., i-1\} = \alpha_i.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 1, two-sided tests"
    kind: result
    source: own
    statement: |
      Although we describe our method in terms of a one-sided test, the generalization to a
      symmetric two-sided test is immediate. That is, we simply replace \alpha by \frac12\alpha
      to construct a one-sided boundary as proposed, and then apply it symmetrically.
    inherits: []
    depends_on: ["Section 2, construction"]
    readings: []
  - label: "Equation (2)"
    kind: definition
    source: own
    statement: |
      A single stage test can be viewed as a special case of a sequential test, with
      \alpha^*(t) = 0 (0 \le t \lt 1), \alpha (t = 1).
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 3, case (ii)"
    kind: definition
    source: own
    statement: |
      In case (ii), \alpha_2^*(t) = \alpha \log\{1 + (e - 1)t\}.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 3, case (iii)"
    kind: result
    source: own
    statement: |
      For case (iii), \alpha_3^*(t) = \alpha t. This \alpha_3^*(t) represents a way of spending
      the error probability uniformly over time, and which is intermediate between the previous
      two functions \alpha_1^*(t) and \alpha_2^*(t).
    inherits: []
    depends_on: ["Equation (1)", "Section 3, case (ii)"]
    readings:
      - choice: "intermediate in what sense"
        reading: "alpha_1*(t) at most alpha t at most alpha_2*(t) for t in [0, 1]"
        evidence: "the comparison of how early each spends alpha in cases (i) and (ii)"
  - label: "Section 3, numerical claims"
    kind: result
    source: own
    statement: |
      Since \alpha_1^*(\frac12) \lt 0.006 for \alpha = 0.05, if \alpha_1^*(t) is employed a
      clinical trial is unlikely to stop very early. ... Since \alpha_2^*(0.5) \doteq 0.62\alpha,
      we spend 62% of the error probability \alpha by t = \frac12.
    inherits: []
    depends_on: ["Equation (1)", "Section 3, case (ii)"]
    readings: []
  - label: "Section 3, iterated logarithm"
    kind: result
    source: "cited: the law of the iterated logarithm"
    statement: |
      However, according to the law of the iterated logarithm, pr\{B(t) \ge c\sqrt t for some t,
      0 \le t \le 1\} = 1, no matter how large c is.
    inherits: []
    depends_on: []
    readings: []
  - label: "Table 1"
    kind: result
    source: own
    statement: |
      Table 1. One sided boundaries for \{B(t_i)/\sqrt{t_i}, t_i = i/5, i = 1, 2, 3, 4, 5\}
      ((a) \alpha = 0.025, (b) \alpha = 0.05; rows O'Brien & Fleming, \alpha_1^*(t), Pocock,
      \alpha_2^*(t), \alpha_3^*(t)).
    inherits: []
    depends_on: ["Section 2, construction", "Equation (1)", "Section 3, case (ii)", "Section 3, case (iii)"]
    readings:
      - choice: "the O'Brien-Fleming and Pocock rows of a one-sided table"
        reading: "the two-sided constants at level 2 alpha, applied one-sided"
        evidence: "they reproduce the printed values; their one-sided size is alpha to 4e-6"
  - label: "Section 3, capped boundary"
    kind: result
    source: own
    statement: |
      With this constraint, for example, the boundary (4.23, 2.89, 2.30, 1.96, 1.74) for
      \alpha_1^*(t) in Table 1b becomes (3.50, 2.91, 2.30, 1.96, 1.74).
    inherits: []
    depends_on: ["Table 1"]
    readings:
      - choice: "how later boundaries are recomputed"
        reading: "spend to the same cumulative targets alpha*(t_i), from the capped boundary"
        evidence: "it reproduces the printed values"
symbols:
  - name: "z_{alpha/2}"
    meaning: "the upper alpha/2 point of N(0, 1); with alpha the one-sided level of Table 1"
```

## Findings

### Table 1, `α₁*` at `α = 0.025` (minor)

With `z = z_{0.0125} = 2.2414` and `t₁ = 0.2`, the paper's closed form gives
`c₁ = Φ⁻¹{2Φ(z/√0.2) − 1} = 4.877`; the table prints `4.90`. That is the finding. The spending
recursion gives `c₂ = 3.357`, printed `3.35`: a last-digit rounding nit (it should round to
`3.36`), not a separate error. The remaining three entries of the row, and all of the other 45,
agree to two decimals (tolerance half a unit plus `0.001`). The first look spends `5·10⁻⁷`, so
the error is probably the original program's accuracy far in the tail. Severity minor: the
practical difference is nil, but the table does not match the paper's own formula. Mirror:
`test_table_1`, `test_table_1_mismatch_values`.

### "Intermediate" (remark)

`αt ≤ α log{1 + (e−1)t}` on `[0, 1]` for every `α ≥ 0` (concavity of `log`; Lean). The other half,
`2 − 2Φ(z_{α/2}/√t) ≤ αt`, holds on a grid of `t` for `α = 0.01, 0.025, 0.05, 0.1` but fails at
`α = 0.5`, `t = 0.5` (`0.340` against `0.25`). The paper's context is conventional `α`.

### Two-sided tests (remark)

Applying the `α/2` one-sided boundary symmetrically gives size
`P(upper or lower crossing) ≤ α/2 + α/2`, with the shortfall the probability of paths that
cross the lower boundary after not crossing the upper one, or vice versa. Numerically the size is
below `α` by less than `10⁻⁷` (`α₁*`) and `α − 5·10⁻⁷` to `α − 7·10⁻⁶` (`α₂*`) at `α = 0.05` and `0.1`. "Immediate"
is right for practice; the test is not exactly of size `α`.

### Equation (1) (no error)

The first-passage identity is the reflection principle; the mirror checks it against a
400-look discretization (`test_equation_1_first_passage`). Lean proves the properties the
construction uses (`eq_1`, `eq_1_strictMono`, `eq_1_quantile`), hence `partialProof`.

### Checked claims

`α₁*(1/2) = 0.00557 < 0.006` at `α = 0.05`; `α₂*(0.5)/α = log{(1+e)/2} = 0.620`; the capped
boundary `(3.50, 2.91, 2.30, 1.96, 1.74)` is reproduced, and its size stays `0.05` because later
looks spend to the cumulative targets.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Section 2, construction | `α < 1` | a target of `1` needs a boundary of `−∞` | regularity: `α` is a significance level |
| Section 2, construction | `t_i ≤ 1` at the look concerned | `α*` is defined on `[0, 1]` | implied by the setting (`t_K = 1`) |
| Section 2, construction | `α*` nondecreasing, not increasing | weaker than the paper's | none (more general) |
| Section 2, first boundary | `0 < z` | `α < 1` | regularity |
| Section 2, first boundary | `t_1 ≤ 1` | `α*` is defined on `[0, 1]` | implied by the setting |
| Section 2, general processes | each `S(t_i)` has no atoms | exact spending | omitted by the paper; graded `conditional`, remark |

## What is formalized

The construction is a recursion with values in `WithTop ℝ` (`⊤` means no rejection is possible
at that look): `spendingBoundary P Y A k` solves
`P(survive to k, Y_k ≥ c) = A_k − A_{k−1}` by the intermediate value theorem for the conditional
upper tail (`exists_measureReal_inter_le_eq` in `Tail.lean`), and returns `⊤` when there is no
real solution (only when nothing is left to spend). Exactness is by induction on `k`; uniqueness
uses that every interval of values of `Z_k` has positive probability on every survival event
(`stdNormalSeq_survives_pos`, from full support of the canonical law).

| Result | Lean | Verdict |
|---|---|---|
| Equation (1) | `eq_1`, `eq_1_strictMono`, `eq_1_quantile` | partialProof |
| Section 2, construction | `sec_2_exact`, `sec_2_size`, `sec_2_unique`, `sec_2_real` | asStated |
| Section 2, first boundary | `sec_2_b1` | asStated |
| Section 2, dependence on past times | `sec_2_prefix` | asStated |
| Section 2, general processes | `sec_2_general` | conditional, remark |
| Section 3, case (ii) | `sec_3_ii` | asStated |
| Section 3, case (iii) | `sec_3_iii`, `sec_3_iii_le` (upper half of "intermediate" only) | partialProof, remark |

## What is not formalized, and why

The first-passage identity (1), the law of the iterated logarithm, Table 1 and the numerical
claims are recomputed or checked in the mirror. The Slud–Wei construction is the case of
`spendingBoundary` with targets `α_1 + ⋯ + α_i` and is not stated separately. Equation (2) is a
definition. The two-sided symmetric size is checked numerically.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-13-group-sequential.txt` and `-2.txt`
to `-4.txt`.

* Alpha-spending, spending functions, Lan–DeMets: absent (`alpha.?spending`, `spending function`,
  `DeMets`, `Slud.?Wei`, `information (time|fraction)`: no matches; `Lan` matches are unrelated).
* First passage of Brownian motion across a level: partial. PaperLib's
  `IsFilteredPreBrownianReal.measure_le_processRunningMax_eq_two_mul`
  (`PaperLib/Probability/BrownianMotion/ReflectionHitting/ReflectionLaw.lean`) is the reflection
  law, `P(max_{s≤t} B_s ≥ a) = 2P(B_t ≥ a)`, which gives equation (1); it is not built in this
  worktree's `.lake` (PaperLib is only partly built), and the canonical model here is a discrete
  sequence rather than a filtered Brownian process, so it was not imported.
* Law of the iterated logarithm: present for Brownian motion in
  `PaperLib/Probability/BrownianMotion/IteratedLogarithm.lean`; not used.
* Pointers from the review search (log
  `~/data/experiment-lib/logs/upstream-search/2026-12-14-gsd-review1b.txt`), all partial:
  `PaperLib/Probability/BrownianMotion/ReflectionHitting/FirstPassage.lean` (running maximum and
  first-passage times of Brownian motion; relevant to equation (1), continuous time only),
  `PaperLib/Probability/RandomWalk/ReflectionPrinciple/RunningMax.lean` (reflection principle for
  the simple random walk, not Gaussian increments),
  `PaperLib/Statistics/Sequential/SiegmundNu.lean` (Siegmund's overshoot function, an
  approximation for one-sided boundaries rather than the exact discrete-look probability) and
  `PaperLib/Probability/Concentration/BirnbaumTingey.lean` (exact linear-boundary crossing for
  the empirical distribution function). None gives the crossing probability of a Gaussian random
  walk at finitely many looks.
* `PaperLib/Statistics/MultipleTesting/ChiSquaredMax.lean` (maxima of independent `χ²` variables)
  does not apply: the statistics at successive looks are dependent.
* Intermediate value theorem, cdf continuity, Gaussian cdf: as in the Pocock note;
  `convexOn_exp` (`Mathlib/Analysis/Convex/SpecificFunctions/Basic.lean`) for case (iii).

## Statement grades

```yaml
- alias: "eq_1"
  label: "Equation (1)"
  grade: "weaker"
  back_translation: |
    Let g_z(t) = 0 for t ≤ 0 and 2 - 2 Phi(z/sqrt t) for t > 0. For every z ≥ 0, g_z is
    nondecreasing on [0, 1], g_z(0) = 0, and g_z(1) = 2 - 2 Phi(z). No Brownian motion or
    first-passage probability appears.
- alias: "eq_1_strictMono"
  label: "Equation (1)"
  grade: "weaker"
  back_translation: |
    For every z > 0, the function g_z(t) (0 for t ≤ 0, 2 - 2 Phi(z/sqrt t) for t > 0) is strictly
    increasing on [0, 1]. No first-passage probability appears.
- alias: "eq_1_quantile"
  label: "Equation (1)"
  grade: "side result"
  back_translation: |
    For every alpha in (0, 1) there is z > 0 with 2 - 2 Phi(z) = alpha.
- alias: "sec_2_exact"
  label: "Section 2, construction"
  grade: "regularity"
  back_translation: |
    w_0, w_1, ... are i.i.d. N(0,1) with law P0; information times t_0 > 0, strictly increasing; Z_k
    = (sum_{i≤k} sqrt(t_i - t_{i-1}) w_i) / sqrt(t_k), t_{-1} = 0. For f, A_k = f(min(t_k, 1)) and
    A_{-1} = 0; the boundary b_k (a real number or +infinity) is a chosen real x solving P0(Z_j <
    b_j for all j < k, x ≤ Z_k) = A_k - A_{k-1} if one exists, else +infinity. If f is
    nondecreasing on [0, 1] with f(0) = 0 and f(1) = alpha < 1, then for every k with t_k ≤ 1,
    P0(b_j ≤ Z_j for some j ≤ k) = f(t_k).
- alias: "sec_2_size"
  label: "Section 2, construction"
  grade: "regularity"
  back_translation: |
    w_0, w_1, ... are i.i.d. N(0,1) with law P0; information times t_0 > 0, strictly increasing; Z_k
    = (sum_{i≤k} sqrt(t_i - t_{i-1}) w_i) / sqrt(t_k), t_{-1} = 0. For f, A_k = f(min(t_k, 1)) and
    A_{-1} = 0; the boundary b_k (a real number or +infinity) is a chosen real x solving P0(Z_j <
    b_j for all j < k, x ≤ Z_k) = A_k - A_{k-1} if one exists, else +infinity. If f is
    nondecreasing on [0, 1], f(0) = 0, f(1) = alpha < 1, and t_k = 1, then P0(b_j ≤ Z_j for some j
    ≤ k) = alpha.
- alias: "sec_2_unique"
  label: "Section 2, construction"
  grade: "regularity"
  back_translation: |
    w_0, w_1, ... are i.i.d. N(0,1) with law P0; information times t_0 > 0, strictly increasing; Z_k
    = (sum_{i≤k} sqrt(t_i - t_{i-1}) w_i) / sqrt(t_k), t_{-1} = 0. For f, A_k = f(min(t_k, 1)) and
    A_{-1} = 0; the boundary b_k (a real number or +infinity) is a chosen real x solving P0(Z_j <
    b_j for all j < k, x ≤ Z_k) = A_k - A_{k-1} if one exists, else +infinity. Let f be as for a
    spending function with level alpha < 1. Any values c_k (real or +infinity) with P0(Z_j < c_j for
    all j < k, c_k ≤ Z_k) = A_k - A_{k-1} for all k ≤ n satisfy c_k = b_k for all k ≤ n.
- alias: "sec_2_real"
  label: "Section 2, construction"
  grade: "regularity"
  back_translation: |
    w_0, w_1, ... are i.i.d. N(0,1) with law P0; information times t_0 > 0, strictly increasing; Z_k
    = (sum_{i≤k} sqrt(t_i - t_{i-1}) w_i) / sqrt(t_k), t_{-1} = 0. For f, A_k = f(min(t_k, 1)) and
    A_{-1} = 0; the boundary b_k (a real number or +infinity) is a chosen real x solving P0(Z_j <
    b_j for all j < k, x ≤ Z_k) = A_k - A_{k-1} if one exists, else +infinity. Let f be
    nondecreasing on [0, 1], f(0) = 0, f(1) = alpha < 1. For every k with A_k - A_{k-1} positive, b_k is
    a real number.
- alias: "sec_2_b1"
  label: "Section 2, first boundary"
  grade: "regularity"
  back_translation: |
    For z > 0 and information times with t_0 ≤ 1, with f(t) = 0 for t ≤ 0 and 2 - 2 Phi(z/sqrt t)
    for t > 0, the first boundary b_0 on the Z scale (Z_0 standard normal, P(b_0 ≤ Z_0) = f(t_0))
    is a real number x with Phi(x) = 2 Phi(z/sqrt(t_0)) - 1.
- alias: "sec_2_prefix"
  label: "Section 2, dependence on past times"
  grade: "matched"
  back_translation: |
    w_0, w_1, ... are i.i.d. N(0,1) with law P0; information times t_0 > 0, strictly increasing; Z_k
    = (sum_{i≤k} sqrt(t_i - t_{i-1}) w_i) / sqrt(t_k), t_{-1} = 0. For f, A_k = f(min(t_k, 1)) and
    A_{-1} = 0; the boundary b_k (a real number or +infinity) is a chosen real x solving P0(Z_j <
    b_j for all j < k, x ≤ Z_k) = A_k - A_{k-1} if one exists, else +infinity. For any function f
    and any two time sequences t, t' that agree at indices 0, ..., k, the boundaries b_j computed
    from t and from t' are equal for every j ≤ k.
- alias: "sec_2_general"
  label: "Section 2, general processes"
  grade: "extra hypothesis"
  back_translation: |
    On any probability space let Y_0, Y_1, ... be measurable statistics, each with no atoms, and A_k
    a nondecreasing sequence with 0 ≤ A_0 and A_k < 1. Define c_k recursively as a chosen real x
    with P(Y_j < c_j for all j < k, x ≤ Y_k) = A_k - A_{k-1} (A_{-1} = 0) if one exists, else
    +infinity. Then P(c_j ≤ Y_j for some j ≤ k) = A_k for every k.
- alias: "sec_3_ii"
  label: "Section 3, case (ii)"
  grade: "regularity"
  back_translation: |
    For every alpha ≥ 0, f(t) = alpha log(1 + (e - 1) t) is nondecreasing on [0, 1], with f(0) = 0
    and f(1) = alpha.
- alias: "sec_3_iii"
  label: "Section 3, case (iii)"
  grade: "weaker"
  back_translation: |
    For every alpha ≥ 0, f(t) = alpha t is nondecreasing on [0, 1], with f(0) = 0 and f(1) = alpha.
- alias: "sec_3_iii_le"
  label: "Section 3, case (iii)"
  grade: "weaker"
  back_translation: |
    For every alpha ≥ 0 and t in [0, 1], alpha t ≤ alpha log(1 + (e - 1) t). Nothing is said about
    2 - 2 Phi(z/sqrt t) ≤ alpha t.
```

## Proof sketches

```yaml
- label: "Equation (1)"
  sketch: |
    Only the spending-function properties of `α₁*(t) = 2 - 2Φ(z/√t)` are proved; the identity with
    the Brownian first-passage probability (reflection principle) is not. Monotonicity
    (`isSpendingFunction_obfSpending`) follows because `z/√t` decreases in `t` for `z ≥ 0` and
    the Gaussian cdf is monotone; the value is `0` at `t = 0` by definition and `2 - 2Φ(z)` at
    `t = 1`. Strict increase on `[0, 1]` (`strictMonoOn_obfSpending`) uses
    `TauCeti.Probability.strictMono_cdf_gaussianReal`. Existence of `z_{α/2}` with
    `2 - 2Φ(z) = α` (`exists_obfSpending_one`) is the intermediate value theorem for the
    continuous Gaussian cdf between its values at `0` and at a point beyond `1 - α/2`.
- label: "Section 2, construction"
  sketch: |
    The construction is proved for any statistics `Y_k` with atomless laws
    (`measureReal_crossBy_spendingBoundary`), then specialized to `Z_k = B(t_k)/√t_k`
    (`measureReal_crossBy_ldBoundary`, with targets `α(min t_k 1)`). Boundary `k` is defined
    recursively (`spendingBoundary`) as a solution `x` of
    `P(Y_j < c_j for j < k, Y_k ≥ x) = A_k - A_{k-1}`, or `⊤` when none exists. If the survival
    probability is `1 - A_{k-1}`, `exists_measureReal_inter_le_eq` (the intermediate value
    theorem for the conditional upper tail, `Tail.lean`) gives a real solution whenever the
    increment is positive, so the first crossing at look `k` has probability exactly
    `A_k - A_{k-1}` (`measureReal_firstCross_of_survives`). Induction on `k`, adding the
    first-crossing probability to the probability of an earlier crossing, gives
    `P(cross by k) = A_k`; `measureReal_crossBy_ldBoundary_of_eq_one` is the case `t_k = 1`.
    Uniqueness (`ldBoundary_unique`) uses `stdNormalSeq_survives_pos`: the tail function is
    strictly decreasing because every interval of `Z_k` has positive probability on each survival
    event. `ldBoundary_ne_top` shows the boundary is real whenever the increment is positive,
    since a `⊤` boundary would give a first-crossing probability of zero. The Lean route
    asks only that `α*` be nondecreasing, where the paper asks for increasing.
- label: "Section 2, first boundary"
  sketch: |
    At the first look the survival event is the whole space, so `ldBoundary_zero` reads off from
    exact spending that the upper Gaussian tail at `c₁` equals `α(t₁)`, that is
    `Φ(c₁) = 1 - α(t₁)`. Substituting `α₁*(t₁) = 2 - 2Φ(z/√t₁)` (`obfSpending_of_pos`) gives
    `Φ(c₁) = 2Φ(z/√t₁) - 1`. Positivity of the increment `α₁*(t₁) > 0`, needed to apply
    `ldBoundary_zero`, comes from `strictMonoOn_obfSpending`. This is the paper's formula for
    `b₁` on the `Z` scale.
- label: "Section 2, dependence on past times"
  sketch: |
    `ldBoundary_congr` is an instance of `spendingBoundary_congr`: by strong induction on the
    look index `j ≤ k`, the survival event and the target increment at look `j` involve only
    `t₀, …, t_j`, so the defining equation of boundary `j` is the same under `t` and `t'`.
    Hence the boundaries do not depend on later times or on the number of looks.
- label: "Section 2, general processes"
  sketch: |
    The recursion is proved for any sequence of measurable statistics with atomless laws, so the
    consecutive computation the paper asserts for a general process `S(t)` holds under that
    hypothesis, which the paper does not state (hence `conditional`).
    `measureReal_crossBy_spendingBoundary` has the same induction as in the construction:
    the step lemma `measureReal_inter_solveBoundary` chooses the boundary by the intermediate
    value theorem (`exists_measureReal_inter_le_eq`), and atomlessness is what makes the
    conditional upper tail continuous. Without atomlessness the tail can skip the target
    and exactness fails.
- label: "Section 3, case (ii)"
  sketch: |
    `isSpendingFunction_pocockSpending`: `α log(1 + (e - 1)t)` is nondecreasing on `[0, 1]`
    because `1 + (e - 1)t` is positive and increasing in `t` (`Real.exp 1 > 2`, so `e - 1 > 0`)
    and `Real.log_le_log` preserves order, multiplied by `α ≥ 0`. At `t = 0` the log argument
    is `1`, giving `0`, and at `t = 1` it is `e`, giving `α`.
- label: "Section 3, case (iii)"
  sketch: |
    `isSpendingFunction_linearSpending` checks that `αt` is nondecreasing, `0` at `0` and `α`
    at `1`. For "intermediate", `linearSpending_le_pocockSpending` proves the upper half
    `αt ≤ α log(1 + (e - 1)t)` from convexity of `exp` (`convexOn_exp`): `e^t ≤ 1 + (e - 1)t` on
    `[0, 1]`, then take logs. The lower half `α₁*(t) ≤ αt` is not formalized: it holds for
    conventional `α` on a grid but fails at `α = 0.5`, `t = 0.5` (`0.340` against `0.25`), so the
    label is `partialProof`.
```

## Verification

* `scripts/axcheck.sh LanDeMets1983`: 13/13 aliases, standard axioms only.
* `uv run -q --with pytest --with scipy --with numpy --with mpmath pytest
  tests/test_exact_lan_demets_1983.py -q`: 20 passed. The mirror checks exactness of the
  cumulative crossing probabilities for all three functions to `10⁻⁸`, prefix dependence, the
  first-boundary formula, the capped boundary, and both two-sided versions.
* Independent Sonnet review (back-translation, upstream re-search): no drift. Following it, the
  case (iii) tags became `partialProof`, `ldBoundary_ne_top` was added (real boundaries when
  there is error to spend), the two-sided `α₁*` shortfall was restated as below `10⁻⁷`, and the
  ledger gained `t_1 ≤ 1`.
* Second review: Table 1's finding is `c₁` (`4.877` against `4.90`); `c₂` is now described as a
  last-digit nit; upstream pointers from the review search were added.

## Upstream results used

`intermediate_value_Icc'`, `convexOn_exp`, `Real.log_le_log`, `Real.add_one_lt_exp`,
`probReal_compl_eq_one_sub`, `measureReal_union`, `cond_apply` (Mathlib);
`Measure.continuous_cdf_of_noAtoms`, `strictMono_cdf_gaussianReal`, `cdf_gaussianReal_self`
(TauCeti).
