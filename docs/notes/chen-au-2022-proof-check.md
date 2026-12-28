# Proof check: Chen and Au, "Robust causal inference for incremental return on ad spend with randomized paired geo experiments" (Annals of Applied Statistics, 2022)

Lean: `ExperimentLib/Papers/ChenAu/` (namespace `ExperimentLib.ChenAu`): `Basic.lean` (Lemma 1,
Proposition 1, the paired design, Proposition 2, Equation (3.3), and the iROAS of Section 7's
virtual experiment), `RankTests.lean` (Proposition 3), `TrimmedMean.lean` (order statistics and
the trimmed mean (5.1)), `TrimmedMatch.lean` (Section 5, Lemma 2, Theorem 1, and the existence
claim of Appendix A.3), `Algorithm1.lean` (Algorithm 1), `Paper.lean`. No shared files. Python mirror: `tests/test_exact_chen_au_2022.py`.

Source: The Annals of Applied Statistics 16(1), 1 to 20 (2022), doi 10.1214/21-AOAS1493,
"© Institute of Mathematical Statistics, 2022"
(`~/data/experiment-lib/papers/chen-au-2022/21-AOAS1493.pdf`, page images at 150 dpi in
`pages/`). The accepted manuscript is arXiv:1908.02922v3 (June 6, 2021), under CC BY-NC-SA 4.0
(`arxiv-v3/1908.02922v3.pdf`, abstract page saved as `arxiv-abs.html`; v1 and v2 carry the same
licence). Every numbered result, equation, and the Appendix statements read the same in both
versions (up to "Assumption 0 & 1" for "Assumptions 0 and 1"), so the formalization covers both.
The metadata records arXiv v3 and its licence; the non-commercial clause makes the paper
ineligible for `formalPapers`.

Read from: PDF text extraction of the AOAS version, with every statement in the outline
transcribed from the page images: Section 1 (p. 2), Lemma 1 (p. 4), Assumption 0 and
Proposition 1 (p. 5), Assumption 1, (3.1), (3.2), and Proposition 2 (p. 6), (3.3) and the test
statistics of Section 4 (p. 7), Proposition 3, (4.1), and (5.1) to (5.5) (p. 8), (5.6) and (5.7)
(p. 9), Sections 6 and 7 (pp. 10 and 11), Lemma 2 (p. 17), and Algorithm 1 and Theorem 1
(p. 18). Every finding below was checked against those pages.

## Summary

The framework is sound. Lemma 1, Propositions 1 and 2, Equation (3.3), the claim that the
trimmed mean `ε̄_{nλ}(θ*)` has mean zero, Lemma 2, and the virtual-experiment iROAS of Section 7
are right (all proved in Lean). Theorem 1, whose proof the paper omits, is right: we prove both
parts, and also the stronger claim of Appendix A.3 that the Trimmed Match estimate (5.4) exists
whenever the trimmed sum of the `x_i` is nonzero. What is off:

1. **Algorithm 1** (minor, verified in Lean and in Python). The algorithm never examines the
   values of `θ` below the first crossing point at which the untrimmed set changes (at least the
   whole leftmost cell), so it misses any root of (5.2) there. Step (iv) outputs `Θ₁[k]` only if
   `Θ₂[k] ≤ Θ₁[k]`, and every entry of `Θ₂` is a crossing point. For `x = (1, 2, 3)`,
   `y = (0, 2, 10)` and `m = 1` the only root is `θ = 1`, below every crossing point
   (2, 5, and 8), and Algorithm 1 outputs nothing. The fix is to seed `Θ₁` with the initial
   `a/b` and `Θ₂` with `-∞`; the Python mirror checks the fixed algorithm against a brute-force
   root finder on random data.
2. **Proposition 3, sign test** (minor, verified in Lean). With the paper's statistic
   `M_n(θ) = Σ (I(ε_i(θ) > 0) - 1/2)`, a pair with `ε_i(θ*) = 0` contributes `-1/2` whatever the
   assignment, so `M_n(θ*)` is symmetric about `-k/2`, not 0, when `k` pairs are perfectly
   matched. The paper itself names this case on p. 9 ("if the two geos in the `i`th pair are
   perfectly matched ... then `ε_i(θ*) = 0`"). With one pair and `ε_1(θ*) = 0`, `M_n(θ*) = -1/2`
   surely. When no `ε_i(θ*)` is zero the claim holds, and the law is that of a centred
   Binomial(n, 1/2). The Wilcoxon statistic, with `sgn(0) = 0`, is symmetric about 0 in every
   case (verified in Lean), but its law is the standard signed-rank law only without zeros and
   ties; in general it is the law of `Σ_i r_i |sgn d_i| A_i` with `r_i` the ranks of the
   `|ε_i(θ*)|`, which the data reveal at each `θ`, so the randomization test is still exact.
3. **Equations (5.4) and (5.5)** (minor, verified in Lean). The rule (5.4), "choose the one that
   minimizes" `D_{nλ}`, cannot choose among roots when `n - 2m` is 1 or 2: then `D_{nλ}` is 0 at
   every root. This happens on generic data. For `x = (4, 6, -18)`, `y = (-7, 25, 22)` and
   `m = 1` the roots are `-7/4`, `-11/9`, and `25/6`, each with `D_{nλ} = 0`. Separately, a whole
   interval of roots can attain the minimum: for `x = (0, 1, 2)`, `y = (0, 1, 4)` and `m = 1`,
   every `θ ∈ [1, 2]` solves (5.2) with `D_{nλ}(θ) = 0`. For `θ ∈ (1, 2)` the untrimmed set is
   the pair with `(X_i, Y_i) = (0, 0)`, and (5.5), which needs `Σ_{i∈I} X_i ≠ 0`, reads `0/0`. In
   both examples the trimmed sum of the `x_i` is nonzero, so Theorem 1 applies. The paper's
   tie-breaking by random perturbation (Appendix A.1) applies to the crossing points, not to
   these cases.
4. **Section 5.2** (remark, not formalized). `σ̂²_{nλ}` is called "the winsorized variance
   estimate for `ε̄_{nλ}(θ)`", but it is the winsorized sum of squared deviations divided by
   `n - 2m`; `σ̂²_{nλ}/(n - 2m - 1)` estimates the variance of `ε̄_{nλ}`, which is the scaling
   (5.6) uses (Tukey and McLaughlin 1963). The statistic itself is right.

## Paper outline

```yaml
estimand: "the overall iROAS theta* = (mean over geos of R^T - R^C) / (mean over geos of S^T - S^C), estimated from a randomized paired geo experiment"
settings:
  potential-outcomes:
    random: "the treatment assignment"
    fixed: "each geo's potential spends and responses (S_g^C, R_g^C), (S_g^T, R_g^T), or under interference the spends and responses as functions of the whole assignment"
    law: "complete randomization (Proposition 1) or the paired design of Section 3"
    results: ["Equation (1.1)", "Equation (1.2)", "Equation (1.3)", "Lemma 1", "Assumption 0", "Proposition 1", "Assumption 1"]
  paired-design:
    random: "the signs A_1, ..., A_n"
    fixed: "the n pairs and the uninfluenced responses Z_{i1}, Z_{i2}; the spends may depend on the whole assignment"
    law: "A_i independent with P(A_i = 1) = P(A_i = -1) = 1/2"
    results: ["Equations (3.1) and (3.2)", "Proposition 2", "Equation (3.3)", "Section 4, test statistics", "Proposition 3", "Equation (4.1)", "Equation (5.1)", "Equation (5.2)", "Equations (5.3) and (5.4)", "Section 5.1, zero trim rate", "Equation (5.5)", "Equations (5.6) and (5.7)", "Section 6"]
  appendix:
    random: "nothing"
    fixed: "the observed differences (x_i, y_i), i = 1..n, and the trim m"
    law: "none: deterministic statements about the trimmed-mean equation"
    results: ["Lemma 2", "Algorithm 1", "Theorem 1", "Appendix A.3, existence"]
  simulation:
    random: "the assignment"
    fixed: "the geo sizes z_g, the parameters theta_0, delta, r"
    law: "the paired design of Section 3"
    results: ["Section 7, virtual-experiment iROAS", "Sections 7 and 8, numerical results"]
results:
  - label: "Equation (1.1)"
    kind: definition
    source: own
    statement: |
      [p. 2] \theta_g = (R_g^{(T)} - R_g^{(C)}) / (S_g^{(T)} - S_g^{(C)}),   (1.1)
      for g \in \mathcal{G}.
    inherits: []
    depends_on: []
    readings:
      - choice: "the denominator"
        reading: "S_g^{(T)} \\ne S_g^{(C)}, so that the ratio is defined"
        evidence: "a ratio of increments; Section 3's 'the parameters theta_g in (1.1) are well defined'"
  - label: "Equation (1.2)"
    kind: definition
    source: own
    statement: |
      [p. 2] the overall iROAS with respect to \mathcal{G} can be defined as the ratio of the
      average incremental response to the average incremental ad spend,
      \theta^* = (1/|\mathcal{G}|) \sum_{g} (R_g^{(T)} - R_g^{(C)}) / ((1/|\mathcal{G}|) \sum_{g} (S_g^{(T)} - S_g^{(C)})),   (1.2)
      which is the parameter of primary interest in this paper.
    inherits: ["Equation (1.1)"]
    depends_on: []
    readings: []
  - label: "Equation (1.3)"
    kind: definition
    source: own
    statement: |
      [p. 2] The ratio of these group differences then gives an empirical estimate of \theta^*,
      \hat\theta^{(emp)} = ((1/|T|) \sum_{g\in T} R_g - (1/|C|) \sum_{g \in C} R_g) / ((1/|T|) \sum_{g\in T} S_g - (1/|C|) \sum_{g\in C} S_g),   (1.3)
      where T and C denote the set of geos in treatment and in control, respectively.
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma 1"
    kind: result
    source: own
    statement: |
      [p. 4] LEMMA 1. R_g^{(T)} - \theta_g S_g^{(T)} = R_g^{(C)} - \theta_g S_g^{(C)} for every
      geo g \in \mathcal{G}.
    inherits: ["Equation (1.1)"]
    depends_on: ["Equation (1.1)"]
    readings:
      - choice: "the hypothesis"
        reading: "S_g^{(T)} \\ne S_g^{(C)}, inherited from (1.1)"
        evidence: "Lemma 1 rearranges (1.1) ('Rearranging the terms in this definition', p. 4)"
  - label: "Assumption 0"
    kind: assumption
    source: own
    statement: |
      [p. 5] ASSUMPTION 0. The uninfluenced response Z_g for any geo g introduced by Lemma 1 is
      invariant to both its own treatment assignment and the treatment assignment of other geos.
    inherits: ["Lemma 1"]
    depends_on: []
    readings:
      - choice: "what is fixed"
        reading: "R_g(w) - \\theta_g S_g(w) = Z_g for every assignment w, where (S_g(w), R_g(w)) are geo g's spend and response under w"
        evidence: "the decomposition R_g = Z_g + theta_g S_g on p. 5"
  - label: "Proposition 1"
    kind: result
    source: own
    statement: |
      [p. 5] PROPOSITION 1. In a completely randomized geo experiment, under Assumption 0, the
      distribution of R_g - \theta_g S_g is the same between the treatment group and the control
      group.
    inherits: ["Assumption 0"]
    depends_on: ["Assumption 0"]
    readings:
      - choice: "the distribution in a group"
        reading: "the expected empirical distribution of Z_g over the group's geos; for every function h, E[(1/|T|) \\sum_{g \\in T} h(Z_g)] = E[(1/|C|) \\sum_{g \\in C} h(Z_g)] = (1/N) \\sum_g h(Z_g)"
        evidence: "Z_g is fixed by Assumption 0, so only the random membership of the groups varies; the groups have different sizes in general, so the two random empirical laws cannot be equal in law"
      - choice: "complete randomization"
        reading: "the treated set is uniform over subsets of a fixed size n_1 with 0 < n_1 < N"
        evidence: "the standard meaning"
  - label: "Assumption 1"
    kind: assumption
    source: own
    statement: |
      [p. 6] ASSUMPTION 1. \theta_g = \theta^* for all geos g \in \mathcal{G}.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equations (3.1) and (3.2)"
    kind: definition
    source: own
    statement: |
      [p. 6] Let A_i be the random assignment for the two geos in the ith pair with
      P(A_i = 1) = P(A_i = -1) = 1/2, where A_i = 1 indicates that the first geo receives
      treatment and the second geo receives control, while A_i = -1 indicates that the second
      geo receives treatment and the first geo receives control. ...
      X_i = (S_{i_1} - S_{i_2}) \cdot A_i  and  Y_i = (R_{i_1} - R_{i_2}) \cdot A_i.   (3.1)
      Let \epsilon_i(\theta) = Y_i - \theta X_i.   (3.2)
    inherits: []
    depends_on: []
    readings:
      - choice: "independence across pairs"
        reading: "the A_i are independent"
        evidence: "the proof of Proposition 2: '{A_i : i = 1, ..., n} are i.i.d.'"
  - label: "Proposition 2"
    kind: result
    source: own
    statement: |
      [p. 6] PROPOSITION 2. With a randomized paired design for geo experiments, under
      Assumptions 0 and 1, {\epsilon_i(\theta^*) : i = 1, ..., n} are mutually independent and
      the distribution of \epsilon_i(\theta^*) is symmetric about 0 for i = 1, ..., n.
    inherits: ["Assumption 0", "Assumption 1", "Equations (3.1) and (3.2)"]
    depends_on: ["Lemma 1"]
    readings:
      - choice: "the probability space"
        reading: "the product of n fair coins for the A_i; the spends and responses may depend on the whole assignment (interference), and Assumptions 0 and 1 fix R_{ij} - \\theta^* S_{ij} = Z_{ij}"
        evidence: "the proof on pp. 6 and 7, and the interference discussion of Section 3"
  - label: "Equation (3.3)"
    kind: result
    source: own
    statement: |
      [p. 7] By Proposition 2 the average of {\epsilon_i(\theta^*) : 1 \le i \le n} is expected
      to be 0, so by setting (1/n) \sum_{i=1}^n \epsilon_i(\theta) = 0 and then solving for
      \theta, we arrive at the following estimator for \theta^*:
      \hat\theta^{(emp)} = \sum_{i=1}^n Y_i / \sum_{i=1}^n X_i,   (3.3)
      which coincides with, and also further motivates, the empirical estimator given in (1.3)
      with |T| = |C|.
    inherits: ["Equations (3.1) and (3.2)"]
    depends_on: ["Proposition 2", "Equation (1.3)"]
    readings:
      - choice: "the hypothesis"
        reading: "\\sum_i X_i \\ne 0"
        evidence: "the division"
  - label: "Section 4, test statistics"
    kind: definition
    source: own
    statement: |
      [p. 7] For any \theta, let M_n(\theta) be a statistic for testing symmetry where, in the
      case of binomial sign test, we have
      M_n(\theta) = \sum_{i=1}^n (I(\epsilon_i(\theta) > 0) - 1/2),
      ... while in the case of Wilcoxon's signed-rank test we have
      M_n(\theta) = \sum_{i=1}^n sgn(\epsilon_i(\theta)) \cdot rank(|\epsilon_i(\theta)|),
      with sgn(.) and rank(.) denoting the sign and rank functions, respectively.
    inherits: ["Equations (3.1) and (3.2)"]
    depends_on: []
    readings:
      - choice: "rank under ties"
        reading: "any rule that depends only on the vector (|\\epsilon_j(\\theta)|)_j"
        evidence: "the paper does not say; the Lean result holds for every such rule"
      - choice: "sgn(0)"
        reading: "0"
        evidence: "the usual sign function"
  - label: "Proposition 3"
    kind: result
    source: own
    statement: |
      [p. 8] PROPOSITION 3. Under Assumptions 0 and 1, the test statistic M_n(\theta^*) for
      either binomial sign test or Wilcoxon's signed-rank test follow a known distribution that
      is symmetric about 0.
    inherits: ["Assumption 0", "Assumption 1", "Section 4, test statistics"]
    depends_on: ["Proposition 2"]
    readings:
      - choice: "known"
        reading: "computable from the data at theta*: it depends on the d_i = Z_{i1} - Z_{i2} only through |d_i| = |\\epsilon_i(\\theta^*)|"
        evidence: "the confidence interval uses its quantile q_{1-alpha/2} (p. 8)"
  - label: "Equation (4.1)"
    kind: definition
    source: own
    statement: |
      [p. 8] \hat\theta = (inf \Theta_M + sup \Theta_M) / 2,   (4.1)
      where \Theta_M = argmin_{\theta} |M_n(\theta)|.
    inherits: ["Section 4, test statistics"]
    depends_on: []
    readings: []
  - label: "Equation (5.1)"
    kind: definition
    source: own
    statement: |
      [p. 8] For a fixed value \lambda \in [0, 1/2), the trimmed mean statistic as a function of
      \theta is defined as
      \bar\epsilon_{n\lambda}(\theta) \equiv (1/(n - 2m)) \sum_{i=m+1}^{n-m} \epsilon_{(i)}(\theta),   (5.1)
      where m \equiv \lceil n\lambda \rceil ... \lambda must satisfy n - 2m \ge 1.
    inherits: ["Equations (3.1) and (3.2)"]
    depends_on: []
    readings:
      - choice: "the order statistics"
        reading: "\\epsilon_{(1)}(\\theta) \\le ... \\le \\epsilon_{(n)}(\\theta), ties kept with multiplicity (TauCeti.orderStatistic, 0-based)"
        evidence: "p. 8"
  - label: "Equation (5.2)"
    kind: result
    source: own
    statement: |
      [p. 8] By Proposition 2, \bar\epsilon_{n\lambda}(\theta^*) has an expected value of 0, so we
      can estimate \theta^* by solving
      \bar\epsilon_{n\lambda}(\theta) = 0.   (5.2)
    inherits: ["Equation (5.1)", "Assumption 0", "Assumption 1"]
    depends_on: ["Proposition 2"]
    readings: []
  - label: "Equations (5.3) and (5.4)"
    kind: definition
    source: own
    statement: |
      [p. 8] When multiple roots exist, we choose the one that minimizes
      D_{n\lambda}(\theta) \equiv (1/(n - 2m)) \sum_{i=m+1}^{n-m} |\epsilon_{(i)}(\theta) + \epsilon_{(n-i+1)}(\theta)|,   (5.3)
      ... \hat\theta_\lambda^{(trim)} = argmin_\theta {D_{n\lambda}(\theta) : \bar\epsilon_{n\lambda}(\theta) = 0}.   (5.4)
    inherits: ["Equation (5.1)"]
    depends_on: []
    readings:
      - choice: "uniqueness"
        reading: "the paper treats the arg min as one value; we formalize 'a minimizer'"
        evidence: "Finding 3: the arg min can be an interval"
  - label: "Section 5.1, zero trim rate"
    kind: result
    source: own
    statement: |
      [p. 8] If \lambda = 0, then no trimming takes place, and \hat\theta_\lambda^{(trim)}
      coincides with the empirical estimator \hat\theta^{(emp)} from (3.3).
    inherits: ["Equations (5.3) and (5.4)"]
    depends_on: ["Equation (3.3)"]
    readings:
      - choice: "the hypothesis"
        reading: "\\sum_i X_i \\ne 0, as for (3.3)"
        evidence: "(3.3) divides by it"
  - label: "Equation (5.5)"
    kind: result
    source: own
    statement: |
      [pp. 8 and 9] Although no simple closed form for \hat\theta_\lambda^{(trim)} exists when
      \lambda > 0, it is straightforward to show that
      \hat\theta_\lambda^{(trim)} = \sum_{i \in I} Y_i / \sum_{i \in I} X_i,   (5.5)
      where I is the set of n - 2m untrimmed indices of \epsilon_i(\theta) used in the
      calculation of \bar\epsilon_{n\lambda}(\hat\theta_\lambda^{(trim)}) and thus I depends on
      \hat\theta_\lambda^{(trim)}.
    inherits: ["Equations (5.3) and (5.4)"]
    depends_on: ["Equation (5.2)"]
    readings:
      - choice: "I under ties"
        reading: "the indices whose rank under some sorting permutation of epsilon(theta-hat) lies in m+1..n-m"
        evidence: "the identity holds for every sorting with sum_I X nonzero; at ties, different sorting orders can give different I"
  - label: "Equations (5.6) and (5.7)"
    kind: result
    source: "cited: tukey1963"
    statement: |
      [p. 9] Define the studentized trimmed mean statistic (Tukey and McLaughlin (1963)) ...
      T_{n\lambda}(\theta) = \bar\epsilon_{n\lambda}(\theta) / (\hat\sigma_{n\lambda}(\theta) / \sqrt{n - 2m - 1}),   (5.6)
      where \hat\sigma^2_{n\lambda}(\theta) = (m[\epsilon_{(m+1)}(\theta)]^2 + \sum_{i=m+1}^{n-m}[\epsilon_{(i)}(\theta)]^2 + m[\epsilon_{(n-m)}(\theta)]^2 - n[\bar w_{n\lambda}(\theta)]^2)/(n - 2m)
      is the winsorized variance estimate for \bar\epsilon_{n\lambda}(\theta) ... |T_{n\lambda}(\theta)| \le c,   (5.7)
      ... [p. 10] Under mild conditions, T_{n\lambda}(\theta^*) approximately follows a
      Student's t-distribution with n - 2m - 1 degrees of freedom.
    inherits: ["Equation (5.1)"]
    depends_on: ["Proposition 2"]
    readings: []
  - label: "Section 6"
    kind: definition
    source: own
    statement: |
      [p. 10] we ... propose to choose the trim rate by minimizing the uncertainty of the point
      estimate measured by the width of the 100(1 - \alpha_0)% two-sided confidence interval,
      previously defined in Section 5.2, where \alpha_0 \in (0, 1) is prespecified.
    inherits: ["Equations (5.6) and (5.7)"]
    depends_on: []
    readings: []
  - label: "Lemma 2"
    kind: result
    source: own
    statement: |
      [p. 17] assume that {(x_i, y_i)} is ordered such that x_1 < x_2 < ... < x_n.
      LEMMA 2. For any two pairs of geos i and j such that 1 \le i < j \le n, let
      \theta_{ij} = (y_j - y_i)/(x_j - x_i). Then, \epsilon_i(\theta) < \epsilon_j(\theta) if and
      only if \theta < \theta_{ij}.
    inherits: ["Equations (3.1) and (3.2)"]
    depends_on: []
    readings: []
  - label: "Algorithm 1"
    kind: result
    source: own
    statement: |
      [p. 18] Algorithm 1: Solving the trimmed match equation (5.2). Input: {(x_i, y_i)} and trim
      rate \lambda > 0; Let m = \lceil n\lambda \rceil. Output: roots of (5.2).
      (i) Reorder the pairs such that x_1 < ... < x_n; calculate {\theta_{ij} : 1 \le i < j \le n}
      and order them such that \theta_{i_1 j_1} < ... < \theta_{i_N j_N}.
      (ii) Initialize the set of untrimmed indices with I = {i : m < i \le n - m}. Initialize
      a = \sum_{i \in I} y_i, b = \sum_{i \in I} x_i, and two ordered sets \Theta_1 = {} and
      \Theta_2 = {}.
      (iii) For k = 1, ..., N: (a) If i_k \in I and j_k \notin I, then update
      I <- I + {j_k} - {i_k}, a <- a + y_{j_k} - y_{i_k}, b <- b + x_{j_k} - x_{i_k} and append
      a/b to \Theta_1 and \theta_{i_k j_k} to \Theta_2. (b) If j_k \in I and i_k \notin I, then
      update I, a and b similar to (a), and append a/b to \Theta_1 and \theta_{i_k j_k} to
      \Theta_2. (c) Otherwise, continue.
      (iv) Append \infty to \Theta_2, and output a subset of \Theta_1 as follows: For
      k = 1, ..., |\Theta_1|, output \Theta_1[k] iff \Theta_2[k] \le \Theta_1[k] \le \Theta_2[k + 1].
    inherits: ["Equation (5.2)"]
    depends_on: ["Lemma 2"]
    readings:
      - choice: "the claim"
        reading: "the output is the set of roots of (5.2)"
        evidence: "'Output: roots of (5.2)'"
  - label: "Theorem 1"
    kind: result
    source: own
    statement: |
      [p. 18] THEOREM 1 (Existence). Suppose that {(x_i, y_i) : 1 \le i \le n} is ordered such
      that x_1 \le x_2 \le ... \le x_n. Then:
      (1) \bar\epsilon_{n\lambda}(\theta) is a continuous function with respect to \theta.
      (2) If \sum_{i=m+1}^{n-m} x_i \ne 0, then \bar\epsilon_{n\lambda}(\theta) = 0 has at least
      one root.
    inherits: ["Equation (5.1)"]
    depends_on: []
    readings:
      - choice: "the hypothesis of (2)"
        reading: "the sum of the order statistics x_{(m+1)}, ..., x_{(n-m)} is nonzero"
        evidence: "the x_i are sorted in the statement"
  - label: "Appendix A.3, existence"
    kind: result
    source: own
    statement: |
      [p. 18] it is not necessarily obvious whether the Trimmed Match point estimate
      \hat\theta_\lambda^{(trim)} always exists. However, the following theorem, whose proof is
      also omitted for conciseness, guarantees that it does indeed always exist as long as the
      trimmed mean of the x_i's is nonzero.
    inherits: ["Equations (5.3) and (5.4)"]
    depends_on: ["Theorem 1"]
    readings:
      - choice: "exists"
        reading: "some root of (5.2) minimizes D_{n lambda} over all roots"
        evidence: "(5.4)"
  - label: "Section 7, virtual-experiment iROAS"
    kind: result
    source: own
    statement: |
      [p. 11] S_g^{(C)} = 0.01 \times z_g \times (1 + 0.25 \times (-1)^g) ... Let
      B = 0.25 \times r \times \sum_{g=1}^{2n} S_g^{(C)} ... \theta_g = \theta_0 \times (1 + \delta \times (-1)^g)
      ... we may assume a virtual experiment where all 2n geos were assigned to treatment with a
      doubled total incremental budget, that is, 2B, and where the incremental budget for each
      geo is still proportional to their potential control spends. It is easy to show that for
      this virtual experiment \Delta S_g = 0.5 \times r \times S_g^{(C)} for each g and that the
      overall iROAS can be simplified to a well-defined static quantity,
      \theta^* = \theta_0 + \delta \times \theta_0 \times \sum_g z_g (0.25 + (-1)^g) / \sum_g z_g (1 + 0.25 \times (-1)^g).
    inherits: ["Equation (1.2)"]
    depends_on: []
    readings: []
  - label: "Sections 7 and 8, numerical results"
    kind: result
    source: own
    statement: |
      [pp. 12 to 16] Tables 2 to 4 and Figures 1 to 4: RMSE, bias, power, and coverage of the
      estimators in simulation, and the three case studies.
    inherits: []
    depends_on: []
    readings: []
symbols:
  - name: "n"
    meaning: "the number of geo pairs"
  - name: "m"
    meaning: "the number trimmed from each end, m = ceil(n lambda), with n - 2m >= 1"
  - name: "d_i"
    meaning: "Z_{i1} - Z_{i2}, so that epsilon_i(theta*) = d_i A_i"
  - name: "T"
    meaning: "the treated set (Section 1), or the studentized statistic T_{n lambda} (Section 5.2)"
```

## Findings

### 1. Algorithm 1 misses roots below the first swap (minor)

Algorithm 1 sweeps `θ` upwards through the crossing points `θ_{i_k j_k}`. The initial set
`I = {i : m < i ≤ n - m}` (in `x` order) is the untrimmed set for `θ` below every crossing
point, since there `ε_i(θ) = y_i - θ x_i` is increasing in `x_i`. A candidate `a/b` is recorded
only after a swap, for the cell to the right of the swap, and step (iv) keeps `Θ₁[k]` only if
`Θ₂[k] ≤ Θ₁[k]`. So no output lies below the first crossing point at which `I` changes, and a
root there is never reported. This region contains the leftmost cell `(-∞, θ_{i₁j₁})` and can be
larger.

Lean defines the algorithm (`algorithm1`, steps (ii) to (iv) on pairs already sorted by `x`) and
proves, for any data, that every output is at least some crossing point
(`exists_crossing_le_of_mem_algorithm1`).

Example (`algorithm1_misses_root`): `x = (1, 2, 3)`, `y = (0, 2, 10)`, `m = 1`. The crossing
points are `θ₁₂ = 2`, `θ₁₃ = 5`, `θ₂₃ = 8`. At `θ = 1` the residuals are `(-1, 0, 7)`, whose
median is 0. Lean proves that `θ = 1` is the only root of (5.2) and that it is not in the
output, and that the output is empty (`algorithm1_exAlg_eq_nil`). By hand and in the Python
mirror, the algorithm records the candidates 0, `10/3`, and 1 for the cells
`[2, 5]`, `[5, 8]`, and `[8, ∞)`, none of which lies in its cell, and outputs nothing. As a check
that the Lean definition can report a root, it outputs the root 4 for `y = (0, 10, 12)`
(`algorithm1_finds_root`).

The missed region can span several cells (Python mirror). For `x = (-13, -10, 4, 6)`,
`y = (-40, 24, -23, 39)`, and `m = 1`, the first two crossing points are `-47/14` and `15/16`,
the first swap is at `15/16`, and the only root, `-1/6`, lies between them. The printed algorithm
outputs nothing.

Seeding `Θ₁` with the initial `a/b` and `Θ₂` with `-∞`,
   and skipping candidates with `b = 0`, fixes the algorithm: on 400 random
instances (less those with tied crossing points) the fixed version returns exactly the
brute-force roots, and the printed version misses roots on some of them. The fix is checked in
Python, not in Lean. The rightmost cell is handled, through the `∞` appended to `Θ₂`.

Severity minor: Algorithm 1 is the paper's recipe for computing the estimator, and the missed
region is a whole half-line, so the miss is not a measure-zero event. The fix is one line. (The
authors' released library may not have this defect; we did not check it.)

### 2. Proposition 3: the sign statistic is not symmetric about 0 when some `ε_i(θ*) = 0` (minor)

Under Assumptions 0 and 1, `ε_i(θ*) = d_i A_i` with `d_i = Z_{i1} - Z_{i2}` (Proposition 2). A
pair with `d_i = 0` contributes `I(0 > 0) - 1/2 = -1/2` to the sign statistic on every
assignment. With `k` such pairs `M_n(θ*)` is symmetric about `-k/2`. Lean: with `n = 1` and
`d = 0`, `M_n(θ*) = -1/2` surely, so its law is the point mass at `-1/2`, and that of
`-M_n(θ*)` is the point mass at `1/2` (`prop3_sign_counterexample`). The paper raises the case
`ε_i(θ*) = 0` itself on p. 9, as the mark of a perfectly matched pair.

Repairs, all proved: if every `d_i ≠ 0`, the law of the sign statistic equals that of
`Σ_i (I(A_i = 1) - 1/2)`, whatever the `d_i`, and it is symmetric about 0
(`prop3_sign_law_eq`, `prop3_sign_symm`). The Wilcoxon statistic with `sgn(0) = 0` is symmetric
about 0 for every `d`, including zeros and ties, and with any rank rule that depends only on the
`|ε_j(θ*)|` (`prop3_wilcoxon_symm`); its law is that of `Σ_i r_i |sgn d_i| s(A_i)`, where
`r_i` is the rank of `|d_i| = |ε_i(θ*)|` (`prop3_wilcoxon_law_eq`). That law is computable from
the data at each `θ`, so the test inversion of Section 4 stays exact. The usual practice of
dropping zero differences (as in PaperLib's `signTestPlus`) also repairs the sign test.

### 3. Equations (5.4) and (5.5): the rule can fail to choose a root, and (5.5) can be `0/0` (minor)

**At most two untrimmed values.** If `n - 2m = 1`, the root equation (5.2) is `ε_{(m+1)} = 0` and
`D_{nλ} = 2|ε_{(m+1)}| = 0`. If `n - 2m = 2`, it is `ε_{(m+1)} + ε_{(m+2)} = 0`, and
`D_{nλ} = |ε_{(m+1)} + ε_{(m+2)}| = 0`. So `D_{nλ}` is 0 at every root and (5.4) selects nothing
(`symDev_eq_zero_of_root`). The paper allows these trim rates (`n - 2m ≥ 1`, p. 8). Several
isolated roots then occur on generic data: for `x = (4, 6, -18)`, `y = (-7, 25, 22)`, and `m = 1`,
the roots are exactly `-7/4`, `-11/9`, and `25/6`, and each has `D_{nλ} = 0`
(`eq_5_4_three_roots`). The `x_i` and the crossing points are distinct, no pair is `(0, 0)`, and
the trimmed sum of the `x_i` is 4.

**An interval of roots.** (5.5) follows from (5.2): at a root `θ̂`,
`Σ_{i∈I} (Y_i - θ̂ X_i) = 0`, so `θ̂ = Σ_I Y_i / Σ_I X_i` when `Σ_I X_i ≠ 0`. Lean proves this for
every way of sorting tied residuals (`eq_5_5`); at a tie, different sorting orders can give different
`I` (in the next example at `θ = 1`, `Σ_I X` is 0 or 1). Without the hypothesis (5.5) fails. For
`x = (0, 1, 2)`, `y = (0, 1, 4)`, and `m = 1` the median residual is the first one, which is 0,
for every `θ ∈ [1, 2]`; so every such `θ` solves (5.2) with `D_{nλ}(θ) = 0`, and every one
attains the minimum in (5.4). Lean proves this, and that some minimizer differs from
`Σ_I y_i / Σ_I x_i` for every index set `I` (`eq_5_4_not_unique`). The trimmed sum of the `x_i`
is 1, so Theorem 1's hypothesis holds.

Severity minor: an interval of roots needs the untrimmed `x_i` and `y_i` both to sum to zero, for
example a pair with `X_i = Y_i = 0`, or two untrimmed pairs `(1, 0)` and `(-1, 0)` (`x = (1, -1,
2, 3)`, `y = (0, 0, 100, -100)`, and `m = 1` in the Python mirror), which is a coincidence. The
failure for `n - 2m ≤ 2` is not: it affects every data set with several roots at the heaviest
trimming the paper allows. A repair needs another rule for choosing among the roots there; the
paper gives none, and the point estimate is otherwise right.

### 4. Section 5.2: the name of `σ̂²` (remark)

See the summary. Not formalized: Section 5.2's t approximation is asymptotic and cited.

### Checked and correct

- **Lemma 1** (`lemma_1`): `R^T - θ_g S^T = R^C - θ_g S^C` when `S^T ≠ S^C`. Without that
  hypothesis (1.1) is undefined.
- **Proposition 1** (`prop1_treated`, `prop1_control`): under complete randomization with
  `0 < n₁ < N`, the expected empirical law of `Z_g` over the treated geos and over the control
  geos are both the population law, from Causalean's inclusion probability `n₁/N`.
- **Proposition 2** (`prop2_eps_eq`, `prop2_iIndepFun`, `prop2_symm`): on the product of fair
  coins, with spends and responses allowed to depend on the whole assignment,
  `ε_i(θ*) = (Z_{i1} - Z_{i2}) A_i`, the `ε_i(θ*)` are mutually independent, and each is
  symmetric about 0.
- **Equation (3.3)** (`eq_3_3_root_iff`, `eq_3_3_eq_eq_1_3`): `ΣY/ΣX` is the only root of
  `Σ ε_i(θ) = 0` when `ΣX ≠ 0`, and it equals (1.3) for the paired design, where
  `|T| = |C| = n`.
- **Equation (5.2)** (`eq_5_2_integral`, `eq_5_2_symm`): `ε̄_{nλ}(θ*)` has mean 0; in fact its law
  is symmetric about 0.
- **Zero trim rate** (`zero_trim_root_iff`): with `m = 0`, (5.2) has the single root `ΣY/ΣX`.
- **Lemma 2** (`lemma_2`): with `x_i < x_j`, `ε_i(θ) < ε_j(θ) ↔ θ < θ_ij`.
- **Theorem 1** (`thm_1_continuous`, `thm_1_exists_root`). The proof: each order statistic is
  Lipschitz in the `ℓ¹` distance, so `θ ↦ ε̄_{nλ}(θ)` is continuous; and
  `|ε̄_{nλ}(θ) + θ T| ≤ C` with `T` the trimmed mean of the `x_i` and `C = Σ|y_i|`, from the same
  bound averaged over the untrimmed ranks, and homogeneity, so `ε̄_{nλ}` changes sign between
  `∓(C + 1)/T`; the intermediate value theorem gives a root.
- **Appendix A.3** (`existence_trim_estimate`): when the trimmed sum of the `x_i` is nonzero the
  roots lie in `|θ| ≤ C/|T|`, form a nonempty compact set, and `D_{nλ}` is continuous (each order
  statistic is 1-Lipschitz in the `ℓ¹` distance), so `D_{nλ}` attains its minimum over the roots.
- **Section 7** (`sec7_virtual_increment`, `sec7_virtual_iroas`): `ΔS_g = 0.5 r S_g^{(C)}` and
  the displayed `θ*`.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Lemma 1 | `S^T ≠ S^C` | the ratio (1.1) | implied by (1.1) |
| Proposition 1 | `0 < n₁ < N` | both groups nonempty | implied |
| Proposition 2 | `A_i` independent fair signs | the product law | stated in the proof ("i.i.d.") |
| Proposition 2 | `R_{ij}(w) - θ* S_{ij}(w) = Z_{ij}` for every assignment `w` | Assumptions 0 and 1 | stated (the assumptions) |
| Equation (3.3), zero trim | `Σ X_i ≠ 0` | the division | implied |
| Proposition 3, sign test | every `d_i = Z_{i1} - Z_{i2} ≠ 0` | symmetry about 0 | not stated; needed (Finding 2) |
| Proposition 3, Wilcoxon | the rank depends only on the `|ε_j|` | invariance under sign flips | implied by `rank(|ε_i(θ)|)` |
| Equation (5.5) | `Σ_{i∈I} X_i ≠ 0` | the division | not stated (Finding 3) |
| Equation (5.4), no choice | `1 ≤ n - 2m ≤ 2` | the case the finding is about | allowed by the paper (`n - 2m ≥ 1`) |
| Algorithm 1 | the pairs are given in increasing order of `x_i` | step (i) | stated (step (i)) |
| Algorithm 1 | a candidate `a/b` with `b = 0` is read as 0 | the division | not stated; no effect on the example, where `b` is 1, 3, and 2. On other data this can make the Lean algorithm report 0 although 0 is not a root (`x = (-41, -35, 0)`, `y = (-11, 45, 9)`, `m = 1`); the Python mirror skips such candidates |
| Equations (5.1) to (5.5), Theorem 1 | `2m < n` | at least one untrimmed term | stated (`n - 2m ≥ 1`); in Theorem 1 implied by its hypothesis |
| Lemma 2 | `x_i < x_j` | the direction of the inequality | stated (the `x_i` are sorted strictly) |
| Section 7 | `r ≠ 0`, `Σ S_g^{(C)} ≠ 0`, `Σ z_g (1 + 0.25 (-1)^g) ≠ 0` | the divisions | implied (`z_g > 0`, `r > 0`) |

## What is formalized

| Label | Lean | Verdict | Severity |
|---|---|---|---|
| Lemma 1 | `lemma_1` | asStated | none |
| Proposition 1 | `prop1_treated`, `prop1_control` | asStated | none |
| Proposition 2 | `prop2_eps_eq`, `prop2_iIndepFun`, `prop2_symm` | asStated | none |
| Equation (3.3) | `eq_3_3_root_iff`, `eq_3_3_eq_eq_1_3` | asStated | none |
| Proposition 3 | `prop3_sign_counterexample`, `prop3_sign_law_eq`, `prop3_sign_symm`, `prop3_wilcoxon_symm`, `prop3_wilcoxon_law_eq` | corrected | minor |
| Equation (5.2) | `eq_5_2_integral`, `eq_5_2_symm` | asStated | none |
| Section 5.1, zero trim rate | `zero_trim_root_iff` | asStated | none |
| Equation (5.5) | `eq_5_5`, `symDev_eq_zero_of_root`, `eq_5_4_three_roots`, `eq_5_4_not_unique` | corrected | minor |
| Lemma 2 | `lemma_2` | asStated | none |
| Algorithm 1 | `algorithm1_misses_root`, `exists_crossing_le_of_mem_algorithm1` | falseCounterexample | minor |
| Theorem 1 | `thm_1_continuous`, `thm_1_exists_root` | asStated | none |
| Appendix A.3, existence | `existence_trim_estimate` | asStated | none |
| Section 7, virtual-experiment iROAS | `sec7_virtual_increment`, `sec7_virtual_iroas` | asStated | none |

## What is not formalized, and why

- **Equations (5.6) and (5.7)**: the t approximation "under mild conditions" is asymptotic and
  cited to Tukey and McLaughlin (1963); the paper gives no conditions. The finite-sample
  randomization alternative it mentions rests on Equation (5.2)'s symmetry, which is proved.
  Scope `imprecise`: an approximation with no error bound or limit.
- **Sections 7 and 8, numerical results**: simulation tables and case studies (scope `noClaim`).
- Definitions (1.1) to (1.3), (3.1), (3.2), the statistics of Section 4, (4.1), (5.1), (5.3),
  (5.4), and Section 6 enter as Lean definitions where results use them.
- **The repaired Algorithm 1** (seeded with the initial `a/b`) is checked against brute force in
  Python; that it returns every root is not proved in Lean. Nor is the stronger form of Finding 1,
  that no output lies below the first swap; Lean proves the bound by the smallest crossing point.

## Upstream search

Log: `~/data/experiment-lib/logs/upstream-search/2026-12-15-chen-au-2022.txt` (terms
`trimmed mean`, `trimm(ed|ing)`, `winsori[sz]ed`, `Hodges.?Lehmann`, `estimating equations?`,
`order statistics?`, `signed.?rank`, `Wilcoxon`, `sign test`, `matched.?pairs?`,
`paired (design|randomi[sz])`, `Rosenbaum`, `effect ratio`, `Tuple.sort`,
`sum of (the )?(k|top) largest`, `symmetric about`, `Yuen`, `Tukey`), and, on PaperLib's v4.37.0
release, `2026-12-28-chen-au-2022-trimmed.txt` (`trimmed.?mean`, `trimmedMean`, `effect ratio`,
`waldRatio`, `order statistics?`).

- **Trimmed mean** (5.1): partial, not used. The formalization was first written on PaperLib's
  `ProbabilityTheory.trimmedMean` (`PaperLib/Statistics/Robust/TrimmedMean.lean`), which matched
  (5.1), but the v4.37.0 release dropped that module. What it has now under
  `Statistics/Robust/TrimmedMean/` (`trimmedMeanSC`, `trimmedMeanHuber`) is the sample-splitting
  estimator of Lugosi and Mendelson, which clips at quantiles of one half of the sample, and
  `medianTrimmedMean1D` averages the `k` values nearest the median. Neither is (5.1).
  `TrimmedMean.lean` defines (5.1) and proves the few facts needed: negation, homogeneity, the
  sum over untrimmed indices, and a Lipschitz bound.
- **Order statistics**: present, used. `TauCeti.orderStatistic` (`TauCeti/Data/Fin/Tuple/
  OrderStatistic.lean`, built on Mathlib's `Tuple.sort`), with its counting characterization
  `orderStatistic_le_iff`. `TrimmedMean.lean` adds monotonicity, negation, and the `ℓ¹` bound for
  it; PaperLib's version of the negation lemma (`Robust/TrimmedMean/Basic.lean`) is private.
  These are textbook facts, and would move to a subject folder if a second paper needs them.
- **Continuity and the root** (Theorem 1): partial. The root comes from Mathlib's
  `intermediate_value_uIcc`, and continuity from the Lipschitz bound; nothing upstream treats the trimmed-mean estimating equation.
- **Sign and Wilcoxon tests** (Proposition 3): partial. PaperLib's
  `Statistics/TwoSampleTest/PairedSignWilcoxon.lean` and `Statistics/Nonparametric/
  SignedRank.lean` give exact paired sign and signed-rank tests under sign-flip invariance
  (`IsSignFlipInvariant`), but with zero differences dropped (`signTestPlus`,
  `pairedWilcoxonStat`); the paper's statistic keeps zeros, which is the point of Finding 2. We
  prove the paper's form directly on the product of coins.
- **Hodges–Lehmann**: partial, not used. `PaperLib/Statistics/Nonparametric/
  HodgesLehmannInversion.lean` treats monotone test inversion; (4.1) is a definition here and is
  not formalized beyond it.
- **Estimating equations**: partial, not used. Causalean's `Stat/MEstimation/ZEstimatorCLT.lean`
  and PaperLib's penalized Z-estimators are asymptotic; the paper's estimating-equation claims
  are finite and algebraic.
- **Complete randomization** (Proposition 1): present, used. Causalean's
  `completeRandomization` and `completeRandomization_incl`
  (`Experimentation/DesignBased/Designs/CompleteRandomization.lean`).
- **Independence on a product space** (Proposition 2): present, used. Mathlib's
  `ProbabilityTheory.iIndepFun_pi` and `MeasureTheory.Measure.pi_map_pi`.
- **Effect ratio** (the ratio (1.2)): partial, not used. PaperLib's `waldRatio` and
  `waldRatio_eq_localAvgTreatmentEffect` (`Statistics/Causal/InstrumentalVariable.lean`) treat
  the superpopulation ratio of intention-to-treat contrasts; they lack the finite population and
  the paired design.
- **Matched-pairs designs, winsorized variance**: absent (`winsori[sz]ed` has no relevant hits;
  `matched.?pairs?` hits are group theory; the review reran both with its own terms, log
  `2026-12-28-chen-au-2022-review.txt`). The paired design here is the product of coins;
  `rankGroupTreated` in `Statistics/GeoExperiments/Basic.lean` (rank groups of size `M`, here
  `M = 2`) is the same design in counting form and is used only for the agreement of (3.3) with
  (1.3).

## Statement grades

Back-translated from the Lean alone (step 9), then compared with the Paper outline; `tm_m` is the
trimmed mean. The entries for `eq_5_5_of_ne`, `eq_5_4_no_choice`,
`eq_5_4_three_roots_counterexample`, `algorithm_1_counterexample`, and `algorithm_1_output_ge`
were written on 2026-12-28 by the agent that changed those statements, and checked by an independent reader the same day.

```yaml
- alias: lemma_1_alias
  label: Lemma 1
  grade: regularity
  back_translation: |
    For reals RT, RC, ST, SC with ST different from SC and theta = (RT - RC)/(ST - SC): RT - theta ST = RC - theta SC.
- alias: prop_1_treated
  label: Proposition 1
  grade: regularity
  back_translation: |
    U is a finite set of N units, the treated set S is uniform over subsets of size n1 with n1 positive and at most N, Z : U -> R is fixed and h : R -> R arbitrary.
    E[(1/n1) sum_{g in S} h(Z_g)] = (1/N) sum_{g in U} h(Z_g).
- alias: prop_1_control
  label: Proposition 1
  grade: regularity
  back_translation: |
    Same design with n1 < N: E[(1/(N - n1)) sum_{g not in S} h(Z_g)] = (1/N) sum_{g in U} h(Z_g).
- alias: prop_2_eps_eq
  label: Proposition 2
  grade: side result
  back_translation: |
    n pairs; A is uniform over {first treated, second treated}^n with sign A_i = +1 or -1. S_ij(A), R_ij(A) may depend on the whole assignment, and for a number theta and fixed Z_ij, R_ij(A) - theta S_ij(A) = Z_ij for all A, i, j.
    With X_i = (S_i1(A) - S_i2(A)) A_i, Y_i likewise and eps_i = Y_i - theta X_i: eps_i = (Z_i1 - Z_i2) A_i for every A and i.
- alias: prop_2_iIndepFun
  label: Proposition 2
  grade: matched
  back_translation: |
    Under the same hypotheses, with A_1..A_n independent fair signs, the random variables eps_1(theta), ..., eps_n(theta) are mutually independent.
- alias: prop_2_symm
  label: Proposition 2
  grade: matched
  back_translation: |
    Under the same hypotheses, for each i the law of -eps_i(theta) equals the law of eps_i(theta).
- alias: eq_3_3_root
  label: Equation (3.3)
  grade: regularity
  back_translation: |
    For X, Y in R^n with sum X_i different from 0 and any theta: (1/n) sum (Y_i - theta X_i) = 0 if and only if theta = sum Y_i / sum X_i.
- alias: eq_3_3_coincides
  label: Equation (3.3)
  grade: matched
  back_translation: |
    2n geos indexed (i, j), j in {1, 2}; c(i) is the treated geo of pair i, T the set of treated geos and C its complement; S, R observed values.
    (mean_T R - mean_C R)/(mean_T S - mean_C S) = sum_i (R_{i,c(i)} - R_{i,other}) / sum_i (S_{i,c(i)} - S_{i,other}).
    No hypotheses (a zero denominator gives 0 on both sides).
- alias: prop_3_sign_counterexample
  label: Proposition 3
  grade: counterexample
  back_translation: |
    One pair, eps_1 = d A_1 with d = 0, and M = sum_i (1{eps_i > 0} - 1/2). Under the fair coin, the law of -M differs from the law of M (M is -1/2 surely).
- alias: prop_3_sign_law
  label: Proposition 3
  grade: repair
  back_translation: |
    For d in R^n with every d_i different from 0, eps_i = d_i A_i and A independent fair signs: the law of sum_i (1{eps_i > 0} - 1/2) equals the law of sum_i (1{A_i = +1} - 1/2).
- alias: prop_3_sign_symm
  label: Proposition 3
  grade: repair
  back_translation: |
    For d with every d_i different from 0: the sign statistic M of eps = d A satisfies law(-M) = law(M).
- alias: prop_3_wilcoxon_symm
  label: Proposition 3
  grade: matched
  back_translation: |
    For every d in R^n and every function rank from R^n to R^n applied to (|eps_j|)_j, let W = sum_i sign(eps_i) rank_i(|eps|), with sign(0) = 0 and eps = d A. Then law(-W) = law(W).
- alias: prop_3_wilcoxon_law
  label: Proposition 3
  grade: matched
  back_translation: |
    For the same W: the law of W equals the law of sum_i rank_i(|d|) sign(|d_i|) A_i under independent fair signs A, so it depends on d only through |d|.
- alias: eq_5_2_mean_zero
  label: Equation (5.2)
  grade: matched
  back_translation: |
    For every trim count m and d in R^n, with tm_m the mean of the order statistics of ranks m..n-1-m (0-based; 0 if none remain): E[tm_m(d A)] = 0 over independent fair signs A.
- alias: eq_5_2_symmetric
  label: Equation (5.2)
  grade: matched
  back_translation: |
    For every m and d: law(-tm_m(d A)) = law(tm_m(d A)).
- alias: sec_5_1_zero_trim
  label: Section 5.1, zero trim rate
  grade: regularity
  back_translation: |
    For n >= 1, x, y in R^n with sum x_i different from 0 and any theta: the untrimmed mean (m = 0) of the residuals y_i - theta x_i is 0 if and only if theta = sum y_i / sum x_i.
- alias: eq_5_5_of_ne
  label: Equation (5.5)
  grade: repair
  back_translation: |
    Let 2m < n, theta a root of tm_m(y - theta x) = 0, sigma any permutation that sorts the residuals at theta, and I the indices whose position under sigma lies in m..n-1-m. If sum_{i in I} x_i is different from 0, then theta = sum_I y_i / sum_I x_i.
    The statement covers every sorting, so every choice of I at ties.
- alias: eq_5_4_no_choice
  label: Equation (5.5)
  grade: side result
  back_translation: |
    Let 2m < n and n - 2m at most 2, and v in R^n with tm_m(v) = 0. Then D(v) = 0, where D(v) is (n - 2m)^{-1} times the sum over kept ranks k of |v_(k) + v_(n-1-k)|. So for residuals v = y - theta x, D is 0 at every root theta.
- alias: eq_5_4_three_roots_counterexample
  label: Equation (5.5)
  grade: side result
  back_translation: |
    For x = (4,6,-18), y = (-7,25,22), m = 1: the trimmed mean of x is nonzero; tm_1(y - theta x) = 0 if and only if theta is -7/4, -11/9 or 25/6; and D(theta) = 0 at every root. So the minimizer of D over the roots is not unique.
    Each of these roots still satisfies (5.5); what fails is the choice among them by (5.4).

- alias: eq_5_5_counterexample
  label: Equation (5.5)
  grade: counterexample
  back_translation: |
    For x = (0,1,2), y = (0,1,4), m = 1: the trimmed mean of x is nonzero; every theta in [1,2] is a root of tm_1(y - theta x) = 0 and has symmetric deviation D(theta) = 0; and there is a root theta minimizing D over all roots such that theta differs from sum_I y_i / sum_I x_i for every index set I.
    D(theta) is (n - 2m)^{-1} times the sum over kept ranks k of |e_(k) + e_(n-1-k)|.
- alias: lemma_2_alias
  label: Lemma 2
  grade: matched
  back_translation: |
    For x, y in R^n, indices i, j with x_i < x_j and any theta: y_i - theta x_i < y_j - theta x_j if and only if theta < (y_j - y_i)/(x_j - x_i).
- alias: algorithm_1_counterexample
  label: Algorithm 1
  grade: counterexample
  back_translation: |
    For x = (1,2,3), y = (0,2,10), m = 1: tm_1(y - theta x) = 0 if and only if theta = 1, and 1 is not in the output list of Algorithm 1.
    The algorithm is defined on pairs already in x order. It sorts the index pairs i < j by theta_ij = (y_j - y_i)/(x_j - x_i), starts from I = {m, ..., n-1-m} (0-based) with a = sum_I y and b = sum_I x and two empty lists, and visits the pairs in turn. If exactly one index of the pair is in I, it is replaced by the other, a and b are updated, and a/b and theta_ij are appended to the two lists (0 is appended for a/b when b = 0). The output keeps the k-th candidate when it is at least the k-th recorded theta_ij and at most the next one, with no upper limit for the last.
- alias: algorithm_1_output_ge
  label: Algorithm 1
  grade: side result
  back_translation: |
    For any n, m and x, y in K^n, with K a field with a linear order: if theta is in the output list of Algorithm 1, then there are i < j with (y_j - y_i)/(x_j - x_i) at most theta.
- alias: thm_1_part_1
  label: Theorem 1
  grade: matched
  back_translation: |
    For every m and x, y in R^n, the function theta -> tm_m(y - theta x) is continuous on R.
- alias: thm_1_part_2
  label: Theorem 1
  grade: matched
  back_translation: |
    If the sum of the order statistics of x of ranks m..n-1-m is nonzero, then for every y there is a theta with tm_m(y - theta x) = 0.
- alias: appendix_a_3_existence
  label: Appendix A.3, existence
  grade: matched
  back_translation: |
    If the sum of the order statistics of x of ranks m..n-1-m is nonzero, then for every y there is a root theta of tm_m(y - theta x) = 0 whose symmetric deviation D(theta) is no larger than that of any other root.
- alias: sec_7_increment
  label: Section 7, virtual-experiment iROAS
  grade: regularity
  back_translation: |
    For N geos with control spends Sc_g with nonzero sum, any r and geo g: Sc_g * (2 * (0.25 r sum Sc)) / sum Sc = 0.5 r Sc_g.
- alias: sec_7_iroas
  label: Section 7, virtual-experiment iROAS
  grade: regularity
  back_translation: |
    For geos g = 1..N, z in R^N, theta0, delta, r different from 0, s_g = (-1)^g, with sum_g z_g (1 + 0.25 s_g) different from 0, and dS_g = 0.5 r (0.01 z_g (1 + 0.25 s_g)):
    sum theta0 (1 + delta s_g) dS_g / sum dS_g = theta0 + delta theta0 (sum z_g (0.25 + s_g)) / (sum z_g (1 + 0.25 s_g)).
```

## Proof sketches

```yaml
- label: "Lemma 1"
  sketch: |
    `lemma_1` is stated for four reals with `S^T ≠ S^C`. The difference `S^T - S^C` is nonzero, so
    after clearing the denominator of `θ = (R^T - R^C)/(S^T - S^C)` the identity
    `R^T - θ S^T = R^C - θ S^C` is closed by `ring`.
- label: "Proposition 1"
  sketch: |
    The "distribution in a group" is the expected empirical average of `h(Z_g)` over the group.
    For the treated set, the sum over the set is written as a sum over all geos of membership
    indicators times `h(Z_g)`; linearity (`FiniteDesign.E_sum`) and Causalean's
    `completeRandomization_incl` give each indicator the mean `n₁/N`, so dividing by `n₁` leaves
    the population mean. The control sum is the population total minus the treated sum, divided by
    `N - n₁`, which gives the same mean.
- label: "Proposition 2"
  sketch: |
    Substituting `R = Z + θ* S` for both geos of a pair under the realized assignment gives
    `ε_i(θ*) = (Z_{i1} - Z_{i2}) A_i` (`prop2_eps_eq`), even when spends depend on the whole
    assignment. Each residual is then a function of its own coin, so independence is
    `iIndepFun_pi` for the product measure. Flipping every coin preserves the design
    (`map_flipOn_assign`, from `Measure.pi_map_pi`) and negates each residual, which gives the
    symmetry (`map_neg_eq_of_flip`).
- label: "Equation (3.3)"
  sketch: |
    The sum of residuals is `Σ Y - θ Σ X`, so with `Σ X ≠ 0` (which forces `n ≠ 0`) the mean
    vanishes exactly at `θ = Σ Y / Σ X`. For the agreement with (1.3), the treated set
    `rankGroupTreated c` has one geo per pair and so does its complement; both group sums reduce
    to sums over pairs, and the common factor `1/n` cancels from numerator and denominator.
- label: "Proposition 3"
  sketch: |
    At `θ*` the residuals are `d_i A_i`. The counterexample takes one pair with `d = 0`: the sign
    statistic is `-1/2` on every assignment, so it and its negative are different point masses.
    When every `d_i ≠ 0`, flipping the coins with `d_i < 0` preserves the design and turns
    `d_i A_i` into `|d_i| A_i`, so the law is that of `Σ (1[A_i = 1] - 1/2)`; flipping all coins
    negates the statistic. The same two flips give the Wilcoxon statements for every `d`: its law
    is that of `Σ rank_i(|d|) sgn|d_i| A_i`, and it is symmetric about 0 because the ranks depend
    only on absolute values.
- label: "Equation (5.2)"
  sketch: |
    Under the representation `ε(θ*) = d A`, flipping every coin negates the residual vector.
    Negation reverses the order statistics (`orderStatistic_neg`) and the untrimmed ranks are
    symmetric, so the trimmed mean is negated too (`trimmedMean_neg`). Since the flip preserves the
    design, the law of the trimmed mean is symmetric about 0, and its integral equals its own
    negative, hence is 0.
- label: "Section 5.1, zero trim rate"
  sketch: |
    With `m = 0` every rank is kept, so summing over indices instead of ranks shows that the
    trimmed mean is the sample mean (`trimmedMean_zero`). With `n ≠ 0`, the mean of `y - θ x`
    vanishes exactly when `Σ y = θ Σ x`, and `Σ x ≠ 0` gives the single root `Σ y / Σ x`.
- label: "Equation (5.5)"
  sketch: |
    At a root, `trimmedMean_eq_sum_symm` writes the trimmed mean as the average of the residuals
    whose rank under a sorting permutation is untrimmed; that sum is `Σ_I y - θ Σ_I x = 0`, so
    `θ = Σ_I y / Σ_I x` when `Σ_I x ≠ 0`. This holds for every sorting. When `n - 2m ≤ 2` the
    untrimmed ranks are one rank fixed by the reversal `k ↦ n - 1 - k`, or two ranks exchanged by it,
    so the root equation says that `ε_(k) + ε_(n-1-k) = 0` and `D = 0` at every root
    (`symDev_eq_zero_of_root`). `eq_5_4_three_roots` finds the roots of a three-pair example by
    counting the signs of the residuals (`trimmedMean_three_eq_zero_iff`). For `x = (0, 1, 2)`,
    `y = (0, 1, 4)`, `m = 1`, the median residual is 0 for every `θ ∈ [1, 2]`, so all of them are
    roots with `D = 0`, and the interval contains a point outside the finitely many ratios
    `Σ_I y / Σ_I x` (`eq_5_4_not_unique`).
- label: "Lemma 2"
  sketch: |
    Since `x_j - x_i > 0`, `θ < (y_j - y_i)/(x_j - x_i)` is equivalent to
    `θ (x_j - x_i) < y_j - y_i`, which is a rearrangement of `y_i - θ x_i < y_j - θ x_j`.
- label: "Algorithm 1"
  sketch: |
    `algorithm1` runs steps (ii) to (iv) as a fold over the pairs sorted by crossing point. By
    induction on the output step, every output is a recorded candidate that is at least its own
    recorded crossing point (`exists_mem_of_mem_algOutput`); by induction on the sweep, every
    recorded crossing point is `θ_ij` for a swept pair `i < j` (`exists_crossing_of_mem_out`). So no
    output lies below every crossing point (`exists_crossing_le_of_mem_algorithm1`). For
    `x = (1, 2, 3)`, `y = (0, 2, 10)`, `m = 1`, counting the signs of the residuals
    (`trimmedMean_three_eq_zero_iff`) shows that `θ = 1` is the only root, and it is below the
    crossing points 2, 5, and 8, so the algorithm misses it. The printed algorithm records a
    candidate only after a swap, which leaves out the cell to the left of the first one; seeding the
    two lists with the initial `a/b` and `-∞` repairs it (checked in Python, not in Lean).
- label: "Theorem 1"
  sketch: |
    Each order statistic is monotone in the sample and shifts with a constant added to every
    entry, so it is 1-Lipschitz in the `ℓ¹` distance (`abs_orderStatistic_sub_le`); hence it is
    continuous in `θ` along the residuals, and so is the trimmed mean. For existence, averaging that
    bound over the untrimmed ranks (`abs_trimmedMean_sub_le`) and homogeneity
    (`trimmedMean_const_mul`) give `|ε̄(θ) + θ T| ≤ C`, where `T` is the trimmed mean of `x` and
    `C = Σ|y_i|`. With `T ≠ 0`, `ε̄` is at least 1 at `-(C+1)/T` and at most -1 at `(C+1)/T`, and the
    intermediate value theorem gives a root.
- label: "Appendix A.3, existence"
  sketch: |
    The roots form a closed set by continuity, and the bound `|ε̄(θ) + θ T| ≤ C` confines them to
    `|θ| ≤ C/|T|`, so they form a compact set, nonempty by Theorem 1. `D_{nλ}` is continuous
    because each order statistic of the residuals is, so it attains its minimum on that set
    (`IsCompact.exists_isMinOn`).
- label: "Section 7, virtual-experiment iROAS"
  sketch: |
    The incremental spend `S_g (2B)/Σ S` with `B = r Σ S / 4` cancels to `r S_g / 2`. For the
    iROAS, `(-1)^{2g} = 1` turns `(1 + δ s_g)(1 + s_g/4)` into
    `(1 + s_g/4) + δ (1/4 + s_g)`, so numerator and denominator share the factor `r/200`;
    cancelling it gives the displayed formula.
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.ChenAu.Paper`: passes on Lean and PaperLib
  v4.37.0, no `sorry`.
- `scripts/axcheck.sh ChenAu`: 28 of 28 aliases use only `propext`, `Classical.choice`,
  `Quot.sound`; none is flagged vacuous, and no label is about a sequence.
- `tests/test_exact_chen_au_2022.py`: 22 tests pass, in exact rational arithmetic, including a
  literal transcription of Algorithm 1 run against a brute-force root finder.
- `scripts/check-outline-coverage.py`, `check-grades.py`, and `check-sketches.py`, with
  `--require`, and `check-note-outline.py` pass.
- Review (step 9), 2026-12-28: an independent re-derivation from the page images found that (5.4)
  cannot choose a root when `n - 2m ≤ 2`, that the region Algorithm 1 misses is larger than the
  leftmost cell, and that an interval of roots does not need a pair with `X_i = Y_i = 0`, and a
  separate back-translation graded the Lean statements. Their findings are applied above. The
  statements added in response were checked by an independent reader the same day (see "Statement grades").

## Upstream results used

- TauCeti: `orderStatistic`, `orderStatistic_le_iff`, `orderStatistic_lt_iff`,
  `orderStatistic_comp_of_monotone`.
- Causalean: `completeRandomization`, `completeRandomization_incl`, `FiniteDesign.E_sum` and
  related expectation lemmas.
- Mathlib: `iIndepFun_pi`, `Measure.pi_map_pi`, `Tuple.sort`, `intermediate_value_uIcc`,
  `IsCompact.exists_isMinOn`, `Metric.isCompact_of_isClosed_isBounded`.
