# Proof check: Chen and Au, "Robust causal inference for incremental return on ad spend with randomized paired geo experiments" (Annals of Applied Statistics, 2022)

Lean: `ExperimentLib/Papers/ChenAu/` (namespace `ExperimentLib.ChenAu`): `Basic.lean` (Lemma 1,
Proposition 1, the paired design, Proposition 2, Equation (3.3), and the iROAS of Section 7's
virtual experiment), `RankTests.lean` (Proposition 3), `TrimmedMatch.lean` (Section 5,
Lemma 2, Algorithm 1, Theorem 1, and the existence claim of Appendix A.3), `Paper.lean`. No
shared files. Python mirror: `tests/test_exact_chen_au_2022.py`.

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
   leftmost cell of the arrangement, the values of `θ` below the first crossing point `θ_{i₁j₁}`,
   so it misses any root of (5.2) there. Step (iv) outputs `Θ₁[k]` only if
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
3. **Equations (5.4) and (5.5)** (nit, verified in Lean). (5.5) needs `Σ_{i∈I} X_i ≠ 0`, and
   (5.4) need not pick out one value. For `x = (0, 1, 2)`, `y = (0, 1, 4)` and `m = 1`, the
   trimmed sum of the `x_i` is 1, so Theorem 1 applies, yet every `θ ∈ [1, 2]` solves (5.2) with
   `D_{nλ}(θ) = 0`: the arg min in (5.4) is the whole interval, the untrimmed set is the pair
   with `(X_i, Y_i) = (0, 0)`, and (5.5) reads `0/0`. The paper's tie-breaking by random
   perturbation (Appendix A.1) applies to the `x_i`, not to this case.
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
        evidence: "any sorting gives the same trimmed sum"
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

### 1. Algorithm 1 misses roots in the leftmost cell (minor)

Algorithm 1 sweeps `θ` upwards through the crossing points `θ_{i_k j_k}`. The initial set
`I = {i : m < i ≤ n - m}` (in `x` order) is the untrimmed set for `θ` below every crossing
point, since there `ε_i(θ) = y_i - θ x_i` is increasing in `x_i`. A candidate `a/b` is recorded
only after a swap, for the cell to the right of the swap, and step (iv) keeps `Θ₁[k]` only if
`Θ₂[k] ≤ Θ₁[k]`. So no output lies below `θ_{i₁j₁}`, and a root in the leftmost cell
`(-∞, θ_{i₁j₁})` is never reported.

Example (`algorithm1_misses_root`): `x = (1, 2, 3)`, `y = (0, 2, 10)`, `m = 1`. The crossing
points are `θ₁₂ = 2`, `θ₁₃ = 5`, `θ₂₃ = 8`. At `θ = 1` the residuals are `(-1, 0, 7)`, whose
median is 0, so `θ = 1` solves (5.2); Lean proves this and that `1 < θ_{ij}` for all `i < j`.
Run by hand (and in the Python mirror), the algorithm records the candidates 0, `10/3`, and 1 for
the cells `[2, 5]`, `[5, 8]`, and `[8, ∞)`, none of which lies in its cell, and outputs nothing.
The Python mirror finds the root set `{1}` by brute force. Seeding `Θ₁` with the initial `a/b`
and `Θ₂` with `-∞` fixes the algorithm: on 400 random instances with distinct crossing points the
fixed version returns exactly the brute-force roots, and the printed version misses roots on some
of them. The rightmost cell is handled, through the `∞` appended to `Θ₂`.

Severity minor: Algorithm 1 is the paper's recipe for computing the estimator, and the leftmost
cell is a whole half-line, so the miss is not a measure-zero event. The fix is one line. (The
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

### 3. Equations (5.4) and (5.5): the arg min need not be unique, and (5.5) can be `0/0` (nit)

(5.5) follows from (5.2): at a root `θ̂`, `Σ_{i∈I} (Y_i - θ̂ X_i) = 0`, so
`θ̂ = Σ_I Y_i / Σ_I X_i` when `Σ_I X_i ≠ 0` (`eq_5_5`). Without that hypothesis it fails. For
`x = (0, 1, 2)`, `y = (0, 1, 4)` and `m = 1` the median residual is the first one, which is 0,
for every `θ ∈ [1, 2]`; so every such `θ` solves (5.2) with `D_{nλ}(θ) = 0`, and every one
attains the minimum in (5.4). Lean proves this, and that some minimizer differs from
`Σ_I y_i / Σ_I x_i` for every index set `I` (`eq_5_4_not_unique`). The trimmed sum of the `x_i`
is 1, so Theorem 1's hypothesis holds; the example needs only a pair with `X_i = Y_i = 0`.
Severity nit: it needs a pair with `X_i = Y_i = 0` exactly (random integer data in the Python
mirror hit one only occasionally), but the paper's wording ("the one that minimizes") presumes a
unique minimizer.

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
- **Theorem 1** (`thm_1_continuous`, `thm_1_exists_root`). The proof: the trimmed mean is
  `ℓ¹`-Lipschitz (PaperLib), so `θ ↦ ε̄_{nλ}(θ)` is Lipschitz; and
  `|ε̄_{nλ}(θ) + θ T| ≤ C` with `T` the trimmed mean of the `x_i` and
  `C = (n - 2m)⁻¹ Σ|y_i|`, from the same bound and homogeneity, so `ε̄_{nλ}` changes sign between
  `∓(C + 1)/T`; the intermediate value theorem gives a root.
- **Appendix A.3** (`existence_trim_estimate`): when the trimmed sum of the `x_i` is nonzero the
  roots lie in `|θ| ≤ C/|T|`, form a nonempty compact set, and `D_{nλ}` is continuous (each order
  statistic is 1-Lipschitz in the sup norm), so `D_{nλ}` attains its minimum over the roots.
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
| Equation (5.5) | `eq_5_5`, `eq_5_4_not_unique` | corrected | nit |
| Lemma 2 | `lemma_2` | asStated | none |
| Algorithm 1 | `algorithm1_misses_root` | falseCounterexample | minor |
| Theorem 1 | `thm_1_continuous`, `thm_1_exists_root` | asStated | none |
| Appendix A.3, existence | `existence_trim_estimate` | asStated | none |
| Section 7, virtual-experiment iROAS | `sec7_virtual_increment`, `sec7_virtual_iroas` | asStated | none |

## What is not formalized, and why

- **Equations (5.6) and (5.7)**: the t approximation "under mild conditions" is asymptotic and
  cited to Tukey and McLaughlin (1963); the paper gives no conditions. The finite-sample
  randomization alternative it mentions rests on Equation (5.2)'s symmetry, which is proved.
- **Sections 7 and 8, numerical results**: simulation tables and case studies.
- Definitions (1.1) to (1.3), (3.1), (3.2), the statistics of Section 4, (4.1), (5.1), (5.3),
  (5.4), and Section 6 enter as Lean definitions where results use them.
- Algorithm 1 itself is not coded in Lean; the Lean result is the root below every crossing
  point, and the argument that the printed algorithm cannot output it is in Finding 1 and is run
  in the Python mirror.

## Upstream search

Log: `~/data/experiment-lib/logs/upstream-search/2026-12-15-chen-au-2022.txt` (terms
`trimmed mean`, `trimm(ed|ing)`, `winsori[sz]ed`, `Hodges.?Lehmann`, `estimating equations?`,
`order statistics?`, `signed.?rank`, `Wilcoxon`, `sign test`, `matched.?pairs?`,
`paired (design|randomi[sz])`, `Rosenbaum`, `effect ratio`, `Tuple.sort`,
`sum of (the )?(k|top) largest`, `symmetric about`, `Yuen`, `Tukey`).

- **Trimmed mean** (5.1): present, used. `ProbabilityTheory.trimmedMean` in
  `PaperLib/Statistics/Robust/TrimmedMean.lean`, with `trimmedMean_neg`,
  `trimmedMean_const_mul`, `abs_trimmedMean_sub_le_sum_abs` (the `ℓ¹` Lipschitz bound),
  `trimmedMean_eq_sum_symm_of_monotone_comp`, and `trimmedMean_zero_trim`. Its definition matches
  (5.1) exactly, with 0-based ranks `m ≤ k < n - m`.
- **Order statistics**: present, used. `TauCeti.orderStatistic` (`TauCeti/Data/Fin/Tuple/
  OrderStatistic.lean`, built on Mathlib's `Tuple.sort`). PaperLib's monotonicity lemma for it is
  private, so `TrimmedMatch.lean` reproves the three-line version.
- **Continuity and the root** (Theorem 1): partial. PaperLib has
  `continuous_trimmedMean_euclidean` (continuity in the sample), not in a parameter `θ`; the
  composition is a few lines from the Lipschitz bound. The root comes from Mathlib's
  `intermediate_value_uIcc`; nothing upstream treats the trimmed-mean estimating equation.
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
- **Effect ratio, matched-pairs designs, winsorized variance**: absent (`effect ratio` and
  `winsori[sz]ed` have no relevant hits; `matched.?pairs?` hits are group theory). The paired
  design here is the product of coins; `rankGroupTreated` in
  `Statistics/GeoExperiments/Basic.lean` (rank groups of size `M`, here `M = 2`) is the same
  design in counting form and was not needed.

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.ChenAu.Paper`: passes, no `sorry`.
- `scripts/axcheck.sh ChenAu`: every alias uses only `propext`, `Classical.choice`,
  `Quot.sound`.
- `tests/test_exact_chen_au_2022.py`: 17 tests pass, in exact rational arithmetic, including a
  literal transcription of Algorithm 1 run against a brute-force root finder.
- `scripts/check-outline-coverage.py --require` and `check-note-outline` pass.

## Upstream results used

- PaperLib: `ProbabilityTheory.trimmedMean` and the lemmas listed above; `TauCeti.orderStatistic`.
- Causalean: `completeRandomization`, `completeRandomization_incl`, `FiniteDesign.E_sum` and
  related expectation lemmas.
- Mathlib: `iIndepFun_pi`, `Measure.pi_map_pi`, `Tuple.sort`, `intermediate_value_uIcc`,
  `IsCompact.exists_isMinOn`, `Metric.isCompact_of_isClosed_isBounded`.
