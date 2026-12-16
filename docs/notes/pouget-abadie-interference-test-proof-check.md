# Proof check: Pouget-Abadie, Saveski, Saint-Jacques, Duan, Xu, Ghosh, and Airoldi, "Testing for arbitrary interference on experimentation platforms" (arXiv:1704.01190v4)

Source: arXiv v4 (29 January 2019), LaTeX source in
`~/data/experiment-lib/papers/1704.01190/src/paper.tex` (e-print `src.tar` and the arXiv API
record `meta.xml` beside it). Licence: arXiv non-exclusive distribution 1.0. The KDD 2017
version of this work is Saveski, Pouget-Abadie, Saint-Jacques, Duan, Ghosh, Xu, and Airoldi,
"Detecting network effects: randomizing over randomized experiments"; this note checks only
the arXiv version, whose author order is taken from the arXiv record.

Read from: LaTeX source (arXiv 1704.01190v4, `paper.tex`)

Lean: `ExperimentLib/Papers/PougetAbadieEtAl/` (namespace `ExperimentLib.PougetAbadieEtAl`),
with the general finite-population sampling facts in
`ExperimentLib/Statistics/DesignBased/SubsetAverage.lean`,
`ExperimentLib/Statistics/DesignBased/ClusterSample.lean`, and
`ExperimentLib/Statistics/DesignBased/LinearOutcomes.lean`. Lemma 3 is a corollary of
`ExperimentLib.E_tauHat_balanced` (`ExperimentLib/Results/LinearInterference.lean`). Python mirror:
`tests/test_exact_pouget_abadie_interference_test.py`.

Numbering. `paper.tex` numbers lemmas, theorems, and corollaries with separate counters:
Lemmas 1 to 3 in Section 2, Lemma 4 (`lem:negative_moment`) inside the appendix proof of
Theorem 5; Theorems 1 to 5 (`thm:theor_var`, `thm:var_ub`, `thm:fisher_null_var`, `thm:dirg`,
`thm:br_vs_cr`); Corollary 1 (`cor:reject_null`). Equation (1) is the linear interference
model, (2) the variance estimator, (3) the stratified estimator, (4) the model again, (5) Eve's
law.

## Summary

The paper proposes a two-level design to test for interference: clusters of a graph are split at
random between a completely randomized (cr) arm and a cluster-randomized (cbr) arm, each arm
estimates the total effect, and the difference `Δ` of the two estimates is compared with an
estimate of its standard error. The design-level facts it states for each arm separately are
right: Lemmas 1 and 2 (Neyman's variance for complete and cluster randomization) and Lemma 3
(the expectations of the two estimators under the linear interference model, which also holds
without equal cluster sizes). Under no interference `Δ` has mean zero (Theorem 1, first display),
and the Chebyshev test of Corollary 1 has level `α` whenever the variance bound holds surely and
is positive. Lemma 4 and Theorem 5 (Bernoulli against complete randomization) are true, but the
printed proof of Lemma 4 has a wrong step. The variance results for the two-level design are
wrong.

Findings, most severe first:

1. **Theorem 2 is false: the variance estimator is not conservative (major).** Under no
   interference the exact gap is
   `E(σ̂²) - var(Δ) = E_W(S_{cr,tc})/n_cr - M S⁺_tc/(N n_cr)`.
   The proof says the coefficient of `S⁺_tc` collected from the two arms,
   `-m_cbr/n_cbr² + M/(n_cr n_cbr)`, is negative; it equals `M/n_cbr · (1/n_cr - 1/N)`, which is
   positive. When the effect is constant within clusters and varies across them, the gap is
   negative for every cluster size `k ≥ 2`. Smallest instance checked: 6 clusters of 2 units,
   `m_cr = 2`, `n_cr,t = 2`, `m_cbr,t = 2`, effect 1 on three clusters and 0 on the others:
   `E(σ̂²) = 1/4 < var(Δ) = 7/20`. The test of Corollary 1 built on `σ̂²` is then
   anti-conservative exactly when effects are heterogeneous across clusters. The equality claim
   for a constant effect is true. The gap's `S⁺_tc` term has the same order as the cbr arm's own
   variance, so it is not negligible. A repair: adding `2M/(N n_cr) (Ŝ⁺_{cbr,t} + Ŝ⁺_{cbr,c})`
   to `σ̂²` gives an estimator that is conservative in expectation. Verified in Lean
   (`thm2_counterexample`, `expect_sigmaHat_sub_var`, `expect_sigmaHatRepaired_ge_var`,
   `expect_sigmaHat_eq_var_of_constant`) and by enumeration in the mirror test.
2. **Theorem 3 is false: the variance under Fisher's null has the wrong coefficients (major).**
   The exact variance is
   `var(Δ) = n_cr/(n_cr,t n_cr,c) · {n_cr(N-1)/((n_cr-1)N) S - m_cbr/(N(n_cr-1)) S⁺}
   + (1/k²) m_cbr/(m_cbr,t m_cbr,c) S⁺`
   with `k = N/M`. The printed formula has `M/(M-1)` for `(N-1)/N`, moves the cr arm's
   `S⁺` term into the cbr term, and drops the `1/k²`. With 4 clusters of 2 units, `m_cr = 2`,
   `n_cr,t = 2`, `m_cbr,t = 1`, outcome 1 on two clusters and 0 on the others, the variance is
   `8/9` and the printed value `62/21`. The printed formula is wrong even with singleton
   clusters. Verified in Lean (`var_delta_fisher`, `thm3_counterexample`) and in the mirror test.
3. **Theorem 1's remainder has the wrong order (moderate).** Its exact form is
   `var(Δ) = σ²_cr + σ²_cbr + M/(n_cr n_cbr) S⁺_tc + R` with
   `R = n_cbr/((n_cr-1)N) σ²_cr - m_cbr/(N(n_cr-1)) (S⁺_t/n_cr,t + S⁺_c/n_cr,c - S⁺_tc/n_cr)`.
   The paper says `R = O(M²/(n_cr N²) σ²_cr)`, which is `k²` times smaller than the first term
   of `R` alone. Two steps of the proof fail: `E_W(S_{cr,t})` has `(N-1)/N` where the proof has
   `(M-1)/M` (with 2 clusters of 2, outcomes 0, 0, 1, 1, the expected arm variance is 0 and the
   printed formula gives `-1/6`), and Cauchy–Schwarz gives `S⁺ ≤ k(N-1)/(M-1) S`, about
   `k² S`, not the printed `S⁺ = O(M N⁻¹ S)`. In the family with 4 clusters of `k` units,
   `m_cr = 2`, `n_cr,t = k`, `m_cbr,t = 1`, and outcome 1 on two clusters,
   `R = -4(k-1)/(3(2k-1)(4k-1))` while `M²/(n_cr N²) σ²_cr = 1/(k³(4k-1))`, so no constant
   bounds the ratio. The mean-zero claim is true. Verified in Lean (`var_delta_eq`,
   `thm1_remainder_unbounded`) and in the mirror test.
4. **Theorem 4 has the wrong sign (moderate).** Under the linear model the exact expectation is
   `E(Δ) = -γ/(n_cr-1) {ρ_C + (1-ρ_C)(m_cr-1)/(M-1)} - γ(Mρ_C-1)/(M-1)`,
   so `|E(Δ) + γρ_C| ≤ |γ| {1/(n_cr-1) + 1/(M-1)}`: `E(Δ) ≈ -γρ_C`, not `+γρ_C`. The proof
   computes `E(τ̂_cbr,γ) = γρ_C` and `E(τ̂_cr,γ) ≈ 0` and then reports the difference
   `τ̂_cr - τ̂_cbr` with the wrong sign. The paper's own Lemma 3 gives the same sign as ours. A
   two-sided test is unaffected, but a reader who uses the theorem to read the sign of `Δ'`
   in Table 1 (`-16.4`) would infer negative interference where the model says `γ > 0`.
   Verified in Lean (`expect_deltaLin`, `abs_expect_deltaLin_add_le`,
   `abs_expect_deltaLin_sub_ge`) and in the mirror test.
5. **Lemma 4's proof bounds the second term wrongly (minor).** The proof bounds
   `|E{1/(1+X)}/(1-α) - 1/(np)|` by `pⁿ/((1-α)n)`; the term is of order `1/(pn²)` (with
   `n = 10`, `p = 1/2` it is `0.018` against the claimed `0.000098`). The lemma is still true:
   a correct accounting gives `(3 + 1/n)/(1 - 1/n²) ≤ 14/3` in units of `(np)⁻²`, and on a grid
   of `n ≤ 120` the largest ratio is about `1.22`. The proof's aside `E(η_t) = n_t` is false for
   the truncated binomial but is not used. Checked by hand and in the mirror test; not in Lean.
6. **Typos (nit).** The conditional variance of `τ̂_cbr` in the proof of Theorem 1 has
   `m_cbr/n_cbr` where `(m_cbr/n_cbr)²` is meant (the next display squares it); the proof of
   Lemma 3 writes `E_{Z∼cr}` for the cluster design; the proof of Corollary 1 writes
   `(τ̂_br - τ̂_cbr) σ̂^{-2}` for `(τ̂_cr - τ̂_cbr)/σ̂`; Theorem 1's statement calls
   `S⁺_tc` "recalled" though only Lemma 2 defines it, for the whole population.

## Paper outline

Written before any Lean. Statements are verbatim from `paper.tex`; `[...]` marks omitted prose.

```yaml
estimand: |
  The total treatment effect \tau = N^{-1} \sum_i \{ Y_i(Z = 1) - Y_i(Z = 0) \}; the test
  statistic is \Delta = \hat\tau_{cr} - \hat\tau_{cbr}, whose null mean is 0.
settings:
  single-design:
    random: "the assignment vector Z only"
    fixed: "potential outcomes Y_i(1), Y_i(0) (under SUTVA) and the clustering"
    law: "complete randomization of n_t of N units, or complete randomization of m_t of M clusters with each unit following its cluster"
    results: ["Lemma 1", "Lemma 2"]
  linear-model:
    random: "the assignment Z, and the noise \\epsilon_i"
    fixed: "the graph (neighbourhoods N_i), the clustering, and \\alpha, \\beta, \\gamma"
    law: "Y_i(Z) = \\alpha + \\beta Z_i + \\gamma \\rho_i + \\epsilon_i with \\rho_i the treated share of N_i, \\epsilon_i of mean zero independent of the design; Z from either design of the single-design setting, or from the hierarchical design"
    results: ["Lemma 3", "Theorem 4"]
  hierarchical:
    random: "the cluster-to-arm assignment \\omega (W at unit level), then Z_cr and Z_cbr independently given W"
    fixed: "potential outcomes under SUTVA, the balanced clustering (M clusters of N/M units)"
    law: "\\omega uniform over m_cr-subsets of the M clusters; given \\omega, n_cr,t of the n_cr cr-arm units treated completely at random, and m_cbr,t of the m_cbr cbr-arm clusters treated completely at random"
    results: ["Theorem 1", "Corollary 1", "Theorem 2", "Theorem 3"]
  bernoulli:
    random: "the assignment Z"
    fixed: "potential outcomes under SUTVA"
    law: "each unit treated independently with probability p = n_t/N, redrawn when all units land in one arm"
    results: ["Theorem 5", "Lemma 4"]
results:
  - label: "Lemma 1"
    kind: result
    source: "cited: widely known (Neyman 1923; Imbens and Rubin 2015, Theorem 6.2)"
    statement: |
      When the stable unit treatment value assumption holds, the expectation and
        variance of the difference-in-means estimator $\hat \tau_{cr}$ under a
        completely randomized design are
        \begin{align*}
          \E_{\Z} \left(\hat \tau_{cr}\right) & = \tau \\
          \sigma_{cr}^2 \defeq \var_{\Z} \left( \hat \tau_{cr} \right) &  =
          \frac{S_t}{n_t} + \frac{S_c}{n_c} - \frac{S_{tc}}{N}.
        \end{align*}
    inherits: []
    depends_on: []
    readings:
      - choice: "variance divisor of S_t, S_c, S_{tc}"
        reading: "\\sigma^2(u) = (N-1)^{-1} \\sum_i (u_i - \\bar u)^2"
        evidence: "defined just before the lemma"
      - choice: "nondegenerate arms"
        reading: "1 \\le n_t \\le N - 1"
        evidence: "the estimator divides by n_t and n_c"
  - label: "Lemma 2"
    kind: result
    source: "cited: widely known (Neyman variance applied to cluster totals)"
    statement: |
      When the stable unit treatment value assumption holds, the expectation and
        variance of the Horvitz--Thompson estimator $\hat \tau_{cbr}$ under a
        cluster-based randomized design are
        \begin{align*}
          \E_{\Z} \left(\hat \tau_{cbr}\right) & = \tau, \\
          \sigma_{cbr}^2 \defeq
          \var_{\Z} \left( \hat \tau_{cbr} \right) & = \frac{M^2}{N^2} \left(
          \frac{S^+_t}{m_t} + \frac{S^+_c}{m_c} - \frac{S^+_{tc}}{M} \right).
        \end{align*}
    inherits: []
    depends_on: ["Lemma 1"]
    readings:
      - choice: "the estimator"
        reading: "\\hat\\tau_{cbr} = (M/N)(\\overline{Y^+_t} - \\overline{Y^+_c}) with Y^+_j the sum of the outcomes in cluster j"
        evidence: "defined just before the lemma; the text after it says equal cluster sizes are not needed"
  - label: "Lemma 3"
    kind: result
    source: own
    statement: |
      Under the model of interference in (\ref{eq:dirg}), the expectations of $\hat
        \tau_{cr}$ and $\hat \tau_{cbr}$ under their respective randomized designs
        are
      \begin{equation*}
        \E_{\Z, \epsilon} ( \hat \tau_{cr} ) = \beta - \gamma (N - 1)^{-1}, \quad
        \E_{\Z, \epsilon} ( \hat \tau_{cbr} ) = \beta + \gamma (\rho_C
        M - 1)(M-1)^{-1}.
      \end{equation*}
        where $\rho_C \defeq \frac{1}{N} \sum_{i=1}^N \frac{|\N_i \cap C(i)|}{|\N_i|}$
        is the average number of each unit's neighbors also present in its cluster,
        with $\calC(i)$ being the units belonging to unit $i$'s cluster.
    inherits: []
    depends_on: []
    readings:
      - choice: "neighbourhoods"
        reading: "N_i is nonempty and does not contain i"
        evidence: "\\rho_i divides by |N_i|; the value -\\gamma/(N-1) needs i not in N_i"
      - choice: "the noise"
        reading: "the \\epsilon_i are any values fixed with respect to the design (the result then holds conditionally on \\epsilon, so for any noise independent of Z)"
        evidence: "the design is randomized independently of \\epsilon; the proof's \\epsilon_i term vanishes for every fixed \\epsilon"
  - label: "Theorem 1"
    kind: result
    source: own
    statement: |
      If the stable unit treatment value assumption holds, and every cluster is the
        same size, then the expectation and variance of the difference-in-differences
        estimator are
       \begin{align*}
         \E_{\W,\Z}(\Delta) & = 0, \\ \var_{\W, \Z}(\Delta) & =  \sigma^2_{cr}  +
         \sigma^2_{cbr} + \frac{M}{n_{cr} n_{cbr}} S_{tc}^+ + O\left(\frac{M^2}{n_{cr}
         N^2}\sigma^2_{cr}\right).
       \end{align*}
    inherits: []
    depends_on: ["Lemma 1", "Lemma 2"]
    readings:
      - choice: "what \\sigma^2_{cr} and \\sigma^2_{cbr} mean in the two-level design"
        reading: "Lemma 1 and Lemma 2's formulas with the arm sizes: \\sigma^2_{cr} = S_t/n_{cr,t} + S_c/n_{cr,c} - S_{tc}/n_{cr} and \\sigma^2_{cbr} = (m_{cbr}/n_{cbr})^2 (S^+_t/m_{cbr,t} + S^+_c/m_{cbr,c} - S^+_{tc}/m_{cbr}), with whole-population S's"
        evidence: "the proof's conditional variances use the arm sizes; with the whole-population sizes the leading terms would be off by constant factors and the claim false a fortiori"
      - choice: "the O(.) term"
        reading: "there is a constant C, not depending on the population or the cluster size k = N/M, with |remainder| \\le C M^2/(n_{cr} N^2) \\sigma^2_{cr}"
        evidence: "the bound is written with explicit dependence on M, N, n_cr; the proof derives it from S^+ = O(M N^{-1} S)"
  - label: "Corollary 1"
    kind: result
    source: own
    statement: |
      Let the null hypothesis be that the stable unit treatment value assumption
        holds and let $\hat \sigma^2 \in \mathbbm{R}_+$ be any computable quantity
        from the experimental data which upper-bounds the true variance: $\hat
        \sigma^2 \geq \var_{\W, \Z}(\Delta)$.  Suppose that we reject the null if and
        only if $|\Delta| \geq \alpha^{-1/2} \sqrt{\hat \sigma^2}$, then if the null
        hypothesis holds, we reject the null (incorrectly) with probability no greater
        than $\alpha$.
    inherits: []
    depends_on: ["Theorem 1"]
    readings:
      - choice: "in what sense \\hat\\sigma^2 upper-bounds the variance"
        reading: "surely: \\hat\\sigma^2(W, Z) \\ge var(\\Delta) for every assignment"
        evidence: "the statement says so; Section 3.2 adds that the paper's estimator meets it only in expectation"
      - choice: "\\hat\\sigma^2 = 0"
        reading: "\\hat\\sigma^2 > 0 surely"
        evidence: "with \\hat\\sigma^2 = 0 the rejection region |\\Delta| \\ge 0 is everything; a degenerate case every reader excludes"
  - label: "Theorem 2"
    kind: result
    source: own
    statement: |
      Let $\hat \sigma^2$ be the variance estimator defined by
      \begin{equation}\label{eq:var_ub}
        \hat \sigma^2 \defeq \frac{\hat S_{cr,t}}{n_{cr,t}} + \frac{\hat
        S_{cr,c}}{n_{cr,c}}+ \frac{m_{cbr}^2}{n_{cbr}^2} \left(\frac{\hat
        S_{cbr,t}^+}{m_{cbr,t}} + \frac{\hat S_{cbr,c}^+}{m_{cbr,c}} \right).
      \end{equation}
        If the null hypothesis holds, then $\hat \sigma^2$ upper-bounds the
        theoretical variance of the difference-in-differences estimator $\Delta$ in
        expectation: $\E_{\W,\Z} \left(\hat \sigma^2 \right) \geq \var_{\W,
        \Z}(\Delta)$. Furthermore, in the case of a constant treatment effect, there
        exists $\tau \in \mathbbm{R}$ such that for all $i$, $Y_i(1) = Y_i(0) + \tau$,
        the inequality becomes tight: $\E_{\W,\Z} \left( \hat \sigma^2  \right) =
        \var_{\W, \Z}(\Delta)$.
    inherits: []
    depends_on: ["Theorem 1"]
    readings:
      - choice: "the sample variances"
        reading: "\\hat S_{cr,t} = \\sigma^2(Y_i : W_i = 1, Z_i = 1) etc., each with divisor (size - 1); so n_{cr,t}, n_{cr,c}, m_{cbr,t}, m_{cbr,c} \\ge 2"
        evidence: "defined in Section 3.2 before the theorem"
  - label: "Theorem 3"
    kind: result
    source: own
    statement: |
      Under the null hypothesis of no treatment effect, if all clusters are the same size,
      \begin{equation*}
        \var_{\W,\Z}(\Delta) = \frac{n_{cr}}{n_{cr} -1} \frac{M}{M-1}
        \frac{n_{cr}}{n_{cr,t} n_{cr,c}} S + \left\{1 - \frac{m_{cbr}}{N(n_{cr} -
        1)}\right\} \frac{m_{cbr}}{m_{cbr,t} m_{cbr,c}} S^+.
      \end{equation*}
    inherits: []
    depends_on: ["Theorem 1"]
    readings:
      - choice: "S and S^+"
        reading: "S = \\sigma^2(Y) over all N units and S^+ = \\sigma^2(Y^+) over the M cluster totals, with Y_i(1) = Y_i(0) = Y_i"
        evidence: "defined just before the theorem"
  - label: "Theorem 4"
    kind: result
    source: own
    statement: |
      If all clusters are the same size, then under the linear model of
        interference defined in (\ref{eq:dirg}), the expectation  of the $\Delta$
        estimator under the suggested hierarchical design is
        $E_{\W, \Z} ( \Delta ) \approx \gamma \rho_C$
        under the assumption that $n_{cr} >> 1$, $m_{cbr}>>1$, and $m_{cr} >> 1$.
    inherits: []
    depends_on: ["Lemma 3"]
    readings:
      - choice: "the meaning of \\approx"
        reading: "E(\\Delta) - \\gamma\\rho_C tends to 0 as n_cr, m_cbr, m_cr grow, uniformly in the graph"
        evidence: "the proof drops terms of order 1/n_cr and 1/m_cbr"
      - choice: "neighbourhoods and noise"
        reading: "as in Lemma 3"
        evidence: "the proof reuses Lemma 3's model"
  - label: "Theorem 5"
    kind: result
    source: own
    statement: |
      Let $CR$ be the completely randomized assignment, assigning exactly $n_t$
        units to treatment and $n_c \defeq N - n_t$ to control. Let $BR$ be the
        corresponding re-randomized Bernoulli assignment, assigning units to treatment
        with probability $p \defeq n_t/N$ and to control with probability $1 - p =
        n_c/N$. For all $N \geq 2$ such that $p^N + (1-p)^N \leq N^{-2}$, the
        following upper-bound holds
      \begin{equation*}
        \left|\var_{\Z \sim BR}(\hat \tau) - \var_{\Z \sim CR}(\hat \tau) \right| \leq
        5 \left[\frac{\sigma^2\{\Y(1)\}}{n_t^2} + \frac{\sigma^2\{\Y(0)\}}{n_c^2} \right].
      \end{equation*}
    inherits: []
    depends_on: ["Lemma 1", "Lemma 4"]
    readings:
      - choice: "re-randomized Bernoulli"
        reading: "Bernoulli(p) assignments conditioned on 1 \\le \\sum Z_i \\le N - 1"
        evidence: "the proof: 'rejects any assignment where all units are in treatment or in control'"
  - label: "Lemma 4"
    kind: result
    source: own
    statement: |
      If $p^N + (1-p)^N \leq N^{-2} \leq 1/4$, then $\left|
        \E_{\eta_t} \left(\eta_t^{-1}\right) -  n_t^{-1} \right| \leq 5 n_t^{-2}$.
    inherits: []
    depends_on: []
    readings:
      - choice: "\\eta_t"
        reading: "a Binomial(N, p) variable conditioned on 1 \\le \\eta_t \\le N - 1, with n_t = Np"
        evidence: "the proof of the lemma"
symbols:
  - name: "\\sigma^2(u)"
    meaning: "the variance with divisor (length - 1), for unit-level vectors and cluster-total vectors alike"
  - name: "S^+_t, S^+_c, S^+_{tc}"
    meaning: "\\sigma^2 of the M cluster totals Y^+_j(1), Y^+_j(0), and their difference (Lemma 2)"
  - name: "k"
    meaning: "the common cluster size N/M (this note's notation; the paper writes N/M)"
  - name: "\\rho_i"
    meaning: "in Equation (1) the treated share of N_i; in the appendix proof of Theorem 4's variance the same letter is reused for |N_i \\cap C(i)|/|N_i|"
```

## Findings

### 1. Theorem 2: `σ̂²` is not conservative (major)

Write `k = N/M`, `a = n_cr(N-1)/((n_cr-1)N)`, `b = m_cbr/(N(n_cr-1))`, and let `S_{cr,x}` be the
sample variance over the cr arm of the potential outcome `x` (as in the paper's proof). Under
SUTVA, conditioning on `W` and using Neyman's formula within each arm (Lemma 1 on the cr arm's
units, Lemma 2's computation on the cbr arm's clusters) and the law of total variance:

    var(Δ) = E_W(S_{cr,t})/n_cr,t + E_W(S_{cr,c})/n_cr,c - E_W(S_{cr,tc})/n_cr
             + (1/k²)(S⁺_t/m_cbr,t + S⁺_c/m_cbr,c - S⁺_tc/m_cbr) + M/(n_cr n_cbr) S⁺_tc,

where the cbr arm's sample variances of cluster totals average to the population ones because the
cbr arm is a simple random sample of clusters. The estimator's sample variances are unbiased for
the arm-level variances given `W`, so

    E(σ̂²) = E_W(S_{cr,t})/n_cr,t + E_W(S_{cr,c})/n_cr,c + (1/k²)(S⁺_t/m_cbr,t + S⁺_c/m_cbr,c),
    E(σ̂²) - var(Δ) = E_W(S_{cr,tc})/n_cr - M S⁺_tc/(N n_cr).

The two arms contribute `-(1/k²)S⁺_tc/m_cbr + M S⁺_tc/(n_cr n_cbr)
= (M/n_cbr)(1/n_cr - 1/N) S⁺_tc ≥ 0` to the variance, and the estimator has nothing to cover it.
The paper's proof asserts this coefficient is negative. With `E_W(S_{cr,tc}) = a S_tc - b S⁺_tc`
(finding 3), and the effect constant on each cluster, `τ_i = t_{C(i)}`, we get
`S_tc = k(M-1)/(N-1) σ²(t)`, `S⁺_tc = k² σ²(t)`, and

    E(σ̂²) - var(Δ) = (k σ²(t)/n_cr) · n_cr(M - N)/((n_cr - 1)N) < 0  whenever k ≥ 2, σ²(t) > 0.

With `k = 1` the gap is identically zero (the design is then a four-group complete randomization,
for which Neyman's bound is exact because the contrast of potential outcomes is zero). Exact
instance: `M = 6`, `k = 2`, `m_cr = 2`, `n_cr,t = 2`, `m_cbr,t = 2`, `Y(0) = 0`, `Y(1) = 1` on
clusters 3 to 5: `E(Δ) = 0`, `var(Δ) = 7/20`, `E(σ̂²) = 1/4`. The second claim (equality for a
constant effect) is true: then `S_tc = S⁺_tc = 0`.

Size of the gap: `M S⁺_tc/(N n_cr)` against the cbr arm's own term `S⁺/(k² m_cbr)` has ratio of
order `m_cbr/m_cr`, so with equal arms the omitted term is as large as the cbr arm's variance
whenever the cluster-level effects vary about as much as the cluster-level outcomes.

Repair: `S⁺_tc ≤ 2(S⁺_t + S⁺_c)`, and the cbr arm's sample variances `Ŝ⁺_{cbr,t}`, `Ŝ⁺_{cbr,c}`
are unbiased for `S⁺_t`, `S⁺_c`, so `σ̃² = σ̂² + 2M/(N n_cr)(Ŝ⁺_{cbr,t} + Ŝ⁺_{cbr,c})`
satisfies `E(σ̃²) ≥ var(Δ)`.

Severity major: the main inferential claim of Section 3.2 is false, and the LinkedIn analysis
(Table 1) uses this estimator. The paper's Figure 1(a) simulation reports the ratio near 1,
consistent with outcomes whose cluster-level effects do not vary. Verdict `corrected`.

### 2. Theorem 3: wrong variance under Fisher's null (major)

Setting `Y(1) = Y(0) = Y` in the exact formula of finding 1 (`S_t = S_c = S`,
`S_tc = S⁺_tc = 0`):

    var(Δ) = n_cr/(n_cr,t n_cr,c) · (a S - b S⁺) + (1/k²) m_cbr/(m_cbr,t m_cbr,c) S⁺.

The printed formula differs in three places: the factor `M/(M-1)` (for the correct
`(N-1)/N`, and not even the `(M-1)/M` of the paper's own proof), the cr arm's `-b S⁺` term
moved into the cbr term as `{1 - b} m_cbr/(m_cbr,t m_cbr,c) S⁺` without its factor
`n_cr/(n_cr,t n_cr,c)`, and the cbr term's missing `1/k²`. Instance `M = 4`, `k = 2`,
`m_cr = 2`, `n_cr,t = 2`, `m_cbr,t = 1`, `Y = 1` on clusters 2 and 3, 0 elsewhere: `S = 2/7`,
`S⁺ = 4/3`, exact variance `8/9`, printed `62/21`. With singleton clusters (`k = 1`) the exact
formula reduces to `n_cr S/(n_cr,t n_cr,c) + m_cbr S/(m_cbr,t m_cbr,c)` and the printed one does
not. Severity major: it is the formula a reader would compute for a Fisher-null test. Verdict
`corrected`.

### 3. Theorem 1: the remainder is not `O(M²σ²_cr/(n_cr N²))` (moderate)

The mean-zero claim is right. For the variance, the paper's
`E_W(S_{cr,t}) = (n_cr/(n_cr-1))((M-1)/M) S_t - m_cbr/(N(n_cr-1)) S⁺_t` is wrong; the
correct factor is `(N-1)/N`. Derivation: `E_W Σ_{i∈cr} Y_i² = (n_cr/N) Σ_i Y_i²` and
`var_W(Ȳ_cr) = m_cr m_cbr S⁺/(M n_cr²)` (cluster totals sampled without replacement), so
`(n_cr - 1) E_W(S_{cr,t}) = (n_cr/N)(N-1)S_t - m_cbr S⁺_t/N`. Witness: two clusters of two
units with outcomes 0, 0, 1, 1; the cr arm is one cluster, its sample variance is always 0, and
the printed formula gives `-1/6`. Next, the proof's "Cauchy–Schwarz, `S⁺_t = O(M N⁻¹ S_t)`"
is inverted: Cauchy–Schwarz gives `(M-1)S⁺ ≤ k(N-1)S`, and homogeneous clusters attain order
`k²S`. The exact remainder (with the arm-level reading of `σ²_cr` and `σ²_cbr` recorded in the
outline) is

    R = n_cbr/((n_cr-1)N) σ²_cr - m_cbr/(N(n_cr-1)) (S⁺_t/n_cr,t + S⁺_c/n_cr,c - S⁺_tc/n_cr),

whose first term alone is of order `σ²_cr/n_cr`, `k²` times the claimed order. In the family
`M = 4`, `m_cr = m_cbr = 2`, `n_cr,t = k`, `m_cbr,t = 1`, `Y(1) = Y(0) = 1` on clusters 2 and
3 and 0 elsewhere, `σ²_cr = 2/(4k-1)`, `R = -4(k-1)/(3(2k-1)(4k-1))`, and
`M²σ²_cr/(n_cr N²) = 1/(k³(4k-1))`, so `|R|` divided by the claimed order is
`4(k-1)k³/(3(2k-1))`, unbounded in `k`. In this family `R` is `-(k-1)/(3(2k-1))` times
`σ²_cr`, so it is a fixed fraction of `σ²_cr`, not a lower-order correction. For fixed `k` and
growing `M` both are `O(σ²_cr/n_cr)`, so the claim's error is in its dependence on cluster size.
Severity moderate: a rate and two proof steps are wrong; the mean-zero conclusion and the
decomposition survive. Verdict `corrected` (exact identity proved, the `O` claim refuted).

### 4. Theorem 4: `E(Δ) ≈ -γρ_C`, not `+γρ_C` (moderate)

Under the linear model with fixed noise, given `W`: within the cr arm, a neighbour `j ≠ i` in the
same arm contributes `-1/(n_cr(n_cr-1))` to `E(τ̂_cr | W) - β` per unit of `γ w_i`
(`w_i = 1/|N_i|`) and a neighbour in the cbr arm contributes 0 (independent assignment); within
the cbr arm, a neighbour in the same cluster contributes `1/m_cbr`, one in another cbr cluster
`-1/(m_cbr(m_cbr-1))`, one in the cr arm 0. Averaging over `W` with cluster inclusion
probabilities `m/M` and `m(m-1)/(M(M-1))`:

    E(τ̂_cr) = β - γ/(n_cr-1) {ρ_C + (1-ρ_C)(m_cr-1)/(M-1)},
    E(τ̂_cbr) = β + γ(Mρ_C - 1)/(M-1),

the same cbr value as Lemma 3. Hence `E(Δ) + γρ_C = -γc/(n_cr-1) + γ(1-ρ_C)/(M-1)` with
`c ∈ [0, 1]`, and `|E(Δ) + γρ_C| ≤ |γ|(1/(n_cr-1) + 1/(M-1))`. The printed `E(Δ) ≈ γρ_C` is
off by `2γρ_C` in the limit. The proof's last line takes `E(τ̂_cr,γ) ≈ 0` and
`E(τ̂_cbr,γ) = γρ_C` and writes their difference `τ̂_cr - τ̂_cbr` as `+ρ_C γ`. Severity
moderate: the power of the two-sided test depends only on `|E(Δ)|`, but the sign is what a reader
would use to read the direction of interference from `Δ'` in Table 1. Verdict `corrected`.

### 5. Lemma 4: a wrong step in a true lemma (minor)

With `D = (1-α)(E(1/η) - 1/(np))` and `T = Σ_{k=1}^{n-1} p_k/(k(k+1)) ≤ 3/(p²(n+1)(n+2))`,
Chao and Strawderman's identity `E{1/(1+X)} = (1-q^{n+1})/((n+1)p)` gives

    D = T - 1/(n(n+1)p) - q^{n+1}/((n+1)p) - qⁿ - pⁿ/(n+1) + α/(np),

so `-(2 + 2/(n+1)) u ≤ D ≤ (3 + 1/n) u` with `u = (np)⁻²` once `α ≤ n⁻²`, and
`|E(1/η) - 1/(np)| ≤ (3 + 1/n)/(1 - n⁻²) · u ≤ 14/3 · u`. The paper's bound of the second term
by `pⁿ/((1-α)n)` is false (it drops the `-1/(n(n+1)p)` term), and the final constant 5 does not
follow from its own displayed terms either. Chao and Strawderman (1972) state the identity as
the paper quotes it. Severity minor (a proof step; the lemma and Theorem 5 hold). Verdict
`notFormalized` in Lean; checked by hand and on a grid in the mirror test.

### 6. Typos (nit)

Listed in the summary. None changes a result.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Lemmas 1, 2 | `1 ≤ n_t ≤ N - 1`, `1 ≤ m_t ≤ M - 1` | the estimators divide by arm sizes | implied by the setting |
| Lemma 3, Theorem 4 | `i ∉ N_i`, `N_i ≠ ∅` | `ρ_i` divides by `|N_i|`; `-γ/(N-1)` needs no self-loops | implied (the paper's graph has no self-loops) |
| Lemma 3, Theorem 4 | interference weights `G` with `G_ii = 0`, `G ≥ 0`, rows summing to 1, in place of `1{j ∈ N_i}/|N_i|` | the Lean states the model as `Y_i(Z) = a0_i + β Z_i + γ Σ_j G_ij Z_j`; `nbWeight_spec` shows the paper's weights qualify and `rhoC_nbWeight` that `ρ_C` is the paper's | more general than the paper |
| Lemma 3, Theorem 4 | the noise `ε_i` is fixed with respect to the design | the Lean puts `α + ε_i` in the baseline `a0_i`, so it conditions on `ε`; the paper's Gaussian, independent noise is a special case | weaker than the paper's assumption (the result holds for every fixed `ε`) |
| Theorems 1 to 4 | units are `C × Fin k` | equal cluster sizes, stated in each theorem | stated |
| Theorems 1 to 3 | `n_cr ≥ 2`, `1 ≤ m_cr`, `m_cbr ≥ 2`, arm sizes positive | the arm variances and cluster sampling moments divide by `n_cr - 1`, `M - 1`, `m_cbr - 1` | implied by the setting |
| Theorem 2 | `n_cr,t, n_cr,c, m_cbr,t, m_cbr,c ≥ 2` | the sample variances have divisor `size - 1` | presupposed by the estimator |
| Corollary 1 | `σ̂ > 0` surely | Chebyshev with threshold 0 is vacuous | degenerate case, `remark` |
| Corollary 1 | the statistic is `Δ` under SUTVA and the hierarchical design | the Lean proves the size bound for this design, using `E(Δ) = 0` | as stated |
| Theorem 4 | `n_cr ≥ 2`, `m_cbr ≥ 2` | same-arm pair probabilities | presupposed by `n_cr, m_cbr ≫ 1` |

## What is formalized

| Label | Lean | Verdict | Severity |
|---|---|---|---|
| Lemma 1 | `expect_dim_cr`, `var_dim_cr` (from `subsetAvg_dimOn`, `subsetVar_dimOn`) | asStated | none |
| Lemma 2 | `expect_ht_cbr`, `var_ht_cbr` (clusters of any sizes) | asStated | none |
| Lemma 3 | `expect_tauCr_linear`, `expect_tauCbr_linear` (corollaries of `E_tauHat_balanced`; clusters of any sizes), `nbWeight_spec`, `rhoC_nbWeight` | asStated | none |
| Theorem 1 | `hierE_delta`, `var_delta_eq`, `thm1_family`, `thm1_remainder_unbounded` | corrected | moderate |
| Corollary 1 | `chebyshev_test_size` (the hierarchical design, statistic `Δ` under SUTVA) | asStated | remark |
| Theorem 2 | `thm2_counterexample`, `expect_sigmaHat_sub_var`, `expect_sigmaHat`, `expect_sigmaHatRepaired_ge_var`, `expect_sigmaHat_eq_var_of_constant` | corrected | major |
| Theorem 3 | `var_delta_fisher`, `thm3_counterexample` | corrected | major |
| Theorem 4 | `expect_deltaLin`, `abs_expect_deltaLin_add_le`, `abs_expect_deltaLin_sub_ge` | corrected | moderate |

The hierarchical design is written as nested uniform averages over `Finset.powersetCard`
(`hierE`, `hierVar` in `Setting.lean`): `ω` uniform among the `m_cr`-subsets of the clusters,
then `A` uniform among the `n_cr,t`-subsets of the cr arm's units and `B` uniform among the
`m_cbr,t`-subsets of the cbr arm's clusters. Units are `C × Fin k`. Theorem 1's variance is
proved by the law of total variance for these averages (`hierVar_eq_total`), Neyman's variance
within each arm (`subsetVar_dimOn`, the cbr arm on cluster totals), independence of the two
arms given `ω` (`subsetAvg_subsetAvg_var_add`), the expected within-arm variance under cluster
sampling (`subsetAvg_popVar_clusterUnits`), and the between-arm term from the variance of a
sample total (`subsetVar_sum_mem`). Theorem 4 uses the expected difference in means of outcomes
affine in the assignment, on a random arm (`subsetAvg_dimOn_linear`), and the expected double
sum over a sample (`subsetAvg_sum_sum_mem`).

## What is not formalized, and why

- **Lemma 4** (`notFormalized`, severity minor). A real inequality about truncated binomial
  inverse moments. PaperLib's `SchwartzJanson.lean` has an inverse binomial moment result in the
  spirit of Chao and Strawderman, but the remaining sum manipulations and case analysis are a
  separate project; the corrected argument is in finding 5 and the bound is checked on a grid in
  the mirror test.
- **Theorem 5** (`notFormalized`). It follows from Lemma 1 and Lemma 4 by conditioning on the
  number treated; without Lemma 4 in Lean it would be conditional on it. Checked by exact
  enumeration for `N = 8` in the mirror test.
- The unnumbered variance computation under the linear model (appendix, "Variance
  computation") is approximate and was not checked; the stratified estimator (3) and the
  normal-approximation interval are not numbered results.

## Upstream search

Log: `~/data/experiment-lib/logs/upstream-search/2026-12-15-pouget-abadie-interference-test.txt`.

- **Neyman's difference-in-means mean and variance (Lemma 1): present.** Causalean
  `E_diffInMeans_eq_sate` (`Experimentation/DesignBased/Estimators/DifferenceInMeans.lean`) and
  `Var_diffInMeans_eq_neyman` (`Experimentation/TwoStageInterference/DesignBasedDifferenceInMeans.lean`),
  for the whole population `Fin n`. The two-level design needs the same facts within a random
  arm, a `Finset` of the unit type chosen by the first stage, so they are reproved on an
  arbitrary finset in `Statistics/DesignBased/SubsetAverage.lean` (`subsetAvg_dimOn`,
  `subsetVar_dimOn`) from Mathlib's incidence count `Finset.card_filter_powersetCard_subset`.
  Transporting the `Fin n` statements along `s.equivFin` for every arm would need the same
  bookkeeping as the direct proof.
- **Unbiasedness of the sample variance under simple random sampling: partial.** Causalean's
  `E_Shat` and `E_ShatTreated` (`TwoStageInterference/VarianceMoments.lean`,
  `VarianceConservative.lean`) state it for a design on `Fin n → Bool`; PaperLib's
  `Statistics/SurveySampling/UniformSubsetMoments.lean` gives inclusion moments for
  `uniformSubsetMeasure U q` on a whole type. Neither is stated for a uniform subset of a
  `Finset`, which is what the arms need; `subsetAvg_popVar` proves it.
- **Expected within-sample variance under cluster sampling: absent.** Terms
  `cluster.?randomi[sz]ed`, `two.?stage`, `hierarchical`, `sample variance`; the hits are
  Hudgens–Halloran two-stage designs (Causalean `TwoStageInterference`, groups fixed, not
  sampled) and PaperLib's survey sampling of units. Proved as
  `ClusterSample.subsetAvg_popVar_clusterUnits`.
- **Compound (two-stage) design: partial.** Causalean `DesignBased/TwoStage.lean` (`compound`,
  `E_compound_factor`) has stage-two designs on fixed types indexed by coordinates; the arms
  here are random subsets, so the design is written as nested uniform averages instead.
- **Chebyshev's inequality (Corollary 1): partial.** Mathlib
  `ProbabilityTheory.meas_ge_le_variance_div_sq` (a probability measure) and Causalean
  `FiniteDesign.chebyshev` (`Stat/FiniteDesign/Chebyshev.lean`, a `FiniteDesign` and a fixed
  threshold). Corollary 1's threshold `√(σ̂²/α)` is random, and the hierarchical design is a
  nested average rather than a measure or a `FiniteDesign`; building either would take more than
  the pointwise bound `1{|Δ| ≥ √(σ̂²/α)} ≤ αΔ²/var(Δ)` plus monotonicity (`hierE_mono`), which
  is what `chebyshev_test_size` uses.
- **Lemma 3: present.** `ExperimentLib.E_tauHat_balanced` (`Results/LinearInterference.lean`,
  moved there from the Eckles, Karrer, and Ugander formalization) gives the Horvitz–Thompson
  expectation under the general linear model `linB a B` and complete randomization of clusters.
  Both cases of Lemma 3 are corollaries (`expect_tauCbr_linear`; `expect_tauCr_linear` with
  singleton clusters). Search log
  `~/data/experiment-lib/logs/upstream-search/2026-12-15-pouget-abadie-linear-outcomes.txt`
  (terms `linear.?interference`, `fraction of treated neighbou?rs`, `second.?order inclusion`,
  `joint inclusion`, `pairwise inclusion`, `Eckles`, `Toulis`, `neighbou?rhood exposure`,
  `Chebyshev`, `finite.?population`).
- **Linear outcomes on a random arm (Theorem 4): partial.** `E_integrand_balanced` and
  `E_pair_balanced` (`Results/LinearInterference.lean`) are the same computation for a design on
  the whole type `C → Bool`; PaperLib's `Statistics/SurveySampling/BlockDesign.lean` and
  `DesignCovariance.lean` give pair inclusion probabilities for designs on a whole population.
  Theorem 4 needs them on an arm that is itself a random `Finset` of a larger type, with the
  other arm's assignment held fixed, so `subsetAvg_dimOn_linear` and `subsetAvg_sum_sum_mem`
  (`Statistics/DesignBased/LinearOutcomes.lean`) state them on an arbitrary finset.
- **SRSWOR moments on a whole type: partial.** PaperLib
  `Statistics/SurveySampling/FinitePopulationMoments.lean` (`integral_subMean_uniformSubsetMeasure`
  and the variance and covariance results after it) is stated for `uniformSubsetMeasure U n` on a
  whole type; the arms need a uniform subset of a `Finset` (same reason as `UniformSubsetMoments`
  above).
- **Chao–Strawderman inverse binomial moment (Lemma 4): partial.** PaperLib
  `Probability/Combinatorics/SchwartzJanson.lean` (terms `Chao`, `Strawderman`, `inverse moment`)
  and `Probability/Moments/BinomialInverseMoment.lean` (second-order inverse moments); not used,
  since Lemma 4 is not formalized.
- **Durbin–Wu–Hausman test: absent** (term `Hausman`, no hits); not needed.

## Verification

- Lean: `scripts/lake-locked.sh build ExperimentLib.Papers.PougetAbadieEtAl.Paper` builds
  with no `sorry`, and `scripts/axcheck.sh PougetAbadieEtAl` passes for all 23 aliases (only
  `propext`, `Classical.choice`, `Quot.sound`).
- Mirror test `tests/test_exact_pouget_abadie_interference_test.py` (22 checks): exact
  enumeration of the hierarchical design for the mean and variance of `Δ` on five
  configurations, the expected arm sample variance, the Theorem 1 remainder family for
  `k = 1, 2, 3`, the Theorem 2 counterexample, exact gap, repair and constant-effect equality,
  Theorem 3 against both formulas, Lemma 3 for both designs (unequal clusters for the cluster
  design), Theorem 4's exact expectation and sign, Lemma 4 on a grid, its wrong proof step and
  aside, and Theorem 5 for `N = 8`.

## Upstream results used

Mathlib `Finset.card_filter_powersetCard_subset`, `Finset.card_powersetCard`,
`Finset.sum_fiberwise`, `Nat.add_one_mul_choose_eq`, `Nat.choose_symm`. ExperimentLib
`E_tauHat_balanced` (`Results/LinearInterference.lean`) for Lemma 3.
