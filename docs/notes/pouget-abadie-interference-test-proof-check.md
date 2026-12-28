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
   `E(σ̂²) = 1/4 < var(Δ) = 7/20`. Then `σ̂²` does not bound `var(Δ)` even in expectation, so the
   argument for the level of the Corollary 1 test built on it fails when effects vary across
   clusters and not within them (whether the test then exceeds level `α` is not checked). The
   equality claim for a constant effect is true. The gap's `S⁺_tc` term has the same order as the cbr arm's own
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
   Exact instance: clusters of two units, each the other's only neighbour, where `ρ_C = 1` and
   `E(Δ) = -γ/(2m_cr-1) - γ` for every `M` and all arm sizes, against the printed `+γ`. Verified in Lean (`expect_deltaLin`, `abs_expect_deltaLin_add_le`,
   `abs_expect_deltaLin_sub_ge`, `thm4_counterexample`) and in the mirror test.
5. **Lemma 4's proof bounds the second term wrongly (minor).** The proof bounds
   `|E{1/(1+X)}/(1-α) - 1/(np)|` by `pⁿ/((1-α)n)`; the term is of order `1/(pn²)` (with
   `n = 10`, `p = 1/2` it is `0.018` against the claimed `0.000098`). The lemma is still true:
   a correct accounting gives `(3 + 1/n)/(1 - 1/n²) ≤ 14/3` in units of `(np)⁻²`, and on a grid
   of `n ≤ 120` the largest ratio is about `1.22`. The proof's aside `E(η_t) = n_t` is false for
   the truncated binomial when `p ≠ 1/2`, but is not used. The lemma, with both constants, and
   Theorem 5 are proved in Lean (`abs_truncBinE_inv_sub_le`, `abs_truncBinE_inv_sub_le_sharp`,
   `abs_brVar_sub_crVar_le`); the false step is checked in the mirror test.
6. **Typos (nit).** The conditional variance of `τ̂_cbr` in the proof of Theorem 1 has
   `m_cbr/n_cbr` where `(m_cbr/n_cbr)²` is meant (the next display squares it); the proof of
   Lemma 3 writes `E_{Z∼cr}` for the cluster design; the proof of Corollary 1 writes
   `(τ̂_br - τ̂_cbr) σ̂^{-2}` for `(τ̂_cr - τ̂_cbr)/σ̂`; Theorem 1's statement calls
   `S⁺_tc` "recalled" though only Lemma 2 defines it, for the whole population. The proof of
   Corollary 1 also says that `T = Δ/σ̂` has mean zero, which need not hold because `σ̂` is
   random; the bound needs only `E(T²) ≤ 1`, which is what the Lean proof uses. The proof of
   Lemma 4 writes its two-term split with `=` where it is `≤`, and its first term is
   `T - pⁿ/(n+1) - (1-p)ⁿ` in the notation of finding 5, not `T + pⁿ/(n+1) + (1-p)ⁿ`. The proof
   of Theorem 2 first defines `Ŝ_{cbr,t}` and `Ŝ_{cbr,c}` from unit outcomes, not cluster totals.

A remark on Table 1, which is not a numbered result: its p-values do not follow from its other
rows. With `σ'² = 8.1` and `8.5` as printed and `Δ' = -3.3` and `-16.4`, the two-sided normal
p-values are `0.25` and `2e-8`, not `0.68` and `0.048`. Read as standard errors, the same values
give `0.68` and `0.054`, so the row is probably a standard error labelled as a variance, and the
second p-value is still slightly off.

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
`4(k-1)k³/(3(2k-1))`, unbounded in `k`. In this family `R` is `-2(k-1)/(3(2k-1))` times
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
off by `2γρ_C` in the limit. The partner graph (clusters `{i, i'}` with `N_i = {i'}`) shows it
exactly: `ρ_C = 1` and `E(Δ) = -γ/(2m_cr-1) - γ`, so `|E(Δ) - γρ_C| ≥ 2|γ|` however large the
arms (`thm4_counterexample`). The proof's last line takes `E(τ̂_cr,γ) ≈ 0` and
`E(τ̂_cbr,γ) = γρ_C` and writes their difference `τ̂_cr - τ̂_cbr` as `+ρ_C γ`. Severity
moderate: the power of the two-sided test depends only on `|E(Δ)|`, but the sign is what a reader
would use to read the direction of interference from `Δ'` in Table 1. Verdict `corrected`.

### 5. Lemma 4: a wrong step in a true lemma (minor)

With `D = (1-α)(E(1/η) - 1/(np))` and `T = Σ_{k=1}^{n-1} p_k/(k(k+1)) ≤ 3/(p²(n+1)(n+2))`,
Chao and Strawderman's identity `E{1/(1+X)} = (1-q^{n+1})/((n+1)p)` gives

    D = T - 1/(n(n+1)p) - q^{n+1}/((n+1)p) - qⁿ - pⁿ/(n+1) + α/(np),

so `-(2 + 2/(n+1)) u ≤ D ≤ (3 + 1/n) u` with `u = (np)⁻²` once `α ≤ n⁻²`, and
`|E(1/η) - 1/(np)| ≤ (3 + 1/n)/(1 - n⁻²) · u ≤ 14/3 · u`. The paper's bound of the second term
by `pⁿ/((1-α)n)` is false (it drops the `-1/(n(n+1)p)` term). The constant 5 would follow from
the displayed terms (they are at most `(4 + 1/n)/(1 - n⁻²) · u ≤ 5u` for `n ≥ 3`, and
`α ≤ n⁻²` with `n ≥ 2` forces `n ≥ 7`), but the display omits that term. Chao and Strawderman
(1972) was not opened; the identity the paper quotes from it is a theorem in PaperLib. Severity
minor (a proof step; the lemma and Theorem 5 hold). Verdict `asStated`: the Lean proof
(`abs_truncBinE_inv_sub_le_sharp`) keeps the two terms together, shows `|D| ≤ (3 + 1/n) u`,
and gets the constant `14/3`, from which the printed 5 follows.

### 6. Typos (nit)

Listed in the summary. None changes a result.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Lemmas 1, 2 | `1 ≤ n_t ≤ N - 1`, `1 ≤ m_t ≤ M - 1` | the estimators divide by arm sizes | implied by the setting |
| Lemma 3 | `0 < n_t < N` (cr); `0 < m_t < M` and `N > 0` (cbr) | the estimators divide by arm sizes and by `N` | implied by the setting |
| Lemma 3, Theorem 4 | `i ∉ N_i`, `N_i ≠ ∅` | `ρ_i` divides by `|N_i|`; `-γ/(N-1)` needs no self-loops | implied (the paper's graph has no self-loops) |
| Lemma 3, Theorem 4 | interference weights `G` with `G_ii = 0`, `G ≥ 0`, rows summing to 1, in place of `1{j ∈ N_i}/|N_i|` | the Lean states the model as `Y_i(Z) = a0_i + β Z_i + γ Σ_j G_ij Z_j`; `nbWeight_spec` shows the paper's weights qualify and `rhoC_nbWeight` that `ρ_C` is the paper's | more general than the paper |
| Lemma 3, Theorem 4 | the noise `ε_i` is fixed with respect to the design | the Lean puts `α + ε_i` in the baseline `a0_i`, so it conditions on `ε`; the paper's Gaussian, independent noise is a special case | weaker than the paper's assumption (the result holds for every fixed `ε`) |
| Theorems 1 to 4 | units are `C × Fin k` | equal cluster sizes, stated in each theorem | stated |
| Theorems 1 to 4, Corollary 1 | `n_cr ≥ 2`, `1 ≤ m_cr`, `m_cbr ≥ 2`, arm sizes positive | the arm variances and cluster sampling moments divide by `n_cr - 1`, `M - 1`, `m_cbr - 1` | implied by the setting |
| Theorem 2 | `n_cr,t, n_cr,c, m_cbr,t, m_cbr,c ≥ 2` | the sample variances have divisor `size - 1` | presupposed by the estimator |
| Corollary 1 | units are `C × Fin k` | balanced clusters, as in Theorem 1, whose `E(Δ) = 0` it uses | implied by the setting (Section 2.2's design) |
| Corollary 1 | `α > 0` | the threshold is `α^{-1/2} σ̂` | implied by the expression |
| Corollary 1 | `σ̂ > 0` surely | Chebyshev with threshold 0 is vacuous | degenerate case, `remark` |
| Corollary 1 | the statistic is `Δ` under SUTVA and the hierarchical design | the Lean proves the size bound for this design, using `E(Δ) = 0` | as stated |
| Theorem 4 | the full `Sizes` conditions: `m_cr ≥ 1`, `m_cbr ≥ 2`, `0 < n_cr,t < n_cr`, `0 < m_cbr,t < m_cbr` (so `n_cr ≥ 2`) | same-arm pair probabilities and nonempty treatment buckets | presupposed by the estimators and by `n_cr, m_cbr, m_cr ≫ 1` |
| Lemma 4 | `n ≥ 2`, `0 ≤ p ≤ 1` | `n⁻² ≤ 1/4` for a positive integer `n`; `p` is a probability | as stated |
| Theorem 5 | `n_t ≤ N` | `n_t` counts treated units; `0 < n_t < N` then follows from `p^N + (1-p)^N ≤ N⁻²` | implied by the setting |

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
| Theorem 4 | `expect_deltaLin`, `abs_expect_deltaLin_add_le`, `thm4_counterexample`, `abs_expect_deltaLin_sub_ge` | corrected | moderate |
| Lemma 4 | `abs_truncBinE_inv_sub_le`, `abs_truncBinE_inv_sub_le_sharp` (constant `14/3`) | asStated | minor |
| Theorem 5 | `abs_brVar_sub_crVar_le`, `brVar_diffMeans` | asStated | none |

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

The re-randomized Bernoulli design (`brE` in `RerandomizedBernoulli.lean`) is the average over the
treated sets with `0 < |A| < N`, weighted by `p^|A| (1-p)^(N-|A|)` and normalized by the total
weight. Grouping the sets by size turns it into an average over the truncated binomial (`truncBinE`)
of simple random samples (`brE_eq_truncBinE`).

## What is not formalized, and why

Every numbered result is formalized.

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
- **Chao–Strawderman inverse binomial moment (Lemma 4): present.** PaperLib
  `ProbabilityTheory.integral_inv_add_one_binomial`
  (`Probability/Combinatorics/SchwartzJanson.lean`) is the identity itself, as an integral against
  the binomial measure. `ProbabilityTheory.binomial_sum_div_add_one` and
  `ProbabilityTheory.binomial_sum_div_add_one_add_two`
  (`Probability/Moments/SubGaussianMoments.lean`) are the exact sums over `1 ≤ k ≤ n` for
  `1/(k+1)` and `1/((k+1)(k+2))`; the Lean proof uses these two, since the truncated expectation
  is a finite sum.
- **Bernoulli assignment given the number treated is a simple random sample (Theorem 5):
  partial.** PaperLib `ProbabilityTheory.setBernoulli_univ_eq_sum_uniformSetMeasure`
  (`Probability/Combinatorics/SetBernoulli/ConvexEquivalence.lean`) writes the Bernoulli random
  set as the binomial mixture of uniform `m`-subsets. It is a statement about measures on
  `Set ι`, without the conditioning on `1 ≤ η ≤ N - 1`, and the variances here are finite sums
  over `Finset`s, so `sum_mixedSets` regroups the sum by size directly. Log
  `~/data/experiment-lib/logs/upstream-search/2026-12-28-pouget-abadie-bernoulli-rerandomized.txt`.
- **Durbin–Wu–Hausman test: absent** (term `Hausman`, no hits); not needed.

## Verification

- Lean: `scripts/lake-locked.sh build ExperimentLib.Papers.PougetAbadieEtAl.Paper` builds
  with no `sorry`, and `scripts/axcheck.sh PougetAbadieEtAl` passes for all 28 aliases (only
  `propext`, `Classical.choice`, `Quot.sound`).
- Mirror test `tests/test_exact_pouget_abadie_interference_test.py` (26 checks): exact
  enumeration of the hierarchical design for the mean and variance of `Δ` on five
  configurations, the expected arm sample variance, the Theorem 1 remainder family for
  `k = 1, 2, 3`, the Theorem 2 counterexample, exact gap, repair and constant-effect equality,
  Theorem 3 against both formulas, Lemma 3 for both designs (unequal clusters for the cluster
  design), Theorem 4's exact expectation, sign, and partner-graph instance, Lemma 4 with constant
  `14/3` on a grid (`n < 80`; the `n ≤ 120` ratio above is a separate run), its wrong proof step and
  aside, and Theorem 5 for `N = 8`.

## Upstream results used

Mathlib `Finset.card_filter_powersetCard_subset`, `Finset.card_powersetCard`,
`Finset.sum_fiberwise`, `Nat.add_one_mul_choose_eq`, `Nat.choose_symm`. ExperimentLib
`E_tauHat_balanced` (`Results/LinearInterference.lean`) for Lemma 3.

## Statement grades

Written on 2026-12-28 by an independent fresh-context grader. The entries for
`theorem_4_counterexample`, `lemma_4`, `lemma_4_sharp`, `theorem_5`, and `theorem_5_var` were
written by the prover and confirmed by a second independent reader on the same day.

```yaml
- alias: lemma_1_mean
  label: "Lemma 1"
  grade: regularity
  back_translation: |
    For a finite set of N units, any two vectors y1, y0, and an integer nt with 0 < nt < N: average over all nt-subsets A (uniformly) the statistic (sum of y1 over A)/nt - (sum of y0 over the complement)/(N - nt).
    The average equals (sum y1 - sum y0)/N.
- alias: lemma_1_var
  label: "Lemma 1"
  grade: regularity
  back_translation: |
    Under the same design and 0 < nt < N, the design variance of the difference in means equals S(y1)/nt + S(y0)/(N - nt) - S(y1 - y0)/N, where S is the variance with divisor N - 1.
- alias: lemma_2_mean
  label: "Lemma 2"
  grade: regularity
  back_translation: |
    Units map to M clusters by any function (sizes arbitrary, empty clusters allowed), and 0 < mt < M. Treated clusters B are a uniform mt-subset. The estimator is (M/N) times [(sum over B of cluster totals of y1)/mt - (sum over the other clusters of cluster totals of y0)/(M - mt)].
    Its average over B is (sum y1 - sum y0)/N.
- alias: lemma_2_var
  label: "Lemma 2"
  grade: regularity
  back_translation: |
    In the same setting, the variance of the estimator over B is (M/N)^2 [S(Y1)/mt + S(Y0)/(M - mt) - S(Y1 - Y0)/M], where Y1, Y0 are the M cluster totals and S has divisor M - 1.
- alias: lemma_3_cr
  label: "Lemma 3"
  grade: regularity
  back_translation: |
    Let G be nonnegative weights on N units with G_ii = 0 and every row summing to 1, a0 any vector, beta, gamma real, and 0 < nt < N.
    Treated units are a uniform nt-subset (indicator Z), and Y_i = a0_i + beta Z_i + gamma sum_j G_ij Z_j.
    The expectation of the Horvitz-Thompson estimator with p = nt/N, which equals the difference in means of the observed Y, is beta - gamma/(N - 1). The noise is part of the fixed a0.
- alias: lemma_3_cbr
  label: "Lemma 3"
  grade: regularity
  back_translation: |
    Same weights and linear outcomes, with units mapped to M clusters (any sizes), N > 0, and 0 < mt < M. A uniform mt-subset of clusters is treated and each unit takes its cluster's treatment.
    The expectation of the Horvitz-Thompson estimator with p = mt/M, equal to (M/N)(treated total/mt - control total/(M - mt)), is beta + gamma (M rho - 1)/(M - 1), where rho = (1/N) sum_i sum over j in i's cluster of G_ij.
- alias: lemma_3_nbWeight
  label: "Lemma 3"
  grade: side result
  back_translation: |
    For neighbourhoods N_i that are nonempty and do not contain i, the weights G_ij = 1{j in N_i}/|N_i| have zero diagonal, are nonnegative, and have rows summing to 1.
- alias: lemma_3_rhoC
  label: "Lemma 3"
  grade: side result
  back_translation: |
    For those neighbourhood weights (no hypotheses), rho = (1/N) sum_i |{j in N_i : j in the cluster of i}| / |N_i|, with 0/0 read as 0.
- alias: theorem_1_mean
  label: "Theorem 1"
  grade: regularity
  back_translation: |
    Units are M clusters of k units each. Design: a uniform m1-subset omega of clusters forms the cr arm; given omega, a uniform n1t-subset A of the m1 k cr-arm units and, independently, a uniform m2t-subset B of the other M - m1 clusters are treated.
    Sizes: m1 >= 1, M >= m1 + 2, 0 < n1t < m1 k, 0 < m2t < M - m1.
    Delta = (difference in means in the cr arm with treated set A) - (1/k)(difference in mean cluster totals in the cbr arm with treated clusters B), with fixed potential outcomes y1, y0.
    Then E(Delta) = 0.
- alias: theorem_1_var
  label: "Theorem 1"
  grade: repair
  back_translation: |
    Under the same design and sizes, with S the unit variance (divisor Mk - 1), S+ the variance of cluster totals (divisor M - 1), n1 = m1 k, and
    E_W S_cr(y) := n1 (Mk - 1)/((n1 - 1) Mk) S(y) - (M - m1)/(Mk (n1 - 1)) S+(y):
    Var(Delta) = E_W S_cr(y1)/n1t + E_W S_cr(y0)/(n1 - n1t) - E_W S_cr(y1 - y0)/n1
    + k^-2 [S+(y1)/m2t + S+(y0)/(M - m1 - m2t) - S+_tc/(M - m1)]
    + M/(n1 (M - m1) k) S+_tc, where S+_tc is S+ of the cluster effect totals.
- alias: theorem_1_family
  label: "Theorem 1"
  grade: side result
  back_translation: |
    For every k >= 1, take M = 4, m1 = 2, n1t = k, m2t = 1, and y1 = y0 = 1 on clusters 2 and 3, 0 on clusters 0 and 1.
    Then R = Var(Delta) - sigma2_cr - sigma2_cbr - M/(n1 n2) S+_tc equals -4(k - 1)/(3(2k - 1)(4k - 1)), and M^2 sigma2_cr/(n1 (Mk)^2) equals 1/(k^3 (4k - 1)).
    Here sigma2_cr and sigma2_cbr are Neyman's formulas with the arm sizes and whole-population variances.
- alias: theorem_1_counterexample
  label: "Theorem 1"
  grade: counterexample
  back_translation: |
    For every real K there is k >= 1 such that, in the four-cluster family above, |R| > K M^2 sigma2_cr/(n1 (Mk)^2).
    So no constant independent of k bounds the remainder by the stated order.
- alias: corollary_1
  label: "Corollary 1"
  grade: regularity
  back_translation: |
    Under the hierarchical design with balanced clusters and nondegenerate sizes, with fixed potential outcomes (no interference): let sigma2(omega, A, B) be any positive function that is at least Var(Delta) at every argument, and alpha > 0.
    The design probability that |Delta| >= sqrt(sigma2/alpha) is at most alpha.
- alias: theorem_2_counterexample
  label: "Theorem 2"
  grade: counterexample
  back_translation: |
    M = 6, k = 2, m1 = 2, n1t = 2, m2t = 2, y0 = 0, y1 = 1 on clusters 3, 4, 5 and 0 on 0, 1, 2.
    Var(Delta) = 7/20 and E(sigma-hat^2) = 1/4, where sigma-hat^2 is the sum of within-bucket sample variances (divisor size - 1) over bucket size in the cr arm, plus k^-2 times the same for cluster totals in the cbr arm.
- alias: theorem_2_gap
  label: "Theorem 2"
  grade: repair
  back_translation: |
    Under the hierarchical design with all four buckets of size at least 2, for any fixed y1, y0:
    E(sigma-hat^2) - Var(Delta) = E_W S_cr(y1 - y0)/(m1 k) - M/(M k m1 k) S+_tc.
- alias: theorem_2_expect
  label: "Theorem 2"
  grade: side result
  back_translation: |
    Under the same conditions, E(sigma-hat^2) = E_W S_cr(y1)/n1t + E_W S_cr(y0)/(m1 k - n1t) + k^-2 [S+(y1)/m2t + S+(y0)/(M - m1 - m2t)].
- alias: theorem_2_constant
  label: "Theorem 2"
  grade: regularity
  back_translation: |
    Under the same conditions, if y1 = y0 + tau for a constant tau, then E(sigma-hat^2) = Var(Delta).
- alias: theorem_2_repaired
  label: "Theorem 2"
  grade: repair
  back_translation: |
    Under the same conditions, for any y1, y0: Var(Delta) <= E[sigma-hat^2 + 2M/(M k m1 k) (s2(treated cbr cluster totals of y1) + s2(control cbr cluster totals of y0))], with s2 the sample variance.
- alias: theorem_3
  label: "Theorem 3"
  grade: repair
  back_translation: |
    Under the hierarchical design with nondegenerate sizes and y1 = y0 = y:
    Var(Delta) = m1 k/(n1t (m1 k - n1t)) E_W S_cr(y) + k^-2 (M - m1)/(m2t (M - m1 - m2t)) S+(y).
- alias: theorem_3_counterexample
  label: "Theorem 3"
  grade: counterexample
  back_translation: |
    M = 4, k = 2, m1 = 2, n1t = 2, m2t = 1, y = 1 on clusters 2 and 3. Var(Delta) = 8/9, while the printed expression (n1/(n1 - 1)) (M/(M - 1)) (n1/(n1t n1c)) S + (1 - (M - m1)/(N (n1 - 1))) ((M - m1)/(m2t m2c)) S+ equals 62/21.
- alias: theorem_4
  label: "Theorem 4"
  grade: repair
  back_translation: |
    Balanced clusters, nondegenerate sizes, weights G with zero diagonal, nonnegative, rows summing to 1, fixed baseline a0. A unit is treated if it is in A or its cluster is in B; Y_i = a0_i + beta Z_i + gamma sum_j G_ij Z_j; Delta uses the observed Y.
    With rho the average weight on a unit's own cluster and n1 = m1 k:
    E(Delta) = -gamma/(n1 - 1) [rho + (1 - rho)(m1 - 1)/(M - 1)] - gamma (M rho - 1)/(M - 1).
- alias: theorem_4_approx
  label: "Theorem 4"
  grade: repair
  back_translation: |
    Under the same hypotheses, |E(Delta) + gamma rho| <= |gamma| (1/(m1 k - 1) + 1/(M - 1)).
- alias: theorem_4_sign
  label: "Theorem 4"
  grade: side result
  back_translation: |
    Under the same hypotheses, |E(Delta) - gamma rho| >= 2 |gamma| rho - |gamma| (1/(m1 k - 1) + 1/(M - 1)).
    This is a lower bound for every instance; it names no instance with rho > 0 where the right side is positive, so by itself it does not exhibit a failure of the printed approximation.
- alias: theorem_4_counterexample
  label: "Theorem 4"
  grade: counterexample
  back_translation: |
    For every R there are M, m1, n1t, m2t with m1 >= R, M - m1 >= R and nondegenerate sizes, such that on M clusters of two units, where each unit's only neighbour is the other unit of its cluster, the neighbourhood weights are interference weights and rho = 1.
    For all baselines a0 and all beta, gamma: E(Delta) = -gamma/(2 m1 - 1) - gamma, and |E(Delta) - gamma rho| >= 2 |gamma|.
- alias: lemma_4
  label: "Lemma 4"
  grade: matched
  back_translation: |
    Let n >= 2, 0 <= p <= 1 and p^n + (1 - p)^n <= 1/n^2. Let eta have the Binomial(n, p) probabilities restricted to 1 <= k <= n - 1 and renormalized.
    Then |E(1/eta) - 1/(np)| <= 5/(np)^2.
- alias: lemma_4_sharp
  label: "Lemma 4"
  grade: matched
  back_translation: |
    Under the same hypotheses, |E(1/eta) - 1/(np)| <= (14/3)/(np)^2.
- alias: theorem_5
  label: "Theorem 5"
  grade: regularity
  back_translation: |
    Let U have N >= 2 units, n_t <= N, p = n_t/N, and p^N + (1 - p)^N <= 1/N^2. The difference in means of a treated set A is (sum of y1 over A)/|A| - (sum of y0 over the complement)/|complement|.
    Its variance when A is drawn with weight p^|A| (1 - p)^(N - |A|) among the sets with 0 < |A| < N, minus its variance when A is a uniform n_t-subset, is in absolute value at most 5 [S(y1)/n_t^2 + S(y0)/(N - n_t)^2], where S has divisor N - 1.
- alias: theorem_5_var
  label: "Theorem 5"
  grade: side result
  back_translation: |
    For N >= 1 and any real p with p^N + (1 - p)^N != 1, the variance of the difference in means under the re-randomized Bernoulli design is S(y1) E(1/eta_p) + S(y0) E(1/eta_{1-p}) - S(y1 - y0)/N, with eta_p the Binomial(N, p) variable restricted to 1..N-1 and renormalized.
```

## Proof sketches

Written on 2026-12-28 by the re-derivation reviewer, except the entries for Lemma 4 and Theorem 5
and the counterexample sentence of Theorem 4, which are the prover's.

```yaml
- label: "Lemma 1"
  sketch: |
    Expectations over the treated set are uniform averages over `n_t`-subsets (`subsetAvg`).
    `subsetAvg_dimOn` gives the mean from the inclusion probability `n_t/N`. For the variance,
    `subsetVar_dimOn` (in `var_dim_cr`) rewrites the difference in means as the sample total of
    `y1/n_t + y0/(N - n_t)` minus a constant (`dimOn_eq`) and applies the variance of a sample
    total without replacement, `subsetVar_sum_mem`; algebra turns it into
    `S_t/n_t + S_c/n_c - S_tc/N`.
- label: "Lemma 2"
  sketch: |
    `htCbr` is `M/N` times the difference in means of the cluster totals `clTotal` over a uniform
    `m_t`-subset of the clusters. `expect_ht_cbr` applies `subsetAvg_dimOn` to the totals and sums
    them back over clusters (`sum_clTotal`); `var_ht_cbr` pulls out `(M/N)^2` and applies
    `subsetVar_dimOn` to the totals. No equal cluster sizes are needed.
- label: "Lemma 3"
  sketch: |
    The model is stated with interference weights `G` (zero diagonal, nonnegative, rows summing
    to one) and fixed baselines, so the noise is conditioned on; `nbWeight_spec` and
    `rhoC_nbWeight` show that the paper's neighbourhood weights and `ρ_C` are a case.
    `expect_tauCbr_linear` starts from `E_tauHat_balanced`, the Horvitz-Thompson expectation under
    a general linear model, `(1/N) Σ_i Σ_j B_ij (1 or -1/(M-1))` by whether `i` and `j` share a
    cluster, with `B = β I + γ G`, and splits each row into its own-cluster part and the rest.
    `expect_tauCr_linear` is the case of singleton clusters, where `ρ_C = 0` because `G_ii = 0`.
    The paper instead sketches the two expectations directly.
- label: "Theorem 1"
  sketch: |
    `hierE_delta` conditions on the arm assignment `ω`, where `Δ` has mean equal to the average
    effect in the cr arm minus that in the cbr arm, and averages over `ω`. `var_delta_eq` uses the
    law of total variance (`hierVar_eq_total`): within `ω` the two arms are independent
    (`subsetAvg_subsetAvg_var_add`) with Neyman variances (`subsetVar_dimOn`); the expected cr-arm
    sample variance under cluster sampling is `a S - b S⁺` with `a` containing `(N-1)/N`
    (`subsetAvg_popVar_clusterUnits`), where the paper has `(M-1)/M`; and the between-arm term is
    `M S⁺_tc/(n_cr n_cbr)` (`subsetVar_sum_mem`). The printed remainder order is refuted by the
    family of four clusters of `k` units with outcome one on two of them (`thm1_family`): the
    remainder is `-4(k-1)/(3(2k-1)(4k-1))` against a claimed order of `1/(k^3 (4k-1))`, and
    `thm1_remainder_unbounded` shows that no constant bounds the ratio. The repair is the exact
    variance, with no order term.
- label: "Corollary 1"
  sketch: |
    Since `E(Δ) = 0` (`hierE_delta`), `var(Δ)` is `E(Δ^2)`. If it is positive, on the rejection
    event `Δ^2 >= σ̂²/α >= var(Δ)/α`, so the indicator is at most `α Δ^2/var(Δ)`, and monotonicity
    of the design average (`hierE_mono`) gives size at most `α`. If it is zero, `Δ` vanishes on
    every assignment (`eq_zero_of_hierE_eq_zero`) and positivity of `σ̂²` means the test never
    rejects. This is Markov's inequality on `Δ^2`; unlike the printed proof it does not claim that
    the studentized statistic has mean zero.
- label: "Theorem 2"
  sketch: |
    `expect_sigmaHat` uses that each bucket is a simple random sample of its arm, so its sample
    variance is unbiased (`subsetAvg_popVar`, `subsetAvg_compl`), and then averages over `ω`.
    Subtracting `var_delta_eq` gives `E(σ̂²) - var(Δ) = E_W S_cr(y1-y0)/n_cr - M S⁺_tc/(N n_cr)`
    (`expect_sigmaHat_sub_var`); the printed step that the coefficient of `S⁺_tc` from the arm
    variances and the between-arm term is negative has the wrong sign. With six clusters of two
    units and effect one on three of them, `var(Δ) = 7/20` but `E(σ̂²) = 1/4`
    (`thm2_counterexample`). The repair adds `2M/(N n_cr)` times the two cbr sample variances, which
    covers `S⁺_tc <= 2(S⁺_t + S⁺_c)` (`popVar_sub_le`, `expect_sigmaHatRepaired_ge_var`). For a
    constant effect both terms of the gap vanish, so the printed equality claim holds
    (`expect_sigmaHat_eq_var_of_constant`).
- label: "Theorem 3"
  sketch: |
    `var_delta_fisher` sets `y1 = y0 = y` in `var_delta_eq`: the unit-effect terms vanish and the
    two bucket terms combine to `n_cr/(n_cr,t n_cr,c) (a S - b S⁺)` for the cr arm and
    `k^-2 m_cbr/(m_cbr,t m_cbr,c) S⁺` for the cbr arm. The printed formula has a different
    finite-population factor, moves the cr arm's `S⁺` term into the cbr term, and drops `k^-2`.
    With four clusters of two units and outcome one on two of them the variance is `8/9` and the
    printed expression is `62/21` (`thm3_counterexample`).
- label: "Theorem 4"
  sketch: |
    Given `ω`, each arm's estimator has its mean computed with the other arm's assignment fixed,
    since that assignment only shifts the baselines: `subsetAvg_dimOn_linear` gives
    `expect_crPart` for units and `expect_cbrPart` for cluster totals. Averaging over `ω` with the
    single and pair cluster inclusion probabilities (`subsetAvg_sum_mem`,
    `subsetAvg_sum_sum_mem`, `subsetAvg_compl`) gives the exact
    `E(Δ) = -γ/(n_cr-1) (ρ_C + (1-ρ_C)(m_cr-1)/(M-1)) - γ(M ρ_C - 1)/(M-1)` (`expect_deltaLin`).
    Since `ρ_C` lies in `[0, 1]`, `|E(Δ) + γ ρ_C| <= |γ| (1/(n_cr-1) + 1/(M-1))`, and the triangle
    inequality keeps `E(Δ)` about `2|γ| ρ_C` from the printed `γ ρ_C`
    (`abs_expect_deltaLin_sub_ge`). The counterexample pairs each unit with its cluster partner:
    then `ρ_C = 1` (`rhoC_partner`) and the exact formula gives `E(Δ) = -γ/(2m_cr-1) - γ`, so the
    distance from the printed `γ` is at least `2|γ|` for arms of any size (`thm4_counterexample`). The printed
    proof computes the two arm means approximately and then takes their difference with the wrong
    sign.
- label: "Lemma 4"
  sketch: |
    Write `α = pⁿ + (1-p)ⁿ`, `u = (np)⁻²`, and `D = (1-α)(E(1/η) - 1/(np))`. Splitting
    `1/k = 1/(k+1) + 1/(k(k+1))` gives a binomial sum that PaperLib evaluates exactly
    (`binomial_sum_div_add_one`) and a remainder `T` with `0 ≤ T ≤ 3u`, from
    `1/(k(k+1)) ≤ 3/((k+1)(k+2))` and `binomial_sum_div_add_one_add_two`. Collecting terms
    (`lemma4_arith`) gives `|D| ≤ (3 + 1/n)u`, and `1 - α ≥ 1 - n⁻²` with `n ≥ 2` turns this
    into the constant `14/3`, hence 5. The paper instead bounds two terms separately, and its
    bound `pⁿ/((1-α)n)` on the second is false because it drops `1/(n(n+1)p)`.
- label: "Theorem 5"
  sketch: |
    Grouping treated sets by size (`sum_mixedSets`, `brE_eq_truncBinE`) shows that the
    re-randomized Bernoulli design draws the number treated from the truncated binomial and then
    a simple random sample of that size. Given the size, the difference in means has mean `τ`
    whatever the size and Neyman's variance (`expect_dim_cr`, `var_dim_cr`), so its variance is
    `S_t E(1/η_t) + S_c E(1/η_c) - S_tc/N` (`brVar_diffMeans`), with `η_c = N - η_t` the truncated
    binomial for `1 - p` (`truncBinE_reflect`). Subtracting Neyman's variance at `n_t` cancels
    `S_tc`, and Lemma 4 applied to each arm gives the bound. This is the paper's proof.
```
