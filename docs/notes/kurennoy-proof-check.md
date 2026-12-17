# Proof check: Kurennoy, "EARL: Exposure- and Allocation-Reweighted Linear Estimator for Bipartite Experiments with Partial Assignment" (arXiv:2609.31022v1)

Source: arXiv 2609.31022v1 (posted 2026-09-25), stat.ME. LaTeX source at
`~/data/experiment-lib/papers/2609.31022/src/main-arxiv.tex` (proofs in the appendix), PDF at
`~/data/experiment-lib/papers/2609.31022/2609.31022v1.pdf`. Licence CC BY 4.0. Linear issue
JRN-733.

Read from: LaTeX source

Result labels are the printed ones, checked against the PDF: acmart numbers theorems,
propositions and lemmas on one counter per section, so the main text has Proposition 3.1 and
Theorems 3.2 to 3.6, and the appendix has Lemmas A.1 to A.4. Remark 1 has its own counter. The
assumptions are printed A1 to A6, with the starred variants A3\* and A4\*.

## Summary

Every numbered result of the paper is either proved in Lean as stated or, for Theorems 3.5
and 3.6, proved in part. No claim is false. The findings are remarks: sharper or degenerate-case
caveats that leave every conclusion intact.

- Proposition 3.1, Theorems 3.2 to 3.4, Remark 1, Lemmas A.1 to A.4, the Example of Section 3.2,
  and the reduction of EARL to ERL at `q = 1` are formalized as stated (`asStated`).
- Theorem 3.4 is proved in full, as a convergence in distribution along a sequence of experiments,
  each on its own probability space. The route is the paper's: a dependency-graph Wasserstein
  bound, Lemma A.3 for the moments, and the rate `d_R^4 d_A^10 = o(N)`. The Wasserstein bound is
  the Chen–Shao and Baldi–Rinott form proved in PaperLib, whose constant `2√(2/π)` is smaller than
  the paper's `√(26/π)` (verified in Lean).
- Theorem 3.5 is proved in part: the exact unbiasedness `E[V̂] = Var(τ̂_EARL)` for every `N`. It
  holds for every correction vector that solves `Σ c = u`, not only `Σ⁻¹ u`, and needs only A1,
  A3\*, A4\* and square-integrable outcomes (verified in Lean and in the mirror test). The
  consistency and studentized-CLT claims are not formalized.
- Theorem 3.6 is proved in part: Step 1, the identity
  `Var(τ̂_EARL) = N⁻² ∑ E[φ_{a₁}φ_{a₂}] E[Y_{a₁}Y_{a₂}]` under the strong null (verified in Lean and
  in the mirror test). The Monte Carlo layer and the size of the test are not formalized.
- Remarks (all verified, none changes a conclusion): the closed dependency neighbourhood has size
  `max(1, d_A d_R)`, not `d_A d_R`; the count `κ ≤ 8 d_A² d_R²` in the proof of Theorem 3.5 needs
  `d_A d_R ≥ 1`; "A3\* implies A3" fails in the empty graph when `B₀ ≠ 0`; Lemma A.4's Chebyshev
  form needs `|Q| κ B > 0`.

## Paper outline

```yaml
estimand: "GATE = N^{-1} \\sum_{a} (\\mu_a(1,1) - \\mu_a(1,0)) = \\mu(1,1) - \\mu(1,0), the contrast between average expected outcomes when every randomisation unit is treated and when every one is in control"
settings:
  finite-experiment:
    random: "the allocation indicators S_r, the assignment indicators Z_r (r = 1, ..., M), and the outcomes Y_a (a in the analysis units), all on one probability space (Omega, F, Pr)"
    fixed: "the bipartite experiment graph (A, R, C), with D(a) the randomisation units joined to a; the rates p and q in (0, 1)"
    law: "Assumption A1 (S_r iid Bernoulli(q), Z_r iid Bernoulli(p), S independent of Z); the outcomes enter only through their conditional moments given (S, Z), e_a(s, z) = E[Y_a | S = s, Z = z]"
    results: ["Proposition 3.1", "Theorem 3.2", "Remark 1", "Lemma A.1", "Lemma A.2", "Lemma A.3", "Example (Section 3.2)", "EARL at q = 1 (Section 3.2)", "Assumption A1", "Assumption A2", "Assumption A3", "Assumption A3*", "Assumption A4", "Assumption A4*"]
  asymptotic:
    random: "as in finite-experiment, for each experiment of a sequence indexed by N"
    fixed: "p and q fixed as N grows; the graph, and so d_A and d_R, may change with N"
    law: "A1 for every N; limits as N tends to infinity along the sequence of experiments, on a common probability space"
    results: ["Theorem 3.3", "Theorem 3.4", "Theorem 3.5", "Theorem 3.6", "Assumption A5", "Assumption A6", "Lemma A.4"]
  re-randomisation:
    random: "J_N fresh draws (S~_j, Z~_j) of the design, independent of the experimental data"
    fixed: "the observed outcomes Y_a are reused in every copy"
    law: "each draw as in A1"
    results: ["Theorem 3.6"]
results:
  - label: "Assumption A1"
    kind: "assumption"
    source: "own"
    statement: |
      The allocation of randomisation units to the experiment is carried out independently at
      random with probability $q\in(0,1)$: $S_1,\ldots,S_M \iidsim \mathrm{Bernoulli}(q)$.
      The assignment of randomisation units to the treatment group is done independently at
      random with probability $p\in(0,1)$: $Z_1,\ldots,Z_M \iidsim \mathrm{Bernoulli}(p)$.
      Allocation to the experiment and assignment to treatment are conducted independently,
      i.e., the indicator vectors $\mathbf S$ and $\mathbf Z$ are independent: $\mathbf S \ind \mathbf Z$.
    inherits: []
    depends_on: []
    readings:
      - choice: "how to state 'iid Bernoulli' and 'S independent of Z' for {0,1}-valued vectors"
        reading: "iIndepFun of the coordinates S_r with Pr(S_r = 1) = q, the same for Z with p, and IndepFun S Z; equivalently the joint law of (S, Z) is the product of Bernoulli(q) and Bernoulli(p) coordinates"
        evidence: "the standard meaning; the table in Section 2.1 and every proof use the product law"
  - label: "Assumption A2"
    kind: "assumption"
    source: "own"
    statement: |
      For every analysis unit $a\in\mathcal A$, the conditional expected outcome $e_a$ defined in
      (1) satisfies: (i) (locality) $e_a(\mathbf s,\mathbf z) = e_a(\mathbf s',\mathbf z')$
      whenever $s_r=s_r'$ and $z_r=z_r'$ for all $r\in\mathcal D(a)$; (ii) (exclusion of would-be
      assignments) $e_a(\mathbf s,\mathbf z) = e_a(\mathbf s,\mathbf z')$ whenever $z_r=z_r'$ for
      all $r\in\mathcal D(a)$ with $s_r=1$.
    inherits: []
    depends_on: ["Assumption A1"]
    readings:
      - choice: "e_a(s, z) = E[Y_a | S = s, Z = z] for a discrete conditioning vector"
        reading: "the elementary conditional expectation given the event {S = s, Z = z}, which has positive probability under A1"
        evidence: "equation (1) conditions on the values s, z themselves; every atom has probability at least min(p, 1-p, q, 1-q)^{2M} > 0"
  - label: "Assumption A3"
    kind: "assumption"
    source: "own"
    statement: |
      For each analysis unit $a\in\mathcal{A}$, the conditional expected outcome $e_a$ defined in
      (1) is additive in the contributions of individual randomisation units: there exist
      coefficients $\beta^a_{r,j}\in\R$, $r=1,\ldots,M$, $j=0,1,2,3$, such that
      $e_a(\mathbf{s},\mathbf{z}) = \sum_{r=1}^M\left(\beta^a_{r,0}+\beta^a_{r,1}(1-s_r)+\beta^a_{r,2}s_rz_r+\beta^a_{r,3}s_r(1-z_r)\right)$
      for all $\mathbf{s}\in\{0,1\}^M$ and $\mathbf{z}\in\{0,1\}^M$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption A3*"
    kind: "assumption"
    source: "own"
    statement: |
      For every $a\in\mathcal A$ there exist $B^a_j\in\R$, $j=0,1,2$, such that
      $e_a(\mathbf s,\mathbf z) = B^a_0 + B^a_1 G_a + B^a_2 F_a$, where $G_a$ and $F_a$ are
      evaluated at $(\mathbf s,\mathbf z)$. [Text after it: A3* is the special case of A3 with
      coefficients not varying with r within D(a) and vanishing outside, so it implies A2 and A3;
      for an isolated unit B_1^a = B_2^a = 0 by convention; then
      $\mu_a(x,y) = B_0^a + B_1^ax + B_2^axy$ and $\gamma_a = B_2^a$.]
    inherits: []
    depends_on: ["Assumption A2", "Assumption A3"]
    readings: []
  - label: "Assumption A4"
    kind: "assumption"
    source: "own"
    statement: |
      The outcome variables $Y_a$, $a\in\mathcal A$, are square integrable (which makes the
      conditional moments below well defined) and, conditional on $(\mathbf S,\mathbf Z)$, the
      errors $\varepsilon_a = Y_a - e_a(\mathbf{S},\mathbf{Z})$ are uncorrelated:
      $\E[\varepsilon_a \varepsilon_{a'}\mid \mathbf{S},\mathbf{Z}] = \E[\varepsilon_a\mid \mathbf{S},\mathbf{Z}] \cdot \E[\varepsilon_{a'}\mid \mathbf{S},\mathbf{Z}]$ for all $a\neq a'\in\mathcal{A}$.
    inherits: []
    depends_on: ["Assumption A1"]
    readings:
      - choice: "conditioning on the discrete vector (S, Z)"
        reading: "the identity holds on every atom {S = s, Z = z} with the elementary conditional expectation"
        evidence: "as for A2; (S, Z) takes finitely many values, each with positive probability"
  - label: "Assumption A4*"
    kind: "assumption"
    source: "own"
    statement: |
      The errors $\{\varepsilon_a\}_{a\in\mathcal A}$, allocation indicators $\mathbf S$, and
      assignment indicators $\mathbf Z$ are jointly independent.
    inherits: []
    depends_on: ["Assumption A4"]
    readings: []
  - label: "Assumption A5"
    kind: "assumption"
    source: "own"
    statement: |
      (Asymptotic Non-Degeneracy) The normalised variance of the EARL estimator is bounded away
      from zero, i.e., there exists $\delta >0$ such that $N\cdot\var(\hat\tau_{EARL}) > \delta$
      for all sufficiently large $N$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption A6"
    kind: "assumption"
    source: "own"
    statement: |
      There exists a sequence $\lambda_N>0$ such that for every pair $(a_1,a_2)\in\mathcal P$ the
      smallest eigenvalue of $\Sigma_{a_1,a_2}$ is at least $\lambda_N$, and
      $d^{3}_{\mathcal A}d^{3}_{\mathcal R} = o(N\lambda_N^2)$.
    inherits: []
    depends_on: []
    readings: []
  - label: "EARL at q = 1 (Section 3.2)"
    kind: "result"
    source: "own"
    statement: |
      Setting $q=1$ in (9) formally recovers ERL. [ERL, eq. (6):
      $\hat\tau_{ERL} = \frac 1 N \sum_{a} \frac{H_a - \E[H_a]}{\var(H_a)}Y_a =\frac{1}{N}\sum_{a}\sum_{r\in\mathcal{D}(a)}\frac{Z_r - p}{p(1-p)}Y_a$;
      EARL, eq. (9): $\hat \tau_{EARL} = \frac 1 N \sum_{a} \sum_{r\in\mathcal{D}(a)}\frac{S_r}{q}\cdot\frac{Z_r - p}{p(1-p)} Y_a$.]
    inherits: []
    depends_on: []
    readings:
      - choice: "what 'formally recovers' means"
        reading: "with every S_r = 1 and q = 1, the EARL weights equal the ERL weights pointwise, and the second form of (6) equals its first form for non-isolated units"
        evidence: "the sentence compares the formulas, not distributions"
  - label: "Example (Section 3.2)"
    kind: "result"
    source: "own"
    statement: |
      $Y_a = \sum_{r\in\mathcal D(a)}\bigl(\alpha(1-S_r) + S_rZ_r\bigr)$. The GATE in this case
      equals $N^{-1}\sum_{a}|\mathcal{D}(a)|$. [...] $\E[\hat\tau_{drop}] = q \cdot GATE$ [and]
      $\E[\hat\tau_{EARL}] = GATE$, where
      $\hat \tau_{drop} = \frac 1 N \sum_{a}\sum_{r\in\mathcal{D}(a)}S_r\frac{Z_r-p}{p(1-p)}Y_a$.
      The computed expectations do not depend on $\alpha$.
    inherits: ["Assumption A1"]
    depends_on: []
    readings: []
  - label: "Proposition 3.1"
    kind: "result"
    source: "own"
    statement: |
      Let the experiment graph contain at least one connection ($\mathcal C\neq\emptyset$), and
      let Assumptions A1, A2, and A4 of Section 3.3 hold (the latter includes square
      integrability of the outcomes). Suppose, in addition, that the conditional second moments
      $m_a(\mathbf s,\mathbf z) := \E[Y_a^2\mid \mathbf S=\mathbf s,\mathbf Z=\mathbf z]$ exclude
      would-be assignments in the sense of Assumption A2(ii): for every $a\in\mathcal A$,
      $m_a(\mathbf s,\mathbf z) = m_a(\mathbf s,\mathbf z')$ whenever $z_r=z_r'$ for all $r$ with
      $s_r=1$. Then:
      (a) $\hat\tau_c$ satisfies $\E[\hat\tau_c]=\E[\hat\tau_{EARL}]$ for every outcome model
      satisfying the above if and only if $q\,c(1)=1$; in particular, under the conditions of
      Theorem 3.2(b) below, $\hat\tau_c$ is unbiased for GATE if and only if $q\,c(1)=1$;
      (b) for every $c$ with $q\,c(1)=1$,
      $\var(\hat\tau_c) = \var(\hat\tau_{EARL}) + c(0)^2\,\var(\hat\tau_U)$,
      where $\hat\tau_U = N^{-1}\sum_{a}\sum_{r\in\mathcal D(a)}(1-S_r)\frac{Z_r-p}{p(1-p)}Y_a$.
      Consequently, $\var(\hat\tau_c) \ge \var(\hat\tau_{EARL})$, with equality if and only if
      $c(0)=0$ or $\var(\hat\tau_U)=0$.
      [The class, eq. (11): $\hat\tau_{c} = \frac 1 N \sum_{a} \sum_{r\in\mathcal{D}(a)}c(S_r)\,\frac{Z_r - p}{p(1-p)}\, Y_a$, $c\colon\{0,1\}\to\R$.]
    inherits: ["Assumption A1", "Assumption A2", "Assumption A4"]
    depends_on: ["Lemma A.1", "Theorem 3.2"]
    readings:
      - choice: "'for every outcome model satisfying the above' in (a): what varies"
        reading: "the design (graph, p, q) is fixed; the probability space, the indicators S and Z with law A1, and the outcomes Y vary over all models satisfying A2, A4 and the second-moment exclusion"
        evidence: "the proof's converse direction exhibits one such model, Y_a = F_a"
      - choice: "'in particular ... unbiased for GATE if and only if q c(1) = 1': for one model or for all"
        reading: "unbiased for GATE for every model that satisfies the conditions of Theorem 3.2(b) and of the proposition, if and only if q c(1) = 1"
        evidence: "the per-model reading is false whenever GATE = 0 (then every c is unbiased); the sentence continues the universal quantifier of the first clause, and the proof's witness Y_a = F_a satisfies A3"
      - choice: "the second-moment condition 'for all r with s_r = 1'"
        reading: "for all r with s_r = 1 (not only r in D(a))"
        evidence: "printed so; the proof only needs the exclusion at each r with s_r = 0"
  - label: "Theorem 3.2"
    kind: "result"
    source: "own"
    statement: |
      Let the random variables $S_r,Z_r\colon\Omega\to\{0,1\}$, $r=1,\ldots,M$, satisfy
      Assumption A1. Suppose the random variables $Y_a$, $a\in\mathcal A$, are integrable and
      Assumption A2 is true. Let the function $\mu\colon[0,1]\times[0,1]\to\R$ be defined by
      relations (1)--(3). Then
      (a) the estimator $\hat\tau_{EARL}$ defined by (9) and the global average treatment effect
      (GATE) defined by (4) satisfy the following bound,
      $\left|\E[\hat\tau_{EARL}] - GATE\right| \le \sup_{x,y\in(0,1)}\Bigg(\left|\frac{\partial^3\mu}{\partial x^2\partial y}(x,y)\right| + \left|\frac{\partial^3\mu}{\partial x\partial y^2}(x,y)\right|\Bigg)$,
      (b) if, in addition, Assumption A3 holds true, $\hat \tau_{EARL}$ is unbiased,
      $\E[\hat\tau_{EARL}] = GATE$.
    inherits: ["Assumption A1", "Assumption A2"]
    depends_on: ["Assumption A3"]
    readings:
      - choice: "the supremum in (a) may be infinite or not attained"
        reading: "(a) says |E tau - GATE| <= K for every K that bounds |mu_xxy| + |mu_xyy| on (0,1)^2"
        evidence: "that is what <= sup means; mu is a polynomial, so the supremum is finite"
      - choice: "the order of differentiation in the mixed third derivatives"
        reading: "any order: mu is a polynomial, so mixed partials commute"
        evidence: "the proof treats mu as a polynomial (Step 2)"
  - label: "Remark 1"
    kind: "result"
    source: "own"
    statement: |
      From the proof of Theorem 3.2 it can be seen that under Assumptions A1--A3, each individual
      $\hat\gamma_a$ is unbiased for its respective estimand $\gamma_a$ (24).
      [$\hat\gamma_a=\phi_aY_a$, $\gamma_a = \mu_a(1,1) - \mu_a(1,0)$.]
    inherits: ["Assumption A1", "Assumption A2", "Assumption A3"]
    depends_on: ["Theorem 3.2"]
    readings:
      - choice: "integrability of Y_a"
        reading: "Y_a integrable, as in Theorem 3.2"
        evidence: "the remark is read off the proof of Theorem 3.2, which assumes it"
  - label: "Theorem 3.3"
    kind: "result"
    source: "own"
    statement: |
      Let the random variables $S_r,Z_r\colon\Omega\to\{0,1\}$, $r=1,\ldots,M$, satisfy
      Assumption A1. Suppose there exists $L>0$ such that $\E[Y_a^2] \le L$ for all
      $a\in\mathcal A$ (uniformly across all values of $N$). Let Assumptions A2, A3, and A4
      hold true. Then, if $d_{\mathcal{R}}d^3_{\mathcal{A}}=o(N)$, the EARL estimator defined in
      (9) is consistent for GATE (4), $\hat\tau_{EARL} \stackrel{p}{\to} GATE$ as $N\to\infty$.
    inherits: ["Assumption A1", "Assumption A2", "Assumption A3", "Assumption A4"]
    depends_on: ["Lemma A.1", "Lemma A.3", "Remark 1"]
    readings:
      - choice: "what 'as N tends to infinity' ranges over"
        reading: "a sequence of experiments (graphs, indicators, outcomes) on one probability space, with p and q fixed, along which d_R d_A^3 / N tends to 0"
        evidence: "Section 2.1: 'all random variables are assumed to be defined on a common probability space' and 'p and q are held fixed'"
      - choice: "d_A and d_R"
        reading: "the maximum analysis-unit degree |D(a)| and the maximum randomisation-unit degree of experiment N"
        evidence: "Section 2.1 definitions"
  - label: "Theorem 3.4"
    kind: "result"
    source: "own"
    statement: |
      Let the random variables $S_r,Z_r\colon\Omega\to\{0,1\}$, $r=1,\ldots,M$, satisfy
      Assumption A1. Suppose there exists $L>0$ such that $\E[Y_a^4] \le L$ for all
      $a\in\mathcal A$ (uniformly across all values of $N$) and Assumptions A2, A3, A4*, and A5
      are true. Then, if $d^{4}_{\mathcal{R}}d^{10}_{\mathcal{A}}=o(N)$, the EARL estimator
      defined in (9) is asymptotically normal,
      $\frac{\hat\tau_{EARL} - GATE}{\sqrt{\var(\hat\tau_{EARL})}}\stackrel{d}{\to} \mathcal{N}(0,1)$
      as $N\to\infty$.
    inherits: ["Assumption A1", "Assumption A2", "Assumption A3", "Assumption A4*", "Assumption A5"]
    depends_on: ["Lemma A.3", "Remark 1"]
    readings:
      - choice: "the asymptotic regime"
        reading: "as for Theorem 3.3"
        evidence: "as for Theorem 3.3"
  - label: "Theorem 3.5"
    kind: "result"
    source: "own"
    statement: |
      Let the assumptions of Theorem 3.4 hold with Assumption A3* in place of Assumptions A2 and
      A3 (in particular, $d^{4}_{\mathcal{R}}d^{10}_{\mathcal{A}}=o(N)$ and $\E[Y_a^4]\le L$),
      and let Assumption A6 hold. Let the variance estimator $\hat V$ be defined by (18)--(19).
      Then $\E[\hat V] = \var(\hat\tau_{EARL})$ for every $N$,
      $\hat V / \var(\hat\tau_{EARL})\stackrel{p}{\to} 1$ as $N\to\infty$, and
      $\frac{\hat\tau_{EARL} - GATE}{\sqrt{\hat V}} \stackrel{d}{\to} \mathcal N(0,1)$.
      [(18): $R_{a_1,a_2} = \phi_{a_1}\phi_{a_2} - \mathbf c_{a_1,a_2}^{\top}(\mathbf m_{a_1,a_2} - \E[\mathbf m_{a_1,a_2}])$
      for overlapping pairs, with $\mathbf c = \Sigma^{-1}\mathbf u$, the monomials
      $(G_{a_1},F_{a_1},G_{a_2},F_{a_2},G_{a_1}G_{a_2},G_{a_1}F_{a_2},F_{a_1}G_{a_2},F_{a_1}F_{a_2})$
      off the diagonal and $(G_a,F_a,G_a^2,G_aF_a,F_a^2)$ on it, $\mathbf u$ selecting the last
      one; $R = 0$ for non-overlapping pairs. (19): $\hat V = N^{-2}\sum_{a_1}\sum_{a_2} Y_{a_1}Y_{a_2}R_{a_1,a_2}$.]
    inherits: ["Assumption A1", "Assumption A3*", "Assumption A4*", "Assumption A5", "Assumption A6"]
    depends_on: ["Lemma A.1", "Lemma A.2", "Lemma A.4", "Theorem 3.4"]
    readings:
      - choice: "Sigma^{-1} when Sigma is singular"
        reading: "A6 makes every Sigma for a pair in P positive definite, so the inverse exists"
        evidence: "the paragraph after A6"
  - label: "Theorem 3.6"
    kind: "result"
    source: "own"
    statement: |
      Let Assumptions A1, A2, A4*, and A5 hold, and suppose there exists $L>0$ such that
      $\E[Y_a^4] \le L$ for all $a\in\mathcal A$ (uniformly across all values of $N$). Let the
      strong null (20) hold true, let $d^{4}_{\mathcal{R}}d^{10}_{\mathcal{A}}=o(N)$, and let
      the number of re-randomisations $J=J_N$ grow so that $d^{6}_{\mathcal{A}}d^{2}_{\mathcal{R}}=o(J_N)$.
      Let $\hat V_{RI}$ be defined by (21)--(22). Then
      $\hat V_{RI} / \var(\hat\tau_{EARL})\stackrel{p}{\to} 1$ as $N\to\infty$, and for any
      $\alpha\in(0,1)$, $\Pr\left\{\left|\hat\tau_{EARL}\right| > z_{1-\alpha/2}\sqrt{\hat V_{RI}}\right\}\to \alpha$
      as $N\to\infty$.
      [(20): $H_0^*$: $e_a(\mathbf s,\mathbf z)$ does not depend on $(\mathbf s,\mathbf z)$ for all $a$.]
    inherits: ["Assumption A1", "Assumption A2", "Assumption A4*", "Assumption A5"]
    depends_on: ["Lemma A.4", "Theorem 3.4"]
    readings: []
  - label: "Lemma A.1"
    kind: "result"
    source: "own"
    statement: |
      Let the random variables $S_r,Z_r\colon\Omega\to\{0,1\}$, $r=1,\ldots,M$, satisfy
      Assumption A1. Then (a) if Assumption A4 holds true (in particular, the outcome variables
      are square integrable), then
      $\E[Y_{a_1}Y_{a_2}\mid \mathbf{S},\mathbf{Z}] = e_{a_1}(\mathbf{S},\mathbf{Z})\,e_{a_2}(\mathbf{S},\mathbf{Z})$
      for all $a_1\neq a_2\in\mathcal A$; (b) if, in addition, Assumptions A2 and A3 hold true,
      then for any two analysis units $a_1,a_2\in\mathcal{A}$ such that
      $\mathcal D(a_1)\cap \mathcal D(a_2) = \emptyset$ it holds that
      $\E[(\hat\gamma_{a_1} - \gamma_{a_1})(\hat\gamma_{a_2} - \gamma_{a_2})] = 0$.
    inherits: ["Assumption A1"]
    depends_on: ["Assumption A2", "Assumption A3", "Assumption A4", "Remark 1"]
    readings:
      - choice: "whether a_1 = a_2 is allowed in (b)"
        reading: "allowed, as printed; then D(a_1) is empty"
        evidence: "(b) says 'any two analysis units'"
  - label: "Lemma A.2"
    kind: "result"
    source: "own"
    statement: |
      Let the random variables $S_r,Z_r\colon\Omega\to\{0,1\}$, $r=1,\ldots,M$, satisfy
      Assumption A1 and let $\phi_a$ be defined as in (17). Then, with $K_w$ from (23),
      $\left|\phi_a\right| \le K_w$ for all $a\in\mathcal A$.
      [(23): $K_w = d_{\mathcal A}/(q\,p(1-p))$.]
    inherits: ["Assumption A1"]
    depends_on: []
    readings: []
  - label: "Lemma A.3"
    kind: "result"
    source: "own"
    statement: |
      Let the random variables $S_r,Z_r\colon\Omega\to\{0,1\}$, $r=1,\ldots,M$, satisfy
      Assumption A1. Let the outcome variables $Y_a$, $a\in\mathcal{A}$, have a finite absolute
      moment of order $K\ge 1$ and let Assumptions A2 and A3 be true. Then for each
      $k=1,\ldots,K$ it holds that
      $\E[|\hat\gamma_a-\gamma_a|^k] \le \left(2K_w\right)^k \E[|Y_a|^k]$.
    inherits: ["Assumption A1", "Assumption A2", "Assumption A3"]
    depends_on: ["Lemma A.2", "Remark 1"]
    readings:
      - choice: "K and k integers or reals"
        reading: "K >= 1 and k = 1, ..., K natural numbers"
        evidence: "'k = 1, ..., K'"
  - label: "Lemma A.4"
    kind: "result"
    source: "own"
    statement: |
      Let $\mathcal Q$ be a finite index set and $\{\eta_\pi\}_{\pi\in\mathcal Q}$ a collection of
      square-integrable random variables with $\E[\eta_\pi^2]\le B$ for all $\pi\in\mathcal Q$.
      Suppose that for every $\pi\in\mathcal Q$,
      $\#\{\rho\in\mathcal Q\colon \cov(\eta_\pi,\eta_\rho)\neq 0\} \le \kappa$. Then, for any
      $n\ge 1$,
      $\frac 1{n^2}\sum_{\pi\in\mathcal Q}(\eta_\pi - \E[\eta_\pi]) = O_p\left(\frac{\sqrt{|\mathcal Q|\,\kappa\, B}}{n^2}\right)$.
    inherits: []
    depends_on: []
    readings:
      - choice: "O_p at a fixed n"
        reading: "the Chebyshev bound the proof gives, uniform in everything: Pr(|n^{-2} sum (eta - E eta)| at least t sqrt(|Q| kappa B)/n^2) is at most 1/t^2 for every positive t, which is what O_p means along any sequence"
        evidence: "the proof ends with 'the claim follows from Chebyshev's inequality'"
symbols:
  - name: "Z~_r"
    meaning: "(Z_r - p)/(p(1-p)) in the appendix (23); in Section 3.4.3 the same tilde marks re-randomised draws Z~_{r,j}"
  - name: "phi_a"
    meaning: "the EARL weight sum_{r in D(a)} (S_r/q) (Z_r - p)/(p(1-p)), eq. (17)"
  - name: "G_a, F_a"
    meaning: "the shares of D(a) that participate, and that participate and are treated; 0 for isolated units"
  - name: "T(a)"
    meaning: "analysis units sharing a randomisation unit with a; contains a when D(a) is nonempty"
  - name: "S_{a_1,a_2}"
    meaning: "in the proof of Theorem 3.5, the subtracted term c^T(m - E m), not the allocation vector"
```

## Findings

### F1. Theorem 3.4: a better constant in the normal approximation (remark)

The proof quotes Ross (2011, Theorem 3.5) as
`d_W ≤ D²/σ³ ∑ E|X|³ + √(26/π) D^{3/2}/σ² √(∑ E X⁴)`. We use the Chen–Shao and Baldi–Rinott
bound proved in PaperLib (`DependencyGraphCLT.lean`), whose second constant is `2√(2/π) ≈ 1.60`
instead of `√(26/π) ≈ 2.88`. Either constant gives Theorem 3.4. Suspected, not checked against
Ross's text: the printed constant in Ross (2011) is `√(28/π)`; the difference is immaterial.
Severity remark. Lean: `ExperimentLib.Probability.DependencyGraph.w1_stdNormal_of_dependencyGraph_fourthMoment`,
`earl_w1_le`.

### F2. Theorem 3.4: the neighbourhood size is `max(1, d_A d_R)` (remark)

The proof sets `D = d_R d_A` for the size of the closed dependency neighbourhood. The closed
neighbourhood contains the unit itself, so its size is at most `max(1, d_A d_R)`; when
`d_A d_R = 0` every unit is isolated, `τ̂_EARL = 0`, and A5 fails, so the theorem is unaffected.
Verified in Lean: `card_insert_neighborFinset_le`, `degBound`, and `degBound_sq_mul_le`, which
shows that `max(1, d_A d_R)² d_A³ ≤ d_A⁵ d_R²`, so the paper's rate is the one the bound needs.
Severity remark.

### F3. Theorem 3.5, Step 1 holds for any calibrated correction (remark)

The unbiasedness of `V̂` uses only the moment equations `Σ c = u`; it does not need `Σ` to be
invertible, A5, A6, fourth moments, or A2 and A3 beyond what A3\* gives. Verified in Lean
(`integral_vHat`, with `isCalibrated_inv_mulVec` showing that the paper's `Σ⁻¹ u` is a
solution) and in the mirror test (`test_theorem_3_5_unbiased`, exact enumeration with discrete
independent errors). Severity remark.

### F4. Theorem 3.5, Step 2: `κ ≤ 8 d_A² d_R²` needs `d_A d_R ≥ 1` (remark)

The proof bounds the number of correlated partners by `2 · 2(Δ + 1)Δ ≤ 8Δ²` with `Δ = d_A d_R`;
the second inequality is `4Δ² + 4Δ ≤ 8Δ²`, true iff `Δ ≥ 1`, which holds whenever the graph has
a connection. Verified by hand. Severity remark. (Step 2 is not formalized.)

### F5. "A3\* implies A3" fails in the empty graph (remark)

The text after A3\* says A3\* is the special case of A3 with coefficients constant within
`D(a)`, hence implies A3. With no randomisation units (`M = 0`) an additive function is `0`, so
`e_a = B₀ ≠ 0` satisfies A3\* but not A3. Nothing in the paper uses this case; our Theorem 3.5
works from A3\* directly. Verified by hand. Severity remark.

### F6. Lemma A.4's Chebyshev form needs `|Q| κ B > 0` (remark)

The Chebyshev inequality behind the `O_p` statement compares with a threshold proportional to
`√(|Q| κ B)`; when that is `0` the sum is almost surely constant and the `O_p(0)` reading still
holds, but the inequality with `≥` fails at `t > 1`. Lean `lemma_A_4` assumes `|Q| κ B > 0`.
Verified in Lean (the statement) and by hand (the degenerate case). Severity remark.

### Checked and found correct

By hand: the rates of Theorems 3.4 (`D² K_w³ ∝ d_R² d_A⁵`), 3.5 (`d_A^{7/2} d_R^{3/2}/√N` and
`(d_A d_R)^{3/2}/(λ_N √N)`) and 3.6 (`d_A² d_R/√N` and `d_A³ d_R/√J`); the diagonal and
off-diagonal moment systems of Theorem 3.5; the partner count `κ = 4 d_A d_R` of Theorem 3.6;
and Step 4 of Theorem 3.6, where "A\ref{a:4}" is the printed A3 (additivity), which the strong
null gives with constant contributions.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 3.4 | `Measurable (Y a)` | the dependency graph is built from measurable functions of independent sources | regularity the paper's expressions presuppose |
| Theorem 3.4 | `MemLp (Y a) 4 P` | `E[Y_a⁴] ≤ L` presupposes a finite fourth moment | regularity |
| Theorem 3.4 | `q, p` fixed along the sequence | the rate constant `κ = 1/(q p (1-p))` | stated elsewhere (Section 2.1, "p and q are held fixed") |
| Theorem 3.4 | each experiment on its own probability space | none: a generalization of the common-space reading | not a restriction |
| Theorem 3.5 | `Measurable (Y a)`, `MemLp (Y a) 2 P` | integrability of `Y_{a₁} Y_{a₂} R` | implied by `E[Y_a⁴] ≤ L` and regularity |
| Theorem 3.5 | `c` solves `Σ c = u` | replaces `c = Σ⁻¹ u`; `isCalibrated_inv_mulVec` shows the paper's choice qualifies | weaker than the paper's (a generalization) |
| Theorem 3.6 | `Measurable (Y a)`, `MemLp (Y a) 2 P` | integrability in Step 1 | implied by `E[Y_a⁴] ≤ L` and regularity |
| Assumption A4\* | `Measurable (Y a)`, `MemLp (Y a) 2 P` for "A4\* implies A4" | A4 includes square integrability, which A4\* alone does not give | supplied by the theorems' moment conditions |
| Lemma A.4 | `0 < |Q| κ B` | the Chebyshev threshold is proportional to `√(|Q| κ B)` | degenerate case excluded (F6) |
| Theorem 3.3 | one probability space for the sequence | `TendstoInMeasure` needs one measure | stated (Section 2.1) |

## What is formalized

All in `ExperimentLib/Papers/Kurennoy/` unless noted; aliases are in `Paper.lean`.

| Label | Lean | Verdict | Severity |
|---|---|---|---|
| Assumptions A1 to A5, A3\*, A4\* | `Assumption1` (witness `assumption1_witness`), `Assumption2`, `Assumption3`, `Assumption3Star`, `Assumption4`, `Assumption4Star` (and `Assumption4Star.assumption4`), `Assumption5` | asStated | A3\*: remark (F5) |
| EARL at q = 1 (Section 3.2) | `earl_one_eq_erl`, `earl_one_eq` (`Examples.lean`) | asStated | none |
| Example (Section 3.2) | `example_gate`, `example_earl_unbiased`, `example_drop_biased` | asStated | none |
| Proposition 3.1 | `prop_3_1_a`, `prop_3_1_a_gate`, `variance_estCRV`, `variance_earlRV_le` (`Optimality.lean`) | asStated | none |
| Theorem 3.2 | `earl_bias_le` (`Bias.lean`), `earl_unbiased` (`Unbiased.lean`) | asStated | none |
| Remark 1 | `remark_1` | asStated | none |
| Theorem 3.3 | `earl_consistent`, `mse_earlRV_le` (`Consistency.lean`) | asStated | none |
| Theorem 3.4 | `earl_asymptotically_normal`, `earl_w1_le_rate`, `earl_w1_le` (`CLT.lean`) | asStated | remark (F1, F2) |
| Theorem 3.5 | `integral_vHat`, `isCalibrated_inv_mulVec` (`Variance.lean`) | partialProof | remark (F3, F4) |
| Theorem 3.6 | `variance_earlRV_strongNull` (`Variance.lean`) | partialProof | none |
| Lemma A.1 | `lemma_A_1_a`, `lemma_A_1_b` (`Moments.lean`) | asStated | none |
| Lemma A.2 | `abs_phi_le` | asStated | none |
| Lemma A.3 | `lemma_A_3` | asStated | none |
| Lemma A.4 | `lemma_A_4` | asStated | remark (F6) |

Supporting files: `Independence.lean` (A1 makes the cells independent; under A1 and A4\* the errors
and cells form one independent family; the unit errors have the overlap graph as a strong
dependency graph; A4\* implies A4), `Design.lean` (the moment identities (25): `E_phi`,
`E_phi_mul_Gsh`, `E_phi_mul_Fsh`).

Theorem 3.4 is stated as `E[f(t_N)] → E[f(Z)]` for every bounded continuous `f`, along a sequence
of experiments indexed by `n`, the `n`-th on its own probability space. Its finite-`N` form
`earl_w1_le_rate` gives `W₁(t_N, N(0,1)) ≤ C √(d_R⁴ d_A¹⁰ / N)` with an explicit `C`
(`cltConst`) whenever `δ < N Var(τ̂_EARL)`.

Theorem 3.5's estimator is `vHat`, with weights `rW` built from the paper's monomials `mOff` (8)
and `mDiag` (5) and a centered correction `corr`. The theorem holds for any family of correction
vectors that satisfy `Σ c = u` (`IsCalibrated`).

Subject-folder and ForMathlib additions (used here, general):
- `ExperimentLib/ForMathlib/Probability/Moments/CovarianceBound.lean`:
  `ProbabilityTheory.abs_covariance_le_half_add`, `|cov[X, Y]| ≤ (Var X + Var Y)/2`.
- `ExperimentLib/Probability/CentralLimitTheorem/DependencyGraphW1.lean`: a copy (Apache-2.0,
  with attribution) of sections 1 and 2 of PaperLib's
  `Probability/CentralLimitTheorem/NormalStein/DependencyGraphCLT.lean` at commit
  `73c76b4ba5589d4214cc55baeacc7d3984d29c86`, because that module does not build on this
  repository's Lean (several transitive imports fail with "Numeric projections are disallowed").
  Main result `w1_stdNormal_of_dependencyGraph_fourthMoment`. Remove in favour of the upstream
  module once it builds.
- `ExperimentLib/Probability/CentralLimitTheorem/DependencyGraph.lean`:
  `tendsto_of_tendsto_wassersteinEDist_one` (`W₁ → 0` implies weak convergence of probability
  measures on `ℝ`), `tendstoInDistribution_of_tendsto_wassersteinEDist_one`, and
  `wassersteinEDist_one_div_le` (the bound for a sum standardized by any `s > 0`).

## What is not formalized, and why

- **Assumption A6** (`paper_not_formalized`): its eigenvalue rate enters only the consistency
  step of Theorem 3.5, which is not formalized; its consequence that `Σ` is invertible enters
  the unbiasedness through `isCalibrated_inv_mulVec`.
- **Theorem 3.5, consistency and studentized CLT** (Steps 2 and 3): Step 2 needs a
  dependency count over pairs of pairs and Lemma A.4 (formalized); Step 3 needs a Slutsky
  theorem. Not attempted for lack of time; the verdict is `partialProof`.
- **Theorem 3.6, Steps 2 to 4**: the re-randomisation layer needs a product space for the `J`
  Monte Carlo draws and conditional variances given the data, then Slutsky for the size of the
  test. Not attempted; the verdict is `partialProof`.
- Section 4 (simulations) has no mathematical claims to formalize.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-16-kurennoy.txt` (terms `Slutsky`,
`TendstoInDistribution`, `wassersteinEDist`, `convergence in distribution`) and
`~/data/experiment-lib/logs/upstream-search/2026-12-16-kurennoy-depgraph.txt` (terms
`dependency.?graph`, `Ross`, `Baldi`, `local dependence`, `Stein`, `abs_covariance`,
`Horvitz.?Thompson variance`, `Harshaw`).

- Dependency-graph normal approximation in `W₁` with fourth moments (Ross 2011, Theorem 3.5;
  Chen and Shao; Baldi and Rinott): **present** in PaperLib,
  `ProbabilityTheory.NormalStein.w1_stdNormal_of_dependencyGraph_fourthMoment` in
  `PaperLib/Probability/CentralLimitTheorem/NormalStein/DependencyGraphCLT.lean`, but the module
  does not build here (build logs `~/data/experiment-lib/logs/kurennoy-paperlib-build.log` and
  `kurennoy-paperlib-build2.log`), so its sections 1 and 2 are copied to
  `ExperimentLib/Probability/CentralLimitTheorem/DependencyGraphW1.lean`.
- Bounded-summand dependency-graph CLTs: **partial**. Causalean's
  `stein_cdf_clt_of_depGraph` (`vendor/Causalean/Mathlib/Probability/SteinMethod/DepGraphCLT.lean`)
  and its standardized wrapper need almost surely bounded summands (Rinott's Kolmogorov bound);
  EARL's unit errors are only fourth-moment bounded.
- Strong dependency graph from functions of disjoint blocks of an independent family:
  **present**, `ProbabilityTheory.isStrongDependencyGraph_blockFactor` in
  `PaperLib/Probability/Independence/DependencyGraph.lean` (builds).
- `W₁` convergence implies weak convergence: **present** in TauCeti,
  `TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self`; the bridge to `Tendsto` of
  probability measures is ours (`tendsto_of_tendsto_wassersteinEDist_one`).
- `|cov| ≤ √(Var Var)`: **partial**. The PaperLib copy calls
  `ProbabilityTheory.abs_covariance_le_sqrt_variance_mul`, which is not in this Mathlib; we use
  the weaker `|cov| ≤ (Var + Var)/2`, which suffices, in `ForMathlib`.
- Variance of a sum as a double sum of covariances: **present**, Mathlib
  `ProbabilityTheory.covariance_fun_sum_fun_sum`.
- Chebyshev (Lemma A.4): **present**, Mathlib `ProbabilityTheory.meas_ge_le_variance_div_sq`.
- The ERL estimator of Harshaw et al.: **present**, `Bipartite.erl` in
  `ExperimentLib/Core/Model/BipartiteERL.lean`.
- Slutsky for Theorems 3.5 and 3.6: not used (those steps are not formalized). Candidates
  found: PaperLib `PolyaSlutsky.lean` and `StableSlutsky.lean`, and Causalean
  `Experimentation/DesignBased/Slutsky.lean`; their buildability was not checked.
- Calibrated (`Σ c = u`) unbiased variance estimators for bipartite designs: **absent** (terms
  `Horvitz.?Thompson variance`, `Harshaw` in the second log); proved here.

## Verification

Run on 2026-12-16 in the worktree `experiment-lib.kurennoy-earl`:

- `scripts/lake-locked.sh build ExperimentLib.Papers.Kurennoy.Paper`: "Build completed
  successfully (7289 jobs)", no `sorry`.
- `scripts/axcheck.sh Kurennoy`: "ok Kurennoy: 34/34 aliases" (only `propext`,
  `Classical.choice`, `Quot.sound`).
- `typos` on the paper folder, the new subject files, this note and the test: clean.
- `uv run -q --with pytest --with scipy --with numpy --with mpmath pytest
  tests/test_exact_kurennoy.py -q`: 11 passed. The test enumerates the A1 design exactly on a
  graph with four randomisation units and three analysis units, with `Fraction` arithmetic. It
  checks the moment identities (25) and `E[φ_a φ_b] = |D(a) ∩ D(b)|/(q p(1-p))`, Lemma A.2, the
  Example for three values of `α`, EARL = ERL at `q = 1`, Theorem 3.2(b) for an additive model,
  `E[V̂] = Var(τ̂_EARL)` with `c = Σ⁻¹ u` and discrete independent errors (Theorem 3.5), the
  strong-null variance identity of Theorem 3.6 Step 1 together with a model where it fails
  without the strong null, and the neighbourhood bound `max(1, d_A d_R)`.
- `scripts/check-outline-coverage.py --require --folder ExperimentLib/Papers/Kurennoy
  docs/notes/kurennoy-proof-check.md`: passes.
- Review (step 9): not yet done. The statement grades and proof sketches are for the reviewers.

## Upstream results used

- PaperLib `ProbabilityTheory.isStrongDependencyGraph_blockFactor`
  (`Probability/Independence/DependencyGraph.lean`).
- PaperLib `w1_stdNormal_of_dependencyGraph_fourthMoment`, copied (see "Upstream search").
- TauCeti `levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self` and Mathlib
  `LevyProkhorov.probabilityMeasureHomeomorph`.
- Mathlib `ProbabilityTheory.covariance_fun_sum_fun_sum`, `covariance_eq_sub`,
  `meas_ge_le_variance_div_sq`, `iIndepFun_iff_measure_inter_preimage_eq_mul`,
  `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`.
- Causalean `FiniteDesign` (expectations and covariances under the design) and this repo's
  `E_mul_of_disjoint` (`Statistics/DesignBased/Locality.lean`) and `Bipartite.erl`
  (`Core/Model/BipartiteERL.lean`).
