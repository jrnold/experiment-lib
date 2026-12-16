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

FINDINGS-PLACEHOLDER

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

FINDINGS-DETAIL-PLACEHOLDER

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|

## What is formalized

## What is not formalized, and why

## Upstream search

## Verification
