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

Every numbered result of the paper is proved in Lean as stated, except Theorem 3.5, whose first
claim alone is proved, and Theorem 3.6, which is not formalized. No claim is false. The findings
are remarks: a sharper constant and degenerate-case caveats that leave every conclusion intact.

- Proposition 3.1, Theorems 3.2 to 3.4, Remark 1, Lemmas A.1 to A.4, the Example of Section 3.2,
  the reduction of EARL to ERL at `q = 1`, and the assumptions, with the remarks that A4\*
  implies A4 and A3\* implies A2, are formalized as stated (`asStated`).
- Theorem 3.4 is proved in full, as a convergence in distribution along a sequence of experiments,
  each on its own probability space. The route is the paper's: a dependency-graph Wasserstein
  bound, Lemma A.3 for the moments, and the rate `d_R^4 d_A^10 = o(N)`. The Wasserstein bound is
  PaperLib's for strong dependency graphs (after Chen and Shao, and Baldi and Rinott); its
  constant `2√(2/π)` is smaller than the `√(26/π)` the paper takes from Ross (2011), which does
  not affect the result (F1).
- Theorem 3.5 is proved in part (`partialProof`): the exact unbiasedness `E[V̂] = Var(τ̂_EARL)`
  for every `N`, with the paper's `c = Σ⁻¹ u` when every `Σ` is invertible, and more generally for
  every correction vector that solves `Σ c = u`. It needs only A1, A3\*, A4\* and
  square-integrable outcomes (verified in Lean and in the mirror test, with a negative control).
  The consistency and studentized-CLT claims are not formalized (F3).
- Theorem 3.6 is not formalized (`paper_not_formalized`). Step 1 of its proof, the identity
  `Var(τ̂_EARL) = N⁻² ∑ E[φ_{a₁}φ_{a₂}] E[Y_{a₁}Y_{a₂}]` under the strong null, is proved
  (`variance_earlRV_strongNull`) and checked in the mirror test, but it is a proof step, not one
  of the theorem's conclusions.
- Remarks (all verified, none changes a conclusion): the closed dependency neighbourhood has size
  `max(1, d_A d_R)`, not `d_A d_R`; the count `κ ≤ 8 d_A² d_R²` in the proof of Theorem 3.5 needs
  `d_A d_R ≥ 1`; "A3\* implies A3" fails in the empty graph when `B₀ ≠ 0`.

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
      - choice: "which of the two printed forms of (9) defines EARL"
        reading: "the second, the sum over connections; the first, |D(a)| G_a (H~_a - p)/(q p(1-p)), equals it by algebra and is not formalized separately. For an isolated unit both ERL forms give 0 (Var(H_a) = 0 and division by 0 gives 0 in Lean), which agrees with the paper's convention H_a = G_a = 0"
        evidence: "(9) prints both forms joined by an equality; Section 2 sets the shares of an isolated unit to 0"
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

### F1. Theorem 3.4: a smaller constant in the normal approximation (remark)

The proof quotes Ross (2011, Theorem 3.5) as
`d_W ≤ D²/σ³ ∑ E|X|³ + √(26/π) D^{3/2}/σ² √(∑ E X⁴)`, which is Ross's eq. (3.8) as printed
(arXiv 1109.1880v1), so the citation is correct. We use instead the bound PaperLib proves for
strong dependency graphs (`DependencyGraphCLT.lean`, after Chen and Shao, and Baldi and
Rinott), whose second constant is `2√(2/π) ≈ 1.60`, smaller than `√(26/π) ≈ 2.88`. Its
hypothesis, a strong dependency graph, holds for the unit errors (`isStrongDependencyGraph_gerr`).
Either constant gives Theorem 3.4, so the difference does not affect the result. Severity
remark. Lean: `ExperimentLib.Probability.DependencyGraph.w1_stdNormal_of_dependencyGraph_fourthMoment`,
`earl_w1_le`.

### F2. Theorem 3.4: the neighbourhood size is `max(1, d_A d_R)` (remark)

The proof sets `D = d_R d_A` for the size of the closed dependency neighbourhood. The closed
neighbourhood contains the unit itself, so its size is at most `max(1, d_A d_R)`; when
`d_A d_R = 0` every unit is isolated, `τ̂_EARL = 0`, and A5 fails, so the theorem is unaffected.
Verified in Lean: `card_insert_neighborFinset_le`, `degBound`, and `degBound_sq_mul_le`, which
shows that `max(1, d_A d_R)² d_A³ ≤ d_A⁵ d_R²`, so the paper's rate is the one the bound needs.
Severity remark.

### F3. Theorem 3.5: the first claim alone is proved, for any calibrated correction (remark)

The unbiasedness of `V̂` uses only the moment equations `Σ c = u`; it does not need `Σ` to be
invertible, A5, A6, fourth moments, or A2 and A3 beyond what A3\* gives. Verified in Lean
(`integral_vHat`) and in the mirror test (`test_theorem_3_5_unbiased`, exact enumeration with
discrete independent errors; the negative control `test_theorem_3_5_uncalibrated_is_biased`
shows that a correction with `Σ c ≠ u` gives `E[V̂] ≠ Var(τ̂_EARL)`). With the paper's
`c = Σ⁻¹ u` the statement is `integral_vHat_inv`, which assumes that the monomial covariance
matrix `Σ` of every overlapping pair is invertible, a consequence of A6;
`isCalibrated_inv_mulVec` shows that `Σ⁻¹ u` then solves `Σ c = u`.

The Theorem 3.5 aliases are graded `weaker` for two reasons: only the first of the theorem's
three conclusions, `E[V̂] = Var(τ̂_EARL)`, is proved (the consistency `V̂/Var → 1` and the
studentized CLT are not), and A6 enters only through its consequence, that `c` solves `Σ c = u`
(or that each `Σ` is invertible). Severity remark.

### F4. Theorem 3.5, Step 2: `κ ≤ 8 d_A² d_R²` needs `d_A d_R ≥ 1` (remark)

The proof bounds the number of correlated partners by `2 · 2(Δ + 1)Δ ≤ 8Δ²` with `Δ = d_A d_R`;
the second inequality is `4Δ² + 4Δ ≤ 8Δ²`, true iff `Δ ≥ 1`, which holds whenever the graph has
a connection. Verified by hand. Severity remark. (Step 2 is not formalized.)

### F5. "A3\* implies A3" fails in the empty graph (remark)

The text after A3\* says A3\* is the special case of A3 with coefficients constant within
`D(a)`, hence implies A3. With no randomisation units (`M = 0`) an additive function is `0`, so
`e_a = B₀ ≠ 0` satisfies A3\* but not A3. With `M ≥ 1` the implication holds (spread `B₀` over
the units). Nothing in the paper uses the degenerate case; our Theorem 3.5 works from A3\*
directly. Verified by hand. The paper's other remark, that A3\* implies A2, holds and is proved
(`Assumption3Star.assumption2`). Severity remark.

### Checked and found correct

By hand: the rates of Theorems 3.4 (`D² K_w³ ∝ d_R² d_A⁵`), 3.5 (`d_A^{7/2} d_R^{3/2}/√N` and
`(d_A d_R)^{3/2}/(λ_N √N)`) and 3.6 (`d_A² d_R/√N` and `d_A³ d_R/√J`); the diagonal and
off-diagonal moment systems of Theorem 3.5; the partner count `κ = 4 d_A d_R` of Theorem 3.6;
and Step 4 of Theorem 3.6, where "A\ref{a:4}" is the printed A3 (additivity), which the strong
null gives with constant contributions. Lemma A.4 also holds when `|Q| κ B = 0`: every `η_π` then
has variance `0`, the sum is almost surely `0`, and the Lean statement, whose event uses a strict
inequality, covers this case without a positivity hypothesis.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 3.4 | `Measurable (Y a)` | the dependency graph is built from measurable functions of independent sources | regularity the paper's expressions presuppose |
| Theorem 3.4 | `MemLp (Y a) 4 P` | `E[Y_a⁴] ≤ L` presupposes a finite fourth moment | regularity |
| Theorem 3.4 | `q, p` fixed along the sequence | the rate constant `κ = 1/(q p (1-p))` | stated elsewhere (Section 2.1, "p and q are held fixed") |
| Theorem 3.4 | each experiment on its own probability space | none: a generalization of the common-space reading | not a restriction |
| Theorem 3.5 | `Measurable (Y a)`, `MemLp (Y a) 2 P` | integrability of `Y_{a₁} Y_{a₂} R` | implied by `E[Y_a⁴] ≤ L` and regularity |
| Theorem 3.5 | `c` solves `Σ c = u` (`integral_vHat`) | replaces `c = Σ⁻¹ u`; `isCalibrated_inv_mulVec` shows the paper's choice qualifies | weaker than the paper's (a generalization) |
| Theorem 3.5 | each `Σ` of an overlapping pair invertible (`integral_vHat_inv`) | so that `c = Σ⁻¹ u` solves `Σ c = u` | a consequence of A6, which replaces it |
| Theorem 3.6, Step 1 (`variance_earlRV_strongNull`, not an alias) | `Measurable (Y a)`, `MemLp (Y a) 2 P` | integrability in Step 1 | implied by `E[Y_a⁴] ≤ L` and regularity |
| Assumption A4\* | `Measurable (Y a)`, `MemLp (Y a) 2 P` for "A4\* implies A4" | A4 includes square integrability, which A4\* alone does not give | supplied by the theorems' moment conditions |
| Lemma A.4 | the event uses a strict inequality, threshold `t √(#Q κ B)/n²` less than the absolute deviation | with a non-strict one the bound fails at `t > 1` when `#Q κ B = 0`, so a hypothesis `#Q κ B > 0` would be needed | a reading of `O_p`; no extra hypothesis |
| Proposition 3.1(a) | the quantified probability space `Ω` lives in the universe `Type u` of `R` (`prop_3_1_a`, `prop_3_1_a_gate`) | Lean quantifies over types in one universe | harmless: the witness model `Ω₀ R` for the "only if" lives in `Type u` |
| EARL (eq. (9)) | defined by its second form, the sum over connections | the first form, through `G_a` and `H̃_a`, is equal by algebra | a reading (outline); isolated units give `0` in both, as in the paper |
| Theorem 3.3 | one probability space for the sequence | `TendstoInMeasure` needs one measure | stated (Section 2.1) |

## What is formalized

All in `ExperimentLib/Papers/Kurennoy/` unless noted; aliases are in `Paper.lean`.

| Label | Lean | Verdict | Severity |
|---|---|---|---|
| Assumptions A1 to A5, A3\*, A4\* | `Assumption1` (witness `assumption1_witness`), `Assumption2`, `Assumption3`, `Assumption3Star` (and `Assumption3Star.assumption2`, A3\* implies A2), `Assumption4`, `Assumption4Star` (and `Assumption4Star.assumption4`), `Assumption5` | asStated | A3\*: remark (F5) |
| EARL at q = 1 (Section 3.2) | `earl_one_eq_erl`, `earl_one_eq` (`Examples.lean`) | asStated | none |
| Example (Section 3.2) | `example_gate`, `example_earl_unbiased`, `example_drop_biased` | asStated | none |
| Proposition 3.1 | `prop_3_1_a`, `prop_3_1_a_gate`, `variance_estCRV`, `variance_earlRV_le` (`Optimality.lean`) | asStated | none |
| Theorem 3.2 | `earl_bias_le` (`Bias.lean`), `earl_unbiased` (`Unbiased.lean`) | asStated | none |
| Remark 1 | `remark_1` | asStated | none |
| Theorem 3.3 | `earl_consistent`, `mse_earlRV_le` (`Consistency.lean`) | asStated | none |
| Theorem 3.4 | `earl_asymptotically_normal`, `earl_w1_le_rate`, `earl_w1_le` (`CLT.lean`) | asStated | remark (F1, F2) |
| Theorem 3.5 | `integral_vHat`, `integral_vHat_inv`, `isCalibrated_inv_mulVec` (`Variance.lean`) | partialProof | remark (F3, F4) |
| Lemma A.1 | `lemma_A_1_a`, `lemma_A_1_b` (`Moments.lean`) | asStated | none |
| Lemma A.2 | `abs_phi_le` | asStated | none |
| Lemma A.3 | `lemma_A_3` | asStated | none |
| Lemma A.4 | `lemma_A_4` | asStated | none |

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
vectors that satisfy `Σ c = u` (`IsCalibrated`); `integral_vHat_inv` states it for the paper's
`cOffInv` and `cDiagInv`, `c = Σ⁻¹ u`.

Subject-folder and ForMathlib additions (used here, general):
- `ExperimentLib/Probability/CentralLimitTheorem/DependencyGraphW1.lean`: a copy (Apache-2.0,
  with attribution) of sections 1 and 2 of PaperLib's
  `Probability/CentralLimitTheorem/NormalStein/DependencyGraphCLT.lean` at commit
  `73c76b4ba5589d4214cc55baeacc7d3984d29c86`, because that module does not build on this
  repository's Lean (several transitive imports fail with "Numeric projections are disallowed").
  Its covariance step calls PaperLib's `abs_covariance_le_sqrt_variance_mul`, as upstream does.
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
- **Theorem 3.6** (`paper_not_formalized`): both conclusions, `V̂_RI / Var(τ̂_EARL) → 1` and the
  asymptotic size of the test, need the re-randomisation layer: a product space for the `J`
  Monte Carlo draws, conditional variances given the data, and Slutsky for the size. Not
  attempted. Step 1 of the proof, the variance under the strong null, is proved as
  `variance_earlRV_strongNull` (`Variance.lean`) and named in the `paper_not_formalized`
  docstring; it is a proof step, not a conclusion, so it carries no alias.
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
- `|cov| ≤ √Var √Var` (covariance Cauchy–Schwarz): **present** in PaperLib,
  `ProbabilityTheory.abs_covariance_le_sqrt_variance_mul` in
  `PaperLib/Statistics/Dependence/Correlation.lean:111` (builds here). Used by the copied
  `DependencyGraphW1.lean`, as upstream does, and by `lemma_A_4`. The first search missed it
  because `find-upstream.py` matches whole words and the term `abs_covariance` is only a prefix
  of the name; the reviewer's search (log
  `~/data/experiment-lib/logs/upstream-search/2026-12-16-kurennoy-review.txt`, followed by
  `rg 'abs_covariance_le|covariance_le_sqrt'`) found it. PaperLib also has
  `MeasureTheory.abs_covariance_le_sqrt_variance_mul_sqrt_variance`
  (`MeasureTheory/Integral/StrongLogConcave/BrascampLiebExt.lean:98`). Mathlib has none.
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

## Statement grades

Written by the step-9 back-translation reviewer (fresh context, Lean only), then adjusted
for the review fixes: `thm_3_6_step_1` removed (Theorem 3.6 is now `paper_not_formalized`),
`assumption_A3_star_imp_A2` and `thm_3_5_unbiased_inv` added, and `lemma_A_4_alias` revised
for the strict inequality.

```yaml
- alias: assumption_A1
  label: "Assumption A1"
  grade: matched
  back_translation: |
    For q, p in (0,1), a measure P and families S, Z : Ω → (R → Bool): every coordinate S_r, Z_r is
    measurable; the S_r are mutually independent, the Z_r are mutually independent; P(S_r = 1) = q
    and P(Z_r = 1) = p for every r; and the vectors S and Z are independent. This is the paper's
    "S_r iid Bernoulli(q), Z_r iid Bernoulli(p), S independent of Z". Measurability is what "random
    variable" presupposes. No probability-measure hypothesis is built in (it is added where needed).
- alias: assumption_A2
  label: "Assumption A2"
  grade: matched
  back_translation: |
    For every a, with f = e_a: (i) f(s,z) = f(s',z') whenever s_r = s'_r and z_r = z'_r for all
    r in D(a); (ii) f(s,z) = f(s,z') whenever z_r = z'_r for all r in D(a) with s_r = 1 (the s
    vector is the same on both sides). This is the paper's locality and exclusion of would-be
    assignments, word for word.
- alias: assumption_A3
  label: "Assumption A3"
  grade: matched
  back_translation: |
    For every a there are reals β_{r,j}, r in R, j = 0..3, such that for all (s,z),
    e_a(s,z) = ∑_{r in R} (β_{r,0} + β_{r,1}(1 - s_r) + β_{r,2} s_r z_r + β_{r,3} s_r (1 - z_r)).
    Identical to the paper's A3 (sum over all M randomisation units).
- alias: assumption_A3_star
  label: "Assumption A3*"
  grade: matched
  back_translation: |
    For every a there are B_0, B_1, B_2 with e_a(s,z) = B_0 + B_1 G_a + B_2 F_a for all (s,z),
    G_a = |D(a)|⁻¹ ∑_{r in D(a)} s_r and F_a = |D(a)|⁻¹ ∑_{r in D(a)} s_r z_r, with G_a = F_a = 0
    when D(a) is empty. For an isolated unit the Lean form lets B_1, B_2 be arbitrary but they
    multiply zero, so it is equivalent to the paper's convention B_1 = B_2 = 0. Matches.
- alias: assumption_A3_star_imp_A2
  label: "Assumption A3*"
  grade: matched
  back_translation: |
    If every e_a has the form B_0 + B_1 G_a + B_2 F_a (A3*), then A2 holds: each e_a depends only
    on the cells of D(a), and e_a(s, z) = e_a(s, z') whenever z_r = z'_r for every r in D(a) with
    s_r = 1. This is the paper's remark after A3* that A3* implies A2, with no extra hypothesis.
- alias: assumption_A4
  label: "Assumption A4"
  grade: matched
  back_translation: |
    Every Y_a is square integrable, and for a ≠ a' and every configuration c,
    E[ε_a ε_a' | (S,Z) = c] = E[ε_a | (S,Z) = c] E[ε_a' | (S,Z) = c], with ε_a = Y_a - e_a(S,Z).
    Matches the paper's A4 (the conditional mean is the average over the cell, a well-defined
    conditional expectation under A1).
- alias: assumption_A4_star
  label: "Assumption A4*"
  grade: matched
  back_translation: |
    The errors ε_a (a in A) are mutually independent, and the random vector (ε_a)_a is independent
    of the configuration (S,Z). With S independent of Z from A1 this is exactly joint independence
    of {ε_a}, S and Z (as three blocks; coordinatewise it is the same given A1's iid structure).
- alias: assumption_A4_star_imp
  label: "Assumption A4*"
  grade: regularity
  back_translation: |
    Under A1, if every Y_a is measurable and square integrable and A4* holds, then A4 holds. The
    paper states this implication in the paragraph after A4* (for outcomes with bounded fourth
    moments). The Lean version adds measurability and square integrability of Y_a, which A4 itself
    presupposes (A4 includes square integrability) and which the paper's settings supply.
- alias: assumption_A5
  label: "Assumption A5"
  grade: matched
  back_translation: |
    For real sequences N_n and V_n: there is δ > 0 with δ < N_n V_n for all sufficiently large n.
    Matches "N Var(τ̂_EARL) > δ for all sufficiently large N" (the Lean is the abstract predicate on
    the two sequences; the use sites instantiate V_n as the EARL variance).
- alias: earl_at_q_one
  label: "EARL at q = 1 (Section 3.2)"
  grade: matched
  back_translation: |
    For 0 < p < 1, any graph D, any configuration c in which every s_r = 1, and any outcome vector
    y: EARL(q = 1, p; D, c, y) = ERL(y) where ERL is `Bipartite.erl` for the design "all units
    allocated, Z_r iid Bernoulli(p)" with exposure H_a = |D(a)|⁻¹ ∑_{r in D(a)} z_r, i.e.
    N⁻¹ ∑_a (H_a - E H_a)/Var(H_a) · y_a, with the division-by-zero convention for isolated units
    (H_a = 0, term 0). This is the first form of eq. (6) and the paper's "setting q = 1 in (9)
    formally recovers ERL". The isolated-unit convention agrees with the paper's.
- alias: earl_at_q_one_weights
  label: "EARL at q = 1 (Section 3.2)"
  grade: matched
  back_translation: |
    For every p, graph, configuration with all s_r = 1 and y: EARL(q = 1) = N⁻¹ ∑_a
    (∑_{r in D(a)} (z_r - p)/(p(1-p))) y_a. The second form of the ERL display (eq. (6)).
- alias: example_sec_3_2_gate
  label: "Example (Section 3.2)"
  grade: matched
  back_translation: |
    Under A1, for any real α and graph, with the outcome function y_a(s,z) = ∑_{r in D(a)}
    (α(1 - s_r) + s_r z_r) used as Y_a(ω) = y_a(S,Z), the conditional mean is y_a itself and
    GATE = N⁻¹ ∑_a |D(a)|. Matches the Example.
- alias: example_sec_3_2_earl
  label: "Example (Section 3.2)"
  grade: matched
  back_translation: |
    In the same model, E[τ̂_EARL] = GATE for every α (A1 only). Matches.
- alias: example_sec_3_2_drop
  label: "Example (Section 3.2)"
  grade: matched
  back_translation: |
    In the same model, E[τ̂_drop] = q · GATE for every α, where τ̂_drop = N⁻¹ ∑_a ∑_{r in D(a)}
    s_r (Z_r - p)/(p(1-p)) Y_a, the class-(11) estimator with c(s) = s. Matches (eq. (10)).
- alias: prop_3_1_a_mean
  label: "Proposition 3.1"
  grade: matched
  back_translation: |
    Fix a graph with at least one connection, q, p in (0,1) and w : {0,1} → ℝ. Then [for every
    probability space (in universe u) with S, Z, Y such that A1, A2, A4 and the second-moment
    exclusion hold, E[τ̂_c] = E[τ̂_EARL]] iff q w(1) = 1. The second-moment exclusion is
    `E[Y_a² | S,Z]` excludes would-be assignments, as in the proposition. The universe restriction
    on the quantified probability space is immaterial (the witness model lives in universe u too).
- alias: prop_3_1_a_unbiased
  label: "Proposition 3.1"
  grade: matched
  back_translation: |
    Same setting; [for every model with A1, A2, A3, A4 and the second-moment exclusion,
    E[τ̂_c] = GATE] iff q w(1) = 1. The paper's "in particular, under the conditions of
    Theorem 3.2(b)" (A1, A2, A3, integrability, here supplied by A4) "unbiased for GATE iff
    q c(1) = 1".
- alias: prop_3_1_b
  label: "Proposition 3.1"
  grade: matched
  back_translation: |
    Under A1, A2(ii) for every a, A4 and the second-moment exclusion, for every w with
    q w(1) = 1: Var(τ̂_c) = Var(τ̂_EARL) + w(0)² Var(τ̂_U) with τ̂_U the class-(11) estimator with
    c(s) = 1 - s. Matches; Lean needs only A2(ii), not locality, so it proves slightly more.
- alias: prop_3_1_b_le
  label: "Proposition 3.1"
  grade: matched
  back_translation: |
    Same hypotheses: Var(τ̂_EARL) ≤ Var(τ̂_c), with equality iff w(0) = 0 or Var(τ̂_U) = 0.
    Matches the "consequently" sentence.
- alias: thm_3_2_a
  label: "Theorem 3.2"
  grade: matched
  back_translation: |
    Under A1, A2, integrable Y_a, and any real K such that for all x, y in (0,1),
    |∂³μ/∂x²∂y (x,y)| + |∂³μ/∂x∂y² (x,y)| ≤ K (partials are `deriv` in the named variable, taken
    in the order ∂y, then ∂x, then ∂x or ∂y, which is the mixed third derivative of the
    polynomial μ), we have |E[τ̂_EARL] - GATE| ≤ K. Taking K = the supremum (finite, since μ is a
    polynomial) gives the paper's bound, and every K is allowed, so the two are equivalent.
- alias: thm_3_2_b
  label: "Theorem 3.2"
  grade: matched
  back_translation: |
    Under A1, A2, A3 and integrable Y_a: E[τ̂_EARL] = GATE. Matches.
- alias: remark_1_unbiased
  label: "Remark 1"
  grade: matched
  back_translation: |
    Under A1, A2, A3, integrable Y_a: for every a, E[φ_a Y_a] = γ_a = μ_a(1,1) - μ_a(1,0).
    Matches the remark (each γ̂_a unbiased for γ_a under A1 to A3).
- alias: thm_3_3
  label: "Theorem 3.3"
  grade: matched
  back_translation: |
    A sequence (index n) of finite experiments on one probability space with fixed q, p: for each
    n, A1, A2, A3, A4 hold; E[Y_a²] ≤ L for all n, a; and d_R d_A³ / N_n → 0. Then
    τ̂_EARL,n - GATE_n → 0 in probability. Matches (when a graph has no edge both sides are zero,
    so allowing N_n bounded in that case is harmless).
- alias: thm_3_3_mse
  label: "Theorem 3.3"
  grade: side result
  back_translation: |
    Under A1, A2, A3, A4 and E[Y_a²] ≤ L for all a, for a single experiment,
    E[(τ̂_EARL - GATE)²] ≤ 4 K_w² L d_A d_R / N. This is the proof's display (eq. (O)) before the
    asymptotics, not a statement of the theorem.
- alias: thm_3_4
  label: "Theorem 3.4"
  grade: regularity
  back_translation: |
    A sequence of experiments, the n-th on its own probability space (P_n probability measures),
    q, p fixed: A1; each Y_a measurable with E[Y_a⁴] ≤ L; A2, A3, A4*; A5 for (N_n, Var τ̂_EARL,n);
    and d_R⁴ d_A¹⁰ / N_n → 0. Then for every bounded continuous f, E f(t_n) → E f(Z), Z ~ N(0,1),
    where t_n = (τ̂_EARL - GATE)/√Var(τ̂_EARL), i.e. t_n → N(0,1) in distribution. Separate
    probability spaces per n are more general than a common space, so no hypothesis is stronger
    than the paper's except measurability of Y_a (presupposed by "random variable").
- alias: thm_3_4_rate
  label: "Theorem 3.4"
  grade: side result
  back_translation: |
    Single experiment under A1, A2, A3, A4*, measurable Y_a with E[Y_a⁴] ≤ L and
    δ < N Var(τ̂_EARL): W_1(law of t, N(0,1)) ≤ C √(d_R⁴ d_A¹⁰ / N), with C an explicit function of
    q, p, L, δ. The finite-N bound the proof's last display yields (with a sharper constant).
- alias: thm_3_4_w1
  label: "Theorem 3.4"
  grade: side result
  back_translation: |
    Single experiment under A1, A2, A3, A4*, measurable Y_a with finite fourth moments and
    Var(τ̂_EARL) > 0: W_1(law of t, N(0,1)) ≤ 2√(2/π) D^{3/2} √(∑_a (2K_w)⁴ E Y_a⁴)/σ² +
    D² ∑_a (2K_w)³ E|Y_a|³ / σ³ with σ = N √Var, D = max(1, d_A d_R). The first display of the
    paper's proof (dependency-graph Wasserstein bound) with Lemma A.3 substituted.
- alias: thm_3_5_unbiased
  label: "Theorem 3.5"
  grade: weaker
  back_translation: |
    Under A1, A3*, A4*, measurable square-integrable Y_a, and correction vectors c(a1,a2)
    (8-dimensional, for overlapping a1 ≠ a2) and c(a,a) (5-dimensional, for non-isolated a) that
    each solve Σ c = u (Σ the design covariance matrix of the monomials, u selecting the last
    monomial): E[V̂] = Var(τ̂_EARL), where V̂ = N⁻² ∑∑ Y_{a1} Y_{a2} R_{a1,a2} with R = 0 on
    disjoint pairs and φφ - cᵀ(m - E m) otherwise. This is the first claim of Theorem 3.5
    (exact unbiasedness for every N). Not proved: V̂/Var → 1 and the studentized CLT. The
    hypotheses A5, the rate condition and fourth moments are dropped (not needed for this
    claim), and invertibility of Σ (A6) is replaced by "c solves Σ c = u", which Σ⁻¹u does when
    Σ is invertible. Replacing A6 by a consequence and proving one of three conclusions: weaker.
- alias: thm_3_5_unbiased_inv
  label: "Theorem 3.5"
  grade: weaker
  back_translation: |
    Under A1, A3*, A4*, measurable square-integrable Y_a, and the condition that the design
    covariance matrix Σ of the monomial vector of every overlapping pair (8 monomials for
    a1 ≠ a2, 5 for a1 = a2 with D(a) nonempty) has a unit determinant: E[V̂] = Var(τ̂_EARL) for
    the estimator (18)-(19) with c = Σ⁻¹ u. This is the first claim of Theorem 3.5 with the
    paper's own correction. A6 is replaced by its consequence, invertibility of each Σ, and the
    consistency and studentized-CLT claims are not proved: weaker.
- alias: thm_3_5_inv
  label: "Theorem 3.5"
  grade: side result
  back_translation: |
    If the design covariance matrix Σ of a monomial vector m has a unit determinant (is
    invertible), then c = Σ⁻¹ u solves Σ c = u. Links the paper's choice of c to the calibration
    hypothesis of `integral_vHat`; not a version of the theorem.
- alias: lemma_A_1_a_alias
  label: "Lemma A.1"
  grade: matched
  back_translation: |
    Under A1 and A4, for a ≠ a' and every configuration c: E[Y_a Y_a' | (S,Z) = c] =
    e_a(c) e_a'(c). Matches Lemma A.1(a) (an a.s. identity of random variables, here at every cell).
- alias: lemma_A_1_b_alias
  label: "Lemma A.1"
  grade: matched
  back_translation: |
    Under A1, A2, A3, A4, for any a, a' with D(a) ∩ D(a') = ∅ (a = a' allowed exactly when D(a) is
    empty): E[(φ_a Y_a - γ_a)(φ_a' Y_a' - γ_a')] = 0. Matches Lemma A.1(b).
- alias: lemma_A_2
  label: "Lemma A.2"
  grade: matched
  back_translation: |
    For q positive and p strictly between 0 and 1, any graph, unit a and configuration c: |φ_a(c)| ≤ K_w =
    d_A/(q p (1-p)). Matches (q below 1 is not needed).
- alias: lemma_A_3_alias
  label: "Lemma A.3"
  grade: matched
  back_translation: |
    Under A1, A2, A3 and E|Y_a|^K < ∞ for every a (K ≥ 1 natural), for each natural k with
    1 ≤ k ≤ K: E|φ_a Y_a - γ_a|^k ≤ (2K_w)^k E|Y_a|^k. Matches Lemma A.3.
- alias: lemma_A_4_alias
  label: "Lemma A.4"
  grade: matched
  back_translation: |
    Let η_π (π in a finite Q) be square integrable with E η_π² ≤ B, each with nonzero covariance
    with at most κ of the η_ρ, and n > 0 real. Then for every t > 0,
    P( |n⁻² ∑ (η_π - E η_π)| > t √(|Q| κ B)/n² ) ≤ 1/t². This is the explicit Chebyshev form of
    the paper's "= O_p(√(|Q| κ B)/n²)" (any n ≥ 1 in the paper; real n > 0 here), with no extra
    hypothesis; the strict inequality covers the degenerate case |Q| κ B = 0, where the sum is
    almost surely 0. (Revised after review: the reviewed version used a non-strict inequality
    and assumed |Q| κ B > 0, graded regularity.)
```

## Proof sketches

Written by the step-9 re-derivation reviewer, then adjusted for the review fixes (A3\* implies
A2, `integral_vHat_inv`, Theorem 3.6 not formalized, and Lemma A.4's strict inequality).

```yaml
- label: "Assumption A1"
  sketch: |
    A1 is the structure `Assumption1`: `q, p ∈ (0, 1)`, measurable coordinates, `iIndepFun` for the
    `S_r` and for the `Z_r`, `P(S_r = 1) = q`, `P(Z_r = 1) = p`, and `IndepFun S Z`. Its main
    consequence is `measureReal_cfg_preimage`: `P(S = s, Z = z) = ∏ᵣ q^{sᵣ}(1-q)^{1-sᵣ}
    p^{zᵣ}(1-p)^{1-zᵣ}`, so the pair `(S, Z)` has the product law of independent cells and every
    configuration has positive probability (`wt_pos`). The witness `assumption1_witness` takes the
    sample space `R ⊕ R → Bool` with the product Bernoulli measure (`FiniteDesign.toMeasure` of
    `prodDesign`) and reads `S` off the left and `Z` off the right coordinates; independence
    comes from `iIndepFun_prodDesign_eval` and `indepFun_prodDesign_of_depends_on_disjoint_blocks`.
- label: "Assumption A2"
  sketch: |
    A2 is a definition, `Assumption2 D e`: for every `a`, `IsLocal (D a) (e a)` (A2(i): `e_a`
    reads only the cells of `D(a)`) and `ExclWouldBe (D a) (e a)` (A2(ii): same allocation, and
    the same assignments on the allocated units of `D(a)`, give the same value). `e` is the
    elementary conditional mean `eOf`, the average of `Y_a` over the event `{(S, Z) = c}`, which
    has positive probability under A1. Nothing is proved here; the consequences are used in
    `muA_zero_left` (`μ_a(0, ·)` is constant) and `E_unalloc_mul_eq_zero`.
- label: "Assumption A3"
  sketch: |
    A3 is a definition: `Additive (e a)` says `e_a(c) = ∑ᵣ contrib (β r) (c r)` with
    `contrib β (s, z) = β₀ + β₁(1-s) + β₂ s z + β₃ s(1-z)`. The consequence used throughout is
    `gammaA_of_additive`: for additive `f`, `γ_f = μ_f(1,1) - μ_f(1,0) = ∑ᵣ (β_{r,2} - β_{r,3})`,
    obtained cell by cell from the product design (`muA_of_additive`).
- label: "Assumption A3*"
  sketch: |
    A3* is a definition: `∀ a, ∃ B, e_a(c) = B₀ + B₁ G_a(c) + B₂ F_a(c)`, with `Gsh` and `Fsh`
    the shares of `D(a)` that participate and that participate and are treated (zero for an
    isolated unit). Lean shows `G_a` and `F_a` are additive (`Gsh_additive`, `Fsh_additive`,
    coefficients `betaG`, `betaF`), local (`Gsh_isLocal`, `Fsh_isLocal`) and exclude would-be
    assignments (`exclWouldBe_Fsh`), which is why `Y_a = F_a` is the witness model in
    Proposition 3.1(a). `Assumption3Star.assumption2` proves the paper's remark that A3* implies
    A2: `G_a` and `F_a` are local, `G_a` reads no assignment, and `F_a` reads `z_r` only where
    `s_r = 1` (`exclWouldBe_Fsh`). The remark that A3* implies A3 is not proved; it fails when
    there are no randomisation units and `B₀ ≠ 0`, since an additive function on an empty index
    set is `0`.
- label: "Assumption A4"
  sketch: |
    A4 is a definition, `Assumption4`: every `Y_a` is in `L²` and, for `a ≠ a'` and every
    configuration `c`, the conditional mean of `ε_a ε_{a'}` given `(S, Z) = c` equals the product
    of the conditional means, where `ε_a = Y_a - e_a(S, Z)` (`err`). Its use is Lemma A.1(a).
- label: "Assumption A4*"
  sketch: |
    A4* is `Assumption4Star`: the errors are `iIndepFun` and the vector of errors is independent
    of the configuration `(S, Z)`. `Assumption4Star.assumption4` shows A4* implies A4 for
    measurable `L²` outcomes: `condMean_of_indepFun` says that under A1 the conditional mean of
    a variable independent of `(S, Z)` is its mean, so both sides of A4 become `E[ε_a ε_{a'}]`
    and `E[ε_a] E[ε_{a'}]`, which agree by pairwise independence of the errors.
- label: "Assumption A5"
  sketch: |
    A5 is a definition along a sequence of experiments, `Assumption5 N V`: there is `δ > 0` with
    `δ < N n · V n` for all large `n`, where `N n` is the number of analysis units and `V n` the
    variance of `τ̂_EARL`. It feeds the rate in Theorem 3.4 through `1/V ≤ N/δ`.
- label: "EARL at q = 1 (Section 3.2)"
  sketch: |
    `earl_one_eq` is the weight identity: with every `S_r = 1` and `q = 1`, `wEarl 1 = 1`, so
    `φ_a = ∑_{r ∈ D(a)} Z̃_r`. `earl_one_eq_erl` then compares with `Bipartite.erl` (Harshaw et al.)
    under the Bernoulli(`p`) design: `E[H_a] = p` (`fullDes_E_Hsh`) and `Var(H_a) = p(1-p)/|D(a)|`
    (`fullDes_Var_Hsh`, from `fullDes_E_centered_sq`), so `(H_a - E H_a)/Var(H_a) =
    ∑_{r ∈ D(a)} (Z_r - p)/(p(1-p))` by `field_simp`; an isolated unit gives `0` on both sides.
    Lean defines EARL by the second form of eq. (9), the sum over connections, so the equality
    of the two printed forms (through `G_a` and `H̃_a`) is not part of the formalization.
- label: "Example (Section 3.2)"
  sketch: |
    The outcome `exY α D a (s, z) = ∑_{r ∈ D(a)} (α(1-s_r) + s_r z_r)` is additive with
    coefficients `(0, α, 1, 0)` on `D(a)` and `0` elsewhere (`exY_eq_sum_contrib`), so
    `gammaA_of_additive` gives `γ_a = |D(a)|` and hence the GATE (`example_gate`). Under A1, A2
    (`assumption2_exY`) and additivity, `earl_unbiased` gives `E[τ̂_EARL] = GATE` for every `α`
    (`example_earl_unbiased`). For `τ̂_drop`, `integral_estCRV_eq` (a corollary of the decomposition
    `estC_eq`, `τ̂_c = q c(1) τ̂_EARL + c(0) τ̂_U`, and `E[τ̂_U] = 0`) with `c(s) = s` gives
    `E[τ̂_drop] = q · GATE` (`example_drop_biased`).
- label: "Proposition 3.1"
  sketch: |
    The class splits as `τ̂_c = q c(1) τ̂_EARL + c(0) τ̂_U` (`estC_eq`, decomposition (39)). The
    removal step `E_unalloc_mul_eq_zero` says `E[(1 - S_r) Z̃_r k] = 0` whenever `k` does not read
    `Z_r` on `{S_r = 0}`; with A2(ii) this gives `E[τ̂_U] = 0` (`integral_tauU`), and with
    Lemma A.1(a) for `a ≠ a'` plus the second-moment exclusion for `a = a'` it gives
    `E[τ̂_U τ̂_EARL] = 0` (`integral_tauU_mul_earlRV`). Then `variance_estCRV` is `variance_add` with
    a zero covariance, and `variance_earlRV_le` is nonnegativity of `c(0)² Var(τ̂_U)`. For (a),
    `integral_estCRV_eq` gives `E[τ̂_c] = q c(1) E[τ̂_EARL]` and the converse uses the model
    `Y_a = F_a` on the canonical space (`assumption1_witness`, `assumption4_comp_cfg`,
    `secondMomentExcl_comp_cfg`), where `E[τ̂_EARL] > 0` (`integral_earlRV_Fsh_pos`). The Lean
    proof of (b) uses A2(ii) but not A2(i).
- label: "Theorem 3.2"
  sketch: |
    Part (b) is Remark 1 summed over `a`: `earl_unbiased` rewrites `E[τ̂_EARL]` as `N⁻¹ ∑_a
    E_design[φ_a e_a]` (`integral_earlRV`, a tower identity under A1) and applies `remark_1`. Part
    (a), `earl_bias_le`, follows the paper's mean-value route but replaces its Horvitz–Thompson
    tilt: `μ` is a separable polynomial `∑ₖ aₖ(x) bₖ(y)` (`muBar_eq_sepF`), the score identity
    `eval_derivative_polyZ` and `E_score_mul_eq` (which uses A2(i) and A2(ii)) give
    `E[τ̂_EARL] = q⁻¹ ∂μ/∂y(q, p)` (`integral_earlRV_eq_pdY`), and `muA_zero_left` gives that
    `μ(0, ·)` is constant. `abs_sub_le_of_sep` then runs Steps 2 to 4: three applications of
    `exists_hasDerivAt_eq_slope`, the last along the segment from `(x̃, p)` to `(η, ξ)`, with
    both increments at most `1` in absolute value. The statement is for every `K` bounding
    `|μ_xxy| + |μ_xyy|` on `(0,1)²`.
- label: "Remark 1"
  sketch: |
    `integral_phi_mul_eq_gammaA` reduces `E[φ_a Y_a]` to `E_design[φ_a e_a]` and then to
    `E_phi_mul_eq_gammaA`. For additive `f = ∑ᵣ contrib(β_r)`, the cells are independent
    (`des_E_two`), `E[wEarl · Z̃] = 0` on a single cell (`cell_sum_wEarl_zt`) kills the terms with
    `r ≠ r'`, and the diagonal term is `β_{r,2} - β_{r,3}` (`cell_sum_wEarl_zt_contrib`), so
    `E[φ_a f] = ∑_{r ∈ D(a)} (β_{r,2} - β_{r,3})`. Locality forces `β_{r,2} = β_{r,3}` for
    `r ∉ D(a)` (`beta_two_eq_three_of_notMem`), so this equals `γ_f` (`gammaA_of_additive`). The
    route is direct and does not go through the paper's mean-value steps.
- label: "Theorem 3.3"
  sketch: |
    `mse_earlRV_le` bounds the mean squared error by `4 K_w² L d_A d_R / N`: write
    `τ̂_EARL - GATE = N⁻¹ ∑_a (γ̂_a - γ_a)` (`earlRV_sub_gate`), expand the square into pair
    covariances, kill every pair with disjoint neighbourhoods by Lemma A.1(b), bound each of the
    at most `d_A d_R` surviving pairs by `4 K_w² L` (Lemma A.3 with `k = 2`, and
    `|xy| ≤ (x² + y²)/2` in place of Cauchy–Schwarz; `card_overlap_le` counts the partners).
    `earl_consistent` then applies Chebyshev (`mul_meas_ge_le_integral_of_nonneg`) to the sequence
    of experiments on one probability space, with `d_R d_A³ / N → 0`. This is the paper's route.
- label: "Theorem 3.4"
  sketch: |
    Under A1, A2, A3 and A4*, the unit errors `X_a = γ̂_a - γ_a` are centered (`integral_gerr`,
    Remark 1) and have the overlap graph as a strong dependency graph
    (`isStrongDependencyGraph_gerr`, from PaperLib `isStrongDependencyGraph_blockFactor`: `X_a` is
    a function of the errors and cells in `srcSupp D a`, which are independent across disjoint
    supports). `wassersteinEDist_one_div_le` (the Chen–Shao and Baldi–Rinott bound
    `w1_stdNormal_of_dependencyGraph_fourthMoment`, copied from PaperLib, standardized by
    `σ = N √Var`) gives `W₁ ≤ 2√(2/π) D^{3/2} √(∑ E X_a⁴)/σ² + D² ∑ E|X_a|³/σ³` with
    `D = max(1, d_A d_R)` (`card_insert_neighborFinset_le`); this has a smaller constant than the
    paper's `√(26/π)` from Ross. `earl_w1_le` substitutes Lemma A.3 and `earl_w1_le_rate` uses A5
    (`σ² ≥ Nδ`) to get `W₁ ≤ C √(d_R⁴ d_A¹⁰ / N)`. `earl_asymptotically_normal` turns `W₁ → 0` into
    `E f(t_n) → E f(Z)` for bounded continuous `f` with `tendsto_of_tendsto_wassersteinEDist_one`
    (via Lévy–Prokhorov in TauCeti); each experiment has its own probability space.
- label: "Theorem 3.5"
  sketch: |
    Only the first claim, `E[V̂] = Var(τ̂_EARL)`, is proved (`integral_vHat`). Write
    `Var(τ̂_EARL) = N⁻² ∑ cov(γ̂_{a₁}, γ̂_{a₂})` (`variance_earlRV_eq_sum_cov`) and compare pair by
    pair. For an overlapping pair, `E[Y_{a₁} Y_{a₂} R] = E_design[R κ]` with `κ = E[Y_{a₁} Y_{a₂} |
    S, Z]`, equal to `e₁ e₂` off the diagonal (Lemma A.1(a)) and to `e² + E[ε²]` on it
    (`condMean_sq`, from A4*). Expanding `e₁ e₂` in the monomials (`mul_eq_off`, `sq_eq_diag`) and
    using the calibration `Σ c = u` (`E_corr_mul_expand`) gives `E[corr · κ] = B₂ B₂'`, and
    `integral_gHat_eq` gives `E γ̂_a = B₂`, so `E[Y Y R] = E[γ̂ γ̂'] - E γ̂ E γ̂'`; disjoint pairs have
    `R = 0` and zero covariance (`E_mul_of_disjoint`). The proof only needs `Σ c = u`, so any
    calibrated `c` works; the paper's `Σ⁻¹ u` qualifies (`isCalibrated_inv_mulVec`), which gives
    `integral_vHat_inv` for the paper's estimator when every `Σ` is invertible. Consistency
    (Step 2, Lemma A.4 with `κ ≤ 8 d_A² d_R²`) and the studentized CLT (Step 3, Slutsky) are not
    formalized.
- label: "Theorem 3.6"
  sketch: |
    Not formalized: neither conclusion is proved. Only Step 1 of the paper's proof is proved,
    `variance_earlRV_strongNull` (no alias): under the strong null `e_a ≡ k_a`
    so `Y_a = k_a + ε_a`, `E[γ̂_a] = k_a E[φ_a] = 0` (`E_phi`), and
    `Var(τ̂_EARL) = N⁻² ∑ E[φ_{a₁} φ_{a₂} Y_{a₁} Y_{a₂}]`. Since `Y_{a₁} Y_{a₂}` is a function of the
    errors, A4* makes it independent of `(S, Z)`, so its conditional mean is its mean
    (`condMean_of_indepFun`) and the expectation factors as `E[φ_{a₁} φ_{a₂}] E[Y_{a₁} Y_{a₂}]`.
    The re-randomisation layer (conditional variance of the copies, the fourth-moment count,
    Slutsky, the size of the test) is not formalized.
- label: "Lemma A.1"
  sketch: |
    (a) `lemma_A_1_a`: expand `ε_a ε_{a'} = Y_a Y_{a'} - e_a Y_{a'} - e_{a'} Y_a + e_a e_{a'}`, take
    conditional means with `condMean_sub`, `condMean_add` and `condMean_comp_mul` (functions of
    `(S, Z)` pull out), and use A4 together with `E[ε | S, Z] = 0`. (b) `lemma_A_1_b`: if `a = a'`
    then `D(a) = ∅`, so `φ_a = 0` and `γ_a = 0` (`gammaA_eq_zero_of_isolated`); otherwise (a) gives
    `E[γ̂_a γ̂_{a'}] = E_design[(φ_a e_a)(φ_{a'} e_{a'})]`, which factors over the disjoint supports
    (`E_mul_of_disjoint`, `phi_isLocal`), and each factor is `γ` by Remark 1; then
    `E[(γ̂ - γ)(γ̂' - γ')] = γγ' - γγ' = 0`.
- label: "Lemma A.2"
  sketch: |
    `abs_phi_le`: each summand `(S_r/q) Z̃_r` has absolute value at most `1/(q p(1-p))`, since
    `S_r ≤ 1` and `|Z_r - p| ≤ 1`, and `φ_a` has `|D(a)| ≤ d_A` summands (`card_le_dA`). It
    needs only `q > 0` and `0 < p < 1`.
- label: "Lemma A.3"
  sketch: |
    Pointwise, `|γ̂_a - γ_a| ≤ K_w |Y_a| + K_w M` with `M = E|Y_a|`, by Lemma A.2 and
    `|γ_a| = |E γ̂_a| ≤ K_w E|Y_a|` (Remark 1, `abs_gammaA_le`). The power-mean inequality
    `(x + y)^k ≤ 2^{k-1}(x^k + y^k)` (`add_pow_le`) and Jensen `M^k ≤ E|Y_a|^k`
    (`integral_abs_pow_le`) give `E|γ̂_a - γ_a|^k ≤ 2^k K_w^k E|Y_a|^k`. This replaces the paper's
    Minkowski step and has the same constant. Lean takes integer `K ≥ 1` with `Y_a ∈ L^K`.
- label: "Lemma A.4"
  sketch: |
    Let `X = n⁻² ∑_π η_π`. Then `Var X = n⁻⁴ ∑_π ∑_ρ cov(η_π, η_ρ)`; each row has at most `κ`
    nonzero covariances, each at most `B` in absolute value (PaperLib's
    `abs_covariance_le_sqrt_variance_mul` and `√(Var η Var η') ≤ (Var η + Var η')/2`, with
    `Var η ≤ E η² ≤ B`), so `Var X ≤ |Q| κ B / n⁴` (`variance_fun_sum`). If `|Q| κ B > 0`,
    Chebyshev (`meas_ge_le_variance_div_sq`) at the threshold `t √(|Q| κ B)/n²` gives probability
    at most `1/t²`, which is the `O_p` statement. If `|Q| κ B = 0`, then `Var X = 0`, `X` is
    almost surely its mean (`evariance_eq_zero_iff`), and the event with the strict inequality
    is null.
```

## Verification

Run on 2026-12-16 in the worktree `experiment-lib.kurennoy-earl`, after the step-9 review fixes:

- `scripts/lake-locked.sh build` of `ExperimentLib.Probability.CentralLimitTheorem.DependencyGraph`
  (which imports the changed `DependencyGraphW1`) and of `ExperimentLib.Papers.Kurennoy.Paper`:
  "Build completed successfully (7216 jobs)" and "(7287 jobs)", no `sorry`.
- `scripts/axcheck.sh Kurennoy`: "ok Kurennoy: 35/35 aliases" (only `propext`,
  `Classical.choice`, `Quot.sound`).
- `typos` on the paper folder, the subject files, this note, the test, `README.md`,
  `docs/references.bib` and `docs/notes/upstream-map.md`: clean.
- `uv run -q --with pytest --with scipy --with numpy --with mpmath pytest
  tests/test_exact_kurennoy.py -q`: 17 passed. The test enumerates the A1 design exactly on a
  graph with four randomisation units and three analysis units, with `Fraction` arithmetic. It
  checks the moment identities (25) and `E[φ_a φ_b] = |D(a) ∩ D(b)|/(q p(1-p))`, Lemma A.2, the
  Example for three values of `α`, EARL = ERL at `q = 1`, Proposition 3.1(b) (the decomposition
  (39), `Var(τ̂_c) = Var(τ̂_EARL) + c(0)² Var(τ̂_U)` and EARL's optimality, for three values of
  `c(0)`) and the "only if" of 3.1(a), Theorem 3.2(a) for a model satisfying A2 but not A3 (a
  nonzero bias bounded by the mixed third derivatives of `μ`, and `E[τ̂_EARL] = q⁻¹ ∂μ/∂y(q, p)`),
  Theorem 3.2(b) for an additive model, `E[V̂] = Var(τ̂_EARL)` with `c = Σ⁻¹ u` and discrete
  independent errors (Theorem 3.5) with a negative control in which `Σ c ≠ u` biases `V̂`, the
  strong-null variance identity of Theorem 3.6 Step 1 together with a model where it fails
  without the strong null, and the neighbourhood bound `max(1, d_A d_R)`.
- `scripts/check-outline-coverage.py`, `scripts/check-grades.py` and `scripts/check-sketches.py`,
  each with `--require --folder ExperimentLib/Papers/Kurennoy docs/notes/kurennoy-proof-check.md`:
  pass.
- Review (step 9): a re-derivation review (Sonnet) re-derived the findings from the source,
  reran the upstream search, and wrote the proof sketches; a fresh-context back-translation
  review graded every alias (no `drift`, no `assumed crux`). Their fixes are in: the covariance
  bound now comes from PaperLib, F1 no longer suspects Ross's constant, Theorem 3.6 is
  `paper_not_formalized`, Lemma A.4 drops its positivity hypothesis, and `integral_vHat_inv` and
  `Assumption3Star.assumption2` are new. `review := .rederivation` is set.

## Upstream results used

- PaperLib `ProbabilityTheory.isStrongDependencyGraph_blockFactor`
  (`Probability/Independence/DependencyGraph.lean`).
- PaperLib `w1_stdNormal_of_dependencyGraph_fourthMoment`, copied (see "Upstream search").
- PaperLib `ProbabilityTheory.abs_covariance_le_sqrt_variance_mul`
  (`Statistics/Dependence/Correlation.lean`).
- TauCeti `levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self` and Mathlib
  `LevyProkhorov.probabilityMeasureHomeomorph`.
- Mathlib `ProbabilityTheory.covariance_fun_sum_fun_sum`, `covariance_eq_sub`,
  `meas_ge_le_variance_div_sq`, `iIndepFun_iff_measure_inter_preimage_eq_mul`,
  `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`.
- Causalean `FiniteDesign` (expectations and covariances under the design) and this repo's
  `E_mul_of_disjoint` (`Statistics/DesignBased/Locality.lean`) and `Bipartite.erl`
  (`Core/Model/BipartiteERL.lean`).
