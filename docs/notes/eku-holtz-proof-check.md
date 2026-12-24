# Proof check: when cluster randomization reduces bias (Eckles et al.; Holtz et al.)

**Date:** 2026-09-29
**Sources:**

- Eckles, Karrer & Ugander, "Design and analysis of experiments in networks:
  reducing bias from interference", arXiv 1404.7530, LaTeX
  `bias_reduction_arxiv.tex`:
  - Theorem 2.1 (`prop:linear_bias_reduction_design`, §2.4.1);
  - Theorem 2.2 (`prop:bias_reduction_analysis`, §2.4.2);
  - §2.4.3, the claim that the difference in sample means is unbiased;
  - the Appendix theorem `prop:linear_bias_reduction_design_balanced`
    ("Bias reduction from design: balanced linear case"), which prints as Theorem A.1;
  - the corollary of Appendix A.3, which prints as Corollary A.2.
- Holtz, Lobel, Lobel, Liskovich & Aral, "Reducing interference bias in online
  marketplace experiments using cluster randomization", *Management Science*
  71(1):390–406 (2025), pp. 394–396:
  - Proposition 1, Definition 1 and Proposition 2;
  - the proof of Proposition 1, Online Appendix C (pp. 8–9 of the e-companion
    `mnsc.2020.01157.sm1.pdf`, retrieved from the INFORMS supplemental page on
    2026-09-30), checked in §1a.

Read from: LaTeX source. This backfill (2026-12-24) read the Eckles, Karrer and Ugander paper from
`~/data/experiment-lib/papers/1404.7530/v2/bias_reduction_arxiv.tex` (arXiv v2, the version in
`Paper.lean`). The original check also names the LaTeX file but does not record its version. The
journal version (Journal of Causal Inference, 2017) is not held and was not compared. The outline
below covers the Eckles, Karrer and Ugander labels only; the text of Holtz et al. is not held, and
the findings about it (§1a, §3, and the Holtz et al. parts of §1, §2, and the Summary) were not
rechecked against their source. The numbers "A.1" and "A.2" come from compiling the LaTeX.

**Method.**

- **Read by hand:** every statement and proof listed above.
- **Numerical checks:** exact enumeration in
  `tests/test_exact_bias_reduction.py` and, for the gap between the difference in
  means and HT, `tests/test_exact_hajek_gap.py`.
- **Lean:** the results are in `ExperimentLib/Results/LinearInterference.lean` (`bias_linB`,
  `E_tauHat_balanced`, `bias_balanced`), `ExperimentLib/Results/DiffInMeans.lean`, and
  `ExperimentLib/Papers/EcklesKarrerUgander/` (`BiasReduction.lean`, `BalancedBias.lean`,
  `HajekGap.lean`, `ExposureEstimand.lean`, and `ExposureBias.lean`). Each finding says whether it
  rests on Lean, exact computation, or hand derivation.

## Summary

| Claim | Verdict | Basis |
|---|---|---|
| EKU Theorem 2.1 (Bernoulli cluster randomization) | **True**, under a weaker assumption than stated | Lean |
| EKU Theorem 2.2 (more restrictive exposure conditions) | **True**, for responses that are all increasing or all decreasing | Lean |
| EKU §2.4.3 (the difference in sample means is unbiased for `τ^d_ITR`) | **False**, under independent and under graph clustered assignment. Horvitz–Thompson is unbiased; the difference in means is unbiased with fixed arm sizes, and its bias vanishes when no cluster dominates | Lean |
| EKU Appendix theorem (Theorem A.1, balanced design) | **False as printed**, against independent coin flips. **True against balanced independent assignment**, which the proof uses, but the proof has a wrong probability; with the right one its average shows equality, not a reduction | Lean |
| EKU Corollary A.2 (cluster-level exposure conditions) | **True**. The remark that FNTR is a condition of this kind is false, but the FNTR against ITR comparison it wanted holds | Lean |
| Holtz et al. Proposition 1 (opposite-signed direct effects) | **True for HT**; the condition on the diagonal is unnecessary. **False as stated** (for the difference in means; `holtz_prop1_dim_counterexample`), and the Appendix C proof treats only HT | Lean; source not rechecked in 2026-12 |
| Holtz et al. Proposition 2 (ranking by a proxy matrix) | **False**; true for a proxy that is a positive multiple of `B` | Lean; source not rechecked in 2026-12 |

## Paper outline

```yaml
estimand: "tau(1,0) = (1/N) sum_i E[Y_i(Z = 1) - Y_i(Z = 0)], approximated by the design-indexed estimand tau^d_ITR(1,0); the results bound the absolute bias tau^d_ITR(1,0) - tau(1,0)"
settings:
  bernoulli:
    random: "the assignment Z (through the cluster draws W_j) and the outcome noise U"
    fixed: "the network, the number N of vertices, the mapping C of vertices to clusters, and a_i and B_ij"
    law: "graph cluster randomization with W_j ~ Bernoulli(p), Z_i = W_C(i); independent assignment is the case of one vertex per cluster"
    results: ["Theorem 2.1", "Theorem 2.2", "Corollary A.2", "Section 2.4.3 (difference in sample means)"]
  balanced:
    random: "which N_C/2 of the N_C clusters are treated, the noise U, and in the second half of the proof the equal-size clustering, uniform over all such clusterings"
    fixed: "the network, N, N_C (even), a_i and B_ij"
    law: "N_C/2 clusters of N/N_C vertices each treated at random; balanced independent assignment is N_C = N"
    results: ["Appendix balanced linear case"]
results:
  - label: "Average treatment effect (tau_is_ate)"
    kind: "definition"
    source: "own"
    statement: |2
      Let $Z$ be a vector of length $N$ giving each unit's treatment assignment, so that $Y_i(Z = z)$ is the potential outcome of interest for unit $i$ when $Z$ is set to $z$. Then the ATE is a contrast between two such treatment vectors,
      \begin{equation}
      \label{tau_is_ate}
      \tau(z_1, z_0) = \frac{1}{N} \sum_i \E[Y_i(Z = z_1) - Y_i(Z = z_0)],
      \end{equation}
      where $N$ is the number of units and $z_1$ and $z_0$ are two treatment assignments vectors;
      the prototypical case has $z_1 = 1$ and $z_0 = 0$, the vectors of all ones and of all zeros.
    inherits: []
    depends_on: []
    readings: []
  - label: "Graph cluster randomization and independent assignment (Section 2.2)"
    kind: "definition"
    source: "own"
    statement: |2
      The treatment assignment phase creates a mapping from vertices to treatment conditions. We only consider a binary treatment here (i.e., an ``A/B'' test), so the mapping is from vertex to treatment or control. Treatment assignment normally involves independent assignment of units to treatments, such that one unit's assignment is uncorrelated with other units' assignments.\footnote{A normal but minor exception occurs when forcing a specific number of units within a block to be assigned to each of treatment and control; this produces negative dependence between units in the same block. This includes global balancing of sample sizes in treatment and control as a special case.
      } In this case, each unit's treatment is a Bernoulli random variable
      $$
      Z_i \sim \text{Bernoulli}(q)
      $$
      with probability of assignment to the treatment $q$.

      [...]

      Let the vertices be partitioned into $N_C$ clusters $C_1, C_2, ..., C_{N_C}$, and define $C(\cdot): \{1, ..., N\} \rightarrow \{1, ..., N_C\}$ as mapping vertex indices to cluster indices. Thus $C_i$ refers to a cluster by its index, while $C(i)$ refers to the cluster containing vertex $i$.

      In standard graph cluster randomization, as presented by \citet{ugander_graph_2013}, treatments are assigned at the cluster level, where each cluster $C_j$ is assigned a treatment $W_j \sim \text{Bernoulli}(q)$. Thus the treatments assigned to vertices are simply those assigned to their clusters,
      $$
      Z_i = W_{C(i)}.
      $$

      [...]

      Lastly, it is important to note that independent random assignment can be considered as clustered random assignment where each vertex is in its own cluster.
    inherits: []
    depends_on: []
    readings:
      - choice: "the letter for the treatment probability"
        reading: "q in Section 2.2 and p in Theorem 2.1 and the appendix theorem are the same Bernoulli probability"
        evidence: "the theorem says 'with a fixed treatment probability p' for the two designs of this section"
  - label: "ITR estimand (eq:tau_itr)"
    kind: "definition"
    source: "own"
    statement: |2
      Consider the simple difference-in-means estimand
      \begin{equation}
      \label{eq:tau_itr}
      \tau^d_{\mathrm{ITR}}(1, 0) = \mu^d_\mathrm{ITR}(1) - \mu^d_\mathrm{ITR}(0)
      \end{equation}
      where the $\mu^d_\mathrm{ITR}$ are mean outcomes when a vertex is in treatment and control, i.e.,
      $$
      \mu^d_\mathrm{ITR}(z) = \frac{1}{N} \sum_{i=1}^N \E^d[Y_i \vert Z_i = z_i].
      $$
      We index these quantities by both the definition of effective treatments (ITR for ``individualistic treatment response'', as in Section \ref{sec:treatment_response_assumptions}) and the experimental design $d$, since the former determines the conditioning involved and the latter determines the distribution of $Z$ over which we take expectations.

      When a vertex's outcome depends on the treatment assignments of others, these quantities need not equal the quantities of interest. That is, they can suffer from some estimand bias, such that
      $
      \tau^d_{\mathrm{ITR}}(1, 0) - \tau(1, 0)
      $
      is non-zero. Each vertex assigned to treatment contributes to this bias through the difference between its expected outcome when assigned to treatment (given the experimental design) and what would be observed under global treatment.
    inherits: []
    depends_on: ["Average treatment effect (tau_is_ate)", "Graph cluster randomization and independent assignment (Section 2.2)"]
    readings:
      - choice: "the conditioning value written Z_i = z_i in a mean indexed by z"
        reading: "mu^d_ITR(z) averages E^d[Y_i | Z_i = z_i] with z the global vector"
        evidence: "z is the global treatment vector throughout Section 2.4"
  - label: "Theorem 2.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}
      \label{prop:linear_bias_reduction_design}
      Assume we have a linear outcome model for all vertices $i \in V$ such that
      \begin{eqnarray}
      \E_U[Y_i(z, U)] = a_i + \sum_{j \in V} B_{ij} z_j
      \end{eqnarray}
      and further assume that $Y_i(z, u)$ is monotonically increasing in $z$
      for every $u \in \mathbb{U}^N$ and
      vertex $i$
      such that $B_{ij} \geq 0$.

      Then for some mapping of vertices to clusters,
      the absolute bias of $\tau^{d}_\mathrm{ITR}(1,0)$ when the design $d$ is graph cluster randomization is less than or equal to
      the absolute bias when $d$ is independent assignment, with a fixed treatment probability $p$.
      \end{theorem}

      \begin{proof}
      Using the linear model for $Y_i$ and the definition of $\tau$, we have that the true ATE $\tau$ is given by
      \begin{eqnarray}
      \label{eq:linear_outcome_model}
      \tau(1,0) = \mu(1) - \mu(0) = \frac{1}{N} \sum_{ij} B_{ij}
      \end{eqnarray}
      for this outcome model.  Under graph cluster randomization,
      \begin{eqnarray}
      \tau^\mathrm{gcr}_\mathrm{ITR}(1,0) = \frac{1}{N} \sum_{ij} B_{ij} \mathbf{1}[C(i) = C(j)].
      \end{eqnarray}
      Then under independent assignment,
      \begin{eqnarray}
      \tau^\mathrm{ind}_\mathrm{ITR}(1,0) = \frac{1}{N} \sum_{i} B_{ii}.
      \end{eqnarray}
      Because $B_{ij} \geq 0$, together this implies that
      $\tau(1,0) - \tau^\mathrm{gcr}_\mathrm{ITR}(1,0)  \leq
      \tau(1,0)-\tau^\mathrm{ind}_\mathrm{ITR}(1,0)$, where monotonicity dictates that each side of this inequality is positive.
      \end{proof}
    inherits: ["Average treatment effect (tau_is_ate)", "Graph cluster randomization and independent assignment (Section 2.2)", "ITR estimand (eq:tau_itr)"]
    depends_on: []
    readings:
      - choice: "'for some mapping of vertices to clusters'"
        reading: "the inequality holds for every mapping C"
        evidence: "the proof uses an arbitrary C, and the footnote after it says 'the mapping of vertices to clusters is not random, so any mapping is bias reducing'"
      - choice: "what 'absolute bias' compares"
        reading: "|tau^d_ITR(1,0) - tau(1,0)|, the estimand bias, not the bias of a finite-sample estimator"
        evidence: "the proof compares tau^gcr_ITR and tau^ind_ITR with tau; Section 2.4 defines estimand bias this way"
      - choice: "the hypothesis 'monotonically increasing ... such that B_ij >= 0'"
        reading: "B_ij >= 0 for all i, j"
        evidence: "the proof says 'Because B_ij >= 0'; monotonicity is used only for the sign of each side"
  - label: "Exposure-conditional estimand (mu_g, effective_treatment_tau)"
    kind: "definition"
    source: "own"
    statement: |2
      Definitions of effective treatments other than ITR correspond to different estimands.
      In particular, we can incorporate assumptions about effective treatments into Equation \ref{tau_is_ate}.   Let
      \begin{align}
      \label{mu_g}
      \mu^d_g(z) = \frac{1}{N} \sum_i \E^d[Y_i \vert g_i(Z) = g_i(z)]
      \end{align}
      be the mean outcome for the global treatment $z$ when $g$ specifies the effective treatments and $d$ is the experimental design.
      Then we have
      \begin{align}
      \tau^d_g(z_1, z_0) &=  \mu^d_g(z_1) - \mu^d_g(z_0)
      \label{effective_treatment_tau}
      \end{align}
      as our revised estimand for the ATE.\footnote{It is precisely the effective treatment assumption that allows generalization from a single sampled $z$ to the behavior at $z_1$ and $z_0$.}
    inherits: ["Average treatment effect (tau_is_ate)", "Graph cluster randomization and independent assignment (Section 2.2)"]
    depends_on: []
    readings:
      - choice: "conditioning on g_i(Z) = g_i(z)"
        reading: "the conditional mean given an event of positive probability; in Lean, E[1{A} Y]/Pr(A)"
        evidence: "Section 2.2 requires every unit to have positive probability of each condition"
  - label: "Threshold effective treatments and 'more restrictive' (Section 2.4.2)"
    kind: "definition"
    source: "own"
    statement: |2
      Here we analyze functions $g_i(\cdot)$ such that $g_i(Z) = g_i(z)$ just implies that
      for some subset of vertices $J_i$ we have that
      $\sum_{j \in J_i} 1\{Z_j = z_j\} \geq l_i$ and that $Z_i = z_i$.
      These are conditions such that some subset of size $l_i$ of a set of vertices $J_i$
      has treatment assignment matching that in $z$, the global treatment vector of interest.
      The fractional neighborhood treatment response (FNTR) assumption corresponds to such a function
      with $J_i = \delta(i)$ and $l_i = \lceil \lambda k_i \rceil$, where $k_i$ is vertex $i$'s degree.
      This has both ITR and NTR as special cases with $\lambda = 0$ and $\lambda = 1$ respectively.\footnote{Of course, ITR can also be analyzed with any choice of $J_i$, including the empty set.}

      If we have two such functions $g_i^A(\cdot)$ and $g_i^B(\cdot)$ with the same $J_i$,
      and $g_i^A(z) = g_i^A(z')$ implies $g_i^B(z) = g_i^B(z')$,
      then we say that $g_i^A(\cdot)$ is \emph{more restrictive} than $g_i^B(\cdot)$.
    inherits: []
    depends_on: []
    readings:
      - choice: "'g_i(Z) = g_i(z) just implies that'"
        reading: "is equivalent to: Z_i = z_i and at least l_i vertices of J_i match z"
        evidence: "the next sentence says 'These are conditions such that', and the proof computes with the event itself"
      - choice: "'g^A_i(z) = g^A_i(z') implies g^B_i(z) = g^B_i(z')'"
        reading: "for z' = 1 and z' = 0, the event of condition A is contained in that of condition B"
        evidence: "the proof uses only that A_i implies B_i"
  - label: "Theorem 2.2"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}
      \label{prop:bias_reduction_analysis}
      Let $g^A(\cdot)$ and $g^B(\cdot)$ be vectors of such functions where $g_i^A(\cdot)$ is more restrictive than $g_i^B(\cdot)$ for every vertex $i$, and let independent random assignment be the experimental design.  A sufficient condition for estimand $\tau^\mathrm{ind}_{g^A}(1, 0)$ to have less than or equal absolute bias than $\tau^\mathrm{ind}_{g^B}(1, 0)$,
      where these estimands are defined by Equation \ref{effective_treatment_tau}, is that we have monotonically increasing responses or
      monotonically decreasing responses for every vertex with respect to $z$.
      \end{theorem}
    inherits: ["Exposure-conditional estimand (mu_g, effective_treatment_tau)", "Threshold effective treatments and 'more restrictive' (Section 2.4.2)"]
    depends_on: []
    readings:
      - choice: "'monotonically increasing responses or monotonically decreasing responses for every vertex'"
        reading: "all vertices increasing, or all vertices decreasing"
        evidence: "the proof assumes 'monotonically increasing responses for every vertex' and then switches all the inequalities. With directions mixed across vertices the claim is false: five units with bias 0 for ITR and -1/10 for the more restrictive condition (exact computation)"
  - label: "Section 2.4.3 (difference in sample means)"
    kind: "result"
    source: "own"
    statement: |2
      First, we can estimate $\tau^d_\mathrm{ITR}(1, 0)$ with the difference in sample means
      $
      \hat{\tau}_{\text{I,S}}(1, 0) = \hat{\mu}_\text{I,S}(1) - \hat{\mu}_\text{I,S}(0)
      $
      where the $\hat{\mu}_\text{I,S}$ are simple sample means, i.e.,
      $$
      \hat{\mu}_\text{ITR,S}(z) = \frac{1}{\sum_{i=1}^N \mathbf{1}[Z_i = z_i]} \sum_{i=1}^N Y_i \mathbf{1}[Z_i = z_i].
      $$
      Note that these estimators are again indexed by the effective treatment $I$ used (i.e., ITR), but, unlike the estimands, they are not indexed by the design, though the design determines their distribution. We additionally distinguish these estimators by the weighting used (discussed below), identifying the simple (i.e., unweighted) means with~$\mathrm{S}$. If a vertex's own treatment is ignorable (as it is under random assignment, independent or graph clustered), then this estimator will be unbiased for $\tau^d_\mathrm{ITR}(1, 0)$.
    inherits: ["ITR estimand (eq:tau_itr)", "Graph cluster randomization and independent assignment (Section 2.2)"]
    depends_on: []
    readings:
      - choice: "the estimator when an arm is empty"
        reading: "the expectation is conditional on both arms being nonempty; the two-unit counterexample does not depend on this choice of value, since the estimator is -1 whenever it is defined"
        evidence: "the displayed sample mean is 0/0 for an empty arm and the paper does not say what is done"
      - choice: "'unbiased'"
        reading: "exactly, in finite samples"
        evidence: "the paper keeps the two apart: it calls the Hajek estimator 'nearly unbiased', with a footnote that its 'bias ... is not zero'. With equal treatment probabilities that estimator is this one"
  - label: "Balanced graph cluster randomization (appendix:balanced_linear_case)"
    kind: "definition"
    source: "own"
    statement: |2
      In this appendix, we consider the linear outcome model under an alternative graph cluster randomization that enforces balance
      (i.e., equal sample sizes in treatment and control)
      Assume there is an even number of clusters $N_C$, each with $N / N_C$ vertices.
      Pick $N_C / 2$ clusters at random and assign them to treatment; assign the remaining clusters to control.
    inherits: []
    depends_on: ["Graph cluster randomization and independent assignment (Section 2.2)"]
    readings:
      - choice: "'at random'"
        reading: "the treated set is uniform over the N_C/2-subsets of clusters"
        evidence: "the proof's cross-cluster weight is that of complete randomization of clusters"
  - label: "Appendix balanced linear case"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}
      \label{prop:linear_bias_reduction_design_balanced}
      Assume we have a linear outcome model for all vertices $i \in V$ such that
      \begin{eqnarray}
      \E_U[Y_i(z, U)] = a_i + \sum_{j \in V} B_{ij} z_j
      \end{eqnarray}
      and further assume that $Y_i(z, u)$ is monotonically increasing in $z$
      for every $u \in \mathbb{U}^N$ and
      vertex $i$
      such that $B_{ij} \geq 0$.

      Then for some mapping of vertices to clusters,
      the absolute bias of $\tau^d_\mathrm{ITR}(1,0)$ when $d$ is graph cluster randomization is less than or equal to
      the absolute bias when $d$ is independent assignment, with a fixed treatment probability $p$.
      \end{theorem}

      \begin{proof}
      Using the linear model for $Y_i$ and the definition of $\tau$, we have that the true ATE $\tau$ is given by
      \begin{align}
      \label{eq:linear_outcome_model}
      \tau(1,0) = \mu(1) - \mu(0) = \frac{1}{N} \sum_{ij} B_{ij}
      \end{align}
      for this outcome model.  Under balanced graph cluster randomization,
      \begin{align}
      \tau^\mathrm{bgcr}_\mathrm{ITR}(1,0) &= \frac{1}{N} \sum_{ij} B_{ij} \left[
      \mathbf{1}[C(i) = C(j)]  + \mathbf{1}[C(i) \neq C(j)] \left(\frac{N_C/2 - 1}{N_C -1} - \frac{N_c / 2}{N_c - 1} \right)
      \right] \\
      &= \frac{1}{N} \sum_{ij} B_{ij} \left[
      \mathbf{1}[C(i) = C(j)]  -  \frac{\mathbf{1}[C(i) \neq C(j)]}{N_C -1} \right].
      \end{align}
      We can extend this to the case where the mapping of vertices to clusters is random:
      \begin{align}
      \tau^\mathrm{bgcr}_\mathrm{ITR}(1,0) &= \frac{1}{N} \sum_{ij} B_{ij} \left[
      \Pr(C(i) = C(j))  -  \frac{\Pr(C(i) \neq C(j))}{N_C -1} \right].
      \end{align}
      Separating out $B_{ii}$:
      \begin{align}
      \tau^\mathrm{bgcr}_\mathrm{ITR}(1,0) &= \frac{1}{N} \left( \sum_i B_{ii} + \sum_{ij; j \neq i} B_{ij} \left(
      \Pr(C(i) = C(j))  -  \frac{\Pr(C(i) \neq C(j))}{N_C -1} \right) \right).
      \end{align}
      If we have uniform probability over all cluster assignments with the same number of vertices per cluster, then for $i \neq j$,
      $$
      \Pr(C(i) = C(j)) = \frac{N / N_C - 1}{N},
      $$
      so
      \begin{align}
      \tau^\mathrm{bgcr}_\mathrm{ITR}(1,0) &= \frac{1}{N} \left( \sum_i B_{ii} - \sum_{ij; j \neq i} B_{ij} \frac{N_C}{(N_C - 1)N} \right).
      \end{align}
      Under balanced independent assignment, we just have $N_C = N$, so
      \begin{align}
      \tau^\mathrm{bind}_\mathrm{ITR}(1,0) &= \frac{1}{N} \left( \sum_i B_{ii} - \sum_{ij; j \neq i} B_{ij} / (N - 1) \right).
      \end{align}
      Because $B_{ij} \geq 0$, together this implies that
      $\tau(1,0) - \tau^\mathrm{gcr}_\mathrm{ITR}(1,0) \leq \tau(1,0)-\tau^\mathrm{ind}_\mathrm{ITR}(1,0)$, where monotonicity again dictates that each side of this inequality is positive.
      \end{proof}
    inherits: ["Average treatment effect (tau_is_ate)", "Graph cluster randomization and independent assignment (Section 2.2)", "ITR estimand (eq:tau_itr)", "Balanced graph cluster randomization (appendix:balanced_linear_case)"]
    depends_on: ["Balanced graph cluster randomization (appendix:balanced_linear_case)"]
    readings:
      - choice: "which 'independent assignment' is the comparator, given 'with a fixed treatment probability p'"
        reading: "two readings, both formalized. (a) Literal: independent coin flips with probability p, the words of Theorem 2.1; false for every mapping. (b) Balanced independent assignment (N_C = N, a fixed number of vertices treated); true for some mapping"
        evidence: "(a) Section 2.2 defines independent assignment by Z_i ~ Bernoulli(q), and Theorem 2.1 uses the same sentence for it; with N = 4 and B_ij = 1 for i != j every equal-size clustering has bias -4 against -3. (b) the proof compares with tau^bind, 'balanced independent assignment', and a footnote in Section 2.2 calls global balancing a minor exception to independent assignment. The verdict follows (a), the printed words; the repair is (b)"
      - choice: "'for some mapping of vertices to clusters'"
        reading: "there exists an equal-size clustering C with |bias under C| <= |bias under balanced independent assignment|; whether C is fixed or random is the proof's choice"
        evidence: "the main text says of this appendix that graph cluster randomization 'no longer always achieves bias reduction for every clustering over independent assignment, but meaningful bias reduction is again possible'; the proof nevertheless argues with a uniformly random clustering"
  - label: "Corollary A.2"
    kind: "result"
    source: "own"
    statement: |2
      \begin{corollary}
      Consider a fixed set of clusters which will be used for graph cluster randomization.  Let function $g_i(\cdot)$,
      for all vertices $i$, be such that $g_i(Z) = g_i(z)$ implies that some subset of clusters $J_i$ which do not include $i$ we have
      that $\sum_{C \in J_i} 1\{Z_C = z_C\} \geq l_i$ (at least $l_i$ of the clusters in $J_i$ match the global treatment vector $z$ exactly),
      and $Z_i = z_i$.  Consider two such functions where $g^A_i(\cdot)$ is more
      restrictive than $g^B_i(\cdot)$ for all $i$.  Then a sufficient condition for estimand $\tau^\mathrm{gcr}_{g^A}(1, 0)$ to have less than or equal absolute bias
      than $\tau^\mathrm{gcr}_{g^B}(1, 0)$, where these estimands are defined by Equation \ref{effective_treatment_tau}, is that we have monotonically
      increasing responses or monotonically decreasing responses for every vertex with respect to $z$.
      \end{corollary}
    inherits: ["Exposure-conditional estimand (mu_g, effective_treatment_tau)", "Graph cluster randomization and independent assignment (Section 2.2)"]
    depends_on: ["Threshold effective treatments and 'more restrictive' (Section 2.4.2)"]
    readings:
      - choice: "'clusters J_i which do not include i'"
        reading: "J_i is a set of clusters without unit i's own; the Lean also allows it to contain that cluster"
        evidence: "the unit's own cluster always matches when Z_i = z_i, so including it only shifts the threshold"
      - choice: "whether the two conditions share the sets J_i"
        reading: "they do"
        evidence: "the definition of 'more restrictive' in Section 2.4.2 says 'with the same J_i'"
      - choice: "'increasing responses or monotonically decreasing responses for every vertex'"
        reading: "one common direction, as in Theorem 2.2"
        evidence: "the proof is 'essentially the same'"
symbols:
  - name: "N_C (also N_c)"
    meaning: "number of clusters; N_c in the first proof display is the same number"
  - name: "tau^gcr_ITR in the appendix"
    meaning: "the balanced design estimand, also written tau^bgcr_ITR; tau^ind_ITR in its last display is tau^bind_ITR"
  - name: "p, q"
    meaning: "treatment probability (p in the theorems, q in Section 2.2)"
  - name: "\\E, \\vert, \\bm"
    meaning: "paper macros: expectation, conditioning bar, and the bold matrix B"
```

## Setting

`E[Y_i(z)] = a_i + Σ_j B_ij z_j`. The GATE is `(1/N) Σ_ij B_ij`. The estimand
`τ_ITR` in EKU is `(1/N) Σ_i (E[Y_i | Z_i = 1] − E[Y_i | Z_i = 0])`. It equals the
expectation of the Horvitz–Thompson estimator
`(1/N) Σ_i (Z_i/p − (1 − Z_i)/(1 − p)) Y_i`, so everything below is exact for HT.
Lean proves this equality for any outcomes and any design that treats every unit with the same
probability (`E_tauHat_eq_tauITR`). The difference in means has a further ratio bias from random
arm sizes, of order at most `√H` with `H = Σₖ nₖ²/n²` (§1a). EKU's §2.4.3 says that this estimator
is unbiased for `τ_ITR`, which is false (§2a).

## 1. EKU Theorem 2.1 and Holtz et al. Proposition 1: true

**The exact bias** (Lean `bias_linB`, for any `p` and any baselines `a`):

```
E[τ̂_HT] − GATE = −(1/N) Σ_ij B_ij 1[C(i) ≠ C(j)] = −cutMass(B, C)/N.
```

EKU's proof computes exactly this. It follows that Holtz et al.'s cluster quality
`Q_C(B) = |Σ_ij B_ij 1[C(i) ≠ C(j)]|` (Definition 1) *is* `N·|bias|`, not just an
indicator of it.

**Only one assumption is needed:** the off-diagonal entries of `B` (the spillovers)
share a sign (`OneSignedSpillovers`). Two stated assumptions can be dropped.

- **EKU's monotonicity of `Y_i(z, u)` in `z`** (and `B_ii ≥ 0`). The diagonal
  never enters the bias, because a unit always shares its own cluster.
- **Holtz et al.'s requirement that the diagonal entries share a sign.** It is not
  needed, for the same reason. What Holtz et al. add over EKU is that the spillovers
  may be negative (competition), which is the case that matters for marketplaces.

**The sign condition can't be dropped.** On 3 units with
`B = [[1, 1, −1], [0, 1, 0], [0, 0, 1]]` and clustering `{0,1},{2}`, GCR has
|bias| = 1/3 and independent assignment is unbiased (`mixed_sign_counterexample`).

**An extension:** coarsening a clustering never increases |bias| under one-signed
spillovers (`abs_bias_antitone_coarsen`). Independent assignment is the finest
clustering, so the theorem is the special case `clus₁ = id`.

**Wording:** EKU's statement says "for *some* mapping of vertices to clusters". The
proof and their footnote give it for *every* mapping, which is what's formalized.

## 1a. Holtz et al. Online Appendix C (proof of Proposition 1)

**What it computes.** For each unit, `E[Y_i | z_i = 1] − E[Y_i | z_i = 0]`, averaged
over units: EKU's `τ_ITR`, which is `E[τ̂_HT]`. Eq. (11) gives `(1/N) Σ_i B_ii`
under independent assignment and eq. (12) gives `(1/N) Σ_ij B_ij 1[C(i) = C(j)]`
under Bernoulli cluster randomization. Both are right and agree with `bias_linB`.

**Findings.**

1. **The proof is for HT, but the proposition is stated for the difference in
   means (p. 394), and for the difference in means it is false.** Take 3 units with
   zero baselines and diagonal, one spillover `B_21 = 1` (so `Y_2 = z_1`), clusters
   `{0,1},{2}` and `p = 1/2`. Conditional on both arms being nonempty, `E[DIM]` is
   `−1/2` under GCR and `−1/6` under independent assignment, against `GATE = 1/3`,
   so the |bias| is `5/6` and `1/2`. This was checked by hand and in
   `test_holtz_prop1_false_for_difference_in_means`. `B` meets both sign conditions.
   The diagonal does not matter (DIM and GATE move together), and `B_21 = −1` flips
   both biases to `+5/6` and `+1/2`, so the marketplace case fails too
   (`test_holtz_prop1_dim_counterexample_any_diagonal_and_sign`).
   In random trials with `a = 0` and one-signed `B` (N ≤ 6), about half violate the
   claim. The gap is the difference in means' ratio bias from random arm sizes (see
   Setting). It is a finite-sample failure, not an asymptotic one, provided the
   largest cluster's share of the units vanishes: the gap tends to 0 when
   `H = Σₖ nₖ²/n² → 0`, but a growing number of clusters alone is not enough (Lean
   `HajekGap.lean`, below).
2. **Absolute values are dropped between eqs. (13) and (14).** Eq. (14),
   `Σ B_ij 1[C(i) ≠ C(j)] ≤ Σ B_ij 1[i ≠ j]`, follows from the "superset" argument
   only when the spillovers are nonnegative. With nonpositive spillovers it is false:
   two units in one cluster with `B_12 = B_21 = −1` give `0 ≤ −2`
   (`test_holtz_appendix_c_eq14_needs_absolute_values`). The absolute-value form
   holds for either sign, which is how `abs_bias_le_indep` proves it. So the
   conclusion survives for HT, but the printed argument covers only positive
   spillovers, and negative spillovers are the marketplace case the paper stresses.
3. **The diagonal condition is never used,** which confirms that it is unnecessary
   (above).
4. **Typos.** The last line of eq. (11) drops the `1/N`, and eqs. (11)–(12) write
   `j ≠ 1` for `j ≠ i`. The argument also runs from the conclusion to eq. (14)
   ("if … then … which implies"). That is valid here only because every step is
   reversible once the absolute values are kept.

**Lean (`ExperimentLib/Results/DiffInMeans.lean`).** `dim` is the difference in means with the
total convention (0 when an arm is empty), and `condE D (BothArms clus) (dim clus μ)`
is `E[DIM | both arms nonempty]`, the convention above and in the Python
(`condE_dim`: it equals `E[dim]/Pr(both arms nonempty)`).

- `holtz_prop1_dim_counterexample` formalizes finding 1: `B` has one-signed
  off-diagonal and diagonal entries, the conditional biases are exactly `−5/6`
  (clusters) and `−1/2` (independent), and the HT biases are both `−1/3`
  (`bias_linB`). `holtz_prop1_dim_counterexample_total` gives `−7/12` and `−11/24`
  under the total convention, so the failure does not come from conditioning.
- The difference in means is location invariant (`dim_add_const`,
  `condE_dim_add_const`), and its arm means are Aronow & Samii's Hájek ratios for
  the exposure mapping "own cluster's arm" (`treatedMean_eq_hajek`,
  `controlMean_eq_hajek`, and `dim_eq_hajekEffect` with M16's `hajekEffect` when
  there is no interference).

**Lean (`HajekGap.lean`): when the gap vanishes.** The claim that the gap
between `E[DIM | both arms nonempty]` and `E[τ̂_HT]` vanishes "as the number of
clusters grows" is false as stated. The corrected condition is `H → 0`, where
`H = Σₖ nₖ²/n²` (`shareH`). It needs no concentration argument beyond M23's
second-order Hartley–Ross expansion and Cauchy–Schwarz. Everything below holds for any
outcomes bounded by `Y`, with or without interference, under Bernoulli(`p`) cluster
randomization.

- `abs_hajekLeadGen_le`: the leading term satisfies
  `|L₁ − L₀| ≤ 2Y √(p(1 − p)) (1/p² + 1/(1 − p)²) √H`. It is
  `L = −Cov(u − R v, v)/(E v)²` (`ratioLead_eq_neg_cov`), and `|u − R v| ≤ 2Y n`, so
  Cauchy–Schwarz bounds it (`abs_ratioLead_le`). With interference the rate is `√H`,
  not `H`. Take singleton clusters and give every unit the outcome `sign(B₁ − pn)`.
  Then DIM is 0 and `E τ̂_HT ≈ 2√(2/π)/√n` at `p = 1/2`
  (`test_singletons_gap_vanishes_at_sqrt_h_rate`). Without interference M23 already
  gives `O(H)`.
- `abs_dim_sub_ht_le`: the gap is at most `gapBound p Y H K'`, which is
  `2Y √(p(1 − p)) (1/p² + 1/(1 − p)²) √H + 2Y((1 − p)/p + p/(1 − p)) H + Y q + 2Y q/(1 − q)`,
  with `q = (1 − p)^{K'} + p^{K'} < 1` and `K'` the number of nonempty clusters.
- `one_le_card_image_mul_shareH`: `K' H ≥ 1`, so `H → 0` forces `K' → ∞` and `q → 0`.
- `tendsto_dim_sub_ht`: along any sequence of experiments with nonempty populations,
  a common outcome bound and `shareH → 0`, the gap tends to 0. Sufficient conditions:
  - `tendsto_dim_sub_ht_of_maxShare`: the largest cluster's share tends to 0. This is
    equivalent to `H → 0`, because `(max share)² ≤ H ≤ max share`.
  - `tendsto_dim_sub_ht_of_bounded`: clusters of at most `s` units and `K' → ∞`.
- `tendsto_dim_sub_ht_singletons`: singleton clusters on `Fin (k + 1)`, with any
  bounded outcomes and any interference. This shows that the hypotheses are satisfiable.
- **Counterexample: many clusters, no convergence** (`giant_gap_le`,
  `giant_counterexample`). Put `N` units in one cluster with outcome 1 and `N` more
  units in singleton clusters with outcome 0. There is no interference and no effect,
  so the average effect and `E τ̂_HT` are 0. `K' = N + 1 → ∞`, but `H ≥ 1/4`.
  - **Lean:** `E[DIM | both arms] ≤ (3p − 1)/2 + (1 − p)^{N+1}/2` whenever the right
    side is `≤ 0`. At `p = 1/4` this is at most `−1/16` for every `N ≥ 7`. So for every
    `p < 1/3` the gap does not tend to 0.
  - **Exactly (Python):** the gap tends to `p/(1 + p) − (1 − p)/(2 − p)`, which is
    `−8/35 ≈ −0.229` at `p = 1/4` and nonzero for every `p ≠ 1/2`. At `p = 1/2`,
    flipping every assignment negates DIM, so this zero-effect example is unbiased.
    With effect `y₁ = 1`, `y₀ = 0` on the big cluster, the gap tends to
    `p/(1 + p) − 1/2 = −1/6` instead (`test_giant_counterexample`,
    `test_giant_limit_nonzero_except_half` in `tests/test_exact_hajek_gap.py`).

## 2. EKU Appendix theorem (balanced design): false as printed, true for the proof's comparator

The theorem says that "for some mapping of vertices to clusters" the absolute bias under balanced
graph cluster randomization is at most that under "independent assignment, with a fixed treatment
probability `p`". The words admit two readings, and the answer depends on which is meant.

- **As printed, independent coin flips.** §2.2 defines independent assignment by
  `Z_i ~ Bernoulli(q)`, and Theorem 2.1 uses the same sentence for it. Then the theorem is false for
  every mapping. Let `B_ij = 1` for `i ≠ j` and `B_ii = 0`. Every clustering into clusters of one
  size, singletons included, has bias `−N` under the balanced design, and independent assignment
  has bias `−(N − 1)` for every `p`: 4 against 3 with four units
  (Lean, `balanced_gt_bernoulli_of_complete`).
- **As the proof reads it, balanced independent assignment** (`N_C = N`). Then the theorem is
  true. If the spillovers share a sign, some clustering into `K` clusters of the same size has
  absolute bias no larger than balanced independent assignment
  (Lean, `exists_balanced_clustering_abs_bias_le`, for every `K` that divides `N` and any numbers of
  treated clusters and units). Singleton clusters give equality trivially.

Earlier versions of this note said that the theorem does not survive. That was wrong for the second
reading: the theorem claims "less than or equal", which equality satisfies. The verdict stays
`corrected` because the printed comparator makes it false and because the proof has a wrong step.

**Design:** `N_C` equal-size clusters, half of them treated by complete randomization.

**The fixed-clustering formula is correct.** Lean `E_tauHat_balanced` proves it for
any number `n₁` of treated clusters, not only `N_C/2`, with `p = n₁/K`:

```
E[τ̂_HT] = (1/N) Σ_ij B_ij (1[same] − 1[different]/(K − 1)),
bias    = −(K/(K − 1)) · cutMass(B, C)/N          (`bias_balanced`).
```

With equal-size clusters, HT at `p = n₁/K` equals the difference in means, because
both group sizes are fixed (`dim_eq_tauHat_of_card`, pointwise). Both arms are then
always nonempty (`Pr_bothArms_balanced`), so the difference in means has exactly
HT's bias (`bias_dim_balanced`). Whether clustering reduces it is the same
condition as for HT (`abs_bias_dim_balanced_le_iff`, below), and the fixed-clustering
counterexample below applies to it unchanged (`balanced_dim_fixed_counterexample`).
So Holtz et al.'s Proposition 1 does not carry over to the balanced design for
either estimator.

**A fixed clustering can increase bias,** as EKU say in §2.4.1 (the balanced design "no longer
always achieves bias reduction for every clustering"). So this example refutes only a "for every
mapping" version, which the theorem does not claim. With 4 units,
spillovers only on the pairs {0,2} and {1,3}, and clusters {0,1},{2,3}, the bias is
−2 against −4/3 for balanced independent assignment
(`balanced_fixed_counterexample`). The clustering {0,2},{1,3} has bias zero for the same `B`.

**The random-clustering step has an arithmetic error.** EKU average over a uniformly
random equal-size clustering and write, for `i ≠ j`,

```
Pr(C(i) = C(j)) = (N/N_C − 1)/N.
```

The correct value is `(N/N_C − 1)/(N − 1)`: the other `N/N_C − 1` members of `i`'s
cluster are drawn from the other `N − 1` units (Lean, `pr_same_cluster_uniform`).
Enumerating all equal-size clusterings of 8 units into 4 clusters gives 1/7, while
EKU's formula gives 1/8 (exact computation).

**Consequences:**

- **With the correct probability, the average shows equality.** The cross-pair coefficient becomes
  `(qK − 1)/(K − 1) = −1/(N − 1)`, with `q` the co-membership probability. This is identical to
  balanced independent assignment, so a uniformly random equal-size clustering has, on average,
  exactly its bias (`balanced_uniform_eq_indep`, and `balanced_random_eq_indep` for any law with
  that co-membership probability). When the spillovers share a sign, all the biases share a sign
  too, so some clustering does no worse than the average. That is the repaired theorem.
- **With EKU's own (wrong) probability, the conclusion doesn't follow.** Their closed form
  `−N_C/((N_C − 1)N)` is *more* negative than independent assignment's `−1/(N − 1)` whenever
  `N_C < N`, so it implies more bias, not less (hand derivation). With `N = 8`, `N_C = 4`,
  `B_ij = 1` for `i ≠ j`, and `B_ii = 0`, it gives an estimand of −7/6 against −1 for balanced
  independent assignment, where the average treatment effect is 7 (exact computation).

**When a given clustering reduces bias:** it needs
`(K/(K − 1))·|cutMass(B, C)| ≤ (N/(N − 1))·|cutMass(B, id)|`, which for the difference in means is
`abs_bias_dim_balanced_le_iff`. Nothing guarantees it for an arbitrary clustering. EKU's closing remark, that meaningful reduction occurs "depending only
on the clustering's relationship to the values `B_ij`", agrees with this.

## 2a. EKU §2.4.3: the difference in sample means is not unbiased for `τ^d_ITR`

EKU write: "If a vertex's own treatment is ignorable (as it is under random assignment, independent
or graph clustered), then this estimator will be unbiased for `τ^d_ITR(1, 0)`." It is false under
both kinds of assignment, because the arm sizes are random.

- **Independent assignment** (Lean, `dim_unbiased_counterexample_indep`). Two units with `Y₁ = Z₂`
  and `Y₂ = Z₁`, for any `p` in `(0, 1)`. The estimand is 0, and the estimator is −1 at every
  assignment where it is defined. At `p = 1/2` the treated and control sample means have
  expectations 1/3 and 2/3, where both estimands are 1/2 (exact computation).
- **Graph clustered assignment, with no interference** (Lean,
  `dim_unbiased_counterexample_cluster`). Clusters `{1}` and `{2, 3}`, `Y₁ = Z₁`, other outcomes
  zero, `p = 1/2`. The estimand is 1/3 and the estimator's expectation, given nonempty arms, is 1/2.

**What the paper says elsewhere.** The next paragraph says that such an estimator "will only be
unbiased for the corresponding estimand `μ^d_g(z)` under certain conditions", and gives as one
sufficient condition that `Pr(g_i(Z) = g_i(z))` or `E[Y_i | g_i(Z) = g_i(z)]` is the same for all
vertices. The two-unit example meets both, so that condition is not sufficient in finite samples
either. For the Hájek estimator the paper claims only a "nearly unbiased estimate", with the
footnote "The bias of the Hajek estimator is not zero, but it is typically small and worth the
variance reduction." With equal treatment probabilities the ITR Hájek estimator is the difference
in means (`treatedMean_eq_hajek`, `controlMean_eq_hajek`), so the paper's own footnote contradicts
the sentence above. The paper therefore knows about the ratio bias; the error is in the word
"unbiased" for the simple means.

**Repairs** (all Lean, for any potential outcomes, with or without interference):

- the Horvitz–Thompson estimator with the design's probability is unbiased for `τ^d_ITR`
  (`E_tauHat_eq_tauITR`; Bernoulli and balanced cluster randomization are instances);
- the difference in means is unbiased when arm sizes are fixed: equal-size clusters and a fixed
  number treated (`condE_dim_eq_tauITR_balanced`);
- under Bernoulli cluster randomization with bounded outcomes its bias is at most `gapBound`, of
  order `√H` (`abs_condE_dim_sub_tauITR_le`), so it vanishes when `H → 0`
  (`tendsto_condE_dim_sub_tauITR`). Many clusters are not enough: see `giant_counterexample` in §1a.

Moderate: the theorems are about estimands and are unaffected, but the claim is about an estimator
that a reader would use.

## 2b. EKU Theorem 2.2 and Corollary A.2: true

**Theorem 2.2** (Lean, `abs_bias_threshold_le_indep`). Under independent assignment, a more
restrictive threshold condition has no larger absolute bias. The paper compares numbers of matches
`q` and `q + 1` by changing a random 0 into a 1. The Lean averages the outcome over permutations of
the coins (`sum_threshold_cross`), which gives the comparison for all pairs of levels at once.

- **One common direction is needed** (remark). The statement can be read as "each vertex is
  increasing or decreasing". Then it is false: with five units, `p = 1/2`, `Y₁ = Z₁Z_a`, and
  `Y₂ = −(2/3) Z₂Z_bZ_c`, ITR has bias 0 and a more restrictive condition has bias −1/10 (exact
  computation). The proof assumes a common direction.

**Corollary A.2** (Lean, `abs_bias_threshold_le`). The same holds under graph cluster randomization
when the condition counts matching clusters.

- **FNTR is not a condition of this kind** (minor). The paper closes with "FNTR and ITR can be
  written as cluster-level exposure conditions of this kind". Its own counterexample shows
  otherwise. A unit's neighbors lie in three other clusters with 10, 1, and 1 of them, and at least
  two must match. The large cluster suffices and so do the two small ones together, but neither
  small one does. No set of clusters and threshold give that event (Lean, `nbr_not_threshold`). If
  they did, the corollary would contradict the counterexample printed just before it.
- **The comparison of FNTR with ITR still holds** (Lean, `abs_bias_nbr_le_itr`). Given the unit's
  own cluster, the FNTR event and the outcome both move in one direction with the other clusters, so
  Harris's inequality applies.
- **The counterexample itself is right** (Lean, `nbr_restrictive_counterexample`): at `p = 1/2` the
  conditional means are exactly 1/2 and 3/5, against 1.

**Nits** (hand reading): the counterexample writes `g^B_i` for both functions, where the more
restrictive one is `g^A_i`; "FTNR" for FNTR in §2.4.2; the hole-punching design writes
`W_i ~ Bernoulli(q_{C(i)})`, where `W` is indexed by clusters. The remark in §2.4.1 that the
numerator has `O(N)` terms and the denominator `O(N²)` needs a dense `B` with comparable entries.

## 3. Holtz et al. Proposition 2: false

**The claim:** suppose `B, P ∈ [0, 1]` entrywise and `P_ij = f(B_ij)` with `f`
convex and increasing. Then `Q_C1(P) ≤ Q_C2(P) ⇒ Q_C1(B) ≤ Q_C2(B)`.

**A counterexample** (`holtz_convex_proxy_counterexample`):

- Take `f(x) = x²` and 4 units with `B_01 = B_23 = 0.6`, `B_02 = 1`, `B_13 = 0.1`, all
  other entries 0.
- Let C1 = {0,2},{1,3} and C2 = {0,1},{2,3}.
- Then `Q_C1(P) = 0.72 ≤ 1.01 = Q_C2(P)`, but `Q_C1(B) = 1.2 > 1.1 = Q_C2(B)`.

**Why it fails:** a convex `f` overweights large entries. A clustering that cuts one
large spillover then looks worse under `P` than one that cuts several moderate ones,
even when the moderate ones add up to more. Composing sums with a nonlinear
monotone map doesn't preserve their order. For every `B`, the order is preserved only
when `f` is linear through the origin; that case is `quality_order_linear_proxy`.

**For practice:** the Airbnb proxy, co-occurrence of PDP views, supports only the
weaker, model-conditional claim in their footnote 10. Ranking clusterings by
`Q_C(P)` is sound only if `P ∝ B`. This is the same issue clustersel faces with a
validation graph standing in for spillovers (a held-out `b_n` is `cutMass` for
`B_ij = φ A_ij/d_i`).

## Relevance to clustersel

- **M3 is a special case of M12a.** `bias_linearOutcome_equal` (bias `−φ·b_n`) is
  `bias_linB` with `B_ij = φ·A_ij/deg_i` off the diagonal.
- **Nested candidate menus.** Under one-signed spillovers, coarsening never
  increases bias, so nested candidates such as Louvain resolution levels and
  agglomerative merges are ordered by bias with no data. Only variance and power
  need the validation window. Selection is informative only because variance moves
  the other way.
- **Negative spillovers.** Holtz et al.'s marketplace setting (competition) keeps
  the guarantee. Mixed-sign spillovers, such as complements and substitutes in one
  market, do not.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index"). Assigned 2026-12-10 when the paper was tagged, revised 2026-12-24. Only Eckles, Karrer & Ugander's results are tagged (`Papers/EcklesKarrerUgander/Paper.lean`); Holtz et al.'s Propositions 1 and 2 are in the same folder but belong to another paper and are not tagged.

| Result | Verdict | Severity | Why |
|---|---|---|---|
| EKU Appendix balanced linear case (Theorem A.1) | corrected | moderate | Against independent coin flips with probability `p`, as printed, it is false for every mapping. Against balanced independent assignment, which the proof uses, it is true, but the proof's co-membership probability is wrong, and with the right one the average shows equality. Moderate is our judgment: an appendix result, repaired by naming the comparator; Theorem 2.1 is unaffected. |
| EKU Section 2.4.3 (difference in sample means) | corrected | moderate | "Unbiased" is false because arm sizes are random. Horvitz–Thompson is unbiased, and the bias vanishes when no cluster dominates. |
| EKU Corollary A.2 | asStated | minor | The corollary is true. The remark after it, that FNTR is a cluster-level condition of its kind, is false; the comparison of FNTR with ITR holds by Harris's inequality. |
| EKU Theorem 2.2 | asStated | remark | One common direction of monotonicity is needed, as the proof assumes. |
| EKU Theorem 2.1 | asStated | remark | True under a weaker assumption than stated (no monotonicity), for every clustering rather than "some" mapping. |

## Assumption ledger

Hypotheses in the Lean statements that the paper does not print.

| Alias | Hypothesis | Why |
|---|---|---|
| all Bernoulli statements | `0 < p < 1` | The estimands condition on both arms, so each needs positive probability |
| `thm_2_1`, `thm_2_1_coarsen`, `app_balanced_exists` | One-signed spillovers in place of monotonicity and `B_ij ≥ 0` | Weaker than the paper's assumption |
| `thm_2_2`, `cor_A_2` | `lA i` is at most the size of `J i` | Otherwise the more restrictive condition has probability zero and its conditional mean is undefined |
| `cor_A_2_fntr_vs_itr` | `l i` is at most the number of neighbors `N i` | Same reason |
| `thm_2_2`, `cor_A_2`, `cor_A_2_fntr_vs_itr` | One common direction of monotonicity | The reading of the printed condition that the proof uses |
| `app_balanced_E`, `app_balanced_bias` | `0 < n₁ < K` treated clusters, any clustering | More general than the paper's `n₁ = N_C/2` and equal sizes |
| `app_balanced_exists` | `N = m K` with `m > 0`, `0 < n₁ < K`, and `0 < n₁' < N` | The paper has equal-size clusters and half of them treated |
| `app_balanced_comembership`, `app_balanced_uniform_eq_indep` | An equal-size clustering exists | True whenever `N = m K` (`nonempty_equalSizeClustering`) |
| `app_balanced_random_eq_indep` | Co-membership probability `(N/K − 1)/(N − 1)` | Holds for the uniform equal-size clustering (`app_balanced_comembership`); witness for four units |
| `sec_2_4_3_dim_bias_le`, `sec_2_4_3_dim_bias_tendsto` | Outcomes bounded by a common constant, nonempty populations; `q < 1` or `H → 0` | Part of the repair, not of the paper's claim |

Outcomes in Lean are fixed functions of the assignment. The paper's outcomes also depend on noise
`U`; the Lean `Y_i(z)` is their mean over `U`, which is all that the estimands use.

## Upstream search

Searched with `scripts/find-upstream.py`; logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-24-eku-holtz-fixes.txt`, `2026-12-24-eku-holtz-fixes-2.txt`, and the reviewer's
`2026-12-24-eku-rederivation.txt` and `2026-12-24-eku-rederivation-2.txt`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Harris's inequality for cluster randomization | present, used | `harris_design` (`ExperimentLib/Core/Probability/Harris.lean`); also Mathlib's `Combinatorics/SetFamily/HarrisKleitman.lean` |
| Extending a bijection of subsets to a permutation | present, used | `Equiv.extendSubtype` (Mathlib, `Logic/Equiv/Fintype.lean`) |
| Bias of the difference in means against Horvitz–Thompson | present in this repo, used | `Results/DiffInMeans.lean`, `Results/Hajek/HajekRatio.lean`, and this folder's `HajekGap.lean` |
| Co-membership probability of a uniform equal-size clustering | partial | `uniformDesign` and `E_uniformDesign_comp` (`ExperimentLib/Statistics/DesignBased/Designs.lean`) give invariance under relabelling, not the probability. Terms: `co.?membership`, `equipartition`, `random partition`, `uniform(ly)? random (partition\|clustering\|colou?ring)` |
| Conditional means of a monotone function increase with the number of ones | partial | `local_lubell_yamamoto_meshalkin_inequality_div` (Mathlib, `Combinatorics/SetFamily/LYM.lean`) and the normalized matching property in PaperLib's `Order/Chain/LYM.lean` are for set families, not real functions or thresholds. Terms: `normalized matching`, `Lubell`, `stochastic(ally)? (monotone\|increasing\|dominan)`, `Efron`, `conditional(ly)? (on\|given) the (number\|sum\|count)`; PaperLib's hits for the last two were judged by title only |

## Not formalized or not checked

- Holtz et al.: the findings in §1a and §3 were not rechecked against their source. The mirror tests
  and the Lean statements behind them were rerun.
- The 2017 journal text (Journal of Causal Inference) was not compared.
- Untagged claims of EKU: the closed form of the utility linear-in-means model as a linear outcome
  model (checked by exact computation), the two relative-bias formulas (checked by hand), "nearly
  unbiased" for the Hájek estimator of a general exposure (not checked), and the simulations (not
  checked).
- Lean proves the counterexample to Theorem A.1 for clusters of one size, as the paper's design
  assumes, not for unequal sizes.

## Verification

Run on 2026-12-24, after the review fixes:

- `scripts/lake-locked.sh build ExperimentLib.Papers.EcklesKarrerUgander.Paper` succeeds. The full
  library was not rebuilt.
- `scripts/axcheck.sh EcklesKarrerUgander`: 26 aliases (`paper_result` and `paper_witness`) pass
  (standard axioms only, no vacuous alias, no missing witness).
- `tests/test_exact_bias_reduction.py` (54 tests) and `tests/test_exact_hajek_gap.py` (12 tests)
  pass in a few seconds.
- `check-note-outline.py`, `check-outline-coverage.py`, `check-grades.py`, and `check-sketches.py`
  pass with `--require`.

## Statement grades

The reviewer's grades, updated on 2026-12-24 for the statements added or changed in the fixes. Those
entries were written by the agent that wrote the statements. A separate reader (2026-12-24) checked them and
agreed with each.

```yaml
- alias: thm_2_1_bias
  label: "Theorem 2.1"
  grade: "side result"
  back_translation: |
    For every finite set U of N units, clustering c into labels C, baselines a, real matrix B and
    p with 0 < p < 1, under independent Bernoulli(p) assignment of labels, outcomes
    Y_i = a_i + sum_j B_ij d_j and the Horvitz-Thompson estimator:
    E[HT] - GATE = -(1/N) sum_{i,j : c(i) != c(j)} B_ij.
    (This is the bias display inside the proof, not the inequality of the theorem.)
- alias: thm_2_1
  label: "Theorem 2.1"
  grade: "matched"
  back_translation: |
    Suppose the off-diagonal entries of B are all nonnegative or all nonpositive (diagonal free).
    Then for every clustering c, all baselines a and every p in (0,1), the absolute
    Horvitz-Thompson bias under Bernoulli(p) cluster randomization is at most that under
    independent Bernoulli(p) assignment of units. (E[HT] is the paper's tau_ITR under these
    designs.)
- alias: thm_2_1_coarsen
  label: "Theorem 2.1"
  grade: "matched"
  back_translation: |
    Under the same sign condition on B, if clustering c2 is coarser than c1 (units together in c1
    are together in c2), then for every p in (0,1) the absolute HT bias under Bernoulli(p)
    randomization of c2 is at most that under c1. Taking c1 to be the singletons gives the theorem.
- alias: thm_2_1_mixed_sign
  label: "Theorem 2.1"
  grade: "side result"
  back_translation: |
    Three units, a = 0, B with rows (1,1,-1), (0,1,0), (0,0,1), clusters {0,1},{2}, p = 1/2: the
    absolute HT bias is 1/3 under cluster randomization and 0 under independent assignment. So the
    sign condition cannot simply be dropped.
- alias: app_balanced_E
  label: "Appendix balanced linear case"
  grade: "side result"
  back_translation: |
    For every fixed clustering into K labels, all a and B, and 0 < n < K, when a uniform set of n
    of the K clusters is treated and p = n/K:
    E[HT] = (1/N) sum_{ij} B_ij (1 if c(i) = c(j), else -1/(K-1)).
    (The first display of the proof.)
- alias: app_balanced_bias
  label: "Appendix balanced linear case"
  grade: "side result"
  back_translation: |
    In the same setting, E[HT] - GATE = -(K/(K-1)) (1/N) sum_{i,j : c(i) != c(j)} B_ij.
- alias: app_balanced_fixed_counterexample
  label: "Appendix balanced linear case"
  grade: "side result"
  back_translation: |
    Four units, a = 0, B_02 = B_20 = B_13 = B_31 = 1, all else 0. With clusters {0,1},{2,3} and one
    cluster treated, the HT bias is -2; with two of the four units treated it is -4/3. So the
    inequality does not hold for every clustering. (It does not refute the printed "some mapping":
    the clustering {0,2},{1,3} has bias 0 for this B.)
- alias: thm_2_1_ht_eq_itr
  label: "Theorem 2.1"
  grade: "side result"
  back_translation: |
    For every clustering, all potential outcomes (any interference), and p in (0,1), the expected
    Horvitz-Thompson estimate under Bernoulli(p) cluster randomization equals tau_ITR = (1/N)
    sum_i (E[Y_i | Z_i = 1] - E[Y_i | Z_i = 0]). It connects the theorem's estimand with the
    Horvitz-Thompson form in the other aliases.
- alias: app_balanced_vs_bernoulli_counterexample
  label: "Appendix balanced linear case"
  grade: "counterexample"
  back_translation: |
    Let N >= 1, B_ij = 1 for i != j and 0 on the diagonal, zero baselines. For every clustering
    into K clusters of exactly m units, every 0 < n < K, and every p in (0,1): B is nonnegative,
    the Horvitz-Thompson bias with n of K clusters treated is -N, the bias under independent
    Bernoulli(p) assignment is -(N-1), and the second is strictly smaller in absolute value. So
    with independent coin flips as the comparator no equal-size mapping satisfies the printed
    inequality.
- alias: app_balanced_exists
  label: "Appendix balanced linear case"
  grade: "repair"
  back_translation: |
    Suppose N = m K with m > 0 and the off-diagonal entries of B share a sign. For all baselines,
    0 < n < K and 0 < n' < N, there is a clustering into K clusters of exactly m units whose
    absolute Horvitz-Thompson bias with n of K clusters treated is at most that with n' of the N
    units treated. This is the theorem with balanced independent assignment as the comparator.
- alias: app_balanced_comembership
  label: "Appendix balanced linear case"
  grade: "repair"
  back_translation: |
    Suppose N = m K and an equal-size clustering exists. Under the uniform distribution over the
    maps from units to K labels with every label used m times, two distinct units have the same
    label with probability (N/K - 1)/(N - 1). The paper prints (N/K - 1)/N.
- alias: app_balanced_uniform_eq_indep
  label: "Appendix balanced linear case"
  grade: "repair"
  back_translation: |
    With N = m K, for all a and B (no sign condition), 0 < n < K and 0 < n' < N: the expected
    Horvitz-Thompson estimate with n of K clusters treated, averaged over a uniform equal-size
    clustering, equals the expected estimate with n' of the N units treated. This corrects the
    last two displays of the printed proof.
- alias: app_balanced_random_eq_indep
  label: "Appendix balanced linear case"
  grade: "side result"
  back_translation: |
    The same equality for any random clustering in which every pair of distinct units shares a
    label with probability (N/K - 1)/(N - 1). It is an equality of averages, and does not by
    itself say that some clustering does as well as independent assignment.
- alias: thm_2_2
  label: "Theorem 2.2"
  grade: "regularity"
  back_translation: |
    Units are assigned independently with probability p in (0,1). For each unit i let J_i be a set
    of units and l^A_i, l^B_i thresholds, with condition X for arm b meaning Z_i = b and at least
    l^X_i units of J_i have Z = b. Suppose condition A implies condition B for every unit and arm,
    l^A_i <= |J_i|, and the outcomes are all nondecreasing or all nonincreasing in the assignment.
    Then |tau_{g^A} - tau| <= |tau_{g^B} - tau|, where tau_g averages E[Y_i | condition, arm 1]
    minus the same for arm 0. The bounds on p and l^A only make the conditional means defined.
- alias: cor_A_2
  label: "Corollary A.2"
  grade: "regularity"
  back_translation: |
    The same statement under Bernoulli(p) cluster randomization, where J_i is a set of clusters,
    the condition for arm b is that unit i's cluster is in arm b and at least l_i clusters of J_i
    are, and J_i may also contain i's own cluster (the paper excludes it). The bounds on p and l^A
    only make the conditional means defined.
- alias: cor_A_2_fntr_not_cluster_level
  label: "Corollary A.2"
  grade: "side result"
  back_translation: |
    Thirteen units: unit 0 alone in a cluster, its twelve neighbors in clusters of 10, 1 and 1.
    There are no sets J and thresholds l for which "unit 0 is treated and at least two of its
    neighbors are" is the same event as "unit 0's cluster is treated and at least l_0 clusters of
    J_0 are". This refutes the remark after the corollary, not the corollary.
- alias: cor_A_2_fntr_vs_itr
  label: "Corollary A.2"
  grade: "side result"
  back_translation: |
    For every clustering, neighbor sets N_i, thresholds l_i <= |N_i|, p in (0,1), and outcomes all
    nondecreasing or all nonincreasing: under Bernoulli(p) cluster randomization the estimand that
    conditions on the unit's own arm and at least l_i matching neighbors has absolute bias no
    larger than the ITR estimand.
- alias: cor_A_2_fntr_counterexample
  label: "Corollary A.2"
  grade: "side result"
  back_translation: |
    In the same thirteen-unit example at p = 1/2, with Y_0 = 1 when units 0 and 12 are treated and
    0 otherwise: E[Y_0 | treated, at least 3 treated neighbors] = 1/2, E[Y_0 | treated, at least
    2] = 3/5, and Y_0 = 1 under global treatment. These are the paper's 0.5 and 0.6.
- alias: sec_2_4_3_counterexample_indep
  label: "Section 2.4.3 (difference in sample means)"
  grade: "counterexample"
  back_translation: |
    Two units with Y_1 = Z_2, Y_2 = Z_1, treated independently with probability p in (0,1).
    tau_ITR is 0; the difference in sample means is -1 at every assignment with both arms
    nonempty, so its expectation given that event is -1.
- alias: sec_2_4_3_counterexample_cluster
  label: "Section 2.4.3 (difference in sample means)"
  grade: "counterexample"
  back_translation: |
    Three units, clusters {1} and {2,3}, Y_1 = Z_1 and Y_2 = Y_3 = 0, p = 1/2. tau_ITR under
    cluster randomization is 1/3 and the expected difference in sample means, given both arms
    nonempty, is 1/2.
- alias: sec_2_4_3_ht_unbiased
  label: "Section 2.4.3 (difference in sample means)"
  grade: "repair"
  back_translation: |
    For every design on clusters under which each unit is treated with the same probability p, and
    all potential outcomes, the expected Horvitz-Thompson estimate with probability p equals
    tau_ITR under that design.
- alias: sec_2_4_3_dim_balanced
  label: "Section 2.4.3 (difference in sample means)"
  grade: "repair"
  back_translation: |
    If every cluster has m > 0 units and exactly n of the K clusters are treated, 0 < n < K, the
    difference in sample means has expectation tau_ITR for all potential outcomes.
- alias: sec_2_4_3_dim_bias_le
  label: "Section 2.4.3 (difference in sample means)"
  grade: "repair"
  back_translation: |
    Under Bernoulli(p) cluster randomization of a nonempty population with outcomes bounded by Y,
    if (1-p)^K' + p^K' < 1 with K' the number of nonempty clusters, the difference between the
    expected difference in sample means (given both arms nonempty) and tau_ITR is at most the
    explicit bound gapBound(p, Y, H, K'), with H the sum of squared cluster shares.
- alias: sec_2_4_3_dim_bias_tendsto
  label: "Section 2.4.3 (difference in sample means)"
  grade: "repair"
  back_translation: |
    Along any sequence of such experiments with nonempty populations, a common outcome bound,
    fixed p in (0,1), and H -> 0, that difference tends to 0.
```

## Proof sketches

```yaml
- label: "Theorem 2.1"
  sketch: |
    Each unit's Horvitz-Thompson term under `linB` is expanded into the unit's own treatment
    indicator and products of pairs of indicators (`integrand_linB`), and the Bernoulli cluster
    moments give `E_tauHat_linB`: the expectation is `(1/N) Σ B_ij 1[C(i) = C(j)]`, so with
    `gate_linB` the bias is `−cutMass(B, C)/N` (`bias_linB`). `abs_cutMass_antitone` compares the
    cut sums entry by entry: when the spillovers share a sign, coarsening a clustering moves every
    cut entry towards zero (`abs_bias_antitone_coarsen`), and Theorem 2.1 is the case where the
    finer clustering is `id` (`abs_bias_le_indep`). The paper compares the same two sums under
    `B_ij ≥ 0`; the Lean needs no condition on the diagonal. The sign condition is needed:
    `mixed_sign_counterexample` has three units with bias `1/3` when clustered and zero when not.
- label: "Theorem 2.2"
  sketch: |
    Theorem 2.2 is Corollary A.2 with singleton clusters (`clus = id`), so the argument is given
    here for coins. Fix a unit and an arm. The outcome is averaged over the coins outside `J_i`,
    as in the paper (`sum_split`, `sumOutside`), leaving a function `g` of the coins in `J_i` that
    increases with matches. Condition A asks for more matches than the event "B but not A". If `x`
    has no more matches than `x'`, a permutation carries the matches of `x` into those of `x'`
    (`exists_perm_match`), so the average of `g` over permutations of `x` is at most that over
    permutations of `x'`. The coin weights do not change under permutations, so the weighted sums
    satisfy the cross-multiplied inequality (`sum_threshold_cross`). The paper instead changes a
    random 0 into a 1 and goes from `q` to `q + 1` by induction. The inequality gives `E[Y_i | B]
    ≤ E[Y_i | A]` (`condE_threshold_le`), and both are at most the value under global treatment
    (`condE_le_const`). Averaging over units, with the other arm handled the same way, compares
    the two biases (`abs_bias_exposure_le`). Decreasing responses follow by negating the outcomes.
- label: "Corollary A.2"
  sketch: |
    The proof of Theorem 2.2, with the coins of clusters in place of units
    (`abs_bias_threshold_le`). A unit's own cluster may be in `J_i`: given its own arm it always
    matches, which shifts the threshold by one. FNTR is not a condition of this kind: in the
    paper's example any `J` and `l` that accept the large cluster alone and the two small ones
    together must accept one of the small ones, by a finite check over the sets `J`
    (`nbr_not_threshold`). For FNTR against ITR, fix the own coin at arm `b` (`E_own_mul`). The
    FNTR indicator and the outcome are then both monotone in the other coins in the same
    direction, so Harris's inequality gives `E[Y | FNTR] ≥ E[Y | own arm]`
    (`nbrArm_closerToGlobal`), and the bias comparison is the same as before
    (`abs_bias_nbr_le_itr`).
- label: "Section 2.4.3 (difference in sample means)"
  sketch: |
    The counterexamples are finite sums: two units whose outcomes are each other's treatments, and
    three units in clusters of one and two (`dim_unbiased_counterexample_indep`,
    `dim_unbiased_counterexample_cluster`). For the Horvitz-Thompson repair, each unit's term
    `E[Z_i Y_i]/p` is `E[Y_i | Z_i = 1]` because `Pr(Z_i = 1) = p`, and likewise for control
    (`E_tauHat_eq_tauITR`). With equal clusters and a fixed number treated, the arm sizes are
    constants and the difference in means is the Horvitz-Thompson estimator
    (`condE_dim_eq_tauITR_balanced`). Under Bernoulli randomization, the gap between the two is a
    ratio bias. A second-order expansion of the ratio and Cauchy-Schwarz bound it by `gapBound`
    (`abs_dim_sub_ht_le`), which tends to zero with `H` (`tendsto_condE_dim_sub_tauITR`). The
    paper gives no proof.
- label: "Appendix balanced linear case"
  sketch: |
    With `n₁` of `K` clusters treated, the inclusion probabilities of complete randomization give
    `E_tauHat_balanced`: same-cluster pairs have weight one and cross-cluster pairs `−1/(K − 1)`,
    so the bias is `−(K/(K − 1)) cutMass(B, C)/N` (`bias_balanced`), as in the paper. When `B_ij =
    1` off the diagonal and clusters have size `N/K`, the cut mass is `N(N − N/K)` and the bias is
    `−N` for every clustering, against `−(N − 1)` for coin flips
    (`balanced_gt_bernoulli_of_complete`). For the average over equal-size clusterings,
    relabelling two units preserves the uniform law, so all `N − 1` other units are equally likely
    to share unit `i`'s cluster, and exactly `N/K − 1` do. This gives `(N/K − 1)/(N − 1)`
    (`pr_same_cluster_uniform`), where the paper prints denominator `N`. Each cross pair then has
    average weight `−1/(N − 1)`, the value for balanced independent assignment
    (`balanced_random_eq_indep`, `balanced_uniform_eq_indep`). With one-signed spillovers all the
    biases share a sign, so if every clustering had a larger absolute bias the average would too,
    a contradiction (`exists_balanced_clustering_abs_bias_le`). A single clustering can do worse
    (`balanced_fixed_counterexample`).
```
