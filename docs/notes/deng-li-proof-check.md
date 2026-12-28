# Proof check: Deng, Li, Zhang, Wang & Chen, aggregated dyadic data (arXiv:2402.12653)

**Date:** 2026-12-03 (JRN-594, Lean milestone M29). Split on 2026-12-22 from
`docs/notes/dyadic-proof-check.md`, which now covers only Li, Deng, Wang & Miao (arXiv:2505.20780).
Re-derived and graded on 2026-12-22, with the fixes applied on 2026-12-23 (JRN-714; see "Review").

**Source.** arXiv:2402.12653v1, "Unbiased estimation for total treatment effect under interference
using aggregated dyadic data" (the only version). Read in full: Sections 1 to 5 and Appendix A
(proofs of Propositions 3.1 to 3.6).

Read from: LaTeX source (this backfill, 2026-12-22, `~/data/experiment-lib/papers/2402.12653/src/main.tex`).
How the original check of 2026-12-03 read the paper is unrecorded.

**Method.** Every claim in the Summary table was derived by hand, checked by exact enumeration, and
proved in Lean: `ExperimentLib/Papers/DengLi/` for the paper, `ExperimentLib/Core/Dyadic/` for the
paper-independent results. A finding that rests on something other than Lean says so where it is made. `tests/test_exact_dyadic.py` covers both papers (`fractions.Fraction`;
designs are probability tables over all assignments of 2 to 6 units).

**Setup.** `Y_ij(z_i, z_j)` is the interaction from `i` to `j`, for `i ≠ j`. Per unit,
`τ = (1/n) ∑_{i≠j} (Y_ij(1,1) − Y_ij(0,0))`. One pair has a sender effect
`β_ij = Y_ij(1,0) − Y_ij(0,0)`, a receiver effect `γ_ij = Y_ij(0,1) − Y_ij(0,0)` and an interaction
`ζ_ij`, and `B, G, I` are their sums over ordered pairs divided by `n`, so `τ = B + G + I`. The
paper's linear model is this setup and nothing more (`exists_linPair`). Its `p` and `π` (enrollment and
treatment given enrollment) are `e` and `π` here.

## Summary

Status **True** means true as printed. "Theirs" means the paper states it, "ours" that I did not
find it in the paper.

| Claim | Origin | Status | Lean |
|---|---|---|---|
| Props. 3.1 and 3.2: means of the received and sent contrasts | theirs | **True** | `E_recvHT_bdc`, `E_sentHT_bdc`; any `p_i`: `E_recvHT`, `E_sentHT` |
| Theorem 3.1: `E[sum] = B + G + 2πI`, unbiased at `π = 1/2` | theirs | **True** | `E_sumHT_bdc`, `E_sumHT_bdc_half`; any `p_i`: `E_sumHT` |
| §3.3: with self-pairs the sum's bias at `1/2` is the mean self effect | theirs | **True** | `dl_selfPair_bias_half`; any `π`: `dl_selfPair_bias` |
| §3.3: even with self-pairs the sum improves on the received contrast | theirs | **False** | `selfPair_counterexample` |
| Props. 3.3 and 3.4, Theorem 3.2: bias `−(1 − 2eπ) I` | theirs | **True** for independent enrollment | `E_enrollRecv_userEnroll`, `E_enrollSent_userEnroll`, `E_enrollSum_sub_tauP_userEnroll`, `E_enrollSum_userEnroll`; any enrollment design: `E_enrollSum` |
| after Theorem 3.2: the sum is biased when `e < 1` and `I ≠ 0` | theirs | **False** at `eπ = 1/2` | `remarkPair_enrollSum_unbiased` |
| display after Theorem 3.2: difference of the two biases | theirs | **Wrong sign** | `remark_difference_sign` |
| after Theorem 3.2: the sum's absolute bias is smaller than the received contrast's | theirs | **False** | `remarkPair_enrollSum_biased`; exact condition `abs_bias_sum_le_iff`; sufficient `abs_bias_sum_le_of_same_sign` |
| Theorem 3.3: the printed bias against the printed expectation | theirs | **Contradict each other** unless `π = 1/2`, `σ̄ = 0` or `I = 0` | `statedExpCluster_sub_eq_statedBias_iff` |
| Theorem 3.3 and Props. 3.5, 3.6: expectation with `σ̄` | theirs | **False** in general; right with the interaction's within-cluster share | `E_enrollSum_sub_tauP_unitDesign`, `E_enrollSum_eq_statedExpCluster_share`, `E_enrollSum_eq_statedExpCluster_iff`, `E_enrollRecv_and_enrollSent_unitDesign`, `statedBiasCluster_counterexample`, `path_counterexample`, `statedRecvSentCluster_counterexample`; right with `σ̄` for equal interactions and equal contact counts: `E_enrollSum_eq_statedExpCluster_of_regular` |
| after Theorem 3.3: enrolling clusters lowers the absolute bias | theirs | **False** in general; it is not raised for `π ≤ 1/2` and interactions of one sign | `cluster_enrollment_counterexample`, `cluster_enrollment_abs_bias_le`, `cluster_enrollment_gain` |
| after Theorem 3.3: enrolling clusters costs no statistical power | theirs | **False** as a claim about the variance at every outcome table: `93/2` against `273/10`, both designs unbiased | `two_stage_variance_counterexample` |
| The received and sent contrasts are the ADE and AIE of the received metric, and the sum is `f′(p)` with `f` quadratic | ours | **True** | `E_recvHT_eq_ade`, `E_sentHT_eq_aie`, `bernPoly_mean_recv`, `E_sumHT_eq_deriv` |
| Partial enrollment does not bias the pair estimator: enrolled pairs alone, weighted by their pair enrollment probability, are unbiased for the population's `τ` | ours | **True** for any enrollment design that enrolls every pair with positive probability | `E_pairEnroll` |

## Paper outline

Transcribed on 2026-12-22 from `src/main.tex` by line range, after the Lean was written (a
backfill, not the pre-formalization outline). Comment lines are dropped.

```yaml
estimand: 'tau = (1/n) sum_i [Y_i(W = 1) - Y_i(W = 0)]'
settings:
  full_population:
    random: 'the treatment vector W'
    fixed: 'potential pair outcomes and the graph'
    law: 'independent Bernoulli(pi) treatment of all n units'
    results: ['Proposition 3.1', 'Proposition 3.2', 'Theorem 3.1', 'Section 3.3, self-pair bias', 'Section 3.3, sum improves on received']
  sub_population:
    random: 'enrollment V and treatment W'
    fixed: 'potential pair outcomes and the graph'
    law: 'independent Bernoulli(p) enrollment, Bernoulli(pi) treatment of the enrolled, control for the rest'
    results: ['Proposition 3.3', 'Proposition 3.4', 'Theorem 3.2', 'Remark after Theorem 3.2']
  two_stage:
    random: 'cluster enrollment and unit treatment W'
    fixed: 'potential pair outcomes and the graph, and the clusters'
    law: 'each cluster enrolled with probability p (read as independent), enrolled units treated by independent Bernoulli(pi) coins'
    results: ['Propositions 3.5 and 3.6', 'Theorem 3.3', 'Remark after Theorem 3.3', 'Statistical power of two-stage enrollment', 'Sample variance for inference']
  numerical:
    random: 'assignments in the simulations and the Weixin experiment'
    fixed: 'the generated coefficients in the simulations'
    law: 'Bernoulli and two-stage designs'
    results: ['Simulations and applications']
results:
  - label: 'Equation (1)'
    kind: 'definition'
    source: "own"
    statement: |
      Consider a finite population of $n$ individuals. Let $W_i \in \{0,1\}$ represent the random binary treatment assignment for individuals $i$, where 1 and 0 denote treatment and control, respectively. Let $\mathbf{W} = (W_1,\dots,W_n)^{\intercal} \in \Omega \overset{\Delta}{=}  \{ 0, 1 \}^n$, a vector of length $n$, be the experiment assignment vector for all individuals. Let $Y_i(\mathbf{W})$ denote the potential outcome for individual $i$ if the treatment vector $\mathbf{W}$ is implemented. Our goal is to estimate the total treatment effect (TTE). TTE is defined as the difference in population mean when all individuals are placed in treatment versus control, which can be expressed as
      \begin{equation}\label{equa: tte}
      \tau \overset{\Delta}{=} \frac{1}{n} \sum_{i=1}^n \Big[Y_i(\mathbf{W} = \mathbf{1}) - Y_i(\mathbf{W} = \mathbf{0})\Big].
      \end{equation}
      where $\mathbf{1} = (1,\dots,1)^{\intercal}, \mathbf{0} = (0,\dots,0)^{\intercal}$. In what follows, expectations $\mathbb{E}$ are over the treatment assignment only, potential outcomes are considered fixed. Under SUTVA, $Y_i(\mathbf{W}) = Y_i(W_i)$ for all $\mathbf{W} \in \Omega$. Therefore, TTE can be simplified as
    inherits: []
    depends_on: []
    readings: []
  - label: 'Network graph'
    kind: 'definition'
    source: "own"
    statement: |
      In the following sections, we consider that the interference can be characterized by a directed graph $G = (V, E)$, where the node set $V = \{1, 2, \dots, n\}$ represents the individuals, and $E=\{ (i, j)\}$ is the collection of edges that represent interference between individuals. We use $|E|$ to denote the cardinality of $E$, which is the number of edges in the graph. Each graph is represented by an adjacency matrix. Let $A$ be an $n\times n$ matrix with entries $(A_{ij})_{1\leq i,j \leq n}$ where $A_{ij} \in \{0, 1\}$ with $A_{ii} = 0$, and for $i\neq j$,
      \begin{equation}
      A_{ij} \overset{\Delta}{=} \begin{cases}
      0 & \text{no edge between $i$ and $j$} \\
      1 & \text{direct edge from $i$ to $j$}.
      \end{cases}
      \end{equation}
      We let $N_u(j) \overset{\Delta}{=} \{i: A_{ij} = 1 \}$ and $N_d(j) \overset{\Delta}{=} \{i: A_{ji} = 1 \}$ represent the upstream neighbors and downstream neighbors set of user $j$ with respect to the graph, respectively. Throughout the article, we assume that the network graph $G$ is fixed and known.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Assumption A1'
    kind: 'assumption'
    source: "own"
    statement: |
      \begin{hypA}
      \label{hyp:neighbor_interference}
      (Neighborhood Interference) The potential outcomes only depend on one's own and neighbors' treatment assignments: $Y_i (\mathbf{W}) = Y_i (\mathbf{W}^{\prime})$ if $W_i = W_i^{\prime}$ and $W_j = W_j^{\prime}$ for all $j \in N_u(i) \cup N_d(i)$.
      \end{hypA}
    inherits: []
    depends_on: ['Network graph']
    readings: []
  - label: 'Aggregated dyadic data'
    kind: 'definition'
    source: "own"
    statement: |
      To estimate the total treatment effect, we propose an assumption that is applicable in real-world scenarios and pertains to potential outcomes. We denote the network graph characterizing the interference as $G = (V, E)$, and adopt the neighborhood interference assumption (A\ref{hyp:neighbor_interference}). In a given scenario, each direct edge $(i,j) \in E$ is associated with an outcome, represented as $z_{i,j}$. The outcome for unit $j$, denoted as $Y_j$, is defined as the summation of these associated outcomes from its upstream neighbors.
      \begin{equation}
      Y_j = \sum_{i \in N_u(j)} z_{i,j}.
      \end{equation}
      It's important to note that $z_{i,j}$ does not necessarily need to be symmetric for the pair $(i,j)$, which means that $z_{i,j} \neq z_{j,i}$ is permissible. Additionally, we set $z_{i,i} = 0$, indicating that we are considering a graph without a self-loop. The value of $z_{i,i}$ will influence the properties of our estimators, a point that will be illustrated in the subsequent section. For each unit $j$, we denote $D_j$ as the summation of paired outcomes from downstream neighbors:
      \begin{equation}
      D_j = \sum_{i \in N_d(j)} z_{j,i}.
      \end{equation}
      To simplify the formula, we assume that $z_{i,j} = 0 $ if $(i,j) \notin E$. Then the TTE $\tau$ can be expressed as follows:
      \begin{equation}\label{equa: tteinmodel}
      \tau =  \frac{1}{n}\sum_{i\neq j}\Big(\beta_{i,j} + \gamma_{i,j} + \zeta_{i,j}\Big).
      \end{equation}
    inherits: ['Assumption A1']
    depends_on: ['Network graph', 'Equation (1)']
    readings: []
  - label: 'Assumption A2'
    kind: 'assumption'
    source: "own"
    statement: |
      \begin{hypA}
      \label{hyp:pair}
      For each $(i,j)$, the potential outcomes $z_{i,j}(\mathbf{W})$ only depend on unit $i$ and unit $j$'s treatment assignments: for any $\mathbf{W}, \mathbf{W}^{\prime} \in \Omega$, if $W_i = W_i^{\prime}$ and $W_j = W_j^{\prime}$, then $z_{i,j} (\mathbf{W}) = z_{i,j} (\mathbf{W}^{\prime})$.
      \end{hypA}
    inherits: []
    depends_on: ['Network graph']
    readings: []
  - label: 'Equation (7)'
    kind: 'assumption'
    source: "own"
    statement: |
      Assumption (A\ref{hyp:pair}) embodies a specific form of the neighbor interference assumption, which is plausible considering that most dyadic data originate from pairwise interactions between units. Under this assumption, we further propose that $z_{i,j}(\mathbf{W})$ can be modeled as follows:
      \begin{equation}\label{equa: zijmodel}
      z_{i,j}(\mathbf{W}) =  \alpha_{i,j} + \beta_{i, j} W_i + \gamma_{i, j} W_j + \zeta_{i,j} W_i W_j.
      \end{equation}
    inherits: ['Assumption A2']
    depends_on: ['Assumption A2']
    readings:
      - choice: 'whether the linear form restricts the pair outcomes'
        reading: 'it does not: four coefficients for the four values of (W_i, W_j), for i != j'
        evidence: 'under A2 each z_{i,j} is a function of two binary treatments'
  - label: 'Equations (11) to (13)'
    kind: 'definition'
    source: "own"
    statement: |
      Consider a simple Bernoulli randomization experiment, where each unit in the experiment is randomly assigned to either the treatment group or the control group. Let $\pi = \mathbb{P}(W_i = 1)$ represent the treatment probability. We define two Horvitz-Thompson (HT) estimators:
      \begin{equation}\label{equa: htate}
      \hat{\tau}^{1}(\pi) = \frac{1}{n} \sum_{i=1}^n\frac{W_i Y_i}{\pi} - \frac{1}{n} \sum_{i=1}^n \frac{(1-W_i)Y_i}{1-\pi},
      \end{equation}
      and
      \begin{equation}\label{equa: htdiffuse}
      \hat{\tau}^{2}(\pi) = \frac{1}{n} \sum_{i=1}^n\frac{W_i D_i}{\pi} - \frac{1}{n} \sum_{i=1}^n \frac{(1-W_i)D_i}{1-\pi}.
      \end{equation}
      The parameter $\pi$ in the estimators suggests that the properties of the estimators are dependent on $\pi$. The $\hat{\tau}^{1}(\pi)$ is a commonly used estimator in causal inference. It is widely recognized that $\hat{\tau}^{1}(\pi)$ is biased for the total treatment effect $\tau$ when interference exists \cite{eckles, gui}.
      Finally, we define a new estimator $\hat{\tau}(\pi)$ as the sum of $\hat{\tau}^1(\pi)$ and $\hat{\tau}^1(\pi)$. That is,
      \begin{equation}\label{equa: htadd}
      \hat{\tau}(\pi) \overset{\triangle}{=} \hat{\tau}^1(\pi) + \hat{\tau}^2(\pi).
      \end{equation}
    inherits: []
    depends_on: ['Aggregated dyadic data']
    readings:
      - choice: 'the text defines the sum as tau^1 + tau^1'
        reading: 'tau(pi) = tau^1(pi) + tau^2(pi)'
        evidence: 'equation (13), on the next lines of the source, prints tau^1 + tau^2'
  - label: 'Proposition 3.1'
    kind: 'result'
    source: "own"
    statement: |
      \begin{prop}\label{prop: prop1}
      $\mathbb{E}\big[\hat{\tau}^1(\pi)\big] = \frac{1}{n} \sum_{i \neq j} \big( \gamma_{i,j} + \zeta_{i,j}\pi \big).$
      \end{prop}
    inherits: ['Assumption A2', 'Equation (7)']
    depends_on: ['Equations (11) to (13)', 'Equation (7)']
    readings: []
  - label: 'Proposition 3.2'
    kind: 'result'
    source: "own"
    statement: |
      \begin{prop}\label{prop: prop2}
      $\mathbb{E}\big[\hat{\tau}^2(\pi)\big] = \frac{1}{n} \sum_{i \neq j} \big(\beta_{i, j} + \zeta_{i,j} \pi\big) .$
      \end{prop}
    inherits: ['Assumption A2', 'Equation (7)']
    depends_on: ['Equations (11) to (13)', 'Equation (7)']
    readings: []
  - label: 'Theorem 3.1'
    kind: 'result'
    source: "own"
    statement: |
      \begin{theorem}\label{thm: thm1}
      Assume (A\ref{hyp:pair}) and that the experiment includes all units, the expectation of $\hat{\tau}(\pi)$ is
      $$\mathbb{E}\big[\hat{\tau}(\pi)\big] =  \frac{1}{n} \sum_{i \neq j} \big( \beta_{i, j} + \gamma_{i, j} + 2\pi\zeta_{i,j}\big).
      $$
      When $\pi=0.5$, that is, when treatment and control assignments are equally probable, $\hat{\tau}(0.5)$ is an unbiased estimator of the total treatment effect $\tau$.
      \end{theorem}
    inherits: ['Equation (7)']
    depends_on: ['Proposition 3.1', 'Proposition 3.2', 'Assumption A2', 'Equations (11) to (13)', 'Equation (1)']
    readings: []
  - label: 'Section 3.3, self-pair bias'
    kind: 'result'
    source: "own"
    statement: |
      There are several important points to note in this subsection. Firstly, our proposed estimator relies heavily on assumption (A\ref{hyp:pair}), which states that $z_{i,j}$ depends solely on the treatment assignments of unit $i$ and unit $j$. This assumption is akin to the neighborhood interference assumption. While a similar approach to the method in \cite{athey} can be used to test assumption A\ref{hyp:pair}, it may not be as efficient. Secondly, we assume that  $z_{i,i} = 0$ for all $i$. This assumption is crucial for the unbiased property of $\hat{\tau}$. If we were to allow $z_{i,i} \neq 0$, then it can be shown that when $\pi = 0.5$, the bias of $\hat{\tau}$ is $\frac{1}{n}\sum_{i}(\beta_{i,i}+\gamma_{i,i}+\zeta_{i,i})$. However, even when $z_{i,i} \neq 0$, compared to $\hat{\tau}^1$, our proposed estimator $\hat{\tau}$ still shows an improvement in terms of bias, which further underscores its potential usefulness in practice. We leave the proof of this statement to the reader.
    inherits: ['Assumption A2', 'Equation (7)']
    depends_on: ['Theorem 3.1']
    readings:
      - choice: 'how a self-pair enters the aggregates and the estimand'
        reading: 'z_{i,i} is a function of W_i alone, enters both Y_i and D_i, and counts once in tau'
        evidence: 'the printed bias (1/n) sum_i (beta_ii + gamma_ii + zeta_ii) is then the excess of the second copy'
  - label: 'Section 3.3, sum improves on received'
    kind: 'result'
    source: "own"
    statement: |
      There are several important points to note in this subsection. Firstly, our proposed estimator relies heavily on assumption (A\ref{hyp:pair}), which states that $z_{i,j}$ depends solely on the treatment assignments of unit $i$ and unit $j$. This assumption is akin to the neighborhood interference assumption. While a similar approach to the method in \cite{athey} can be used to test assumption A\ref{hyp:pair}, it may not be as efficient. Secondly, we assume that  $z_{i,i} = 0$ for all $i$. This assumption is crucial for the unbiased property of $\hat{\tau}$. If we were to allow $z_{i,i} \neq 0$, then it can be shown that when $\pi = 0.5$, the bias of $\hat{\tau}$ is $\frac{1}{n}\sum_{i}(\beta_{i,i}+\gamma_{i,i}+\zeta_{i,i})$. However, even when $z_{i,i} \neq 0$, compared to $\hat{\tau}^1$, our proposed estimator $\hat{\tau}$ still shows an improvement in terms of bias, which further underscores its potential usefulness in practice. We leave the proof of this statement to the reader.
    inherits: ['Assumption A2', 'Equation (7)']
    depends_on: ['Section 3.3, self-pair bias', 'Equations (11) to (13)']
    readings:
      - choice: 'at which pi, and in what sense the bias is improved'
        reading: 'at pi = 0.5, |bias of tau| <= |bias of tau^1| for all outcomes'
        evidence: 'the sentence follows the bias at pi = 0.5 and says "in terms of bias"; the proof is left to the reader'
  - label: 'Sub-population experiment'
    kind: 'definition'
    source: "own"
    statement: |
      Let's suppose we randomly select a proportion $p(0 < p \leq 1)$ of the population to participate in the experiment. For each user $i$, we use $V_i \in \{0,1\}$ to denote whether user $i$ is included in the experiment or not. Users who are included in the experiment are then assigned to either the treatment or control group through a Bernoulli randomization process. Let's denote $\pi = \mathbb{P}(W_i = 1 | V_i = 1)$ as the probability of users in the experiment receiving the treatment. To simplify the problem, we'll assume that users who are not included in the experiment receive the control group strategy, i.e., $\mathbb{P}(W_i = 0 | V_i = 0)=1$. Under these assumptions, the two HT estimators become functions of $p$ and $\pi$:
      \begin{equation}\label{equa: htate2}
      \hat{\tau}^{1}(p, \pi) = \frac{1}{n} \sum_{i=1}^n\frac{V_iW_i Y_i}{p\pi} - \frac{1}{n} \sum_{i=1}^n \frac{V_i(1-W_i)Y_i}{p(1-\pi)},
      \end{equation}
      and
      \begin{equation}\label{equa: htdiffuse2}
      \hat{\tau}^{2}(p, \pi) = \frac{1}{n} \sum_{i=1}^n\frac{V_i W_i D_i}{p\pi} - \frac{1}{n} \sum_{i=1}^n \frac{V_i (1-W_i)D_i}{p(1-\pi)}.
      \end{equation}
      This setup allows us to explore how the proportion of the population included in the experiment and the probability of receiving treatment affect the bias of our estimators. The bias property of these two estimators are presented below.
    inherits: []
    depends_on: ['Equations (11) to (13)']
    readings:
      - choice: 'what "randomly select a proportion p" means'
        reading: 'V_i are independent Bernoulli(p), independent of the treatment coins'
        evidence: 'the proofs of Propositions 3.3 and 3.5 use E[V_i (1 - W_i) W_j] = p^2 pi (1 - pi)'
  - label: 'Proposition 3.3'
    kind: 'result'
    source: "own"
    statement: |
      \begin{prop}\label{prop: prop4}
      $\mathbb{E}\big[\hat{\tau}^1(p, \pi)\big] = \frac{1}{n} \sum_{i \neq j} \big(\gamma_{j,i} + p\pi\zeta_{j,i} \big) .$
      \end{prop}
    inherits: ['Assumption A2', 'Equation (7)']
    depends_on: ['Sub-population experiment']
    readings: []
  - label: 'Proposition 3.4'
    kind: 'result'
    source: "own"
    statement: |
      \begin{prop}\label{prop: prop5}
      $\mathbb{E}\big[\hat{\tau}^2(p, \pi)\big] = \frac{1}{n} \sum_{i \neq j} \big(\beta_{i,j}+ p\pi\zeta_{i,j}\big) .$
      \end{prop}
    inherits: ['Assumption A2', 'Equation (7)']
    depends_on: ['Sub-population experiment']
    readings: []
  - label: 'Theorem 3.2'
    kind: 'result'
    source: "own"
    statement: |
      Note that $\hat{\tau}(p, \pi) = \hat{\tau}^1(p, \pi) + \hat{\tau}^2(p, \pi)$, We have the following theorem about $\hat{\tau}(p, \pi)$.
      \begin{theorem}\label{thm: thm2}
      Assume (A\ref{hyp:pair}). The expectation of $\hat{\tau}(p, \pi)$ is
      \begin{equation}
      \mathbb{E}\big[\hat{\tau}(p, \pi)\big] =  \frac{1}{n} \sum_{i \neq j} \big( \beta_{i, j} + \gamma_{i, j} + 2p\pi\zeta_{i,j}  \big).
      \end{equation}
      and the bias is
      \begin{equation}\label{equa:bias_sub}
      \mathbb{E}\big[\hat{\tau}(p, \pi) - \tau\big] = - \frac{1-2p\pi}{n} \sum_{i \neq j} \zeta_{i,j}.
      \end{equation}
      \end{theorem}
    inherits: ['Equation (7)']
    depends_on: ['Proposition 3.3', 'Proposition 3.4', 'Assumption A2', 'Sub-population experiment', 'Equation (1)']
    readings: []
  - label: 'Remark after Theorem 3.2'
    kind: 'result'
    source: "own"
    statement: |
      Theorem \ref{thm: thm1} can be seen as a special case of Theorem \ref{thm: thm2}. Specifically, when $p = 1$, meaning the entire population is included in the experiment, Theorem \ref{thm: thm2} simplifies to Theorem \ref{thm: thm1}. However, in general, we have $\sum_{i \neq j} \zeta_{i,j} \neq 0$. This implies that the estimator $\hat{\tau}(p, \pi)$ in a sub-population experiment (where $p<1$) is biased for the total treatment effect. Furthermore, there are $O(|E|)$ terms in the summands of $\sum_{i \neq j} \zeta_{i,j}$, which suggests that the bias is $O\Big(\frac{|E|}{n}\Big)$. When comparing the biases of the two estimators $\hat{\tau}(p, \pi)$ and $\hat{\tau}^{1}(p, \pi)$, we find that the difference in their expected biases is given by:
      \begin{equation*}
      \mathbb{E}\big[\hat{\tau}^{1}(p, \pi) - \tau\big] - \mathbb{E}\big[\hat{\tau}(p, \pi) - \tau\big] = \frac{1}{n} \sum_{i \neq j} (\beta_{i,j} + p\pi \zeta_{i,j}).
      \end{equation*}
      This result implies that the absolute bias of $\hat{\tau}(p, \pi)$ is smaller than the absolute bias of $\hat{\tau}^{1}(p, \pi)$. In other words, the estimator $\hat{\tau}(p, \pi)$ is more accurate in estimating the total treatment effect when only a subset of the population is included in the experiment.
    inherits: ['Assumption A2', 'Equation (7)']
    depends_on: ['Theorem 3.2', 'Proposition 3.3']
    readings:
      - choice: 'for which outcomes the absolute bias is claimed to be smaller'
        reading: 'for all outcomes, p in (0, 1), and pi in (0, 1)'
        evidence: 'the text states it with no condition ("This result implies")'
  - label: 'Two-stage experiment'
    kind: 'definition'
    source: "own"
    statement: |
      Given a network graph $G$, let's assume we can partition the graph into disjoint clusters using common clustering algorithm like Louvain community detection \cite{blondel2008fast}. Our two-stage experiment scheme consists of two steps:
      \begin{enumerate}
      \item First, we randomly select $p$ percent of the clusters to form the sub-population in the experiment.
      \item Second, we randomly assign the units in the sub-population to either the treatment group with probability $\pi$, or the control group with probability $1-\pi$.
      \end{enumerate}
      A visualization of this two-stage experiment process is provided in Figure \ref{fig:two_stage_expt}. Similar to the setting in subsection \ref{subsec:subpopulation}, for each user $i$, we use $V_i \in \{0,1\}$ to  indicate whether they are included in the experiment, with $\mathbb{P}(V_i = 1) = p$. Users who are not included in the experiment are assigned the control strategy. To distinguish this scenario from the one discussed in subsection \ref{subsec:subpopulation}, we denote the two HT estimators in \eqref{equa: htate2} and \eqref{equa: htdiffuse2} as $\hat{\tau}^{1}_c(p, \pi)$ and $\hat{\tau}^{2}_c(p, \pi)$, respectively. The HT estimator of the total treatment effect is then given by $\hat{\tau}_c(p, \pi) = \hat{\tau}^{1}_c(p, \pi) + \hat{\tau}^{2}_c(p, \pi)$. Finally, let $\bar{\sigma}$ denote the proportion of each user's friends within the same cluster relative to their total number of friends, i.e.,
      \begin{equation*}
      \bar{\sigma} = \frac{1}{n}\sum_{i} \frac{|\{j:j \text{ and }i \text{ are in the same cluster}\}|}{d_i}
      \end{equation*}
      We have the following results.
    inherits: []
    depends_on: ['Sub-population experiment', 'Network graph']
    readings:
      - choice: 'how p percent of the clusters are selected'
        reading: 'each cluster is enrolled independently with probability p; units are then treated by independent pi coins'
        evidence: 'the text gives P(V_i = 1) = p, and the proof of Proposition 3.5 uses p^2 pi (1 - pi) across clusters; a fixed number of clusters is not excluded by the text'
      - choice: 'who counts as a friend in sigma-bar'
        reading: 'the numerator counts the friends of i in the cluster of i, and d_i counts all friends of i'
        evidence: 'the prose says "the proportion of each user''s friends within the same cluster"; the displayed numerator omits the word friend'
  - label: 'Propositions 3.5 and 3.6'
    kind: 'result'
    source: "own"
    statement: |
      \begin{prop}\label{prop: prop6}
      $\mathbb{E}\big[\hat{\tau}^{1}_c(p, \pi)\big] = \frac{1}{n} \sum_{i \neq j} \Big(\gamma_{i,j} + \big(\bar{\sigma}\pi+(1-\bar{\sigma})p\pi \big)\zeta_{i,j} \Big) .$
      \end{prop}
      \begin{prop}\label{prop: prop7}
      $\mathbb{E}\big[\hat{\tau}^{2}_c(p, \pi)\big] = \frac{1}{n} \sum_{i \neq j} \Big(\beta_{i,j} + \big(\bar{\sigma}\pi+(1-\bar{\sigma})p\pi \big)\zeta_{i,j} \Big) .$
      \end{prop}
    inherits: ['Assumption A2', 'Equation (7)']
    depends_on: ['Two-stage experiment']
    readings: []
  - label: 'Theorem 3.3'
    kind: 'result'
    source: "own"
    statement: |
      \begin{theorem}\label{thm: thm3}
      Assume (A\ref{hyp:pair}). Under a two-stage experiment scheme, the expectation of $\hat{\tau}_c(p, \pi)$ is
      \begin{equation}
      \mathbb{E}\big[\hat{\tau}_c(p, \pi)\big] =  \frac{1}{n} \sum_{i \neq j} \Big(\beta_{i,j} + \gamma_{i,j} + 2\pi\big(\bar{\sigma}+(1-\bar{\sigma})p \big)\zeta_{i,j} \Big).
      \end{equation}
      The bias is
      \begin{equation}\label{equa:bias_cluster_sub}
      \mathbb{E}\big[\hat{\tau}^{2}_c(p, \pi) -\tau \big] = - \frac{(1-2p\pi)(1-\bar{\sigma})}{n} \sum_{i \neq j}\zeta_{i,j}.
      \end{equation}
      \end{theorem}
    inherits: ['Equation (7)']
    depends_on: ['Propositions 3.5 and 3.6', 'Assumption A2', 'Two-stage experiment', 'Equation (1)']
    readings:
      - choice: 'the left side of the bias display names tau^2_c'
        reading: 'the bias of tau_c = tau^1_c + tau^2_c'
        evidence: 'the theorem is about tau_c, and the next paragraph calls it the absolute bias of tau_c'
  - label: 'Remark after Theorem 3.3'
    kind: 'result'
    source: "own"
    statement: |
      From equations \eqref{equa:bias_sub} and \eqref{equa:bias_cluster_sub}, we can observe that the absolute bias of the estimator $\hat{\tau}_c(p, \pi)$ in the two-stage experiment is reduced by $\frac{\bar{\sigma}(1-2p\pi)}{n} \sum_{i \neq j}\zeta_{i,j}$ compared to the absolute bias of the estimator $\hat{\tau}(p, \pi)$ in the simple randomized experiment. This indicates that the two-stage experiment can further reduce the bias of the estimator without sacrificing any statistical power. This is a significant finding, as it suggests that a two-stage experimental design can provide more accurate estimates of the treatment effect, thereby improving the reliability of our results. In practical applications, the value of $\bar{\sigma}$ typically falls between  $30\%$ to $40\%$ \cite{kakhki}, meaning that the bias can be reduced by a minimum of 30\%.
    inherits: ['Assumption A2', 'Equation (7)']
    depends_on: ['Theorem 3.2', 'Theorem 3.3']
    readings:
      - choice: 'for which outcomes the reduction is claimed'
        reading: 'for all outcomes; the absolute bias under two-stage enrollment is no larger than under user enrollment'
        evidence: 'the text draws it from the two bias displays with no sign condition'
  - label: 'Statistical power of two-stage enrollment'
    kind: 'result'
    source: "own"
    statement: |
      From equations \eqref{equa:bias_sub} and \eqref{equa:bias_cluster_sub}, we can observe that the absolute bias of the estimator $\hat{\tau}_c(p, \pi)$ in the two-stage experiment is reduced by $\frac{\bar{\sigma}(1-2p\pi)}{n} \sum_{i \neq j}\zeta_{i,j}$ compared to the absolute bias of the estimator $\hat{\tau}(p, \pi)$ in the simple randomized experiment. This indicates that the two-stage experiment can further reduce the bias of the estimator without sacrificing any statistical power. This is a significant finding, as it suggests that a two-stage experimental design can provide more accurate estimates of the treatment effect, thereby improving the reliability of our results. In practical applications, the value of $\bar{\sigma}$ typically falls between  $30\%$ to $40\%$ \cite{kakhki}, meaning that the bias can be reduced by a minimum of 30\%.
    inherits: ['Assumption A2', 'Equation (7)']
    depends_on: ['Theorem 3.3']
    readings:
      - choice: 'what "statistical power" refers to, when the paper gives no test and no variance'
        reading: 'the variance of tau_c is no larger than that of tau at the same p and pi, for all outcomes'
        evidence: 'the sentence compares the two designs with no condition on the outcomes; at equal means a larger variance is a loss of precision'
  - label: 'Sample variance for inference'
    kind: 'result'
    source: "own"
    statement: |
      Several potential avenues exist for extending our current work. Firstly, we have not yet presented the variance properties of these estimators. In practical applications, we utilize the sample variance of $Y_i$ and $D_i$ to facilitate statistical inference. Our simulation findings suggest that the sample variance provides a reasonably accurate estimate of the true variance. Future work could involve deriving the expression for the variance of these estimators, demonstrating the convergence rate, and proposing alternative estimators for variance within a dyadic data structure.
    inherits: ['Assumption A2', 'Equation (7)']
    depends_on: ['Equations (11) to (13)']
    readings: []
  - label: 'Simulations and applications'
    kind: 'result'
    source: "own"
    statement: |
      To compare the performance of the estimators mentioned earlier under various conditions, we conducted several simulation studies. These studies were based on two real-world social networks: FB-Standard3 and FB-Cornell5 \footnote{Network topology data can be found in https://networkrepository.com/socfb-Stanford3.php and https://networkrepository.com/socfb-Cornell5.php}. The FB-Standard3 network comprises 11,586 nodes and 568,309 edges, yielding an average degree of 98.1. On the other hand, the FB-Cornell5 network consists of 18,660 nodes and 790,777 edges, resulting in an average degree of 84.7. To initiate our simulations, we first generated the paired outcomes based on the model defined in equation \eqref{equa: zijmodel}:
      A two-stage experiment spanning two weeks was executed to evaluate a novel algorithm. The experiment contains about 4\% of the users. In the treatment group, the algorithm increased the likelihood of users sharing videos. The underlying hypothesis was that promoting video sharing would lead to users exiting the "Channels" page to engage in conversations with friends, thereby reducing their consumption but increasing that of their friends. The primary objective was to ascertain whether this new algorithm could enhance user activity and consumption when deployed to all users.
    inherits: []
    depends_on: ['Equations (11) to (13)', 'Sub-population experiment', 'Two-stage experiment']
    readings: []
symbols:
  - name: 'z_{i,j}'
    meaning: 'the outcome on the directed edge (i, j), not an assignment; the note writes Y_ij, and z for assignments'
  - name: 'pi'
    meaning: 'P(W_i = 1 | V_i = 1)'
  - name: 'p'
    meaning: 'enrollment probability of a unit (of a cluster in the two-stage design); the note and Lean write e'
  - name: 'bar sigma'
    meaning: 'average over users of the share of contacts in the own cluster (defined before Proposition 3.5)'
  - name: 'gamma_{i,j}'
    meaning: 'coefficient of the receiver treatment W_j; beta_{i,j} is that of the sender treatment W_i'
  - name: 'sum_{i != j}'
    meaning: 'over ordered pairs, with z_{i,j} = 0 off the edge set'
```

## 1. Means of the contrasts

With weights `1/p_i` and `−1/(1 − p_i)` each pair `(i, j)` contributes to the received contrast
through the receiver's coin only, so its mean is the receiver's direct effect with the sender
treated with probability `p_i`: `γ_ij + p_i ζ_ij`. The sent contrast gives `β_ij + p_j ζ_ij`. The
sum is

```
E[received + sent] = τ + (1/n) ∑_{i≠j} (p_i + p_j − 1) ζ_ij,
```

which is `τ + (2p − 1) I` at a common `p`. The paper has the common-`p` case.

**Through M22 (arXiv:2104.03802).** Let `f(t)` be the mean of what users receive when everyone is
treated independently with probability `t`. It is `f(0) + t(B + G) + t² I` (`bernPoly_mean_recv`),
and M22 says `ADE + AIE = f′(t)`. The received contrast is the HT estimator of the ADE. The sent
contrast is an HT estimator of the AIE in which each contact's outcome is cut down to the part that
comes from the sender: the rest of a contact's receipts does not depend on the sender's coin. So the
sum targets `f′(p) = τ + (2p − 1) I`, and at `p = 1/2` the slope of a quadratic at the midpoint is
its secant slope `f(1) − f(0) = τ`.

**Self-pairs.** If users also have an outcome of their own, `s_i(z_i)`, it enters both contrasts. At
`π = 1/2` the sum's bias is the mean self effect, as the paper says; at any `π` it is `(2π − 1) I`
plus the mean self effect (Lean, `dl_selfPair_bias`). The paper adds that the sum still improves on
the received contrast and leaves the proof to the reader. With no pair outcomes and `s_i(z) = z`, the
received contrast has bias 0 and the sum has bias 1 (Lean, `selfPair_counterexample`). The failure is
not special to having no pair outcomes: at `π = 1/2` the received contrast has bias `−(B + I/2)`, so
the sum is worse whenever the mean self effect exceeds `|B + I/2|` in absolute value (hand
derivation, checked by exact enumeration on random outcomes).

## 2. Partial enrollment

Let `V` be any enrollment design with `P(V_i = 1) = e`, and let enrolled users be treated by
independent `π` coins. Given that the receiver is enrolled, the sender is treated with probability
`π P(V_i = V_j = 1)/e`, whichever arm the receiver is in. So

```
E[sum] − τ = −(1/n) ∑_{i≠j} (1 − 2π P(V_i = V_j = 1)/e) ζ_ij          (E_enrollSum, ours).
```

The design matters only through the pair enrollment probabilities. Independent users give `e²` and
the paper's `−(1 − 2eπ) I`. The paper enrolls "a proportion" of users; if that means a fixed number
`n₁`, replace `e` by `(n₁ − 1)/(n − 1)` in the formula.

**When a subset is not biased.** The text after Theorem 3.2 says that the sum is biased when `p < 1`,
given `I ≠ 0`. The bias `−(1 − 2eπ) I` vanishes at `eπ = 1/2`, for example at `e = 4/5`, `π = 5/8`
(Lean, `remarkPair_enrollSum_unbiased`). The statement is right for `eπ ≠ 1/2`, in particular
whenever `π ≤ 1/2` and `e < 1`.

**The comparison after Theorem 3.2.** All of this paragraph is proved in Lean. Write `r = eπ`. The received contrast has bias `−(B + (1 − r) I)`
and the sum has bias `−(1 − 2r) I`. The received bias minus the sum's bias is `−(B + r I)`, and the
paper prints `+(B + r I)`. It concludes that the sum's absolute bias is always smaller.

- *Counterexample.* `β = −0.95`, `γ = 1`, `ζ = 1` on both ordered pairs of two users, `e = 0.1`,
  `π = 0.5`. The received contrast is unbiased and the sum has bias `−0.9`, for `τ = 1.05`.
- *Exact condition.* `|bias sum| ≤ |bias received|` iff `(B + r I)(B + (2 − 3r) I) ≥ 0`.
- *Sufficient condition.* The sender effects and the interaction have the same sign in total
  (`B I ≥ 0`) and `eπ ≤ 2/3`. The threshold is sharp: with `B = 0`, `I ≠ 0` and `eπ > 2/3` the sum
  is strictly worse.

The paper's simulations draw all effects from distributions on the nonnegative numbers, and the ones
with partial enrollment have `eπ ≤ 1/2`, so they satisfy the sufficient condition.

**The pair estimator does not have this bias** (`E_pairEnroll`, ours). A pair with both endpoints
enrolled is treated together with probability `π²` and in control together with probability
`(1 − π)²`, whatever the enrollment design. Weight enrolled pairs by `1/(P(V_i = V_j = 1) π²)` and
`−1/(P(V_i = V_j = 1)(1 − π)²)` and the mean is the whole population's `τ`.

## 3. Enrolling whole clusters (Theorem 3.3)

Clusters are enrolled independently with probability `e`, and users inside them are treated with
probability `π`. Two users of one cluster are both enrolled with probability `e`, two users of
different clusters with probability `e²`. With `I_in` the part of `I` from pairs inside clusters,
the formula of Section 2 gives

```
E[sum] − τ = −(1 − 2π) I_in − (1 − 2eπ)(I − I_in)                     (E_enrollSum_sub_tauP_unitDesign).
```

Pairs inside a cluster behave as in a full-population experiment, pairs across clusters as in
Theorem 3.2. The findings of this section rest on Lean unless they say otherwise. The paper prints two formulas:

```
expectation:  E[sum] = B + G + 2π(σ̄ + (1 − σ̄) e) I
bias:         −(1 − 2eπ)(1 − σ̄) I
```

1. **They contradict each other.** The expectation implies the bias `−(1 − 2π(σ̄ + (1 − σ̄) e)) I`.
   The difference between the two is `(2π − 1) σ̄ I`, so they agree iff `π = 1/2`, `σ̄ = 0` or
   `I = 0`. (The left side of the bias display also names the sent contrast instead of the sum.) The case
   `e = 1` shows it plainly: everyone is enrolled, so Theorem 3.1's bias `−(1 − 2π) I` applies, and
   the printed bias is `−(1 − 2π)(1 − σ̄) I` (exact computation: `−6/5` against `−4/5` for four
   users, `Y_ij = z_i z_j`, `π = 3/10`).
2. **`σ̄` is the wrong share.** The expectation is right with `I_in/I`, the share of the
   *interaction* inside clusters. `σ̄` is the average over users of the share of their *contacts*
   inside clusters. For `e < 1` the printed expectation holds iff `σ̄ I = I_in`.

**Counterexample.** Four users in two clusters of two,
`Y_ij = 1 + z_i + z_j + z_i z_j·1(same cluster)`, `π = 1/2`, `e = 1/5`. The true bias is 0: all of
the interaction is inside clusters. Both of the paper's formulas give `−8/15 ≈ −0.533`, with
`σ̄ = 1/3`. The same instance refutes Propositions 3.5 and 3.6: the received and the sent contrast
both have mean `7/2`, and the propositions print `97/30`
(`statedRecvSentCluster_counterexample`).

*The definition of `σ̄`.* The paper says "the proportion of each user's friends within the same
cluster relative to their total number of friends", and the graph's edges are the pairs with an
outcome (`z_ij = 0` if `(i, j) ∉ E`). In an example with interactions only inside clusters and
nothing else, one could say that only pairs inside clusters are friends; then `σ̄ = 1` and the
formula is right. The main effects above rule that out: every ordered pair has a nonzero outcome in
all four cells, so all three other users are friends and `σ̄ = 1/3`. The displayed formula for `σ̄`
counts all cluster-mates of `i` in the numerator, friends or not and possibly `i` itself. Counting
`i` gives `σ̄ = 2/3` and a printed bias of `−4/15` (exact computation). No value but 1 gives the right
answer.

**Equal effects are not enough.** If every contact has the same interaction, `I_in/I` is the share
of contacts inside clusters pooled over users, and `σ̄` averages the users' shares. They agree when
all users have the same number of contacts (`sigmaBar_mul_inter_of_regular`), and then the printed
expectation is right (`E_enrollSum_eq_statedExpCluster_of_regular`); the printed bias still
contradicts it as in point 1. On the path
`0 − 1 − 2 − 3` cut in the middle `σ̄ = 3/4`, the pooled share is `2/3`, the bias at `π = 1/2`,
`e = 1/5` is `−2/5` and the printed one is `−3/10`.

**The printed proof is of something else.** The last lines of the proofs of Propositions 3.5 and 3.6
have a main-effect term `β_ij σ̄` (or `γ_ij σ̄`) and `σ̄ + (1 − σ̄) eπ` as the factor on `ζ_ij`.
Those are the means when whole clusters are *treated* together, and they differ from the
propositions (read from the source and re-derived by hand).

**Does enrolling clusters help?** It moves the mean by `2π(1 − e) I_in` (`cluster_enrollment_gain`),
not by the paper's `σ̄(1 − 2eπ) I`. If `π ≤ 1/2` and the interactions inside and across clusters
have the same sign, the absolute bias does not go up (`cluster_enrollment_abs_bias_le`). With interaction `1` inside clusters and `−1/2`
across, `I = 0`: enrolling users is unbiased, and enrolling clusters has bias `4/5` (`π = 1/2`,
`e = 1/5`; `cluster_enrollment_counterexample`). The condition `π ≤ 1/2` matters too: with all of the
interaction inside clusters (`I = I_in = 1`), `e = 1/10` and `π = 19/20`, the absolute bias is `0.81`
for users and `0.90` for clusters (exact arithmetic from the two bias formulas). The paper's "minimum
of 30%" reduction rests on the rejected `σ̄` formula; at `π = 1/2` the relative reduction is `I_in/I`.

**Power.** The paper says that the two-stage experiment reduces the bias "without sacrificing any
statistical power", and gives no variance. The variance can go up. Take four users in two clusters
of two, `Y_ij = z_j`, and `π = 1/2`. There is no interaction, so both designs are unbiased for
`τ = 3`.

| `e` | variance, users enrolled | variance, clusters enrolled | rests on |
|---|---|---|---|
| `1/5` | `273/10` | `93/2` | Lean (`two_stage_variance_counterexample`) and exact enumeration |
| `1/2` | `57/4` | `39/2` | exact enumeration |

`D_i` sums the outcomes of other users, and enrolling clusters correlates their enrollment with that
of `i`. This compares the variances of the sum estimator at one outcome table. It is not a
calculation of the power of a test, and it does not say that clusters have the larger variance for
every outcome: with outcomes that nobody's treatment affects, the two variances are equal in the
same instance (exact enumeration).

## Slips in the printed proofs and text

None affects a result. All were checked against the LaTeX.

- Proof of Proposition 3.3, item 2: `E(V_i W_i W_j) = p²π` should be `p²π²`. The next display uses the
  right value.
- Proof of Proposition 3.4, control sum: `V_i(1 − W_j)` should be `V_i(1 − W_i)`.
- Proof of Proposition 3.6: the first expectation display has `β_ji` and `γ_ji` where the terms are
  `β_ij` and `γ_ij`. Its last line has the larger problem described in section 3.
- The text before equation (13) defines the sum as `τ̂¹ + τ̂¹`; the display has `τ̂¹ + τ̂²`.
- The bias display of Theorem 3.3 has `τ̂²_c` for `τ̂_c`.

## A gap in Table 1

This is a remark on the reporting, not an error in a result, and rests on arithmetic from the
printed table. Equation (13) makes `τ̂ = τ̂¹ + τ̂²` on every data set, but Table 1 has
`−0.605% + 3.498% = 2.893%` against `0.621%`, and `−0.712% + 3.381% = 2.669%` against `0.678%`. The
half-widths cannot be on one scale either: the standard deviation of a sum is at least the difference
of the two standard deviations, and `1.198 − 0.255 = 0.943` exceeds the printed `0.5` (`0.822` for the
second metric). So the columns are on different scales or baselines. The paper says only that each
metric was re-scaled to make the interval of `τ̂` one unit wide.

## Severities

The tags in `ExperimentLib/Papers/DengLi/Paper.lean` record a verdict and a severity per result. This
list is the source for the severities; the tags must agree with it. Results not listed have severity `none`. Definitions of the levels are in the root
`README.md` ("Verdicts and severities").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Theorem 3.3 | corrected | major | The cluster-enrollment headline: the printed bias and expectation contradict each other and both are wrong for the paper's own setting (`σ̄` is the wrong share; bias `−8/15` printed against `0`). A reader computing the bias gets the wrong value. |
| Propositions 3.5 and 3.6 | corrected | moderate | Intermediate formulas with the same `σ̄` error; printed `97/30` against `7/2`; the printed proof is of the case where whole clusters are treated. The headline error is carried by Theorem 3.3. |
| remark after Theorem 3.2 | corrected | moderate | The sum's absolute bias is not always smaller (counterexample), the displayed difference has the wrong sign, and the sum is not always biased when `e < 1`. A secondary claim that guides the choice of estimator; the exact and sufficient conditions are proved. |
| remark after Theorem 3.3 | corrected | moderate | "Enrolling clusters lowers the absolute bias" is false in general (bias `4/5` against `0`); it is not raised for `π ≤ 1/2` and one-signed interactions. |
| Statistical power of two-stage enrollment | falseCounterexample | moderate | A secondary claim that recommends the design. The variance is larger under cluster enrollment at one outcome table (`93/2` against `273/10`) where both designs are unbiased. No repair stated. |
| §3.3 "sum improves on received" | falseCounterexample | minor | A side claim left to the reader; counterexample (bias `0` against `1`). No repair stated. |
| Propositions 3.3 and 3.4 | asStated | nit | Typos in the printed proofs. |
| Simulations and applications | notFormalized | remark | Table 1's columns are on different scales that the paper does not define. |

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Propositions 3.3 and 3.4, Theorem 3.2 | users are enrolled by independent Bernoulli(`e`) draws, independent of the treatment coins | the pair enrollment probability must be `e²` | the paper says "randomly select a proportion `p`"; its proofs use `p²`. With a fixed number `n₁` drawn, replace the `e` in `eπ` by `(n₁ − 1)/(n − 1)` |
| Propositions 3.5 and 3.6, Theorem 3.3 and the claims after it | clusters are enrolled by independent Bernoulli(`e`) draws, independent of the coins | the pair enrollment probability across clusters must be `e²` | same wording for clusters. With `m` of `K` clusters drawn, the factor on `ζ_ij` across clusters is `π(m − 1)/(K − 1)` instead of `eπ` |
| All | `0 < π < 1`, `0 < e ≤ 1` | the weights divide by `π`, `1 − π`, and `e` | the paper states `0 < p ≤ 1`; `0 < π < 1` is implied by the estimators |
| Section 3.3, self-pairs | `z_ii` depends on `W_i` alone, enters `Y_i` and `D_i`, and counts once in `τ` | the paper does not say how it enters | the only reading that gives the printed bias |
| `E_enrollSum_eq_statedExpCluster_share` | `I ≠ 0` | the share `I_in/I` divides by it | regularity |
| `E_enrollSum_eq_statedExpCluster_iff` | `e < 1` | at `e = 1` every share gives the right expectation | needed for the "only if" direction |
| `σ̄` | a user with no contacts contributes 0 | Lean division is total | the paper's ratio is undefined there; every user has a contact in the counterexamples |

## Upstream search

Searched with `scripts/find-upstream.py`; logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-22-deng-li-review.txt` and `2026-12-23-deng-li-fixes.txt`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Two-stage (compound) design | present, used | `compoundCore`, `vendor/Causalean/Experimentation/DesignBased/TwoStage.lean`, through `enrollCoins` |
| Independent Bernoulli assignment, its moments, and pushforward of a design | present, used | `bernoulliDesign`, `bernoulliDesign_E_treat` (Causalean), `FiniteDesign.E_map`, `FiniteDesign.Var_eq` (`vendor/Causalean/Stat/FiniteDesign/DesignCore.lean`) |
| Unit-level law of cluster randomization | present, used | `unitDesign`, `ExperimentLib/Core/Design/ClusterUnitDesign.lean` |
| Variance of the pair estimator for dyadic outcomes | present, not used | `ExperimentLib/Core/Dyadic/DyadicVariance.lean`; it is about the pair estimator, and the power claim is about the sum of unit contrasts |
| Variance of the sum of unit contrasts under user or cluster enrollment | absent | terms `design.?effect`, `intra.?class`, cluster sampling, `two.?stage`, `dyadic`, `variance.*cluster` (second log); judged from the listed files and titles, not by reading every hit. `Power.lean` evaluates the one instance as a finite sum |

## Not formalized or not checked

- The use of the sample variances of `Y_i` and `D_i` for inference (Discussion). The paper gives no
  formula for combining them, so there is nothing definite to prove or refute.
- The order `O(|E|/n)` of the bias after Theorem 3.2. It follows from Theorem 3.2 if the `ζ_ij` are
  bounded, which the paper does not say (hand derivation).
- The "minimum of 30%" reduction after Theorem 3.3, which rests on the rejected formula (section 3).
- A general formula for the variance under either enrollment design, and any condition under which
  enrolling clusters does not raise it.
- Simulations and applications. The simulations were not rerun, and the Weixin data are not public.

## Files

- `ExperimentLib/Papers/DengLi/`: `DengLiDyadic.lean` (results), `Power.lean` (the variance
  comparison), `Witness.lean`, `WitnessApplied.lean`, `Paper.lean` (tags)
- `ExperimentLib/Core/Dyadic/Dyadic.lean`, `ExperimentLib/Core/Dyadic/LinearPair.lean`,
  `ExperimentLib/Core/Dyadic/Witness.lean`
- `tests/test_exact_dyadic.py`

## Statement grades

Back-translated from the Lean alone by a reviewer who had not seen the paper or this note
(2026-12-22), then compared with the Paper outline by a second reviewer. The agent that applied the
fixes wrote the entries for the four aliases added since then: `remark_3_2_unbiased`,
`prop_3_5_3_6_counterexample`, `thm_3_3_regular_expectation`, and `two_stage_power_counterexample`. A separate reader then read the Lean of the new and changed statements, compared it
with the outline's quotations (2026-12-23), and agreed with every grade.

```yaml
# Common notation. n units; Y_ij(a,b) is the outcome from i to j; beta_ij = Y_ij(1,0) - Y_ij(0,0);
# gamma_ij = Y_ij(0,1) - Y_ij(0,0); zeta_ij = Y_ij(1,1) - Y_ij(1,0) - Y_ij(0,1) + Y_ij(0,0).
# B, G, I = (1/n) times their sums over ordered pairs i != j; tau = B + G + I; I_in = the part of I
# from pairs in one cluster. T1, T2 = received and sent contrasts with everyone enrolled; E1, E2 = the
# same among enrolled units. User enrollment: independent Bernoulli(e) draws per unit; cluster
# enrollment: one independent Bernoulli(e) draw per cluster; enrolled units are treated by independent
# Bernoulli(pi) coins, and the rest are controls. sbar = the average over units of the share of
# contacts N(i) in the unit's own cluster.
# StExp(s,e,pi) = B + G + 2 pi (s + (1-s) e) I; StBias(s,e,pi) = -(1 - 2 e pi)(1-s) I.
- alias: eq_7
  label: "Equation (7)"
  grade: matched
  back_translation: |
    For every pair outcome Y (any U, not necessarily finite) and all i, j, a, b:
    Y_ij(a,b) = Y_ij(0,0) + beta_ij a + gamma_ij b + zeta_ij a b.
- alias: prop_3_1
  label: "Proposition 3.1"
  grade: matched
  back_translation: |
    For every finite U, every pi in (0,1) and every Y, under independent Bernoulli(pi) treatment:
    E[T1] = (1/n) sum_{i != j} (gamma_ij + pi zeta_ij).
- alias: prop_3_2
  label: "Proposition 3.2"
  grade: matched
  back_translation: |
    Same setting as Proposition 3.1: E[T2] = (1/n) sum_{i != j} (beta_ij + pi zeta_ij).
- alias: thm_3_1
  label: "Theorem 3.1"
  grade: matched
  back_translation: |
    Same setting: E[T1 + T2] = (1/n) sum_{i != j} (beta_ij + gamma_ij + 2 pi zeta_ij).
- alias: thm_3_1_half
  label: "Theorem 3.1"
  grade: matched
  back_translation: |
    For every finite U and every Y, with independent Bernoulli(1/2) treatment:
    E[T1 + T2] = tau = (1/n) sum_{i != j} (Y_ij(1,1) - Y_ij(0,0)).
- alias: sec_3_3_self_bias
  label: "Section 3.3, self-pair bias"
  grade: matched
  back_translation: |
    Let each unit also have an own outcome s_i(a), an arbitrary function of its own treatment.
    The self-pair received contrast is T1 + (1/n) sum_i w_i s_i(z_i), and the self-pair sum is
    (T1 + own contrast) + (T2 + own contrast), where w_i = z_i/pi - (1-z_i)/(1-pi). So the own
    outcome enters the estimator twice. The target is tau_self = tau + (1/n) sum_i (s_i(1) - s_i(0)),
    where it enters once. For every pi in (0,1), Y and s:
    E[self-pair sum] - tau_self = (2 pi - 1) I + (1/n) sum_i (s_i(1) - s_i(0)).
- alias: sec_3_3_self_bias_half
  label: "Section 3.3, self-pair bias"
  grade: matched
  back_translation: |
    Same definitions, pi = 1/2: E[self-pair sum] - tau_self = (1/n) sum_i (s_i(1) - s_i(0)).
- alias: sec_3_3_self_counterexample
  label: "Section 3.3, sum improves on received"
  grade: counterexample
  back_translation: |
    For every nonempty finite U, with pi = 1/2, all pair outcomes identically zero and own
    outcomes s_i(a) = a: the self-pair received contrast has bias 0 for tau_self (= 1), and the
    self-pair sum has bias 1.
- alias: prop_3_3
  label: "Proposition 3.3"
  grade: matched
  back_translation: |
    For every finite U, e in (0,1], pi in (0,1) and Y, under user enrollment:
    E[E1] = (1/n) sum_{i != j} (gamma_ij + e pi zeta_ij).
- alias: prop_3_4
  label: "Proposition 3.4"
  grade: matched
  back_translation: |
    Same setting: E[E2] = (1/n) sum_{i != j} (beta_ij + e pi zeta_ij).
- alias: thm_3_2
  label: "Theorem 3.2"
  grade: matched
  back_translation: |
    Same setting: E[E1 + E2] - tau = -(1 - 2 e pi) I.
- alias: thm_3_2_expectation
  label: "Theorem 3.2"
  grade: matched
  back_translation: |
    Same setting: E[E1 + E2] = (1/n) sum_{i != j} (beta_ij + gamma_ij + 2 e pi zeta_ij).
- alias: remark_3_2_unbiased
  label: "Remark after Theorem 3.2"
  grade: counterexample
  back_translation: |
    For the two-unit table of remark_3_2_counterexample, I != 0, and under user enrollment with
    e = 4/5 and pi = 5/8, E[E1 + E2] - tau = 0.
- alias: remark_3_2_sign
  label: "Remark after Theorem 3.2"
  grade: repair
  back_translation: |
    Under user enrollment, for every e in (0,1], pi in (0,1), Y:
    (E[E1] - tau) - (E[E1 + E2] - tau) = -(B + e pi I).
- alias: remark_3_2_counterexample
  label: "Remark after Theorem 3.2"
  grade: counterexample
  back_translation: |
    Take two units with, on each ordered pair, Y(a,b) = -(19/20) a + b + a b (so beta = -19/20,
    gamma = 1, zeta = 1), e = 1/10, pi = 1/2, user enrollment. Then tau = 21/20,
    E[E1] - tau = 0 and E[E1 + E2] - tau = -9/10.
- alias: remark_3_2_iff
  label: "Remark after Theorem 3.2"
  grade: repair
  back_translation: |
    Under user enrollment, for every e in (0,1], pi in (0,1), Y, with r = e pi:
    |E[E1 + E2] - tau| ≤ |E[E1] - tau|  if and only if  (B + r I)(B + (2 - 3 r) I) ≥ 0.
- alias: remark_3_2_same_sign
  label: "Remark after Theorem 3.2"
  grade: repair
  back_translation: |
    Under user enrollment, if B I ≥ 0 (population totals) and e pi ≤ 2/3, then
    |E[E1 + E2] - tau| ≤ |E[E1] - tau|.
- alias: remark_3_2_large_share
  label: "Remark after Theorem 3.2"
  grade: side result
  back_translation: |
    Under user enrollment, if the total B = 0, I != 0 and e pi > 2/3, then
    |E[E1] - tau| < |E[E1 + E2] - tau|.
- alias: prop_3_5_3_6
  label: "Propositions 3.5 and 3.6"
  grade: repair
  back_translation: |
    Under cluster enrollment, for every clustering, e in (0,1], pi in (0,1), Y:
    E[E1] = G + pi I_in + e pi (I - I_in), and E[E2] = B + pi I_in + e pi (I - I_in).
- alias: prop_3_5_3_6_counterexample
  label: "Propositions 3.5 and 3.6"
  grade: counterexample
  back_translation: |
    Take the table of thm_3_3_counterexample, clusters {0,1}, {2,3}, e = 1/5, pi = 1/2, cluster
    enrollment, and N(i) = all other units. Then sbar = 1/3, E[E1] = E[E2] = 7/2, and the printed
    values G + (s pi + (1-s) e pi) I and B + (s pi + (1-s) e pi) I at s = 1/3 are both 97/30.
- alias: thm_3_3_internal
  label: "Theorem 3.3"
  grade: side result
  back_translation: |
    For all reals s, e, pi and every Y:
    StExp(s,e,pi) - tau = StBias(s,e,pi)  if and only if  pi = 1/2, or s = 0, or I = 0.
- alias: thm_3_3
  label: "Theorem 3.3"
  grade: repair
  back_translation: |
    Under cluster enrollment, for every clustering, e in (0,1], pi in (0,1), Y:
    E[E1 + E2] - tau = -(1 - 2 pi) I_in - (1 - 2 e pi)(I - I_in).
- alias: thm_3_3_share
  label: "Theorem 3.3"
  grade: repair
  back_translation: |
    Under cluster enrollment, if I != 0, then E[E1 + E2] = StExp(I_in / I, e, pi).
- alias: thm_3_3_iff
  label: "Theorem 3.3"
  grade: repair
  back_translation: |
    Under cluster enrollment with 0 < e < 1, pi in (0,1), for every real s:
    E[E1 + E2] = StExp(s,e,pi)  if and only if  s I = I_in.
- alias: thm_3_3_regular
  label: "Theorem 3.3"
  grade: side result
  back_translation: |
    Let clus : U -> C, contact sets N(i) with i not in N(i), |N(i)| = d != 0 for every i, a constant
    c, and suppose for all i != j that zeta_ij = c if j in N(i) and 0 otherwise. Then
    sbar * I = I_in.
- alias: thm_3_3_regular_expectation
  label: "Theorem 3.3"
  grade: repair
  back_translation: |
    Under the hypotheses of thm_3_3_regular and cluster enrollment, for every e in (0,1] and pi in
    (0,1): E[E1 + E2] = StExp(sbar, e, pi).
- alias: thm_3_3_counterexample
  label: "Theorem 3.3"
  grade: counterexample
  back_translation: |
    Four units, clusters {0,1}, {2,3}; Y_ij(a,b) = 1 + a + b + a b 1{same cluster}; e = 1/5,
    pi = 1/2, cluster enrollment. Then: (i) every Y_ij(a,b) is nonzero; (ii) with N(i) = all other
    units, sbar = 1/3; (iii) E[E1 + E2] - tau = 0; (iv) StBias(1/3) = -8/15;
    (v) StExp(1/3) - tau = -8/15; (vi) for every s, StBias(s) = 0 implies s = 1.
- alias: thm_3_3_path_counterexample
  label: "Theorem 3.3"
  grade: counterexample
  back_translation: |
    Four units on the undirected path 0-1-2-3, clusters {0,1}, {2,3}; zeta_ij = 1 on path edges
    (both directions) and 0 otherwise, all other effects and baselines zero; e = 1/5, pi = 1/2.
    Then sbar = 3/4 (N = path neighbours), I = 3/2, I_in = 1, E[E1 + E2] - tau = -2/5 under cluster
    enrollment, and StBias(3/4) = -3/10.
- alias: remark_3_3_gain
  label: "Remark after Theorem 3.3"
  grade: repair
  back_translation: |
    For every clustering, e in (0,1], pi in (0,1), Y, at the same e and pi:
    E_cluster[E1 + E2] - E_user[E1 + E2] = 2 pi (1 - e) I_in.
- alias: remark_3_3_abs_bias
  label: "Remark after Theorem 3.3"
  grade: repair
  back_translation: |
    For e in (0,1], 0 < pi ≤ 1/2, and I_in (I - I_in) ≥ 0:
    |E_cluster[E1 + E2] - tau| ≤ |E_user[E1 + E2] - tau|.
- alias: remark_3_3_counterexample
  label: "Remark after Theorem 3.3"
  grade: counterexample
  back_translation: |
    Four units, clusters {0,1}, {2,3}; zeta_ij = 1 within a cluster and -1/2 across, all other
    effects zero; e = 1/5, pi = 1/2. Then E_user[E1 + E2] - tau = 0 and
    E_cluster[E1 + E2] - tau = 4/5.
- alias: two_stage_power_counterexample
  label: "Statistical power of two-stage enrollment"
  grade: counterexample
  back_translation: |
    Four units, clusters {0,1}, {2,3}; Y_ij(a,b) = b for all i != j; e = 1/5, pi = 1/2. Then tau = 3,
    E_user[E1 + E2] = E_cluster[E1 + E2] = 3, Var_user(E1 + E2) = 273/10, and
    Var_cluster(E1 + E2) = 93/2.
```

## Proof sketches

```yaml
- label: "Equation (7)"
  sketch: >-
    Set the baseline to Y_ij(0,0) and the three coefficients to the sender effect, the receiver
    effect, and the interaction (`sndEff`, `rcvEff`, `inter`). Checking the four values of
    (W_i, W_j) gives the identity (`exists_linPair`).
- label: "Proposition 3.1"
  sketch: >-
    Rewrite the received contrast as a sum over ordered pairs in which pair (i, j) carries the
    weight of the receiver j (`recvHT_eq`, using `pairMean_swap`), and pass the expectation through
    the sum (`E_pairMean`). Under independent coins each term is an average over the four cells of
    (W_i, W_j) (`E_two_bernoulli`), which simplifies to the receiver effect plus pi times the
    interaction (`E_recvHT`, then the common-probability case `E_recvHT_bdc`).
- label: "Proposition 3.2"
  sketch: >-
    As for Proposition 3.1, but pair (i, j) carries the weight of the sender i (`sentHT_eq`). The
    four-cell average leaves the sender effect plus pi times the interaction (`E_sentHT`).
- label: "Theorem 3.1"
  sketch: >-
    Split the expectation of the sum into the two contrasts and use `E_sumHT`, which adds `E_recvHT`
    and `E_sentHT`; at a common probability this is tau + (2 pi - 1) I (`E_sumHT_common`).
    Substituting tau_ij = beta_ij + gamma_ij + zeta_ij gives the printed expectation, and at
    pi = 1/2 the correction term vanishes (`sumHT_unbiased_half`).
- label: "Section 3.3, self-pair bias"
  sketch: >-
    A self-pair outcome depends on one unit's coin and enters both aggregates, so the estimator is
    the pair sum plus two copies of the unit contrast on own outcomes, while the estimand counts them
    once. Each copy is unbiased for the mean self effect (`E_contrast_own`) and the pair part is
    biased by (2 pi - 1) I (`E_sumHT_common`), so the total bias is (2 pi - 1) I plus the mean self
    effect (`dl_selfPair_bias`); at pi = 1/2 only the self effect remains.
- label: "Section 3.3, sum improves on received"
  sketch: >-
    Take no pair outcomes and own outcome s_i(a) = a, at pi = 1/2. The received contrast is then an
    unbiased estimator of the mean self effect, so it has bias 0, while the sum counts that effect
    twice and has bias 1 (`selfPair_counterexample`). The paper leaves the proof of the claimed
    improvement to the reader, and no repair is stated.
- label: "Proposition 3.3"
  sketch: >-
    Write the received contrast as a sum over pairs and compute each pair's mean by conditioning on
    enrollment and then summing over the two coins (`E_enroll_two`). For any enrollment design with
    marginals e_j this gives the receiver effect plus pi P(V_i = V_j = 1)/e_j times the interaction
    (`E_enrollRecv`). Independent enrollment makes the joint probability e^2.
- label: "Proposition 3.4"
  sketch: >-
    The same calculation with the sender's weight gives the sender effect plus
    pi P(V_i = V_j = 1)/e_i times the interaction (`E_enrollSent`), which is e pi under independent
    enrollment.
- label: "Theorem 3.2"
  sketch: >-
    Add the two contrasts to get, for any enrollment design with common marginal e, the bias
    -(1/n) sum (1 - 2 pi P(V_i = V_j = 1)/e) zeta_ij (`E_enrollSum`). Substituting
    P(V_i = V_j = 1) = e^2 gives -(1 - 2 e pi) I, and adding tau = B + G + I (`tauP_eq_sum`) gives
    the expectation.
- label: "Remark after Theorem 3.2"
  sketch: >-
    With r = e pi, the received contrast has bias -(B + (1 - r) I) and the sum -(1 - 2r) I, so their
    difference is -(B + r I), the negative of the printed display. The claimed ranking of absolute
    biases fails on two users with beta = -0.95, gamma = zeta = 1, e = 0.1, pi = 0.5, where the
    biases are 0 and -0.9. Factoring the difference of squares gives the exact condition
    (B + r I)(B + (2 - 3r) I) >= 0 (`abs_bias_sum_le_iff`), which holds when B I >= 0 and r <= 2/3 and
    fails when B = 0, I != 0 and r > 2/3. The sum is also not always biased when e < 1: at r = 1/2 the
    bias formula vanishes (`remarkPair_enrollSum_unbiased`).
- label: "Propositions 3.5 and 3.6"
  sketch: >-
    Apply the any-design formulas `E_enrollRecv` and `E_enrollSent`. Under independent cluster
    enrollment the joint probability is e within a cluster and e^2 across (`cell_clusterEnroll`), so
    the factor on zeta_ij is pi inside and e pi across; splitting the pair sum at cluster boundaries
    (`pairMean_split`) gives the corrected means. The printed versions replace the within-cluster
    share of the interaction by the average share of contacts, and the appendix proofs end with the
    formulas for treatment assigned by cluster. With main effects of 1 on every pair of four users and
    interaction 1 only inside the two clusters, both means are 7/2 and the printed ones are 97/30
    (`statedRecvSentCluster_counterexample`).
- label: "Theorem 3.3"
  sketch: >-
    Adding the corrected Propositions 3.5 and 3.6 gives the bias
    -(1 - 2 pi) I_in - (1 - 2 e pi)(I - I_in), so the printed expectation holds with I_in/I in place
    of sigma-bar, and for e < 1 exactly when sigma-bar I = I_in; a constant interaction on contacts
    with equal degrees is one such case (`sigmaBar_mul_inter_of_regular`,
    `E_enrollSum_eq_statedExpCluster_of_regular`). The printed bias and expectation differ by
    (2 pi - 1) sigma-bar I, an algebraic identity. Two counterexamples on four users in two clusters
    show the failure: main effects on every pair with interaction only inside clusters (true bias 0,
    printed -8/15), and a path cut in the middle (-2/5 against -3/10).
- label: "Remark after Theorem 3.3"
  sketch: >-
    Subtracting the user-enrollment bias from the cluster-enrollment bias shows that clustering moves
    the mean by 2 pi (1 - e) I_in. If pi <= 1/2 and I_in and I - I_in have the same sign, comparing
    squares shows the absolute bias does not increase. Without the sign condition it can: with
    interaction 1 inside clusters and -1/2 across, I = 0, user enrollment is unbiased and cluster
    enrollment has bias 4/5.
- label: "Statistical power of two-stage enrollment"
  sketch: >-
    Take Y_ij = W_j on four users in two clusters, e = 1/5 and pi = 1/2. There is no interaction, so
    the bias formulas (`E_enrollSum_sub_tauP_userEnroll`, `E_enrollSum_sub_tauP_unitDesign`) give mean
    3 under both designs. The estimator is 5/2 times an integer function of the enrollment and coin
    vectors (`enrollSum_receiverOnly`), so each second moment is a finite integer sum that the kernel
    evaluates (`sumZ_sq_user`, `sumZ_sq_cluster`): 363/10 for users and 111/2 for clusters.
    Subtracting 9 (`FiniteDesign.Var_eq`) gives the variances 273/10 and 93/2. The paper gives no
    argument for its claim, and no repair is stated.
```

## Review

A re-derivation review (2026-12-22) derived every result from the LaTeX before reading this note and
confirmed all of its findings. It added the power counterexample, the unbiased case `eπ = 1/2`, the
proof typos, and the Table 1 remark. The reports are in
`~/data/experiment-lib/logs/jrn-714/batch-3/` (`deng-li-rederivation.md`,
`deng-li-grades-report.md`, `deng-li-fixes.md`).
