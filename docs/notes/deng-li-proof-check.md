# Proof check: Deng, Li, Zhang, Wang & Chen, aggregated dyadic data (arXiv:2402.12653)

**Date:** 2026-12-03 (JRN-594, Lean milestone M29). Split on 2026-12-22 from
`docs/notes/dyadic-proof-check.md`, which now covers only Li, Deng, Wang & Miao (arXiv:2505.20780),
called **paper B** here. This paper is **paper A**.

**Source.** arXiv:2402.12653v1, "Unbiased estimation for total treatment effect under interference
using aggregated dyadic data" (the only version). Read in full: Sections 1 to 5 and Appendix A
(proofs of Propositions 3.1 to 3.6).

Read from: LaTeX source (this backfill, 2026-12-22, `~/data/experiment-lib/papers/2402.12653/src/main.tex`).
How the original check of 2026-12-03 read the paper is unrecorded.

**Method.** Every claim in the table was derived by hand, checked by exact enumeration, and then
proved in Lean: `ExperimentLib/Papers/DengLi/` for the paper, `ExperimentLib/Core/Dyadic/` for the
paper-independent results. `tests/test_exact_dyadic.py` covers both papers (`fractions.Fraction`;
designs are probability tables over all assignments of 2 to 6 units).

**Setup.** `Y_ij(z_i, z_j)` is the interaction from `i` to `j`, for `i ≠ j`. Per unit,
`τ = (1/n) ∑_{i≠j} (Y_ij(1,1) − Y_ij(0,0))`. One pair has a sender effect
`β_ij = Y_ij(1,0) − Y_ij(0,0)`, a receiver effect `γ_ij = Y_ij(0,1) − Y_ij(0,0)` and an interaction
`ζ_ij`, and `B, G, I` are their sums over ordered pairs divided by `n`, so `τ = B + G + I`. Paper
A's linear model is this setup and nothing more (`exists_linPair`). Its `p` and `π` (enrollment and
treatment given enrollment) are `e` and `π` here.

## Summary

Status **True** means true as printed. "Theirs" means the papers state it, "ours" that I did not
find it in the texts listed above.

| Claim | Origin | Status | Lean |
|---|---|---|---|
| Props. 3.1 and 3.2: means of the received and sent contrasts | theirs | **True** | `E_recvHT_bdc`, `E_sentHT_bdc`; any `p_i`: `E_recvHT`, `E_sentHT` |
| Theorem 3.1: `E[sum] = B + G + 2πI`, unbiased at `π = 1/2` | theirs | **True** | `E_sumHT_bdc`, `E_sumHT_bdc_half`; any `p_i`: `E_sumHT` |
| §3.3: with self-pairs the sum's bias at `1/2` is the mean self effect | theirs | **True** | `dl_selfPair_bias_half`; any `π`: `dl_selfPair_bias` |
| §3.3: even with self-pairs the sum improves on the received contrast | theirs | **False** | `selfPair_counterexample` |
| Props. 3.3 and 3.4, Theorem 3.2: bias `−(1 − 2eπ) I` | theirs | **True** for independent enrollment | `E_enrollRecv_userEnroll`, `E_enrollSent_userEnroll`, `E_enrollSum_sub_tauP_userEnroll`, `E_enrollSum_userEnroll`; any enrollment design: `E_enrollSum` |
| display after Theorem 3.2: difference of the two biases | theirs | **Wrong sign** | `remark_difference_sign` |
| after Theorem 3.2: the sum's absolute bias is smaller than the received contrast's | theirs | **False** | `remarkPair_enrollSum_biased`; exact condition `abs_bias_sum_le_iff`; sufficient `abs_bias_sum_le_of_same_sign` |
| Theorem 3.3: the printed bias against the printed expectation | theirs | **Contradict each other** unless `π = 1/2`, `σ̄ = 0` or `I = 0` | `statedExpCluster_sub_eq_statedBias_iff` |
| Theorem 3.3 and Props. 3.5, 3.6: expectation with `σ̄` | theirs | **False** in general; right with the interaction's within-cluster share | `E_enrollSum_sub_tauP_unitDesign`, `E_enrollSum_eq_statedExpCluster_share`, `E_enrollSum_eq_statedExpCluster_iff`, `statedBiasCluster_counterexample`, `path_counterexample` |
| after Theorem 3.3: enrolling clusters lowers the absolute bias | theirs | **False** in general; true for `π ≤ 1/2` and interactions of one sign | `cluster_enrollment_counterexample`, `cluster_enrollment_abs_bias_le`, `cluster_enrollment_gain` |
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
    results: ['Propositions 3.5 and 3.6', 'Theorem 3.3', 'Remark after Theorem 3.3', 'Statistical power of two-stage enrollment']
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
      Several potential avenues exist for extending our current work. Firstly, we have not yet presented the variance properties of these estimators. In practical applications, we utilize the sample variance of $Y_i$ and $D_i$ to facilitate statistical inference. Our simulation findings suggest that the sample variance provides a reasonably accurate estimate of the true variance. Future work could involve deriving the expression for the variance of these estimators, demonstrating the convergence rate, and proposing alternative estimators for variance within a dyadic data structure.
    inherits: ['Assumption A2', 'Equation (7)']
    depends_on: ['Theorem 3.3']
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

which is `τ + (2p − 1) I` at a common `p`. Paper A has the common-`p` case.

**Through M22 (arXiv:2104.03802).** Let `f(t)` be the mean of what users receive when everyone is
treated independently with probability `t`. It is `f(0) + t(B + G) + t² I` (`bernPoly_mean_recv`),
and M22 says `ADE + AIE = f′(t)`. The received contrast is the HT estimator of the ADE. The sent
contrast is an HT estimator of the AIE in which each contact's outcome is cut down to the part that
comes from the sender: the rest of a contact's receipts does not depend on the sender's coin. So the
sum targets `f′(p) = τ + (2p − 1) I`, and at `p = 1/2` the slope of a quadratic at the midpoint is
its secant slope `f(1) − f(0) = τ`.

**Self-pairs.** If users also have an outcome of their own, `s_i(z_i)`, it enters both contrasts. At
`π = 1/2` the sum's bias is the mean self effect, as paper A says. It adds that the sum still
improves on the received contrast and leaves the proof to the reader. With no pair outcomes and
`s_i(z) = z`, the received contrast has bias 0 and the sum has bias 1.

## 2. Partial enrollment

Let `V` be any enrollment design with `P(V_i = 1) = e`, and let enrolled users be treated by
independent `π` coins. Given that the receiver is enrolled, the sender is treated with probability
`π P(V_i = V_j = 1)/e`, whichever arm the receiver is in. So

```
E[sum] − τ = −(1/n) ∑_{i≠j} (1 − 2π P(V_i = V_j = 1)/e) ζ_ij          (E_enrollSum, ours).
```

The design matters only through the pair enrollment probabilities. Independent users give `e²` and
paper A's `−(1 − 2eπ) I`. The paper enrolls "a proportion" of users; if that means a fixed number
`n₁`, replace `e` by `(n₁ − 1)/(n − 1)` in the formula.

**The remark after Theorem 3.2.** Write `r = eπ`. The received contrast has bias `−(B + (1 − r) I)`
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

## 3. Enrolling whole clusters (paper A, Theorem 3.3)

Clusters are enrolled independently with probability `e`, and users inside them are treated with
probability `π`. Two users of one cluster are both enrolled with probability `e`, two users of
different clusters with probability `e²`. With `I_in` the part of `I` from pairs inside clusters,
the formula of Section 2 gives

```
E[sum] − τ = −(1 − 2π) I_in − (1 − 2eπ)(I − I_in)                     (E_enrollSum_sub_tauP_unitDesign).
```

Pairs inside a cluster behave as in a full-population experiment, pairs across clusters as in
Theorem 3.2. The paper prints two formulas:

```
expectation:  E[sum] = B + G + 2π(σ̄ + (1 − σ̄) e) I
bias:         −(1 − 2eπ)(1 − σ̄) I
```

1. **They contradict each other.** The expectation implies the bias `−(1 − 2π(σ̄ + (1 − σ̄) e)) I`.
   The difference between the two is `(2π − 1) σ̄ I`, so they agree iff `π = 1/2`, `σ̄ = 0` or
   `I = 0`. (The left side of the bias display also names the sent contrast instead of the sum.)
2. **`σ̄` is the wrong share.** The expectation is right with `I_in/I`, the share of the
   *interaction* inside clusters. `σ̄` is the average over users of the share of their *contacts*
   inside clusters. For `e < 1` the printed expectation holds iff `σ̄ I = I_in`.

**Counterexample.** Four users in two clusters of two,
`Y_ij = 1 + z_i + z_j + z_i z_j·1(same cluster)`, `π = 1/2`, `e = 1/5`. The true bias is 0: all of
the interaction is inside clusters. Both of the paper's formulas give `−8/15 ≈ −0.533`, with
`σ̄ = 1/3`.

*The definition of `σ̄`.* The paper says "the proportion of each user's friends within the same
cluster relative to their total number of friends", and the graph's edges are the pairs with an
outcome (`z_ij = 0` if `(i, j) ∉ E`). In an example with interactions only inside clusters and
nothing else, one could say that only pairs inside clusters are friends; then `σ̄ = 1` and the
formula is right. The main effects above rule that out: every ordered pair has a nonzero outcome in
all four cells, so all three other users are friends and `σ̄ = 1/3`. The displayed formula for `σ̄`
counts all cluster-mates of `i` in the numerator, friends or not and possibly `i` itself. Counting
`i` gives `σ̄ = 2/3` and a printed bias of `−4/15`. No value but 1 gives the right answer.

**Equal effects are not enough.** If every contact has the same interaction, `I_in/I` is the share
of contacts inside clusters pooled over users, and `σ̄` averages the users' shares. They agree when
all users have the same number of contacts (`sigmaBar_mul_inter_of_regular`). On the path
`0 − 1 − 2 − 3` cut in the middle `σ̄ = 3/4`, the pooled share is `2/3`, the bias at `π = 1/2`,
`e = 1/5` is `−2/5` and the printed one is `−3/10`.

**The printed proof is of something else.** The last lines of the proofs of Propositions 3.5 and 3.6
have a main-effect term `β_ij σ̄` (or `γ_ij σ̄`) and `σ̄ + (1 − σ̄) eπ` as the factor on `ζ_ij`.
Those are the means when whole clusters are *treated* together, and they differ from the
propositions.

**Does enrolling clusters help?** It moves the mean by `2π(1 − e) I_in` (`cluster_enrollment_gain`),
not by the paper's `σ̄(1 − 2eπ) I`. If `π ≤ 1/2` and the interactions inside and across clusters
have the same sign, the absolute bias goes down. With interaction `1` inside clusters and `−1/2`
across, `I = 0`: enrolling users is unbiased, and enrolling clusters has bias `4/5` (`π = 1/2`,
`e = 1/5`).

## Severities

The results index (`ExperimentLib/Papers/DengLi/Paper.lean`, `docs/notes/results-index.md`) records a
verdict and a severity per result. This list is the source for the severities; the tags must agree
with it. Results not listed have severity `none`. Definitions of the levels are in the README
("Results index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Theorem 3.3 | corrected | major | The cluster-enrollment headline: the printed bias and expectation contradict each other and both are wrong for the paper's own setting (`σ̄` is the wrong share; bias `−8/15` printed against `0`). A reader computing the bias gets the wrong value. |
| Propositions 3.5 and 3.6 | corrected | moderate | Intermediate formulas with the same `σ̄` error; the printed proof is of the case where whole clusters are treated. The headline error is carried by Theorem 3.3. |
| remark after Theorem 3.2 | corrected | moderate | The sum's absolute bias is not always smaller (counterexample), and the displayed difference has the wrong sign. A secondary claim that guides the choice of estimator; the exact and sufficient conditions are proved. |
| remark after Theorem 3.3 | corrected | moderate | "Enrolling clusters lowers the absolute bias" is false in general (bias `4/5` against `0`); true for `π ≤ 1/2` and one-signed interactions. |
| §3.3 "sum improves on received" | falseCounterexample | minor | A side claim left to the reader; counterexample (bias `0` against `1`). No repair stated. |

## Not formalized or not checked

- The statement that two-stage enrollment costs no statistical power, and the use of the sample
  variance for inference. The paper gives no variance result.
- Simulations and applications.

## Files

- `ExperimentLib/Papers/DengLi/`, `ExperimentLib/Core/Dyadic/Dyadic.lean`,
  `ExperimentLib/Core/Dyadic/Witness.lean`
- `tests/test_exact_dyadic.py`
