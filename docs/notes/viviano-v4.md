# Viviano et al., "Causal clustering": the check of arXiv v4

This is the record for v4, superseded on 2026-12-23 by `viviano-proof-check.md`, which covers v5. It is
kept because the library still proves results that v5 dropped (v4's Lemma 3.2, Lemma B.2, Theorem 3.3,
Theorem 5.2, Theorem B.1 (the paper's C.1) on random outcomes, and the heterogeneous theorem). Labels, line numbers, and
alias names are v4's; `Paper.lean` no longer has these aliases.

**Date:** 2026-09-27; Lean pass 2026-12-09 (JRN-625); review and fixes 2026-12-21 (JRN-714)
**Source:** arXiv:2310.14983 v4 (revised 2026-06-10), LaTeX `main.tex` from the
arXiv e-print. Line numbers below refer to that file. Licence CC0 1.0. arXiv lists a v5 (2026-12-10),
which was not read.

Read from: LaTeX source (this outline backfill read `main.tex` of v4 on 2026-12-21; the original
check also read the LaTeX, by hand and through three review agents, as "Method" below records).

**Method.**

- **Read by hand, line by line:** Lemma 3.1 and Theorem 3.4.

- **Read line by line by three parallel review agents,** each given the LaTeX
  and asked to check every step:
  - variance and MSE results,
  - optimization results,
  - inference, regret and random-outcome results.

  I reviewed their reports for consistency.

- **Numerical checks:**
  - exact enumeration on an 18-unit graph (all 2⁶ cluster assignments),
  - random graphs for the SDP identities,
  - Monte Carlo for Theorem B.1,
  - my recomputation of Table 1.

  The scripts for this first round were not kept, so its numbers can't be rerun. The current checks
  are in `tests/test_exact_viviano.py`.

- **Lean formalization (2026-12-09, JRN-625; extended 2026-12-21, JRN-714):** every main-text result
  except Algorithm 1, plus Lemmas B.1, B.2, B.4 and B.5, Theorem B.1 and Theorem
  `thm:worst_case_heterogeneous`, with an exact-enumeration mirror in `tests/test_exact_viviano.py`.
  See the last sections.

## Summary

**The main-text results hold for the values of `α` a reader would use.** Lean proves Lemmas 3.1 and
3.2 and Theorems 3.3, 3.4, 4.1, 4.2 and 5.3 as stated, Theorem 5.1 for `α < 1/2` and Theorem 5.2 for
`α ≤ 1/2`. The heterogeneous-range theorem is proved as stated. The random-outcomes theorem is proved
for every square-integrable outcome law.

What is wrong or missing, most severe first:

1. **Theorem 5.2's proof has a wrong step** (moderate). It turns an additive `O(ε)` error into a
   multiplicative one although `σ* → 0`. Positive homogeneity of `χ` repairs it (Lean). The theorem
   states no range for `α` and is false for every `1/2 < α < 1` (finding B; hand derivation and
   computation). Line 2269 is false as printed for every `α` (finding C; exact moments).
2. **Theorem 5.1 states no range for `α` and is false for every `1/2 ≤ α < 1`** (minor, because nobody
   uses such an `α`; finding A, by hand derivation and computation).
3. **Lemma B.5 is false for `α > 1/2`** (minor; Lean).
4. **The appendix's variance estimator can be negative** although it is called "guaranteed to be
   positive" (minor; finding D, numerical computation).
5. **Remark `rem:unobserved_a` prints the wrong bias term** (minor; finding E) and **Theorem C.5's bias
   formula miscounts units without neighbors** (minor; finding F, exact computation).
6. Line 1082 inverts `ξ`; line 1792's equality should be `≥` (both minor, with Lean counterexamples).
   The rest are missing `o(1)` terms, unstated regularity conditions, and typos.

Three points of interpretation matter for how we use the paper; see below. No finding is only
suspected. The findings with no Lean proof are A to H, and each says what it rests on.

## Paper outline

Backfilled on 2026-12-21 from the LaTeX, after the Lean was written, so it was not frozen before
formalization. The entries for Lemmas B.3 to B.6, Theorems C.3 to C.5, Assumption 9, Lemma C.6 and the
HAC variance estimator were added the same day, during the review fixes. Statements are the source lines with TeX comments and leading whitespace removed;
the paper's macros are left unexpanded. Labels are those of `Paper.lean`. Three of them are not the
paper's numbers: `Theorem B.1` is the paper's Theorem C.1, `Theorem worst_case_heterogeneous` is
Theorem C.2, and `Approximation certificate` is Theorem 4.2.

```yaml
estimand: "tau_n = (1/n) sum_i [Y_i(1) - Y_i(0)], the global average treatment effect; with random outcomes, the same average of the means mu_i"
settings:
  design-based:
    random: "the cluster treatment assignments only"
    fixed: "the graph A, the potential outcomes and the clustering"
    law: "one independent Bernoulli(0.5) draw per cluster, copied to its units"
    results: ["Setup: notation and estimand", "Setup: clustering and estimator", "Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Definition of b_n", "Definition of psi bar", "Objective B_n", "Definition of B_n star", "Objective R_n and xi_n", "Lemma 3.1", "Lemma B.1", "Lemma B.2", "Lemma 3.2", "Theorem 3.3", "Theorem 3.4", "Theorem 4.1", "SDP relaxation", "Algorithm 1", "Approximation certificate", "Bias-aware interval", "Theorem 5.1", "Theorem 5.2", "Regret criterion", "Theorem 5.3", "Theorem worst_case_heterogeneous", "Assumption 8", "Theorem C.3", "Theorem C.4", "HAC variance estimator"]
  random-outcomes:
    random: "the potential outcomes and the cluster treatment assignments"
    fixed: "the graph A, the clustering and the means mu_i"
    law: "Assumption 4 for the assignments; outcomes independent of the assignments, with second moments from Assumption 6 and weak correlation from Assumption 7"
    results: ["Assumption 5", "Assumption 6", "Assumption 7", "Theorem B.1", "Theorem B.1 examples of g"]
  saturation:
    random: "the cluster treatment probabilities and the unit treatments"
    fixed: "the graph A, the potential outcomes and the clustering"
    law: "Assumption 9: each cluster draws q_0 or q_1 = 1 - q_0 with probability 1/2, then units are independent Bernoulli"
    results: ["Assumption 9", "Theorem C.5"]
  general-variables:
    random: "the variables X_1, ..., X_n of a dependency graph (Lemma B.3); the intercepts nu_i of the endogenous-effects model (Lemma C.6)"
    fixed: "the bounds b_n and sigma_n (Lemma B.3); the graph and the coefficients (Lemma C.6)"
    law: "a dependency graph in the sense of Ross (2011), Theorem 3.5; independent nu_i with common variance"
    results: ["Lemma B.3", "Lemma C.6"]
  critical-value:
    random: "nothing; chi(b, nu) is the (1 - alpha) quantile of |b + nu Z|, Z standard normal"
    fixed: "alpha, b and nu"
    law: "none"
    results: ["Lemma B.4", "Lemma B.5", "Lemma B.6"]
results:
  - label: "Setup: notation and estimand"
    kind: "definition"
    source: "own"
    statement: |
      We consider a setting with $i \in \{1, \cdots, n\}$ units. Let $Y_i \in \mathbb{R}$ denote the observed outcome of interest for individual $i$, $D_i \in \{0,1\}$ denote a binary treatment assignment, and $\mathbf{D} \in \{0,1\}^n$ the vector of treatment assignments of each unit. Define $\mathbf{A}$ a symmetric adjacency matrix with $\mathbf{A}_{i,j} \in \{0,1\}$, and
      $
      Y_i(\mathbf{d}), \mathbf{d} \in \{0,1\}^n
      $
      the potential outcome as a function of the entire vector of treatment assignments, with $Y_i = Y_i(\mathbf{D})$. We implicitly condition on $\mathbf{A}$, observed to the researchers, and (unobserved) potential outcomes $Y(\mathbf{d})$ (taking therefore a design-based perspective), unless otherwise
      specified (see Remark \ref{rem:unobserved_a} for an extension with unobserved $\mathbf{A}$). We define
      $\mathcal{N}_i = \{j: \mathbf{A}_{i,j} = 1\}$ the set of individuals connected to $i$. To avoid dividing by zero, we define $|\mathcal{N}_i| = \max\{1, \sum_j \mathbf{A}_{i,j}\}$. Let $\mathcal{N}_{n, \max} = \max_{i \in \{1, \cdots, n\}} |\mathcal{N}_i|$, the maximum degree.
      We focus on estimating the global average treatment effect (GATE),
      \begin{equation} \label{eqn:overall}
      \small
      \begin{aligned}
      \tau_n = \frac{1}{n} \sum_{i=1}^n \Big[Y_i(\mathbf{1}) - Y_i(\mathbf{0})\Big].
      \end{aligned}
      \end{equation}
      The GATE defines the effect if all units had received the treatment compared to none of the individuals receiving the treatment. This is a target estimand in many applications when researchers are interested in implementing the policy at scale, e.g., \cite{egger2022general}, \cite{muralidharan2017experimentation}, \cite{karrer2021network} (see Appendix \ref{sec:saturations} for a discussion on other estimands).
    inherits: []
    depends_on: []
    readings:
      - choice: "degree of a unit with no neighbors"
        reading: "|N_i| = max{1, sum_j A_ij}, while the set N_i is empty"
        evidence: "line 336 states it to avoid dividing by zero"
  - label: "Setup: clustering and estimator"
    kind: "definition"
    source: "own"
    statement: |
      Next, we turn to the class of designs and estimators considered here. Define a clustering of size $K_n$ as a collection of subsets of unit indices satisfying
      $$
      \small
      \begin{aligned}
      \mathcal{C}_{ n} = \left\{c_k \subseteq \{1, \cdots, n\}, k \in \{1, \cdots, K_n\}, \bigcup_k c_k = \{1, \cdots, n\}, c_k \bigcap c_{k'} = \emptyset \text{ for } k \neq k' \right\}.
      \end{aligned}
      $$
      Here, $\mathcal{C}_{ n}$ denotes
      a particular partition of the units in the population with $K_n$ exclusive clusters. With an abuse of notation, let $c(i) \subseteq \{1, \cdots, n\}$ denote the cluster assigned to unit $i$, and $|c_k| = n_k$ the number of individuals in cluster $k$.
      For ease of exposition, we focus our discussion and assumptions below in the presence of a given clustering $\mathcal{C}_{ n}$ and return to choosing the optimal clustering in Section \ref{sec:opt}.
      \begin{equation} \label{eqn:estimatormain}
      \small
      \begin{aligned}
      \hat{\tau}_n(\mathcal{C}_{ n}) = \frac{2}{n} \sum_{i=1}^n \Big[D_i Y_i - (1 - D_i) Y_i  \Big]  = \frac{2}{n}\sum_{i=1}^{n}(2D_i - 1)Y_i.
      \end{aligned}
      \end{equation}
      The estimator $\hat{\tau}_n(\mathcal{C}_{ n})$ takes the difference between the treated units and control units' outcomes and appropriately rescales this difference by the probability of treatment.
    inherits: []
    depends_on: ["Setup: notation and estimand"]
    readings: []
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{ass}[First-order local interference] \label{ass:first_order} For $i \in \{1, \cdots,n\}$,
      $
      Y_i(\mathbf{d}) = \mu_i(\mathbf{d}_i, \mathbf{d}_{\mathcal{N}_i}), \forall \mathbf{d} \in \{0,1\}^n,
      $
      for some functions $\mu_i(1, \cdot) \in \mathcal{M}_{1,i}, \mu_i(0, \cdot) \in
      \mathcal{M}_{0, i}$ for some set of functions $\mathcal{M}_{1, i}, \mathcal{M}_{0, i}$.
      \end{ass}
    inherits: []
    depends_on: ["Setup: notation and estimand"]
    readings: []
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{ass}[Class of potential outcome functions] \label{ass:exposure_restriction} The potential outcomes $\mu = (\mu_1, \cdots, \mu_n) \in \mathcal{M}  = \otimes_{i=1}^n \mathcal{M}_i$ where $\mathcal{M}_i$ is the set such that $\mu_i(1, \cdot) \in \mathcal{M}_{1, i}, \mu_i(0, \cdot) \in \mathcal{M}_{0, i}$. For all $i \in \{1, \cdots, n\}$, $d \in \{0,1\}$, the function class $\mathcal{M}_{d,i}$ is the class of functions that include \textit{all} functions $\mu_i(d, \cdot)$ satisfying the following two conditions:
      \begin{itemize}
      \item[(i)] $\mu_i(d, \cdot)\in [\psi_L, \psi_R]$ for some constants $-\infty < \psi_L < \psi_R < \infty$ that do not vary with $n$;
      \item[(ii)] for all $\mathbf{d} \in \{0,1\}^{|\mathcal{N}_i|}$,  for some $\bar{\phi}_n \le \psi_R - \psi_L$
      \begin{equation} \label{eqn:interference}
      \small
      \begin{aligned}
      \Big|\mu_i(0, \mathbf{d}) - \mu_i(0, \mathbf{0})\Big| & \le  \frac{\bar{\phi}_n}{|\mathcal{N}_i|} \sum_{k \in \mathcal{N}_i} \mathbf{d}_k, \quad
      \Big|\mu_i(1, \mathbf{d}) - \mu_i(1, \mathbf{1})\Big| & \le  \frac{\bar{\phi}_n}{|\mathcal{N}_i|} \sum_{k \in \mathcal{N}_i} \Big(1 - \mathbf{d}_k\Big).
      \end{aligned}
      \end{equation}
      \end{itemize}
      \end{ass}
    inherits: []
    depends_on: ["Setup: notation and estimand", "Assumption 1"]
    readings: []
  - label: "Assumption 3"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{ass}[Spillover local asymptotics] \label{defn:local} We consider a sequence of $\Big(\mathbf{A}, (Y_{i}(\cdot))_{i=1}^n\Big)$, indexed by $n$, where $\lim \sup_n \bar{\phi}_n \min\{n, \mathcal{N}_{n, \max}^2\} \le \varepsilon$, for some finite constant $\varepsilon \ge 0$.
      \end{ass}
    inherits: []
    depends_on: ["Assumption 2"]
    readings:
      - choice: "how small the remainder is, given that the condition is a limsup"
        reading: "phi_n min{n, N_max^2} <= epsilon + o(1)"
        evidence: "the display is a lim sup, not a bound at each n"
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{ass}[Cluster designs] \label{ass:clusters} Let $\mathbf{A}$ and $\{Y_i(\mathbf{d})\}_{i \in \{1, \cdots, n\} \mathbf{d} \in \{0,1\}^n}$ be fixed (non-random). Assume that $\mathcal{C}_{ n}$ is a deterministic function of $\mathbf{A}$ and is such that the number of units in cluster $k$ is $n_k = \gamma_k \frac{n}{K_n}$ with $\max_k \gamma_k \le \bar{\gamma} < \infty$, for some $\bar{\gamma} < \infty$. Assume that $D_i = \tilde{D}_{c(i)}$ almost surely, for independent random variables $(\tilde{D}_1, \cdots, \tilde{D}_{K_n})$ where for $k \in \{1, \cdots, K_n\}$, $\tilde{D}_{k} \sim \mathrm{Bern}(0.5)$.
      \end{ass}
    inherits: []
    depends_on: ["Setup: clustering and estimator"]
    readings: []
  - label: "Definition of b_n"
    kind: "definition"
    source: "own"
    statement: |
      Let
      \begin{equation}\label{eq:bn}
      \small
      \begin{aligned}
      b_n(\mathcal{C}_n) = \frac{1}{n}\sum_{i=1}^n\frac{1}{|\mathcal{N}_i|} \Big|\mathcal{N}_i \bigcap \Big\{j: c(i) \neq c(j)\Big\} \Big|
      \end{aligned}
      \end{equation}
      and $\Big\{j: c(i) \neq c(j)\Big\}$ denotes the set of units $j$ in a different cluster from unit $i$.
    inherits: []
    depends_on: ["Setup: notation and estimand", "Setup: clustering and estimator"]
    readings: []
  - label: "Definition of psi bar"
    kind: "definition"
    source: "own"
    statement: |
      To derive the worst-case variance, we define
      \begin{equation}\label{eq:psibar}
      \small
      \begin{aligned}
      \bar{\psi}^{1/2} =  2\max\{|\psi_R|, |\psi_L|\} .
      \end{aligned}
      \end{equation}
      By Assumption \ref{ass:exposure_restriction} (i), $\bar{\psi}$ can also be expressed as $\max_{\mu_i\in \mathcal{M}_i}(\mu_i(\mathbf{1}) + \mu_i(\mathbf{0}))^2$ for every $i$.
    inherits: []
    depends_on: ["Assumption 2"]
    readings: []
  - label: "Objective B_n"
    kind: "definition"
    source: "own"
    statement: |
      \begin{equation} \label{eqn:worst-case}
      \small
      \begin{aligned}
      \mathcal{B}_n(\mathcal{C}_{ n}, \lambda) = \sup_{\mu \in \mathcal{M}} \left\{\mathbb{E}_\mu\Big[\Big(\hat{\tau}_n(\mathcal{C}_{ n}) - \mathbb{E}_\mu[\hat{\tau}_n(\mathcal{C}_{ n})]\Big)^2\Big] + \lambda \Big(\tau_{n,\mu} - \mathbb{E}_\mu[\hat{\tau}_n(\mathcal{C}_{ n})]\Big)^2 \right\},
      \end{aligned}
      \end{equation}
      where the supremum is intended over $(\mu_i)_{i=1}^n$, and $\mathcal{M}$ is the product space of potential outcome functions as in Assumption \ref{ass:exposure_restriction}. The user may specify $\lambda$.
      For $\lambda = 1$, $\mathcal{B}_n(\mathcal{C}_n, \lambda)$ is the worst-case mean-squared error.
    inherits: []
    depends_on: ["Assumption 2", "Setup: clustering and estimator"]
    readings: []
  - label: "Lemma 3.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}[Worst-case bias] \label{lem:worst_case_bias}  Let Assumptions \ref{ass:first_order}, \ref{ass:exposure_restriction},  \ref{ass:clusters} hold. Then
      $
      \sup_{\mu \in \mathcal{M} } \Big|\tau_{n, \mu} - \mathbb{E}_\mu[\hat{\tau}_n(\mathcal{C}_{ n})]\Big| = \bar{\phi}_n b_n(\mathcal{C}_n).
      $
      \end{lem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 4"]
    depends_on: ["Definition of b_n", "Setup: clustering and estimator"]
    readings: []
  - label: "Lemma B.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}[Zero covariances] \label{lem:2} Suppose that Assumptions \ref{ass:first_order}, \ref{ass:clusters} hold. For all $i \in \{1, \cdots, n\}$
      $$
      \begin{aligned}
      & \mu_i(D_i, \mathbf{D}_{-i})\Big[2D_i - 1\Big] \perp  \mu_j(D_j, \mathbf{D}_{-j})\Big[2D_j - 1\Big] \quad \forall j \not \in B_i \cup G_i,
      \end{aligned}
      $$
      where
      $$
      \small
      \begin{aligned}
      B_i& =  \Big\{v \in \{1, \cdots, n\}: \text{ either } c(v) = c(i) \text{ or } c(v) = c(v'), \text{ for some } v' \in \mathcal{N}_i \Big\}. \\
      G_i &= \Big\{ g \in \{1, \cdots, n\}: \mathcal{N}_g \cap B_i \neq \emptyset \Big\}
      \end{aligned}
      $$
      \end{lem}
    inherits: ["Assumption 1", "Assumption 4"]
    depends_on: ["Setup: clustering and estimator"]
    readings: []
  - label: "Lemma B.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}[Non-zero Covariances] \label{lem:rel} Suppose Assumptions \ref{ass:first_order},  \ref{ass:exposure_restriction}, \ref{ass:clusters} hold. Then
      \begin{equation} \label{eqn:bound_covariances}
      \small
      \begin{aligned}
      &\Big|\mathrm{Cov}\Big(\mu_i(D_i, \mathbf{D}_{-i})\Big[2D_i - 1\Big], \mu_j(D_j, \mathbf{D}_{-j})\Big[2D_j - 1\Big]\Big)\Big| = \mathcal{O}(\bar{\phi}_n )\quad \forall j: c(j) \neq c(i).
      \end{aligned}
      \end{equation}
      In addition, for $c(i) = c(j)$,
      \begin{equation} \label{eqn:bound_covariances2}
      \small
      \begin{aligned}
      & \mathrm{Cov}\Big(\mu_i(D_i, \mathbf{D}_{-i})[2D_i - 1], \mu_j(D_j, \mathbf{D}_{-j})[2D_j - 1]\Big)
      =  \frac{1}{4}\Big(\mu_i(\mathbf{1}) + \mu_i(\mathbf{0}) \Big)\Big(\mu_j(\mathbf{1}) + \mu_j(\mathbf{0}) \Big) + \mathcal{O}(\bar{\phi}_n ).
      \end{aligned}
      \end{equation}
      Above, the big-O terms are uniform over $i$ and $j$.
      \end{lem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 4"]
    depends_on: []
    readings:
      - choice: "what the O(phi_n) terms are uniform over"
        reading: "uniform over i and j"
        evidence: "the last sentence of the lemma"
  - label: "Lemma 3.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}[Worst-case variance] \label{prop:main}
      Let Assumptions \ref{ass:first_order}, \ref{ass:exposure_restriction}, \ref{defn:local}, \ref{ass:clusters} hold. Then as $K_n \rightarrow \infty$
      $$
      \small
      \begin{aligned}
      &  \sup_{\mu \in \mathcal{M}} \mathbb{E}_\mu\Big[\Big(\hat{\tau}_n(\mathcal{C}_{ n}) - \mathbb{E}[\hat{\tau}_n(\mathcal{C}_{ n})]\Big)^2\Big]  = \frac{1}{n^2} \sum_{k=1}^{K_n} n_k^2 \times  \Big[\bar{\psi} + \mathcal{O}(\varepsilon) \Big].
      \end{aligned}
      $$
      \end{lem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Definition of psi bar", "Setup: clustering and estimator"]
    readings:
      - choice: "order of the remainder"
        reading: "O(epsilon + o(1)) as K_n grows"
        evidence: "Assumption 3 is a limsup"
  - label: "Theorem 3.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm} \label{thm:Bn_Bnstar} Suppose that Assumptions \ref{ass:first_order}, \ref{ass:exposure_restriction}, \ref{defn:local}, \ref{ass:clusters} hold.  Then as $K_n \rightarrow \infty$
      $
      \mathcal{B}_n(\mathcal{C}_{ n}, \lambda) = \mathcal{B}_n^*(\mathcal{C}_{ n}, \lambda)(1 + \mathcal{O}(\varepsilon)),
      $
      where
      \begin{equation}\label{eqn:bound2}
      \small
      \begin{aligned}
      \mathcal{B}_n^*(\mathcal{C}_{ n}, \lambda) = \bar{\psi}\cdot \frac{1}{n^2} \sum_{k=1}^{K_n} n_k^2  + (\lambda \bar{\phi}_n^2) \cdot b_n^2(\mathcal{C}_n).
      \end{aligned}
      \end{equation}
      \end{thm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Objective B_n", "Definition of b_n", "Definition of psi bar"]
    readings: []
  - label: "Definition of B_n star"
    kind: "definition"
    source: "own"
    statement: |
      \begin{equation}\label{eqn:bound2}
      \small
      \begin{aligned}
      \mathcal{B}_n^*(\mathcal{C}_{ n}, \lambda) = \bar{\psi}\cdot \frac{1}{n^2} \sum_{k=1}^{K_n} n_k^2  + (\lambda \bar{\phi}_n^2) \cdot b_n^2(\mathcal{C}_n).
      \end{aligned}
      \end{equation}
    inherits: []
    depends_on: ["Definition of b_n", "Definition of psi bar"]
    readings: []
  - label: "Theorem 3.4"
    kind: "result"
    source: "own"
    statement: |
      Before discussing the optimal choice of the cluster, we explore a simpler question, that is central in many randomized trials with spillovers. Suppose we are given a clustering $\mathcal{C}_n$, but we have the option to run a Bernoulli design where treatments are assigned independently between individuals. When should we prefer the (more complex) cluster design over a Bernoulli design? Denote a Bernoulli design as $\mathcal{C}_{\mathrm{B},n} = \{c_k = \{k\}, k \in \{1, \cdots, n\}\}$.
      \begin{thm}[Rule of thumb] \label{thm:thumb} Suppose that Assumptions \ref{ass:first_order},  \ref{ass:exposure_restriction}, \ref{ass:clusters} hold.  Let $\underline{\gamma} = \frac{1}{K_n} \sum_{k=1}^{K_n} \gamma_k^2$, where $\gamma_k = n_k K_n/n$. Suppose that each individual has at least one connection. Then
      $
      \frac{\mathcal{B}_n^{*}(\mathcal{C}_{\mathrm{B},n}, \lambda)}{\mathcal{B}_n^{*}(\mathcal{C}_{ n}, \lambda)} \ge 1 \quad  \text{ if }   \quad  (\lambda \bar{\phi}_n^2/\bar{\psi})^{-1} \le \frac{K_n(1 -
      b_n(\mathcal{C}_n)^2) }{\underline{\gamma} }.
      $
      \end{thm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 4"]
    depends_on: ["Definition of B_n star", "Definition of b_n"]
    readings:
      - choice: "meaning of at least one connection"
        reading: "every N_i is nonempty"
        evidence: "the padded |N_i| is at least 1 for every unit, so the hypothesis must be about the set"
  - label: "Objective R_n and xi_n"
    kind: "definition"
    source: "own"
    statement: |
      Since multiplying the objective by the positive constant \(\bar\psi\) does not affect the minimizer, the optimization problem is equivalent to minimizing
      \begin{equation} \label{eqn:optimization_v10}
      R_n(\mathcal C_n;\xi_n)
      =
      \frac{\xi_n }{n^2}\sum_{k=1}^{K_n}n_k^2
      +
      b_n(\mathcal C_n)^2 .
      \end{equation}
      where $\xi_n = (\lambda \bar{\phi}_n^2/\bar{\psi})^{-1}$.
    inherits: []
    depends_on: ["Definition of B_n star"]
    readings: []
  - label: "Theorem 4.1"
    kind: "result"
    source: "own"
    statement: |
      Let $\mathbf{V} =  \diag(|\mathcal{N}_{1}(1)|, \ldots, |\mathcal{N}_{n}(1)|)$. Define
      \begin{equation}\label{eq:laplacian}
      \small
      \begin{aligned}
      \mathbf{L} = \mathbf{V}^{-1}\mathbf{A}.
      \end{aligned}
      \end{equation}
      Given a set of $K$ clusters (i.e., fixing the number of clusters), for any cluster mapping $c: \{1, \cdots, n\} \mapsto \{1, \cdots, K\}$, let $\mathbf{M}_c(K)\in \R^{n\times K}$ with
      $$
      \small
      \begin{aligned}
      \mathbf{M}_{c, ik}(K) = 1\{c(i)=k\}, \quad i\in \{1, \cdots, n\}, \quad  k\in \{1, \cdots, K\},
      \end{aligned}
      $$
      where $\mathbf{M}_c(K)$'s dimension depends on $K$. Here, $\mathbf{M}_{c, ik}(K) = 1$ if unit $i$ is in cluster $k$.
      \begin{thm}[Trace-optimization program]
      \label{thm:opt1}
      Fix \(K\ge 2\), and let \(\mathfrak C_K\) denote the set of clusterings with \(K\) nonempty clusters with each cluster $k$ having size $n_k \le \bar{\gamma} n/K$ for given $\bar{\gamma}$ in Assumption \ref{ass:clusters}.
      A clustering \(c^\star\in\mathfrak C_K\) minimizes
      \(\mathcal B_n^*(\mathcal C_n,\lambda)\) if and only if
      \[
      \begin{aligned}
      \min_{c \in \mathfrak C_K,z,t}\quad
      &  \frac{\xi_n }{n^2} \mathrm{Trace}\left( \mathbf{1} \mathbf{1}_n^\top \mathbf{M}_c(K) \mathbf{M}_c(K)^\top \right)+ t, \\
      \text{s.t.}\quad
      & z= \frac{1}{n} \mathrm{Trace}\left(\mathbf{L}^\top (\mathbf{1}_n \mathbf{1}_n^\top - \mathbf{M}_c(K) \mathbf{M}_c(K)^\top \right) , \qquad
      \begin{pmatrix}
      t & z\\
      z & 1
      \end{pmatrix}
      \succeq 0 .
      \end{aligned}
      \]
      \end{thm}
    inherits: []
    depends_on: ["Assumption 4", "Definition of B_n star", "Objective R_n and xi_n", "Definition of b_n"]
    readings:
      - choice: "the matrix V"
        reading: "diag(|N_1|, ..., |N_n|) with the padded degrees of line 336"
        evidence: "line 753 writes |N_i(1)|, a notation defined nowhere; the proof (from line 1896) recovers b_n"
  - label: "SDP relaxation"
    kind: "definition"
    source: "own"
    statement: |
      Let $\mathbf{X}_c(K) = \mathbf{M}_c(K) \mathbf{M}_c(K)^\top$.
      Every exact
      \(K\)-cluster matrix \(\mathbf X_c(K)=\mathbf M_c(K)\mathbf M_c(K)^\top\)
      satisfies
      $
      \mathbf X_c(K)\succeq0,
      X_{c,ii}(K)=1,
      0\le X_{c,ij}(K)\le1.
      $
      In addition,
      $
      \frac{n^2}{K}
      \le
      \operatorname{tr}\left(
      \one_n\one_n^\top\mathbf X_c(K)
      \right)
      =
      \sum_{k=1}^K n_k^2
      \le
      \bar{\gamma} \frac{n^2}{K}.
      $
      The lower bound follows from Cauchy--Schwarz. The upper bound avoids unbalanced clusters (Assumption \ref{ass:clusters}).  This motivates the following SDP relaxation:
      \begin{equation}
      \label{eq:SDP}
      \small
      \begin{aligned}
      \underline R_{n,K}^{\mathrm{sdp}}(\xi_n)
      =
      \min_{\mathbf X,z,t}\quad
      &
      \frac{\xi_n }{n^2}
      \operatorname{tr}\left(
      \one_n\one_n^\top \mathbf X
      \right)
      +
      t
      \\
      \text{s.t.}\quad
      &
      \mathbf X\succeq0,
      \qquad
      \mathbf{X}_{ii}=1,\quad i=1,\ldots,n,
      \\
      &
      z=
      \frac1n
      \operatorname{tr}\left(
      \mathbf L^\top
      \left[
      \one_n\one_n^\top-\mathbf X
      \right]
      \right), \qquad \begin{pmatrix}
      t & z\\
      z & 1
      \end{pmatrix}
      \succeq0
      \\
      & \mathrm{Optional: } \quad   \frac{n^2}{K}
      \le
      \operatorname{tr}\left(
      \one_n\one_n^\top \mathbf X
      \right)
      \le
      \bar{\gamma} \frac{n^2}{K}, \quad 0\le \mathbf{X}_{ij}\le1,
      \quad i,j=1,\ldots,n,.
      \end{aligned}
      \end{equation}
    inherits: []
    depends_on: ["Theorem 4.1", "Objective R_n and xi_n"]
    readings:
      - choice: "whether the optional constraints are part of the program"
        reading: "they are imposed only when the K-constraint flag of Algorithm 1 is true"
        evidence: "the display marks them Optional, and Algorithm 1 branches on the flag"
  - label: "Algorithm 1"
    kind: "definition"
    source: "own"
    statement: |
      \begin{algorithm}[!ht]
      \caption{Causal Clustering}
      \label{alg:1}
      \begin{algorithmic}[1]
      \Require Adjacency matrix \(\mathbf A\), smallest and largest number of clusters
      \(\underline K,\bar K\), parameter $\bar{\gamma}$ (default is $\bar{\gamma} = 10$), and calibration \(\xi_n=(\lambda\bar\phi_n^2/\bar\psi)^{-1}\). Boolean ``$K$-constraint''.
      \item \textit{If $K$-constraint is false:} Solve the SDP relaxation in Equation \eqref{eq:SDP} without the optional constraints and let
      \(\widehat{\mathbf X}\) denote the solution.
      \For{\(K\in\{\underline K,\ldots,\bar K\}\)}
      \begin{algsubstates}
      \State \textit{If $K$-constraint is true:} Solve the SDP relaxation in Equation \eqref{eq:SDP} with the optional constraints, and let
      \(\widehat{\mathbf X}\) denote the solution.
      \State Retrieve a feasible clustering with \(K\) clusters by applying
      \(K\)-means to the first \(K\) eigenvectors of \(\widehat{\mathbf X}\).
      Call the resulting clustering \(\widehat{\mathcal C}_{n,K}\).
      \State Compute the objective in Equation \eqref{eqn:optimization_v10},
      $
      R_n(\widehat{\mathcal C}_{n,K};\xi_n)
      =
      \frac{\xi_n}{n^2}\sum_{k=1}^{K}\widehat n_k^2
      +
      b_n(\widehat{\mathcal C}_{n,K})^2 .
      $
      \end{algsubstates}
      \EndFor
      \State Denote the chosen clustering and the approximation error from discretization as
      \[
      \mathcal C_n^\star
      \in
      \arg\min_{\widehat{\mathcal C}_{n,K}:K\in\{\underline K,\ldots,\bar K\}}
      R_n(\widehat{\mathcal C}_{n,K};\xi_n), \qquad \Gamma_n := R_n(\mathcal{C}_n^\star;\xi_n)\Big/\min_{K\in\{\underline K,\ldots,\bar K\}}
      \underline R_{n,K}^{\mathrm{sdp}}(\xi_n).
      \]
      \Return \(\mathcal C_n^\star\), and  $\Gamma_n$
      \end{algorithmic}
      \end{algorithm}
    inherits: []
    depends_on: ["SDP relaxation", "Objective R_n and xi_n"]
    readings: []
  - label: "Approximation certificate"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm}[Observable approximation bound]
      \label{thm:observable_approximation_error}
      Let \(\Gamma_n\) be the observed approximation error from discretization of the SDP solution reported by Algorithm \ref{alg:1} and \(\mathcal C_n^\star\) be the corresponding clustering returned by Algorithm
      \ref{alg:1}. Let $\xi_n = (\lambda \bar{\phi}_n^2/\bar{\psi})^{-1}$. Let \(\bar{\mathfrak C}\) denote the set of clusterings with \(K \in \{\underline{K}, \cdots, \bar{K}\}\) nonempty clusters with each cluster $k$ having size $n_k \le \bar{\gamma} n/K$ for given $\bar{\gamma}$ in Assumption \ref{ass:clusters}.   Then
      \[
      \frac{
      \mathcal B_n^*(\mathcal C_n^\star,\lambda)
      }{
      \min_{\mathcal C_n \in \bar{\mathfrak C}}
      \mathcal B_n^*(\mathcal C_n,\lambda)
      }
      \le
      \Gamma_n.
      \]
      \end{thm}
    inherits: ["Assumption 4"]
    depends_on: ["Algorithm 1", "SDP relaxation", "Definition of B_n star"]
    readings:
      - choice: "which printed result the Lean tag Approximation certificate stands for"
        reading: "Theorem 4.2 (Observable approximation bound) of the paper"
        evidence: "it is the only theorem about Gamma_n"
  - label: "Bias-aware interval"
    kind: "definition"
    source: "own"
    statement: |
      \begin{equation}\label{eq:exante_CBA_CI}
      \small
      \begin{aligned}
      \mathcal{I}_{\ea}(b, \sigma) = [\hat{\tau} \pm \chi(b, \sigma)],
      \end{aligned}
      \end{equation}
      where
      \begin{equation}
      \small
      \begin{aligned}
      \label{eq:chi}
      \chi(b, \sigma) = (1-\alpha)\text{-th quantile of }|b + \sigma Z|\text{ where }Z \sim N(0, 1).
      \end{aligned}
      \end{equation}
      In addition, define
      $$
      \small
      \begin{aligned}
      \beta_n(\mu) = \tau_{n,\mu} - \mathbb{E}_\mu[\hat{\tau}_n(\mathcal{C}_n)], \quad \nu_n(\mu) = \sqrt{\mathbb{E}_\mu\left[\Big(\mathbb{E}_\mu[\hat{\tau}_n(\mathcal{C}_n)] - \hat{\tau}_n(\mathcal{C}_n)\Big)^2\right]}, \quad \sigma_{*,n}^2 =  \frac{\bar{\psi}}{n^2} \sum_{k=1}^{K_n} n_k^2.
      \end{aligned}
      $$
    inherits: []
    depends_on: ["Setup: clustering and estimator", "Definition of psi bar"]
    readings:
      - choice: "the symbol b_*,n of line 1020"
        reading: "phi_n b_n(C_n), the worst-case bias of Lemma 3.1"
        evidence: "line 1020 and the display of Theorem 5.2"
  - label: "Theorem 5.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm} \label{thm:inference1} Suppose that Assumptions \ref{ass:first_order}, \ref{ass:exposure_restriction}, \ref{ass:clusters} hold. Let $\mathcal{N}_{n, \max} = o(K_n^{1/8})$.
      For any $\mu$ and sequences $\bar{b}_n, \bar{\sigma}_n$ such that $|\beta_n(\mu)| \le \bar{b}_n$, $\nu_n(\mu) \le \bar{\sigma}_n$, with $\bar{\sigma}_n^2 \ge \frac{\eta + o(1)}{K_n}$ for some $\eta > 0$, it follows that
      $
      \liminf_{n \rightarrow \infty} \mathbb{P}(\tau_{n, \mu} \in \mathcal{I}_{\ea}(\bar{b}_n, \bar{\sigma}_n)) \ge 1 - \alpha.
      $
      \end{thm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 4"]
    depends_on: ["Bias-aware interval"]
    readings:
      - choice: "range of alpha, which is not stated"
        reading: "alpha in (0, 1/2] as the proof requires through Lemma B.4"
        evidence: "Lemma B.4 (line 2204) assumes alpha <= 0.5; the statement itself is silent, see finding 6"
  - label: "Theorem 5.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm} \label{thm:worst_case_inference} Suppose that Assumptions \ref{ass:first_order}, \ref{ass:exposure_restriction}, \ref{defn:local}, \ref{ass:clusters} hold. Then
      $$
      \small
      \begin{aligned}
      \lim_{n\rightarrow \infty} \frac{\sup_{\mu \in \mathcal{M}} |\mathcal{I}_{\ea}(\beta_n(\mu), \nu_n(\mu))|}{|\mathcal{I}_{\ea}^*|(1 + \mathcal{O}(\varepsilon))} = 1, \quad
      |\mathcal{I}_{\ea}^*| = 2\left|\chi\Big(\bar{\phi}_n b(\mathcal{C}_n), \sigma_{*,n}\Big)\right|
      \end{aligned}
      $$
      \end{thm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Bias-aware interval", "Definition of b_n", "Definition of psi bar"]
    readings:
      - choice: "what the lim of a ratio containing O(epsilon) means"
        reading: "the ratio of the worst length to |I*| tends to 1 up to a factor 1 + O(epsilon)"
        evidence: "the proof (lines 2269 to 2280) bounds the length above and below"
  - label: "Regret criterion"
    kind: "definition"
    source: "own"
    statement: |
      Specifically, for any feasible clustering $\mathcal C_n$, define its relative
      loss at a given value of $\xi_n = (\lambda \bar{\phi}_n^2/\bar{\psi})^{-1}$ by the regret in terms of MSE-ratio for a given range of values $\xi \in [\underline{\xi}, \bar{\xi}]$
      $$
      \small
      \begin{aligned}
      \mathcal{A}_{\xi_n}(\mathcal{C}_n) := \frac{
      \frac{\xi_n}{n^2}\sum_{k=1}^{K_n}n_k^2
      +
      b_n(\mathcal C_n)^2
      }{
      \inf_{\widetilde{\mathcal C}_n}
      \left\{
      \frac{\xi_n}{n^2}\sum_{k=1}^{| \widetilde{\mathcal C}_n| }\widetilde n_k^2
      +
      b_n(\widetilde{\mathcal C}_n)^2
      \right\}
      },\qquad \bar{\mathcal{A}}(\mathcal{C}_n) = \sup_{\xi_n \in [\underline{\xi}, \bar{\xi}]} \mathcal{A}_{\xi_n}(\mathcal{C}_n)
      \end{aligned}
      $$
      where the infimum is over the same feasible class, and $\widetilde n_k$ denotes
      the size of cluster $k$ under $\widetilde{\mathcal C}_n$. Let
      $$
      \small
      \begin{aligned}
      R_n^*(\xi)
      =
      \inf_{\widetilde{\mathcal C}_n}
      R_n(\mathcal C_n;\xi).
      \end{aligned}
      $$
    inherits: []
    depends_on: ["Objective R_n and xi_n"]
    readings:
      - choice: "the argument of R_n in the definition of R_n star"
        reading: "R_n(tilde C_n; xi), the infimum over tilde C_n"
        evidence: "line 1112 prints R_n(C_n; xi), which would not depend on the infimum variable"
      - choice: "xi in this subsection"
        reading: "xi_n = (lambda phi_n^2 / psi)^{-1}"
        evidence: "lines 1085 to 1086 and line 739; line 1082 prints the reciprocal"
  - label: "Theorem 5.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm} \label{thm:adaptation_regret} Let $\mathcal{C}_n^\star \in \mathrm{arg} \min_{\mathcal{C}_n} \bar{\mathcal{A}}(\mathcal{C}_n)$ and $\infty\ge \bar{\xi} >\underline{\xi} > 0$. Then
      $$
      \small
      \begin{aligned}
      \mathcal C_n^\star
      \in
      \arg\min_{\mathcal C_n}
      \max\left\{
      \frac{R_n(\mathcal{C}_n, \bar{\xi})}{R_n^*(\bar{\xi})},
      \frac{R_n(\mathcal{C}_n, \underline{\xi})}{R_n^*(\underline{\xi})}
      \right\}.
      \end{aligned}
      $$
      \end{thm}
    inherits: []
    depends_on: ["Regret criterion", "Objective R_n and xi_n"]
    readings:
      - choice: "the value at xi bar = infinity"
        reading: "the limit of the ratio as xi grows"
        evidence: "line 1133 allows xi bar = infinity without defining the ratio there"
  - label: "Assumption 5"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{ass}[Weaker version of Assumption \ref{ass:first_order}] \label{ass:first_order_random} For $i \in \{1, \cdots,n\}$,
      $
      \E[Y_i(\mathbf{d})] = \mu_i(\mathbf{d}_i, \mathbf{d}_{\mathcal{N}_i}), \quad \forall \mathbf{d}\in \{0, 1\}^n.
      $
      for some functions $\mu_i(1, \cdot) \in \mathcal{M}_{1,i}, \mu_i(0, \cdot) \in
      \mathcal{M}_{0, i}$ for some set of functions $\mathcal{M}_{1, i}, \mathcal{M}_{0, i}$.
      \end{ass}
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 6"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{ass}[Second moment of potential outcomes] \label{ass:second_moment} For some non-decreasing and Lipschitz
      function $g: \R\rightarrow \R^{+}$, for any $i\in \{1, \ldots, n\}$ and $\mathbf{d}\in \{0, 1\}^n$,
      $\E[Y_i(\mathbf{d})^2] = g(\E[Y_i(\mathbf{d})])$.
      \end{ass}
    inherits: []
    depends_on: ["Assumption 5"]
    readings: []
  - label: "Assumption 7"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{ass}[Weak correlation among potential outcomes] \label{ass:weak_correlation} Let $\mathbf{C}(\mathbf{d})$ denote the correlation matrix of $(Y_1(\mathbf{d}), \ldots, Y_n(\mathbf{d}))$. Then, by letting $||\cdot||_{\mathrm{op}}$ the operator norm,
      $\sup_{\mathbf{d}\in \{0, 1\}^n}\|\mathbf{C}(\mathbf{d}) - \mathbf{I}\|_{\mathrm{op}} = o(1).$
      \end{ass}
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem B.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm}\label{thm:random}
      Let Assumptions \ref{ass:exposure_restriction}, \ref{defn:local}, \ref{ass:clusters}, \ref{ass:first_order_random}, \ref{ass:second_moment}, \ref{ass:weak_correlation} hold, with $\mu_i(\cdot)$ as defined in Assumption \ref{ass:first_order_random} and $\varepsilon = 0$ in Assumption \ref{defn:local}. Further assume $|\psi_R|\ge |\psi_L|$. Then the worst-case bias is
      $$
      \small
      \begin{aligned}
      \sup_{\mu \in \mathcal{M} } \Big|\tau_{n, \mu} - \mathbb{E}_\mu[\hat{\tau}_n(\mathcal{C}_{ n})]\Big| = \bar{\phi}_n b_n(\mathcal{C}_n),
      \end{aligned}
      $$
      the worst-case variance is
      $$
      \small
      \begin{aligned}
      &  \sup_{\mu \in \mathcal{M}} \mathbb{E}_\mu\Big[\Big(\hat{\tau}_n(\mathcal{C}_{ n}) - \mathbb{E}[\hat{\tau}_n(\mathcal{C}_{ n})]\Big)^2\Big]  = \left(\frac{\bar{\psi}}{n^2} \sum_{k=1}^{K_n} n_k^2 + \frac{4g(\psi_R) - \bar{\psi}}{n}\right)(1 + o(1)),
      \end{aligned}
      $$
      and the worst-case MSE is
      $$
      \small
      \begin{aligned}
      \sup_{\mu\in \mathcal{M}} \E_{\mu}[(\hat{\tau}_n(\mathcal{C}_{ n}) - \tau_{n, \mu})^2] = \left(\mathcal{B}_n^*(\mathcal{C}_{ n}, 1) + \frac{4g(\psi_R) - \bar{\psi}}{n}\right)(1 + o(1)).
      \end{aligned}
      $$
      \end{thm}
    inherits: ["Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6", "Assumption 7"]
    depends_on: ["Lemma 3.1", "Definition of B_n star", "Definition of psi bar"]
    readings:
      - choice: "which printed result the Lean tag Theorem B.1 stands for"
        reading: "Theorem C.1 of the paper (label thm:random)"
        evidence: "it is the random-outcomes theorem of the appendix"
      - choice: "what the expectations are over"
        reading: "the random potential outcomes and the treatment assignments"
        evidence: "lines 2317 and 2330 and the proof by the law of total variance"
  - label: "Theorem B.1 examples of g"
    kind: "result"
    source: "own"
    statement: |
      Assumption \ref{ass:second_moment} holds for a variety of outcome distributions, including the Bernoulli distribution ($g(\mu) = \mu$), Poisson distribution ($g(\mu) = \mu + \mu^2$), Exponential distribution ($g(\mu) = 2\mu^2$), $\chi^2$ distribution ($g(\mu) = 2\mu + \mu^2$), and Gaussian distribution ($g(\mu) = \mu^2 + \sigma^2$). Assumption \ref{ass:weak_correlation} holds when $\{Y_i(\mathbf{d}): \mathbf{d}\in \{0, 1\}^n\}$ are independent or weak dependent across $i$ and we consider a local asymptotic framework in Assumption \ref{defn:local} with $\varepsilon = o(1)$ (i.e., effects are local to zero but possibly non-negligible for inference). In particular, under the endogenous peer effects model \citep{manski1993identification, bramoulle2009identification}, this assumption is satisfied when the peer effect is small; see Appendix \ref{example:endogenous}.
    inherits: []
    depends_on: ["Assumption 6", "Assumption 7"]
    readings: []
  - label: "Assumption 8"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{ass} \label{ass:exposure_restriction_heterogeneous} The potential outcomes $\mu = (\mu_1, \cdots, \mu_n) \in \mathcal{M}  = \otimes_{i=1}^n \mathcal{M}_i$ where $\mathcal{M}_i$ is the set such that $\mu_i(1, \cdot) \in \mathcal{M}_{1, i}, \mu_i(0, \cdot) \in \mathcal{M}_{0, i}$. For all $i \in \{1, \cdots, n\}$, $d \in \{0,1\}$, the function classes $\mathcal{M}_{d,i}$ is the class of functions that include all functions $\mu_i(d,\cdot)$ satisfying the following two conditions
      \begin{itemize}
      \item[(i)] $\mu_i(d, \cdot)\in [\psi_{Li}, \psi_{Ri}]$ for some $-\infty < \psi_{Li} < \psi_{Ri} < \infty$;
      \item[(ii)] for all $\mathbf{d} \in \{0,1\}^{|\mathcal{N}_i|}$, for some (unknown) $\alpha_i \in [\underline{\alpha},1], \underline{\alpha} > 0$, with $\max_i \alpha_i = 1$,
      \begin{equation} \label{eqn:interference}
      \small
      \begin{aligned}
      \Big|\mu_i(0, \mathbf{d}) - \mu_i(0, \mathbf{0})\Big| & \le \bar{\phi}_n \frac{\alpha_i}{|\mathcal{N}_i|} \sum_{k \in \mathcal{N}_i} \mathbf{d}_k, \qquad
      \Big|\mu_i(1, \mathbf{d}) - \mu_i(1, \mathbf{1})\Big| & \le  \bar{\phi}_n \frac{\alpha_i}{|\mathcal{N}_i|} \sum_{k \in \mathcal{N}_i} \Big(1 - \mathbf{d}_k\Big),
      \end{aligned}
      \end{equation}
      for some $\bar{\phi}_n \le \min_{i}\{\psi_{Ri} - \psi_{Li}\}$.
      \end{itemize}
      \end{ass}
    inherits: []
    depends_on: ["Assumption 1"]
    readings: []
  - label: "Theorem worst_case_heterogeneous"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm}\label{thm:worst_case_heterogeneous}
      Let Assumptions \ref{ass:first_order}, \ref{defn:local}, \ref{ass:clusters}, \ref{ass:exposure_restriction_heterogeneous} hold. Further assume that $|\psi_{Ri}|\ge |\psi_{Li}|$ for all $i\in \{1, \ldots, n\}$, or $|\psi_{Li}|\ge |\psi_{Ri}|$ for all $i\in \{1, \ldots, n\}$. Let $\bar{\psi}_i = 2 \max\{|\psi_{Ri}|, |\psi_{Li}|\} $ and assume that $\underline{\psi}\le (1/n)\sum_{i=1}^{n}\bar{\psi}_i\le \bar{\psi}$.
      for some constants $0 < \underline{\psi} < \bar{\psi} < \infty$ that does not vary with $n$.
      Then the worst-case bias is
      $$
      \small
      \begin{aligned}
      \sup_{\mu \in \mathcal{M} } \Big|\tau_{n, \mu} - \mathbb{E}_\mu[\hat{\tau}_n(\mathcal{C}_{ n})]\Big| = \bar{\phi}_n b_{n, \alpha}(\mathcal{C}_n),
      \qquad b_{n, \alpha}(\mathcal{C}_n) = \frac{1}{n} \sum_{i=1}^n \frac{\alpha_i}{|\mathcal{N}_i|} \Big| \mathcal{N}_i \bigcap \Big\{j: c(j) \neq c(i) \Big\}\Big|.
      \end{aligned}
      $$
      The worst-case variance is
      $$
      \small
      \begin{aligned}
      &  \sup_{\mu \in \mathcal{M}} \mathbb{E}_\mu\Big[\Big(\hat{\tau}_n(\mathcal{C}_{ n}) - \mathbb{E}[\hat{\tau}_n(\mathcal{C}_{ n})]\Big)^2\Big]  = \left\{\sum_{k=1}^{K_n}\frac{n_k^2}{n^2} \lb\frac{1}{n_k}\sum_{i\in c_k}\bar{\psi}_i\rb^2\right\}(1 + \mathcal{O}(\varepsilon)),
      \end{aligned}
      $$
      and the worst-case MSE is
      $$
      \small
      \begin{aligned}
      \sup_{\mu\in \mathcal{M}} \E_{\mu}[(\hat{\tau}_n(\mathcal{C}_{ n}) - \tau_{n, \mu})^2] = \left\{\bar{\phi}_n^2 b_{n, \alpha}(\mathcal{C}_n)^2 + \sum_{k=1}^{K_n}\frac{n_k^2}{n^2} \lb\frac{1}{n_k}\sum_{i\in c_k}\bar{\psi}_i\rb^2\right\}(1 + \mathcal{O}(\varepsilon)).
      \end{aligned}
      $$
      \end{thm}
    inherits: ["Assumption 1", "Assumption 3", "Assumption 4", "Assumption 8"]
    depends_on: ["Assumption 8", "Setup: clustering and estimator"]
    readings:
      - choice: "which printed result the Lean tag stands for"
        reading: "Theorem C.2 of the paper"
        evidence: "it is labelled thm:worst_case_heterogeneous"
      - choice: "scale of psi bar_i"
        reading: "2 max{|psi_Ri|, |psi_Li|}, on the outcome scale, so its cluster average is squared in the variance"
        evidence: "the display of the theorem; the main text psi bar is the square of this quantity"
  - label: "Lemma B.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}\label{thm:CBA_CLT}
      Let $X_1, \ldots, X_n$ be a set of random variables whose dependency graph has degree $m_i$ for variable $X_i$, with the dependency graph as denoted in Theorem 3.5 in \cite{ross2011fundamentals}.
      Let $m_{\max} = \max_{i}m_i + 1$. Assume that
      $\max_{i}|X_i|\le B,$
      for some constant $B$ that does not depend on $n$, and
      $\left|\frac{1}{n} \sum_{i=1}^{n}\E[X_i]\right|\le b_n, \quad \Var\lb \frac{1}{n} \sum_{i=1}^{n}X_i\rb \le \sigma_n^2,$
      for some deterministic sequences $b_n, \sigma_n$ that depend on $n$. Further assume that, as $n\rightarrow \infty$,
      \begin{equation}
      \label{eq:rate_mmax}
      \frac{1}{\sigma_n^3} \frac{m_{\max}^2}{n^2} + \frac{1}{\sigma_n^2} \frac{m_{\max}^{3/2}}{n^{3/2}} = o(1).
      \end{equation}
      Then
      $\liminf_{n\rightarrow \infty}\P\lb \left|\frac{1}{n} \sum_{i=1}^{n}X_i\right|\le \chi(b_n, \sigma_n)\rb\ge 1- \alpha.$
      \end{lem}
    inherits: []
    depends_on: ["Bias-aware interval"]
    readings: []
  - label: "Lemma B.4"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}\label{lem:upper_lower_bound}
      Assume $\alpha \le 0.5$. Let $z_{\beta}$ denote the $\beta$-th quantile of $N(0, 1)$. Then
      $\chi(b, \nu) \in [b + q_{1-\alpha}\nu, b + q_{1-\alpha/2}\nu].$
      \end{lem}
    inherits: []
    depends_on: ["Bias-aware interval"]
    readings:
      - choice: "the range of b and nu"
        reading: "b > 0 and nu > 0"
        evidence: "line 2200 assumes b > 0 throughout the section, and chi is defined through a division by nu"
  - label: "Lemma B.5"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}\label{lem:monotonicity}
      $\chi(b, \nu)$ is increasing in $b$ and $\nu$.
      \end{lem}
    inherits: []
    depends_on: ["Bias-aware interval"]
    readings:
      - choice: "the range of alpha"
        reading: "alpha in (0, 1); the lemma states none"
        evidence: "Lemma B.4 states alpha at most 0.5 and this lemma does not, although its proof takes chi >= b from it"
  - label: "Lemma B.6"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}\label{lem:lipschitz}
      $\chi(b, \nu)$ is Lipschitz in $b$ and $\nu$. The Lipschitz constant is bounded by $L_\alpha$ for some constant $L_\alpha$ that only depends on $\alpha$.
      \end{lem}
    inherits: []
    depends_on: ["Lemma B.4", "Lemma B.5"]
    readings: []
  - label: "Theorem C.3"
    kind: "result"
    source: "own"
    statement: |
      To illustrate how our framework generalizes to alternative estimators, in this section we study properties of
      \begin{equation} \label{eqn:estimator2}
      \small
      \begin{aligned}
      \hat{\tau}_n^{w}(\mathcal{C}_{ n}) = \frac{2}{\sum_{i=1}^n w_i} \sum_{i=1}^n w_i \Big[D_i Y_i - (1 - D_i) Y_i \Big], \,\, w_i\ge 0
      \begin{thm}\label{thm:weighted_estimator}
      Let Assumptions \ref{ass:first_order}, \ref{ass:exposure_restriction}, \ref{defn:local}, \ref{ass:clusters} hold. Consider an estimator $\hat{\tau}_n^{w}$,
      as in Equation \eqref{eqn:estimator2}.  Then as $n \rightarrow \infty$,
      $$
      \small
      \begin{aligned}
      \sup_{\mu \in \mathcal{M} } \Big|\tau_{n, \mu} - \mathbb{E}_\mu[\hat{\tau}_n^{w}(\mathcal{C}_{ n})]\Big| = \left(\bar{\phi}_n b_n^{w}(\mathcal{C}_n) +(\psi_R - \psi_L)\sum_{i=1}^{n}\Big| \frac{w_i}{\|w\|_1} - \frac{1}{n}\Big|\right)\cdot (1 + \mathcal{O}(\varepsilon))
      \end{aligned}
      $$
      where
      $$
      \small
      \begin{aligned}
      b_n^{w}(\mathcal{C}_{ n}) = \sum_{i=1}^n \frac{w_i }{||w||_1}\frac{1}{|\mathcal{N}_i|} \Big| \mathcal{N}_i \bigcap \Big\{j: c(i) \neq c(j)\Big\}\Big|.
      \end{aligned}
      $$
      If, further, $w_i\le \bar{w}$ and $\|w\|_1\ge \underline{w}n$ for some constants $0 < \underline{w} < \bar{w} < \infty$ that do not vary with $n$. Then, as $K_n \rightarrow \infty$,
      \[\sup_{\mu \in \mathcal{M}} \mathbb{E}_\mu\Big[\Big(\hat{\tau}_n^{w}(\mathcal{C}_{ n}) - \mathbb{E}_\mu[\hat{\tau}_n^{w}(\mathcal{C}_{ n})]\Big)^2\Big] = \frac{1}{\|w\|_1^2}\sum_{k=1}^{K_n}\left(\sum_{i: c(i)  = k}w_i\right)^2\cdot \bar{\psi} (1 + \mathcal{O}(\varepsilon)).\]
      \end{thm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Definition of psi bar"]
    readings: []
  - label: "Theorem C.4"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm}\label{thm:worst_case_mse_trimming}
      Under the conditions in Theorem \ref{thm:weighted_estimator}, with $w_i\le \bar{w}$ and $\|w\|_1\ge \underline{w}n$ for some constants $0 < \underline{w} < \bar{w} < \infty$ that do not vary with $n$,
      \[1/4 \le \liminf_{K_n\rightarrow \infty}\frac{\sup_{\mu\in \mathcal{M}}\E_{\mu}[(\hat{\tau}_n^{w}(\mathcal{C}_{ n}) - \tau_{n, \mu})^2]}{\mathcal{B}_n^*(\mathcal{C}_n, w, 1)(1 + \mathcal{O}(\varepsilon))}\le \limsup_{K_n\rightarrow \infty}\frac{\sup_{\mu\in \mathcal{M}}\E_{\mu}[(\hat{\tau}_n^{w}(\mathcal{C}_{ n}) - \tau_{n, \mu})^2]}{\mathcal{B}_n^*(\mathcal{C}_n, w, 1)(1 + \mathcal{O}(\varepsilon))}\le 1.\]
      \end{thm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Theorem C.3"]
    readings: []
  - label: "Assumption 9"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{ass}[Treatment assignments] \label{ass:arbitrary_treatments} Suppose that for all $i \in \{1,\cdots, n\}$,
      $$
      \small
      \begin{aligned}
      D_i  \sim \mathrm{Bern}(p_{c(i)}), \quad P(p_{c(i)} = q_0) = P(p_{c(i)} = q_1) = 1/2
      \end{aligned}
      $$
      where  for some $(q_0, q_1)$, $0 < q_0 < 0.5 < q_1 < 1, q_0 + q_1 = 1$, and $p_1, \cdots, p_{K_n}$ are independent.  In addition $D_i \perp D_j | p_{c(i)}, p_{c(j)}$
      \end{ass}
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem C.5"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm} \label{thm:saturation} Suppose that Assumptions \ref{ass:first_order}, \ref{ass:exposure_restriction}, \ref{defn:local}, \ref{ass:clusters} hold except that treatments are assigned as in Assumption \ref{ass:arbitrary_treatments}.  Then as $K_n \rightarrow \infty$, the worst-case bias is
      \begin{equation} \label{eqn:bound3}
      \small
      \begin{aligned}
      \sup_{\mu \in \mathcal{M}}\Big|\mathbb{E}[\hat{\tau}_n^q(\mathcal{C}_{ n})] - \tau_{n,\mu} \Big| = & \bar{\phi}_n \left\{b_n(\mathcal{C}_n) + 4q_1q_0 (1 - b_n(\mathcal{C}_n))\right\},
      \end{aligned}
      \end{equation}
      the worst-case variance is
      \begin{equation}\label{eq:saturated_variance}
      \small
      \begin{aligned}
      \sup_{\mu \in \mathcal{M}}\mathbb{E}\Big[\Big(\mathbb{E}[\hat{\tau}_n^q(\mathcal{C}_{ n})] - \hat{\tau}_n^q\Big)^2\Big] = & \Big((q_1 - q_0)^2\sum_{k=1}^{K_n} \frac{n_k^2}{n^2} + \frac{4 q_0 q_1}{n}\Big)  \bar{\psi} + \mathcal{O}(\varepsilon/K_n),
      \end{aligned}
      \end{equation}
      and the worst-case MSE is the sum of the right-hand side of \eqref{eqn:bound3} squared and \eqref{eq:saturated_variance}.
      \end{thm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Assumption 9", "Definition of b_n", "Definition of psi bar"]
    readings: []
  - label: "Lemma C.6"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}\label{lem:endogenous_peer_effects_weak_correlation}
      Assume that $\mathbf{A}$ is connected and $\nu_1, \ldots, \nu_n$ are independent with $\Var(\nu_i) = \sigma^2 < \infty$. Then Assumption \ref{ass:weak_correlation} holds if
      $\gamma_{n}\sqrt{\mathcal{N}_{n, \max}} = o(1).$
      \end{lem}
    inherits: []
    depends_on: ["Assumption 7"]
    readings: []
  - label: "HAC variance estimator"
    kind: "result"
    source: "own"
    statement: |
      Returning to Section \ref{sec:bias_aware_inferece}, in this section we discuss the estimation of the variance for ex-post inference.  We define the \emph{ex post bias-aware confidence interval} as
      $
      \mathcal{I}_{\ep} = [\hat{\tau} \pm \chi(\bar{b}_{*, n}, \hat{\sigma})],
      $ where $\hat{\sigma}(\mathcal{C}_n)$ is an estimate of $\Var(\hat{\tau})$ using the experimental data.
      Let
      $
      X_i = 2Y_i (2D_i - 1),
      $ and
      $$
      \small
      \begin{aligned}
      B_i = \{v: \text{either }c(v) = c(i) \text{ or } c(v) = c(v')\text{ for some }v'\in \mathcal{N}_i\}, \quad G_i = \{g: \mathcal{N}_g \cap B_i \neq \emptyset\}.
      \end{aligned}
      $$
      Lemma \ref{lem:2} below implies
      $
      X_j \indep X_i, \quad \forall j \not\in B_i \cup G_i.$
      It is easy to see that
      $j\in B_i \cup G_i \Longleftrightarrow i \in B_j \cup G_j.$
      Thus, Lemma \ref{lem:2} defines a undirected dependency graph among $(X_1, \ldots, X_n)$. Define
      $i\sim j \text{ iff }j\in B_i \cup G_i.$
      A particular choice is the network HAC estimator studied in \cite{gao2023causal}, which is guaranteed to be positive.
      $
      \hat{\sigma}^2(\mathcal{C}_n) = \frac{1}{n^2}\sum_{i}\sum_{j\in B_i\cup G_i} K_{ij}(X_i - \hat{\tau})(X_j - \hat{\tau}),
      $
      where $K = (K_{ij})_{i,j}$ is a matrix satisfying
      $
      K \succeq (I(i \sim j))_{i,j}$.
      For example, \cite{gao2023causal} suggests
      $K = Q \max\{\Lambda, 0\}Q^T$
      where $Q\Lambda Q^T$ is the eigendecomposition of $(I(i \sim j))_{i,j}$.\footnote{As with other work in the literature, \cite{gao2023causal} prove that
    inherits: []
    depends_on: ["Lemma B.1"]
    readings:
      - choice: "what 'guaranteed to be positive' is said of"
        reading: "the displayed estimator, whose inner sum runs over dependent pairs only"
        evidence: "the sentence introduces the display"
symbols:
  - name: "|N_i|"
    meaning: "max{1, sum_j A_ij} (line 336), not the cardinality of N_i when unit i is isolated"
  - name: "psi bar"
    meaning: "(2 max{|psi_R|, |psi_L|})^2 in the main text (line 607); in Theorem C.2 the same letter is an upper bound on the average of psi bar_i, which are on the outcome scale"
  - name: "xi_n"
    meaning: "(lambda phi_n^2 / psi bar)^{-1} (line 739); line 1082 prints the reciprocal"
  - name: "B_n and B_n star"
    meaning: "B_n is the supremum of variance plus lambda times squared bias (line 565); B_n star is its closed-form surrogate (line 643)"
  - name: "gamma bar and gamma underline"
    meaning: "gamma bar bounds gamma_k = n_k K_n / n (Assumption 4); gamma underline is the mean of gamma_k^2 (Theorem 3.4)"
  - name: "epsilon"
    meaning: "the bound on limsup phi_n min{n, N_max^2} (Assumption 3)"
```

## Results

| Result | Verdict | Checked by | Lean |
| --- | --- | --- | --- |
| Lemma 3.1, worst-case bias `φ̄ b_n` | Correct | hand; enumeration | `abs_bias_le`, `exists_abs_bias_eq`: proved |
| Lemmas B.1, B.2, covariance structure | Correct | hand | `indepFun_summand`, `cov_summand_eq_zero` (B.1), `abs_cov_summand_sub_le` (B.2): proved |
| Lemma 3.2, worst-case variance | Correct, small gaps | enumeration | `worstVar_bounds` (finite, explicit error), `worstVar_asymptotic` (paper form): proved; line 1792 refuted, `line1792_eq_false` |
| Theorem 3.3, worst-case MSE | Correct, small gaps | hand | `worstMSE_bounds`, `worstMSE_asymptotic`: proved |
| Theorem 3.4, rule of thumb; Table 1 | Correct (sufficient, not necessary) | hand (all 9 Table 1 rows reproduced) | `rule_of_thumb_iff`, `rule_of_thumb_paper`: proved |
| Theorem 4.1, trace reformulation | Correct, notation slip | numeric identities | `trace_program_argmin_iff`, with `trace_ones_member`, `trace_normAdj_cut`, `sdp_program_value`: proved |
| SDP relaxation (`eq:SDP`) | Correct | hand | `memberGram_feasible_optional`: proved, optional constraints included |
| Approximation certificate (Theorem 4.2) | Correct; exposition overstates it | hand | `sdp_certificate_min` (minimum over `K`), `sdp_certificate`, `sdp_certificate_worstMSE`, `memberGram_trace_bounds`: proved |
| Lemma B.4, bounds on `χ` | Correct | hand | `chi_mem_Icc`: proved |
| Lemma B.5, `χ` increasing | False in `ν` for `α > 1/2` | hand; Lean | `chi_strictMono_bias` (every `α`), `chi_strictMono_scale` (`α ≤ 1/2`), `chi_not_mono_scale` (failure for `α > 1/2`): proved |
| Theorem 5.1, bias-aware CI coverage | Correct for `α < 1/2`, false for `1/2 ≤ α < 1` | hand; computation | `kolmogorov_tauHat`, `miss_le_max`, `coverage_liminf`: proved for `α < 1/2` (finding A) |
| Theorem 5.2, worst-case CI length | Correct for `α ≤ 1/2`, false for `1/2 < α < 1`; one wrong proof step | hand; computation | `chi_smul`, `ciLength_bounds`, `ciLength_tauHat`, `ciLength_tauHat_asymptotic`, `additive_error_vacuous`: proved for `α ≤ 1/2` and every `ε` (findings B and C) |
| Theorem 5.3, regret endpoints | Correct | hand | `regretRatio_le_max`, `worstRegret_eq`, `regret_argmin_iff`, `sdpR_regret_argmin_iff` (finite `ξ̄`), `worstRegret_Ici_eq` (`ξ̄ = ∞`, no argmin-iff): proved |
| Theorem B.1 (the paper's C.1), random outcomes | Correct, gaps | hand; Monte Carlo 0.4085 vs 0.4089 | `bias_tauRand`, `randVar_bounds`, `randMSE_bounds`, `randMSE_asymptotic` (`ε = 0`) for laws with finite support; `randWorstBias_eq`, `abs_randWorst_div_sub_one_le`, `randWorst_tendsto` for every square-integrable law, as suprema (findings 10, 11) |
| Theorem `thm:worst_case_heterogeneous` (the paper's C.2) | Correct; the sign hypothesis is needed | hand; Lean | `abs_biasHalf_het_le`, `biasHalf_hetOutcome`, `hetVar_bounds`, `het_rel` (`κ = 40γ̄·locRate/ψ̲`), `het_asymptotic`: proved as stated (finding 9); `mixed_sign_counterexample` (finding 8) |
| Lemma B.6; Theorems C.3, C.4; Lemma C.6 | No error found | review (hand) | not formalized |
| Theorem C.5, saturation designs | Bias formula needs every unit to have a neighbor | review (hand); exact computation | not formalized (finding F) |

## Issues

**Errors and typos that affect correctness if taken literally**

  | Line | Issue | Fix |
  | ---- | ----- | --- |
  | 1023, 1042 | Theorems 5.1 and 5.2 state no range for `α`, and are false for `1/2 ≤ α < 1` and `1/2 < α < 1` (findings A and B). | Assume `α < 1/2` in Theorem 5.1 and `α ≤ 1/2` in Theorem 5.2. |
  | 2217 | Lemma B.5 omits `α ≤ 1/2`, which its proof uses through `χ ≥ b`. | Add it for the monotonicity in `ν`. |
  | 2269 | `\|I(β, ν)\| ≤ \|I*\|` is false: the variance can exceed `σ*²` by a factor `1 + O(ε)` (finding C). | Put `1 + O(ε)` on the right. |
  | 2269, 2274 | An additive `O(ε)` error is written where a multiplicative one is needed, and `σ* → 0`. | Positive homogeneity, `χ(cb, cν) = c·χ(b, ν)`. |
  | HAC display | The estimator is called "guaranteed to be positive", but it sums over dependent pairs only and can be negative (finding D). | Sum over all pairs. |
  | 655 | The worst-case bias under a prior on `A` is written `φ̄ E_A[b_n²]` (finding E). | The squared bias is `φ̄² E_A[b_n²]`. |
  | 2580 | Theorem C.5's bias counts units without neighbors in `1 − b_n` (finding F). | Assume every unit has a neighbor, or replace `1` by the share of units that have one. |
  | 1082 | `ξ = λφ̄²/ψ̄`, contradicting eq. 9 and line 1086. Theorem 5.3 survives because the ratio is scale-invariant, but the interval endpoints swap. | `ξ = (λφ̄²/ψ̄)⁻¹` |

**Fixable gaps**

  | Line | Issue |
  | ---- | ----- |
  | 1781, 1797 | Assumption 3 is a limsup, so the remainders are `O(ε + o(1))`, not `O(ε)`. This carries through to Theorem 3.3. |
  | 1792 | `=` should be `≥`: units with no neighbors have `μ(1)+μ(0) = ψ̄^{1/2}`, not `ψ̄^{1/2} − φ̄`. |
  | 1851 | Sharpness of Theorem 3.3 should cite the variance construction (1785–1802) and state that the *same* `μ` serves both bounds. |
  | 673 | Theorem 3.4 uses `A_ii = 0`, which is not stated there: with self-loops the Bernoulli design has `b_n < 1` (finding H). |
  | 731 | "Multiplying by ψ̄" should be "dividing by `λφ̄² > 0`"; the case `φ̄ = 0` (`ξ = ∞`) needs separate treatment. |
  | 2162 | A dependency graph needs independence from the whole set of non-neighbors, not just pairwise independence. It holds (disjoint cluster draws) but should be said. |
  | 5.1 statement | `K_n → ∞` is used but not listed. It is implied by the stated rate `N_max = o(K_n^{1/8})`, since `N_max ≥ 1` (finding 5 below), so this is a presentation gap only. |
  | 2340 vs 2331 | Gaussian outcomes are listed as satisfying "`g` non-decreasing", but `μ² + σ²` isn't non-decreasing for negative `μ`. The proof only needs `max_{[ψL,ψR]} g = g(ψR)`. |
  | Alg. 1 | K-means can return fewer than `K` nonempty clusters; the output is then not in the feasible class. |

**Minor typos:**

- line 753: `V = diag(|N_i(1)|)`, a notation used nowhere else, for `V = diag(|N_i|)` with
  `|N_i| = max{1, deg_i}` (line 336);
- line 1112: `R_n*(ξ)` is an infimum over `C̃_n` of `R_n(C_n; ξ)`, which should be `R_n(C̃_n; ξ)`;
- line 1596: "inequality" should be "equality";
- line 1591: a stray `\Big|`;
- line 1636: a stray parenthesis;
- line 614: "as `K_n → ∞`" is never used;
- line 2204: `z_β` vs `q`;
- line 1046: an ill-posed limit;
- lines 2733, 2769, 2778, 2802: term labels and brackets.

An earlier version of this note listed two more. Line 1940 does not need `A_ii = 0`: a diagonal term
carries `1{c(i) ≠ c(i)} = 0`, and `|N_i|` is used the same way on both sides. The signed `β` inside `χ`
(lines 1037 and 2269) is harmless, because `χ` is even in `b` (`chiCover_neg`).

## Findings without a Lean proof

Each finding names its evidence. The computations are in `tests/test_exact_viviano.py`
(`test_finding_*`).

### A. Theorem 5.1 is false for every `1/2 ≤ α < 1` (minor)

The theorem (line 1023) states no range for `α`. Its proof uses Lemma B.4, which assumes `α ≤ 0.5`, and
the Chebyshev branch divides by `q_{1−α}`, which is 0 at `α = 1/2`.

*For `1/2 < α < 1`.* Take `n/2` disjoint edges, singleton clusters (`K = n`, `N_max = 1`), range `[0, 1]`,
`φ̄ = 1` and `μ_i(d) = d_partner`. Then `τ = 1`, `E τ̂ = 0` and `Var τ̂ = 3/n`. Let `b̄ = 1` and `σ̄ = s`, a
constant, which is at least `sd(τ̂)` once `n ≥ 3/s²`. Since `τ̂ → 0` in probability, coverage tends to 0
when `χ(1, s) < 1`, that is, when `Φ(0) − Φ(−2/s) > 1 − α`. This holds for small `s`, because the left side
tends to `1/2`. At `α = 0.9`, `χ(1, 1) = 0.207`, `χ(1, 0.5) = 0.368` and `χ(1, 0.1) = 0.872`.

*At `α = 1/2`.* Take range `[−1, 1]`, `φ̄ = 1`, singleton clusters and `σ̄ = 1/√n`. Put `n − 2` units in
complete bipartite blocks `K_{N,N}` with `μ_i = h·(treated share of neighbors − 1/2)`, where
`h = √(c log n / n)`, `c > 1/4` and `N = n^{1/10}`. Give the last two units an edge and `μ(1, 1) = 1`, with
`μ = 0` otherwise. The bias is `−b̄` with `b̄ = h(n−2)/n + 1/n`. The block part of `τ̂` has mean 0 and
variance `2h²(n−2)/(n²N)`. The pair part is `4/n` with probability `1/4` and 0 otherwise. On the event
that it is 0, the error is `−b̄` plus the block part, and it exceeds `χ(b̄, σ̄)` in size as soon as the block
part is above `−(1/n − (χ − b̄))`. Because `χ(b̄, σ̄) − b̄ = o(1/n)`, Chebyshev's inequality gives coverage
at most `1/4 + o(1) < 1/2`. The computed upper bounds, with `c = 0.3`, are 0.254 at `n = 10⁴⁰` and 0.2501 at
`n = 10⁶⁰`; at `n = 10²⁰` the bound is 0.458.

Evidence: hand derivation for general `n`. The moments are enumerated exactly on small graphs, `χ` is
computed numerically, and the first model's coverage at `n = 1000` is computed from its exact law. Not in
Lean. Lean proves the theorem for `α < 1/2` (`coverage_liminf`), so the verdict is `corrected`. The paper
omits a hypothesis that every application meets, which is why the severity is `minor`.

### B. Theorem 5.2 is false for every `1/2 < α < 1` (part of the moderate severity)

Take disjoint edges, singleton clusters, range `[−1, 1]`, `φ̄_n = h/√n` and
`μ_i(d) = φ̄_n(d_partner − 1/2)`, so that Assumption 3 holds with `ε = 0`. Then `|bias| = φ̄_n = φ̄_n b_n`,
`Var τ̂ = 2φ̄_n²/n` and `σ* = 2/√n`. By homogeneity
`|I(β, ν)|/|I*| = χ(h, h√(2/n))/χ(h, 2) → h/χ(h, 2)`, which exceeds 1 when `1/2 − Φ(−h) > 1 − α`. That
holds for large `h` whenever `α > 1/2`. At `α = 0.9` and `h = 1` the ratio is 2.88 at `n = 100`, 3.45 at
`10⁴` and 3.51 at `10⁶`, where the theorem says 1. The model with a small variance has the longer interval.

Evidence: hand derivation, with moments enumerated for `n = 2, 4, 6` and `χ` computed numerically. The
cause, that `χ(b, ·)` is not increasing for `α > 1/2`, is proved in Lean (`chi_not_mono_scale`). For
`α ≤ 1/2` Lean proves the theorem for every `ε` (`ciLength_tauHat_asymptotic`).

### C. Line 2269 is false as printed (part of Theorem 5.2's moderate severity)

`eq:length1` says `|I(β, ν)| ≤ |I*|` for every model in the class. Take a triangle with singleton clusters,
range `[−1, 1]`, `φ̄ = 1/2` and `μ_i = 1`, lowered to `1/2` when both neighbors have the other treatment. The
bias is 0 and `Var τ̂ = 7/4 > 4/3 = σ*²`. The interval is 4 to 6 percent longer than `I*` at
`α = 0.05, 0.25, 0.5`. The line needs a factor `1 + O(ε)`, and the theorem survives.

Evidence: exact enumeration of the bias and the variance, and numerical `χ`. A larger variance alone does
not refute the line: on a single edge a model can have `Var = 17/8 > 2 = σ*²` while its interval is shorter
than `I*`, because its bias is smaller.

### D. The appendix's variance estimator can be negative (minor)

The estimator of Section `sec:estimated_variance2` sums `K_ij(X_i − τ̂)(X_j − τ̂)` over dependent pairs
only and is called "guaranteed to be positive". Take a path of four units with singleton clusters,
`Y_i = 1/2` and `D = (0, 1, 1, 0)`. Then `X = (−1, 1, 1, −1)`, `τ̂ = 0`, and units 1 and 4 are the only
independent pair. With `K = Q max{Λ, 0} Q^T`, `σ̂² = −0.0085`. The sum over all pairs is `0.0133`, and it is
never negative because `K ⪰ 0`.

Evidence: floating-point computation. The cited source of the estimator was not read.

### E. Remark `rem:unobserved_a` prints the wrong bias term (minor)

Line 655 replaces the worst-case bias by `φ̄ E_A[b_n²]` when `A` has a prior. If the prior puts all its mass
on one graph, Lemma 3.1 gives `φ̄ b_n`, not `φ̄ b_n²`. The term for the MSE is the squared bias,
`φ̄² E_A[b_n²]`.

Evidence: hand derivation from Lemma 3.1, with one graph enumerated exactly (`b_n = 1/2`).

### F. Theorem C.5's bias formula needs every unit to have a neighbor (minor)

The formula is `φ̄{b_n + 4q₀q₁(1 − b_n)}`. The term `1 − b_n` stands for the share of neighbors in the same
cluster, but it also counts units without neighbors, which have no spillovers. On two units without an
edge every outcome in the class has bias 0, while the formula gives `4q₀q₁φ̄ = 3φ̄/4` at `q₁ = 3/4`. On one
edge inside a cluster the formula is right.

Evidence: exact enumeration. The theorem is not formalized.

### G. The insurance application uses an outcome variance for `ψ̄` (remark)

The calibration near line 1236 takes `ψ̄ = 0.24`, the outcome variance, and `φ̄ = 0.27`, so `ξ = 3.29`. By
`eq:psibar`, `ψ̄ = (2 max{|ψ_L|, |ψ_R|})²`. A binary outcome has `ψ̄ = 4` (`ξ = 54.9`), or `ψ̄ = 1` after
centering at `1/2` (`ξ = 13.7`). This is an instance of interpretation point 1 below. The input 0.27 was not
checked against Cai, de Janvry and Sadoulet (2015).

Evidence: arithmetic from the paper's definitions.

### H. Smaller readings (remark)

- Without the optional constraints, the certificate says nothing on a disconnected graph. On two disjoint
  edges `X = vvᵀ` with `v = (1, 1, −1, −1)` is feasible with objective 0, so the relaxation value is 0.
- Theorem 3.4 needs `A_ii = 0`. On two units with self-loops joined by an edge, with `ψ̄ = λφ̄² = 1`, the
  condition holds for one cluster, but `B* = 1` there and `3/4` for singletons.
- Algorithm 2 is not defined at `ξ̄ = ∞` when the relaxation value is infinite.

Evidence: exact computation for the first two, reading for the third.

## Three interpretation points that matter for us

1. **ψ̄ bounds the size of outcome levels, not their noise.** Lemma 3.2's worst
   case is attained by a *constant* outcome, `Y ≡ ψ_R`, with no treatment effect
   and no dispersion. In the enumeration it still gives the full variance
   `ψ̄ Σ n_k²/n²` (0.66667 = 0.66667). That is a property of Horvitz–Thompson
   with known `p` applied to raw outcomes. The paper's practical advice,
   `ψ̄ = c·σ̄²` with `c ∈ [1, 4]` (line 1288), holds only for centered or
   regression-adjusted outcomes. This argues for Hájek or adjusted
   estimators in `clustersel`. Finding G shows the paper's own insurance application taking the
   outcome variance for `ψ̄`.

2. **Our ICC variance formula is an analogy, not a special case of Theorem
   B.1.** Theorem B.1 assumes weakly correlated noise, `‖C − I‖_op = o(1)`.
   Cluster random effects with ICC `ρ` and size `m` give `‖C − I‖_op ≈ ρ(m−1)`,
   which violates that. In the paper, all within-cluster correlation comes from
   the fixed means `μ_i(1) + μ_i(0)`. So the mapping `ψ̄ ↔ 4ρσ²` is only
   structural. Proving the random-effects version is new work.

3. **The SDP certificate is relative to the surrogate `B*`,** not the true
   worst-case MSE. Without the optional constraints, it bounds every
   clustering, not just those with `K` clusters. It is valid but can be loose, and on a
   disconnected graph it is vacuous (finding H).

## Consequences for this project

- **Fix #1 still stands:** switch `cut_share` to the paper's convention
  (average over all `n`, units with no neighbors contribute 0).
- **Theorem 3.4 is sufficient only.** `clustersel` should implement the exact
  comparison, which keeps the `−ψ̄/n` term (`rule_of_thumb_iff`).
- **Random-effects variance becomes a real contribution.** It is analogous to
  Theorem B.1, not implied by it.
- **Positive homogeneity of `χ`** is a useful lemma for the bias-aware-CI
  criterion.

## Lean formalization (JRN-625, 2026-12-09; JRN-714, 2026-12-21)

All files are in `ExperimentLib/Papers/Viviano/`, in namespace `ExperimentLib.Viviano`.
Witnesses are in `Witness.lean`, `WitnessAsymptotic.lean`, `WitnessCI.lean`, `WitnessRegret.lean`,
`WitnessEdges.lean`, `WitnessHet.lean` and `WitnessRandom.lean`. The edgeless witnesses have `b_n = 0` and `κ = 0`; `WitnessEdges.lean` uses `n + 1`
disjoint edges with singleton clusters, so `b_n = 1`, each unit is dependent on its partner, `κ = 17φ̄ > 0`,
and the bias argument of `χ` is positive. It instantiates `sdp_certificate_min`, `kolmogorov_tauHat`, `ciLength_tauHat` (through
`ciLength_bounds`), `ciLength_tauHat_asymptotic` and `coverage_liminf`. `WitnessHet.lean` puts ranges
`[0, 1]` (`α = 1/2`) and `[−1, 2]` (`α = 1`) on the two ends of each edge: at `φ̄ = 1/100`, `L = 5`,
`b_{n,α} = 3/4` and the construction's variance is pinned to `[5 − 3/10, 5 + 3/10]` (exact value
4.975); it also instantiates `het_asymptotic`. `WitnessRandom.lean` builds Bernoulli outcomes with
means exactly `μ*` on `[0, 1/2]` (`g = id`, `L_g = 1`, `δ = 0` from disjoint coins): at `φ̄ = 1/100`,
`T = 1`, `κ = 2/5`, `|bias| = 1/100` and the MSE is in `[0.6, 1.4]` (exact value 0.99015); it also
instantiates `randMSE_asymptotic`. None of the files uses `sorry` or
extra axioms.

`tests/test_exact_viviano.py` checks, by exact enumeration with `Fraction`: Lemmas B.1, B.2, 3.1, 3.2 and
Theorem 3.3 (finite forms), both attaining outcomes, line 1792, the `ξ` typo example, Theorem 5.3's
endpoints over every clustering of three 4-unit graphs, the two-node SDP bound `15/16`, the
heterogeneous theorem in both sign cases (finite and relative forms) and its mixed-sign counterexample,
and Theorem B.1's finite bounds with independent Bernoulli outcomes (the noise term is computed from
the law of total variance) plus the Bernoulli witness by full enumeration of the joint law. It checks
`miss_le_chebyshev` with exact probabilities but floating-point `χ`. It also checks Theorem 4.1's
argmin statement over every clustering of 5 units, Lemmas B.4 and B.5 on a grid, and findings A to H. It
does not check the Rinott branch
(`kolmogorov_tauHat`, `miss_le_max`), whose error term exceeds 1 on graphs small enough to enumerate, or
any asymptotic statement.

| File | Paper result | How the gap is handled |
| --- | --- | --- |
| `Covariance.lean` | Lemmas B.1, B.2 | B.1 is stated as pairwise independence of two summands (`indepFun_summand`) and as `Cov = 0` (`cov_summand_eq_zero`). The joint dependency-graph condition of line 2162 is proved inside `kolmogorov_tauHat`, through `Saturation.blockDepGraph`. B.2 gives `\|Cov(T_i,T_j) − Cov(base_i,base_j)\| ≤ 2Ψφ̄ + φ̄²` with `Ψ = max(\|ψ_L\|, \|ψ_R\|)`. |
| `WorstCaseVariance.lean` | Lemma 3.2, Theorem 3.3 | A finite-sample version with an explicit error: `\|sup Var − ψ̄S\| ≤ κψ̄S`, `κ = 17 φ̄ min(n, N_max²)/Ψ`, with `S = Σn_k²/n²` (`worstVar_bounds`), and the same for the MSE (`worstMSE_bounds`). The paper's form follows (`worstVar_asymptotic`, `worstMSE_asymptotic`), with Assumption 3 read as a limsup, so the remainder is `O(ε + η)` for every `η > 0`, i.e. `O(ε + o(1))`. |
| `Chi.lean`, `Coverage.lean` | Lemmas B.4 and B.5, Theorem 5.1 | `chi_mem_Icc` is Lemma B.4. Lemma B.5 splits into `chi_strictMono_bias` (every `α`), `chi_strictMono_scale` (`α ≤ 1/2`) and `chi_not_mono_scale` (it fails for `α > 1/2`). Theorem 5.1 goes through Rinott's explicit Kolmogorov bound on the cluster dependency graph (`kolmogorov_tauHat`); the independence of non-neighbor sets is proved, not assumed. `coverage_liminf` keeps `K_n → ∞` as a hypothesis (`hK`), but it is redundant except in the degenerate case `K_n = 0`, which Lean's `x/0 = 0` lets through the rate hypothesis. `chi α b 0 = 0` by convention, where the paper's `χ(b, 0)` is `\|b\|`. Theorem 5.1 assumes `σ̄ > 0`. Theorem 5.2 allows a model with `Var τ̂ = 0`; then `τ̂` is constant, its values under all-treated and all-control assignments cancel, and the bias is 0, so the two conventions agree. |
| `CILength.lean` | Theorem 5.2 | Positive homogeneity `χ(cb, cν) = c·χ(b, ν)` (`chi_smul`) turns the relative error of Theorem 3.3 into a multiplicative error on the length (`ciLength_bounds`, `ciLength_tauHat`). The paper's `σ*√(1 + O(ε)) = σ* + O(ε)` is true, but the multiplicative claim does not follow from it, because `σ* → 0`; `additive_error_vacuous` records the scaling fact. No condition on `ε` is needed: for `17(ε + η)/Ψ ≥ 1` the lower bound is trivial (`√` of a nonpositive number is 0 in Lean) and the upper bound still holds. |
| `Regret.lean` | Theorem 5.3 | Abstract endpoint theorem for any finite family of affine objectives positive at both endpoints. The calibration `B* = λφ̄² R_n(C; ψ̄/(λφ̄²))` (`worstMSE_eq_mul_sdpR`) gives `ξ = (λφ̄²/ψ̄)⁻¹`. At `φ̄ = 0`, `B* = ψ̄S` (`worstMSE_zero`) and the interval is `[ξ_lo, ∞)` (`worstRegret_Ici_eq`). Under the inverted `ξ` of line 1082 the endpoints swap (`regretRatio_le_max_literal`). `sdpR_regret_argmin_iff` covers finite `ξ̄` only; for `ξ̄ = ∞` there is `worstRegret_Ici_eq` but no argmin-iff statement. |
| `Heterogeneous.lean` | Theorem `thm:worst_case_heterogeneous` | Bias per unit from Lemma 3.1 with spillover bound `φ̄αᵢ`. Finite form: `\|Var − L\| ≤ 10φ̄M(Σψ̄ᵢ)/n²`, with `M` a bound on the number of units dependent on any unit (`hetVar_bounds`). Only the sum of the `ψ̄ᵢ` enters. `exists_dep_bound` supplies `M` from Assumption 4, and `L ≥ ψ̲²/K` (Cauchy–Schwarz, line 2861) gives the relative form for bias, variance and MSE (`het_rel`, `het_asymptotic`). The case `\|ψ_{Li}\| ≥ \|ψ_{Ri}\|` for all `i` uses the mirror `negOutcome`. `max αᵢ = 1`, `α̲ > 0` and the upper bound `ψ̄` on the average are not used. |
| `RandomOutcomes.lean` | Theorem B.1 | Outcomes `Yᵢ(d)(ω)` with `ω` drawn from a finite law independent of the assignment (`mixDesign`, as in `CortezEichhornYu/Noise.lean`). The law of total variance splits `Var τ̂` into the variance on the means (Lemma 3.2) and the noise term; the noise term is bounded by the diagonal identity of lines 2801–2814 plus `δ` times itself. Assumption `second_moment` is used as `max_{[ψ_L, ψ_R]} g = g(ψ_R)` (upper bound) and a Lipschitz bound on `[ψ_L, ψ_R]` (lower bound); `weak_correlation` as the quadratic-form bound on the covariance matrix. The lower bound holds for every model in the class whose means are `μ*`. |
| `GeneralOutcomes.lean` | Theorem B.1 | Outcomes on any probability space, square integrable. The bias and variance of `τ̂` depend only on first and second moments (`moments_eq`), and finitely many square-integrable variables have the same first two moments as functions of independent fair coins, through a square root of the covariance matrix (`exists_finite_match`), so the finite theorem applies. Independent signs around `μ*`, scaled to second moment `g(μ*)`, give a law that attains the lower bound (`exists_worstLaw`), and the theorem is stated for the supremum over all laws. |
| `SDPCertificate.lean` | Theorem 4.1, SDP relaxation, Approximation certificate | `trace_program_argmin_iff` is Theorem 4.1 over any set of clusterings. `memberGram_feasible_optional` shows that a clustering that satisfies Assumption 4 meets the relaxation's constraints and the optional ones, `0 ≤ X_ij ≤ 1` and `n²/K ≤ Tr(11ᵀX) ≤ γ̄n²/K`. The certificate is relative to the surrogate `B*`: `sdp_certificate_worstMSE` for any constraint predicate `P`, and `sdp_certificate_min` with the paper's minimum over `K` and its optional constraints. |

**New findings from the formalization.**

1. **Line 1792 is false as an equality.** `line1792_eq_false`: one unit with no neighbors, outcome range
   `[0, 1]` and `φ̄ = 1`. The paper's attaining outcome has leading term 4 (`μ(1) + μ(0) = 2ψ_R`), not
   `S(ψ̄^{1/2} − φ̄)² = 1`. The proof needs only `≥` (`mainVar_worstOutcome_ge`), so Lemma 3.2 survives.
2. **Lemma 3.2 and Theorem 3.3 need neither `K_n → ∞` nor the degree bound `γ̄`** once the error is stated
   relative to `ψ̄S`. Two counts carry the proof: dependent pairs `D ≤ n²` and `D ≤ 4N_max² Σn_k²`, and
   `S ≥ 1/n`. The explicit constant is `κ = 17 φ̄ min(n, N_max²)/Ψ`.
3. **The same outcome serves both bounds** in Theorem 3.3 (`worstMSE_bounds`): it attains the bias bound,
   and its leading variance term is at least `(2Ψ − φ̄)²S` (`exists_attainer`), as the paper's
   eq. `worst_case` (lines 1599–1607) and lines 1786–1790 say for both sign cases. For `|ψ_L| > |ψ_R|`
   the paper's second branch is `ψ_L + φ̄·(treated share)`; `worstOutcomeL_attains` proves it directly.
   `exists_attainer` uses the mirror image `−μ*` of the first branch, `ψ_L + φ̄·(untreated share)`, for
   convenience; it is a valid alternative to the paper's second branch. (Theorem B.1, by contrast,
   assumes `|ψ_R| ≥ |ψ_L|` explicitly.)
4. **Line 1082 inverts `ξ`, a typo** (lines 735 and 1086 are right). Read literally it would change the
   design: `literal_xi_misranks` gives a single edge with `ψ̄ = 1`, `λφ̄² = 4` where `B*` prefers one cluster
   (`1 < 9/2`) but `R_n` at `ξ = 4` prefers singletons (`3 < 4`). Theorem 5.3 itself holds for any interval.
5. **`K_n → ∞` in Theorem 5.1 is implied by the stated rate.** Under the clamp `N_max ≥ 1`,
   `N_max = o(K^{1/8})` forces `K → ∞` once `K > 0`, so the "used but not listed" gap above is
   presentation only. Lean keeps `hK` because `x/0 = 0` makes the rate hypothesis hold trivially at
   `K = 0`; it is redundant otherwise.
6. **Theorem 5.1 needs `α < 1/2`.** The `α ≤ 0.5` comes from Lemma B.4 (line 2204), which the proof
   invokes, and the Chebyshev branch (`miss_le_chebyshev`, eq. `small_nu`) divides by `q_{1−α}`, which is
   0 at `α = 1/2`. The restriction is not an artifact of the proof: the theorem is false for
   `1/2 ≤ α < 1` (finding A). The normal branch (`miss_le_normal`) allows `α ≤ 1/2`.
7. **Theorem 5.1's proof splits on `sd(τ̂) < aσ̄` versus `sd(τ̂) ≥ aσ̄`** with `a = q_{1−α}√δ`
   (`miss_le_max`). It needs `σ̄² ≥ η/K`, not the same bound on the true variance. With
   `k ≤ 4γ̄N_max²n/K` and `B = 4Ψ/(n a σ̄)`, the quantities `k³nB⁴` and `(k²nB³)²` are both
   `O(N_max⁸/K)`. The Rinott error terms are, up to constants, their square roots and the first-order
   term `kB ≤ (k³nB⁴)^{1/4}` (since `k ≤ n`), so all go to 0 under the stated rate.

8. **Theorem `thm:worst_case_heterogeneous` needs its sign hypothesis.** `mixed_sign_counterexample`:
   two units without edges in one cluster, ranges `[0, 1]` (`|ψ_R| ≥ |ψ_L|`) and `[−1, 0]`
   (`|ψ_L| ≥ |ψ_R|`), `φ̄ = 0`, so the `O(ε)` remainder is 0. Every outcome has `Var τ̂ ≤ 1`, but the
   theorem's leading term is `L = 4`. The upper bound `Var ≤ L` still holds; the attainment fails
   because the two units cannot both reach `ψ̄ᵢ/2` with the same sign. The paper assumes the
   hypothesis, so this shows it is necessary, not that the theorem is wrong.
9. **The heterogeneous theorem holds with a bound on the average range only.** The paper bounds only
   `(1/n)Σψ̄ᵢ` and says the covariance error is `O(ε/K_n)` "following the proof of Lemma 3.2" (line 2842).
   That proof's error per dependent pair scales with a uniform bound on the ranges, which the theorem does
   not assume. Lean supplies the missing argument. On a dependent pair the error is at most
   `φ̄(ψ̄ᵢ + ψ̄ⱼ)/2 + φ̄²`, and `φ̄ ≤ ψ̄ᵢ` for every `i`. Each unit has at most `M` dependent units, with
   `M = O(min(n, N_max²)·γ̄n/K)`, so the total error is at most `10φ̄M(Σψ̄ᵢ)/n²` (`hetVar_bounds`). Relative
   to `L ≥ ψ̲²/K` this is `κ = 40γ̄·locRate/ψ̲` (`het_rel`). An earlier Lean version assumed a uniform bound.
   Also, line 2848's `μᵢ(0) = ψ̄ᵢ/2 − φ̄αᵢ` fails for units without neighbors (as in finding 1); the proof
   needs only `≥` (`mainVar_hetOutcome_ge`).
10. **Theorem B.1 uses weaker conditions on `g` than it states.** Assumption `second_moment` asks for
    `g : ℝ → ℝ⁺` non-decreasing and Lipschitz. The proof (lines 2756, 2774–2780 and 2806–2810) uses only
    `g(x) ≤ g(ψ_R)` on `[ψ_L, ψ_R]` and a Lipschitz bound there. Most of the listed examples fail the
    global condition: the Gaussian `g(μ) = μ² + σ²` decreases for `μ < 0`, and the Poisson, exponential,
    `χ²` and Gaussian `g` are not Lipschitz on `ℝ`. All satisfy the local conditions on a bounded range,
    the Gaussian exactly when `|ψ_L| ≤ ψ_R`, which the theorem assumes. Lean states the local
    conditions (`hgmax`, `hLip`) plus `g(ψ_R) ≥ ψ_R²`, which makes the inflation `(4g(ψ_R) − ψ̄)/n`
    non-negative. In the paper's setting this follows from Jensen's inequality: the constant outcome
    with mean `ψ_R` is in the class, so some law has mean `ψ_R` and second moment `g(ψ_R)`. Lean assumes
    it because its statement fixes a noise law and does not posit one for every mean.
11. **Theorem B.1's correlation matrix can be undefined at the worst case.** For Bernoulli outcomes
    with `ψ_R = 1`, `μ*` has `μᵢ(1) = 1`, so `Var Yᵢ(1) = 0` and `C(1)` is undefined. Lean states
    `weak_correlation` as `|Σ_{i≠j} xᵢxⱼ Cov(Yᵢ(d), Yⱼ(d))| ≤ δ Σᵢ xᵢ² Var Yᵢ(d)` for all `x`; with
    `vᵢ = xᵢσᵢ` this is `|vᵀ(C − I)v| ≤ δ‖v‖²`, which equals `‖C − I‖_op ≤ δ` for the symmetric `C − I`
    when every `σᵢ > 0`, and it is the step the proof uses (lines 2748–2752). The lower bound needs an outcome
    law with means `μ*` that satisfies the assumptions; whether one exists depends on `g`, so Lean
    assumes `x² ≤ g(x)` on `[ψ_L, ψ_R]` and builds one (`exists_worstLaw`). By Jensen's inequality every
    mean that some law attains satisfies this (`sq_le_of_second`), so the paper's supremum over all
    means assumes it implicitly. Explicit
    constants: `κ = ((18Ψ + L_g)·locRate + δ g(ψ_R))/Ψ²` with `Ψ = ψ_R`.

## Assumption ledger

Hypotheses of the Lean theorems that the paper does not state, or states differently.

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 5.1 | `α < 1/2` (`coverage_liminf`, `miss_le_max`) | The Chebyshev branch divides by `q_{1−α}` | Omitted by the paper. The theorem is false without it (finding A), so the verdict is `corrected` |
| Theorem 5.2 | `α ≤ 1/2` (`ciLength_bounds`, `ciLength_tauHat`, `ciLength_tauHat_asymptotic`) | `χ` must increase in `ν` | Omitted by the paper. The theorem is false for `1/2 < α < 1` (finding B), so the verdict is `corrected` |
| Lemma B.5 | `α ≤ 1/2` for the monotonicity in `ν` (`chi_strictMono_scale`) | Same | Omitted by the paper; false without it (`chi_not_mono_scale`) |
| Theorem B.1 | Outcomes are square integrable (`RandomClassM.memLp`) | Variances and covariances exist | Implied by Assumption 6 for measurable outcomes, since `g` is finite |
| Theorem B.1 | `g(x) ≤ g(ψ_R)` and `g(ψ_R) − g(x) ≤ L_g(ψ_R − x)` on `[ψ_L, ψ_R]` | Upper and lower bounds on the noise term | Weaker than Assumption 6 (finding 10) |
| Theorem B.1 | `x² ≤ g(x)` on `[ψ_L, ψ_R]` (the finite bounds use it at `ψ_R` only) | A law with the attaining means exists, and the inflation `(4g(ψ_R) − ψ̄)/n` is nonnegative | Follows by Jensen if every mean in the class, constant means included, is realized by some law, as the paper's supremum presupposes (findings 10 and 11) |
| Theorem B.1 | One correlation bound `δₙ` for every law in the class | The supremum is `1 + o(1)` only if the bound is uniform | The reading of Assumption 7's `o(1)` that the printed supremum needs |
| Theorem B.1 | Weak correlation as `\|Σ_{i≠j} xᵢxⱼ Cov\| ≤ δ Σ xᵢ² Var` | Defined when some variance is 0 | Equivalent to Assumption 7 when every variance is positive (finding 11) |
| Theorem 5.1 | `K_n → ∞` | The Rinott error vanishes | Implied by the rate (finding 5) |
| Lemma 3.2, Theorems 3.3, 5.2 and the heterogeneous theorem | Assumption 3 as "for every `η > 0`, eventually `φ̄ min(n, N_max²) ≤ ε + η`" | The definition of the limsup | Equivalent; the remainder is `O(ε + η)` for every `η > 0` |
| Theorem 3.4 | Every unit has a neighbor, and the graph has no self-loops | `b_n = 1` for singleton clusters | The first is the theorem's own assumption; the second is unstated (finding H) |
| Approximation certificate | The relaxation value is positive | Division | Implied by the ratio in the statement |

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Thm 5.2 | corrected | moderate | The proof's additive step does not give the multiplicative claim because `σ* → 0`: a wrong proof step, repaired by positive homogeneity of `χ`. Line 2269 is false as printed (finding C). The theorem needs `α ≤ 1/2`, which it does not state (finding B). |
| Thm 5.1 | corrected | minor | It needs `α < 1/2`, which it does not state, and is false otherwise (finding A); no application uses `α ≥ 1/2`. Also `K_n → ∞` is used but not listed (implied by the rate), and the dependency graph needs independence from the whole set of non-neighbors (line 2162). |
| Lemma B.5 | corrected | minor | The monotonicity in `ν` needs `α ≤ 1/2`, which the lemma omits (`chi_not_mono_scale`). |
| Lemma 3.2 | asStated | minor | Line 1792's equality is false for units with no neighbors (`line1792_eq_false`; the proof needs only `≥`), and Assumption 3 is a limsup, so the remainder is `O(ε + o(1))`. |
| Thm 3.3 | asStated | minor | The same `o(1)` remainder carries through. |
| Thm 5.3 | asStated | minor | Line 1082 inverts `ξ`, which swaps the interval endpoints and can change the ranking (`literal_xi_misranks`); line 731 divides wrongly and the case `φ̄ = 0` is missing. |
| Thm B.1 | asStated | minor | Proved for every square-integrable outcome law, as suprema over the class. In the paper, the listed `g` examples do not satisfy the global conditions, and the correlation matrix can be undefined at the worst case. |
| Thm `worst_case_heterogeneous` | asStated | minor | The proof cites Lemma 3.2 for an error bound that needs a uniform range bound the theorem does not assume; the average suffices with a further argument (finding 9). Line 2848 fails for units without neighbors. |
| Lemma B.1 | asStated | nit | The dependency graph needs independence from the whole set of non-neighbors, not pairwise independence; it holds but is not said. |
| Thm 4.1 | asStated | nit | Line 753 writes `V = diag(\|N_i(1)\|)`, a notation slip. |
| Thm 3.4 | asStated | remark | Sufficient, not necessary; the exact comparison keeps the `−ψ̄/n` term. |
| Approximation certificate | asStated | remark | The certificate is relative to the surrogate `B*`, not the true worst-case MSE, and the paper's exposition overstates it. |
| Algorithm 1 | not formalized | minor | K-means can return fewer than `K` nonempty clusters, so the output may leave the feasible class. |
| Thm B.1 examples of `g` | not formalized | minor | Gaussian `g` is listed as non-decreasing but is not for negative `μ`; the proof needs only `max g = g(ψ_R)` on `[ψ_L, ψ_R]`. |
| Lemma B.3 | not formalized | minor | The same unstated range for `α` as Theorem 5.1. |
| Thm C.5 | not formalized | minor | The bias formula miscounts units without neighbors (finding F). |
| HAC variance estimator | not formalized | minor | It can be negative (finding D). |

Finding E (Remark `rem:unobserved_a`, minor) and finding G (remark) have no tag, since neither is a
numbered result.

## Not formalized

- **Algorithm 1 (spectral clustering + K-means).** It is a heuristic without a guarantee. It can return
  fewer than `K` nonempty clusters, so its output may not be in the feasible class; nothing in the
  paper depends on its output being optimal.
- **The `g` examples (line 2340).** They are illustrations; finding 10 covers what the proof uses.
- **Lemma B.3.** The central limit step for general bounded variables. The part that Theorem 5.1 needs is
  proved at finite `n` for `τ̂` (`kolmogorov_tauHat`, `miss_le_max`).
- **Lemma B.6.** `χ` is Lipschitz. The paper uses it only for the additive step that homogeneity replaces.
- **Theorems C.3 and C.4 (weighted estimators), Theorem C.5 (saturation designs), Lemma C.6 (endogenous
  effects) and the HAC variance estimator.** Read by the re-derivation review, which found the errors in
  findings D and F and none in C.3, C.4 and C.6.
- **Findings A to H.** Python and hand derivation only.

## Upstream search

Searched by the re-derivation reviewer (logs
`~/data/experiment-lib/logs/upstream-search/2026-12-21-viviano-rederiv{2,3}.txt`) and again during the fixes
(`2026-12-21-viviano-fixes.txt`, terms `FoldedNormal`, `folded normal`, `regret ratio`, `minimax regret`,
`saturation designs?`, `spectral clustering`).

| Ingredient | Verdict | Evidence |
|---|---|---|
| `χ` as a quantile of `\|b + νZ\|`, and its homogeneity | present | TauCeti `Probability/Distributions/FoldedNormal/Quantile.lean` (`quantile_foldedNormalMeasure_const_mul`, `cdf_foldedNormalMeasure_eq`). Found after `chi` was written; `chi` was kept because every statement here is in terms of it. TauCeti is not in the search list of `AGENTS.md` |
| Monotonicity of `χ` in `b` and `ν`, and its failure for `α > 1/2` | partial | The same file has the quantile's monotonicity in the level (`strictMonoOn_quantile_foldedNormalMeasure`), not in the location or the scale. Proved in `Chi.lean` |
| Berry–Esseen bound for a dependency graph | present, used | PaperLib's Rinott bound, applied in `kolmogorov_tauHat` |
| Rinott error term and its monotonicity | present, used | `ExperimentLib/Probability/RinottError.lean` (`rinottErr`, `rinottErr_mono`). `Coverage.lean` had its own copy until 2026-12-21; deprecated aliases remain |
| Law of total variance for general outcome laws (Theorem B.1) | present | Mathlib `ProbabilityTheory.integral_condVar_add_variance_condExp` (`Probability/CondVar.lean`), not used: the general case reduces to finite support |
| Matching the first two moments of finitely many variables with a finite law (Theorem B.1) | present, not used | PaperLib `MeasureTheory.exists_pos_sum_of_integrable` (`MeasureTheory/Measure/RichterMoment.lean`): integrals of finitely many integrable functions are positive finite sums. Applied to `1`, `Xᵢ`, and `XᵢXⱼ` it gives a finite law with the same two moments, on a support that depends on the law. `exists_finite_match` (`GeneralOutcomes.lean`) is kept because it puts every law on one fixed space of fair coins, which is the finite design `RandomClass` takes, and its proof is short. Found in review; `UnscentedTransform.lean` also matches two moments, but with weights that can be negative |
| SDP relaxation of a clustering problem | partial | PaperLib `Optimization/Combinatorial/MaxCutSDP.lean` treats max-cut; the feasibility argument here is short and direct |
| Guarantee for spectral clustering plus K-means (Algorithm 1) | partial | PaperLib `Statistics/Clustering/KMeans.lean` and `LloydSeeding.lean` are about K-means alone; the paper claims no guarantee |
| Regret ratio of an affine family is largest at an endpoint (Theorem 5.3) | absent | Terms `regret ratio`, `minimax regret`; the hits are about online learning and bandits. Proved in `Regret.lean` |

## Review

Independent re-derivation (2026-12-21; report
`~/data/experiment-lib/logs/jrn-714/batch-2/viviano-rederivation.md`): the main-text results re-derived
from the LaTeX as correct for `α < 1/2`; findings A to H are new. Its report left Theorem 5.1 at `α = 1/2` open
and finding B as a suspicion. Both were settled while applying the fixes, and those two arguments have
had no second reader.

Its witness for finding C, a single edge, shows only that the variance can exceed `σ*²`. There the interval
is still shorter than `I*`, so the triangle above replaces it.

Back-translation (2026-12-21, fresh context; blind phase in
`~/data/experiment-lib/logs/jrn-714/batch-2/viviano-backtranslation.md`, grades in `viviano-grades.yaml`): 48
aliases, no drift or assumed crux. It led to the verdict changes for Theorems 5.1, 5.2 and B.1, and to the new
Lean statements for Theorem 4.1 and the SDP relaxation.

The aliases added or restated afterwards were graded first by the author of the fixes, then by a second
reader from the Lean (`~/data/experiment-lib/logs/jrn-714/batch-2/new-statement-grades.md`): `thm_4_1`, `sdp_relaxation`, `sdp_certificate_min_K`, `lemma_B_4`, `lemma_B_5_bias`,
`lemma_B_5_scale`, `lemma_B_5_scale_false`, `thm_5_2_bounds`, `thm_5_2_tauHat`, `thm_5_2`, `thm_het_var`,
`thm_het_mse_rel` and `thm_het_mse_asymptotic`. That reader had Theorems 5.1 and 5.2 and Lemma B.5 changed
from `conditional` to `corrected`, and `thm_het_var` regraded as a side result. The sketches for Lemmas B.4 and B.5, and the changed parts of
the others, are the author's too.

## Statement grades

```yaml
- alias: lemma_3_1
  label: "Lemma 3.1"
  grade: matched
  back_translation: |
    Setting used below: n units on a symmetric graph without self-loops, N_i the neighbours of
    i, deg_i = max(1, |N_i|); a clustering c into K labels (some may be empty) with sizes n_k;
    one independent Bernoulli(p) coin per label copied to its units; tauhat = (1/n) sum_i (D_i/p
    - (1-D_i)/(1-p)) Y_i; tau = (1/n) sum_i (mu_i(all 1) - mu_i(all 0)). The class M(psiL, psiR,
    phi): mu_i(d) depends only on i and its neighbours, lies in [psiL, psiR], and is within
    (phi/deg_i) times the number of treated (untreated) neighbours of mu_i(all 0) when d_i = 0
    (of mu_i(all 1) when d_i = 1). b_n = (1/n) sum_i #{j in N_i : c(j) != c(i)}/deg_i.
    For every graph, clustering, psiL, psiR, phi, p in (0,1) and mu in M: |E tauhat - tau| <=
    phi b_n.
- alias: lemma_3_1_attained
  label: "Lemma 3.1"
  grade: matched
  back_translation: |
    For every graph, clustering, p in (0,1) and 0 <= phi <= psiR - psiL there is mu in M(psiL,
    psiR, phi) with |E tauhat - tau| = phi b_n. With lemma_3_1 this gives the supremum of Lemma
    3.1.
- alias: lemma_B_1_indep
  label: "Lemma B.1"
  grade: matched
  back_translation: |
    Let mu_i(d) depend only on i and its neighbours, C_i the set of cluster labels of i and its
    neighbours, and p = 1/2. If C_i and C_j are disjoint (equivalently j is outside B_i union
    G_i), the summands (2D_i - 1)Y_i and (2D_j - 1)Y_j are independent. This is for one pair of
    units; no independence between sets of summands is stated.
- alias: lemma_B_1
  label: "Lemma B.1"
  grade: side result
  back_translation: |
    Same hypotheses and C_i, C_j disjoint: the covariance of the two summands is zero. A
    corollary of independence.
- alias: lemma_B_2
  label: "Lemma B.2"
  grade: matched
  back_translation: |
    p = 1/2, phi >= 0, mu in M(psiL, psiR, phi), Psi = max(|psiL|, |psiR|). For all units i, j:
    |Cov((2D_i-1)Y_i, (2D_j-1)Y_j) - 1[c(i)=c(j)] (mu_i(all 1)+mu_i(all 0))(mu_j(all 1)+mu_j(all
    0))/4| <= 2 Psi phi + phi^2.
- alias: lemma_3_2_finite
  label: "Lemma 3.2"
  grade: matched
  back_translation: |
    p = 1/2, n > 0, psiL < psiR, 0 <= phi <= psiR - psiL. Let Psi = max(|psiL|, |psiR|), psibar
    = 4 Psi^2, S = sum_k n_k^2/n^2, m = min(n, N_max^2) with N_max the maximum of deg_i, and
    kappa = 17 phi m/Psi. Every mu in M has Var(tauhat) <= psibar S (1 + kappa), and some mu in
    M has |bias| = phi b_n and Var(tauhat) >= psibar S (1 - kappa). No condition on K_n or on
    cluster sizes.
- alias: lemma_3_2
  label: "Lemma 3.2"
  grade: matched
  back_translation: |
    Along a sequence of graphs and clusterings with psiL < psiR fixed, 0 <= phi_n <= psiR -
    psiL, n > 0 and limsup phi_n m_n <= eps: for every
    eta > 0, eventually every mu in M_n has
    Var(tauhat) <= psibar S_n (1 + (17/Psi)(eps+eta)), and some mu has |bias| = phi_n b_n and
    Var(tauhat) >= psibar S_n (1 - (17/Psi)(eps+eta)).
- alias: lemma_3_2_line_1792_false
  label: "Lemma 3.2"
  grade: side result
  back_translation: |
    On one unit with no neighbours, psiR = 1 and phi = 1, the within-cluster variance term of
    the paper's attaining outcome is 4, not S (2 max(0,1) - 1)^2 = 1. Refutes an equality inside
    the proof.
- alias: thm_3_3_finite
  label: "Theorem 3.3"
  grade: regularity
  back_translation: |
    Hypotheses of lemma_3_2_finite and lambda >= 0; B* = psibar S + lambda phi^2 b_n^2. Every mu
    in M has Var + lambda bias^2 <= B* (1 + kappa), and some mu in M has |bias| = phi b_n and
    Var + lambda bias^2 >= B* (1 - kappa).
- alias: thm_3_3
  label: "Theorem 3.3"
  grade: regularity
  back_translation: |
    Hypotheses of lemma_3_2 and lambda >= 0; B*_n = psibar S_n + lambda phi_n^2 b_n^2. For every
    eta > 0, eventually every mu in M_n has Var + lambda bias^2 <= B*_n (1 + (17/Psi)(eps+eta)),
    and some mu has |bias| = phi_n b_n and Var + lambda bias^2 >= B*_n (1 - (17/Psi)(eps+eta)).
- alias: thm_3_3_attainer
  label: "Theorem 3.3"
  grade: side result
  back_translation: |
    For 0 <= phi <= psiR - psiL there is mu in M with |bias| = phi b_n whose within-cluster
    variance term V0 = (1/n^2) sum_k (sum_{i in k} (mu_i(all 1) + mu_i(all 0)))^2 is at least (2
    Psi - phi)^2 S. It bounds V0, not the variance or the MSE.
- alias: thm_3_3_attainer_left
  label: "Theorem 3.3"
  grade: side result
  back_translation: |
    If psiR < |psiL| and 0 <= phi <= psiR - psiL, the outcome psiL + phi (treated neighbours of
    i)/deg_i is in M, has |bias| = phi b_n, and has V0 >= (2 Psi - phi)^2 S. It bounds V0, not
    the variance or the MSE.
- alias: thm_3_4_iff
  label: "Theorem 3.4"
  grade: matched
  back_translation: |
    B*(c) = psi S(c) + L b_n(c)^2, with psi > 0 and L real (the paper's psibar and lambda
    phi^2), n > 0 and every unit with a neighbour. B*(c) <= B*(singleton clusters) if and only
    if S(c) - 1/n <= (L/psi)(1 - b_n(c)^2).
- alias: thm_3_4
  label: "Theorem 3.4"
  grade: regularity
  back_translation: |
    psi > 0, L > 0, n > 0, K > 0, every unit with a neighbour, gamma = (1/K) sum_k (n_k K/n)^2.
    If (L/psi)^{-1} <= K (1 - b_n(c)^2)/gamma then B*(c) <= B*(singleton clusters).
- alias: thm_4_1
  label: "Theorem 4.1"
  grade: matched
  back_translation: |
    psi real, L > 0 (the paper's psibar and lambda phi^2), F any set of clusterings into a fixed
    label set, cs a clustering. Call (z, t) feasible for c if z = (1/n) Tr(Lm^T (J - M_c M_c^T))
    and [[t, z],[z, 1]] is positive semidefinite. Then B*(cs) <= B*(c) for all c in F if and
    only if some (z, t) is feasible for cs and has (psi/L)/n^2 Tr(J M_cs M_cs^T) + t at most the
    same objective at every c in F and every (z', t') feasible for c. With cs in F this says
    that the minimisers of B* over F are the clustering parts of the minimisers of the trace
    program. The program is written with M M^T for a clustering, not with a free matrix M.
- alias: thm_4_1_trace_ones
  label: "Theorem 4.1"
  grade: side result
  back_translation: |
    For the n by K membership matrix M of any clustering and J the all-ones matrix: Tr(J M M^T)
    = sum_k n_k^2.
- alias: thm_4_1_trace_cut
  label: "Theorem 4.1"
  grade: side result
  back_translation: |
    With Lm_ij = 1[j in N_i]/deg_i: (1/n) Tr(Lm^T (J - M M^T)) = b_n.
- alias: thm_4_1_program_value
  label: "Theorem 4.1"
  grade: side result
  back_translation: |
    For a fixed clustering and any xi, with R = xi S + b_n^2: every (z, t) with z = (1/n)
    Tr(Lm^T (J - M M^T)) and [[t, z],[z, 1]] positive semidefinite has R <= (xi/n^2) Tr(J M M^T)
    + t; [[b_n^2, b_n],[b_n, 1]] is positive semidefinite; and (xi/n^2) Tr(J M M^T) + b_n^2 = R.
    So the inner minimum over (z, t) is R. No minimisation over clusterings and no statement
    about B*.
- alias: sdp_relaxation
  label: "SDP relaxation"
  grade: matched
  back_translation: |
    K > 0 labels and every n_k <= gamma n/K. For X = M M^T: (X, b_n, b_n^2) is feasible for the
    relaxation (X positive semidefinite with unit diagonal, z = (1/n) Tr(Lm^T (J - X)), [[t,
    z],[z, 1]] positive semidefinite), 0 <= X_ij <= 1, Tr(J X) = sum_k n_k^2, n^2/K <= Tr(J X)
    <= gamma n^2/K, and the objective is xi S + b_n^2 for every xi.
- alias: sdp_certificate_min_K
  label: "Approximation certificate"
  grade: matched
  back_translation: |
    psi >= 0, L > 0, xi = psi/L, a nonempty finite set Ks of cluster counts, and for each K in
    Ks a number v_K > 0 that is a lower bound of the relaxation objective over feasible points
    with 0 <= X_ij <= 1 and n^2/K <= Tr(J X) <= gamma n^2/K. For every clustering c whose number
    of labels is in Ks and whose clusters have at most gamma n/K units, and every clustering c*:
    R(c*)/R(c) <= R(c*)/min_K v_K and B*(c*)/B*(c) <= R(c*)/min_K v_K.
- alias: sdp_certificate
  label: "Approximation certificate"
  grade: side result
  back_translation: |
    R(c) = xi S(c) + b_n(c)^2 with xi >= 0. Let P be any predicate on matrices and v > 0 a lower
    bound of the relaxation objective over feasible points satisfying P. For every clustering c
    with P(M M^T) and every clustering c*: R(c*)/R(c) <= R(c*)/v. The form of the certificate on
    R.
- alias: sdp_certificate_worstMSE
  label: "Approximation certificate"
  grade: regularity
  back_translation: |
    psi >= 0, L > 0, B*(c) = psi S(c) + L b_n(c)^2, P any predicate on matrices and v > 0 a
    lower bound of the relaxation objective at xi = psi/L over feasible points satisfying P. For
    every clustering c with P(M M^T) and every clustering c*: B*(c*)/B*(c) <= R(c*; psi/L)/v.
    Taking P to be the union over K of the optional constraints and v the smallest relaxation
    value gives the minimum over K.
- alias: sdp_trace_bounds
  label: "Approximation certificate"
  grade: side result
  back_translation: |
    If K > 0 and every n_k <= gamma n/K then n^2/K <= Tr(J M M^T) <= gamma n^2/K. Checks that a
    balanced clustering satisfies the optional constraints.
- alias: lemma_B_4
  label: "Lemma B.4"
  grade: matched
  back_translation: |
    0 < alpha <= 1/2,
    b >= 0, nu > 0, q_u the standard normal quantile: b + q_(1-alpha) nu <=
    chi(b, nu) <= b + q_(1-alpha/2) nu.
- alias: lemma_B_5_bias
  label: "Lemma B.5"
  grade: matched
  back_translation: |
    0 < alpha < 1,
    nu > 0, 0 <= b < b': chi(b, nu) < chi(b', nu).
- alias: lemma_B_5_scale
  label: "Lemma B.5"
  grade: repair
  back_translation: |
    0 < alpha <= 1/2,
    b >= 0, 0 < nu < nu': chi(b, nu) < chi(b, nu'). The restriction alpha <=
    1/2 is not in the paper's statement.
- alias: lemma_B_5_scale_false
  label: "Lemma B.5"
  grade: counterexample
  back_translation: |
    For every 1/2 < alpha < 1 and
    b > 0 there are 0 < nu < nu' with chi(b, nu') < chi(b, nu).
    The restriction alpha <= 1/2 is needed.
- alias: thm_5_1_kolmogorov
  label: "Theorem 5.1"
  grade: side result
  back_translation: |
    p = 1/2, mu in M, nu = sd(tauhat) > 0, k a bound on the number of units dependent on any
    unit. For every s: |P((tauhat - E tauhat)/nu <= s) - Phi(s)| <= (2 pi)^{-1/2} k B + 16
    sqrt(n) k^{3/2} B^2 + 10 n k^2 B^3 with B = 4 Psi/(n nu).
- alias: thm_5_1_miss
  label: "Theorem 5.1"
  grade: side result
  back_translation: |
    With chi(b, s) the (1-alpha) quantile of |b + sZ|, mu in M, b >= |bias|, sigma >=
    sd(tauhat), sigma > 0, a > 0, 0 < alpha < 1/2: P(|tauhat -
    tau| > chi(b, sigma)) <=
    max((a/q_{1-alpha})^2, alpha + 2 Err), Err the Kolmogorov error at B = 4 Psi/(n a sigma).
- alias: thm_5_1
  label: "Theorem 5.1"
  grade: repair
  back_translation: |
    p = 1/2, mu_n in M(psiL, psiR, phi_n), every cluster size <= gamma n/K_n, K_n to infinity,
    N_max^8/K_n to 0, deterministic b_n >= |bias|, sigma_n >= sd(tauhat), eventually sigma_n^2
    >= eta/K_n with eta > 0, and 0 < alpha < 1/2. For every
    delta > 0, eventually P(|tauhat -
    tau| <= chi(b_n,
    sigma_n)) >= 1 - alpha - delta. The restriction alpha < 1/2 is not in the
    paper's statement.
- alias: thm_5_2_homogeneous
  label: "Theorem 5.2"
  grade: side result
  back_translation: |
    For all alpha, b, nu and c > 0: chi(alpha, c b, c nu) = c chi(alpha, b, nu).
- alias: thm_5_2_bounds
  label: "Theorem 5.2"
  grade: side result
  back_translation: |
    0 < alpha <= 1/2, any family with bias beta_m and sd
    nu_m >= 0, b* >= 0, s* > 0, kappa >= 0,
    all |beta_m| <= b* and nu_m <= s* sqrt(1+kappa), and some m0 with |beta_m0| = b* and nu_m0
    >= s* sqrt(1-kappa), where the root of a negative number is 0. Then 2 chi(|beta_m|, nu_m) <=
    sqrt(1+kappa) 2 chi(b*, s*) for all m, and m0 has length at least sqrt(1-kappa) 2 chi(b*,
    s*). The worst-case bias and variance facts are hypotheses.
- alias: thm_5_2_tauHat
  label: "Theorem 5.2"
  grade: repair
  back_translation: |
    psiL < psiR, 0 <= phi <= psiR - psiL,
    n > 0, 0 < alpha <= 1/2, kappa = 17 phi m/Psi, I* = 2
    chi(phi b_n, sqrt(psibar S)). Every mu in M has 2 chi(|bias|, sd) <= sqrt(1+kappa) I*, and
    some mu in M has 2 chi(|bias|, sd) >= sqrt(1-kappa) I* (0 when kappa >= 1). alpha <= 1/2 is
    not in the paper.
- alias: thm_5_2
  label: "Theorem 5.2"
  grade: repair
  back_translation: |
    Hypotheses of lemma_3_2 and 0 < alpha <= 1/2. For every
    eta > 0, with kappa =
    (17/Psi)(eps+eta), eventually every mu in M_n has length 2 chi(|bias|, sd) <= sqrt(1+kappa)
    I*_n and some mu has length at least sqrt(1-kappa) I*_n (0 when kappa >= 1), where I*_n = 2
    chi(phi_n b_n, sqrt(psibar S_n)). alpha <= 1/2 is not in the paper; no restriction on eps.
- alias: thm_5_2_additive_vacuous
  label: "Theorem 5.2"
  grade: side result
  back_translation: |
    For all alpha, b, nu and e > 0 there is c > 0 with 2 chi(alpha, c b, c nu) < e. A scaling
    fact; it says nothing about an O(eps) error.
- alias: thm_5_3_ratio_le_max
  label: "Theorem 5.3"
  grade: side result
  back_translation: |
    Finite nonempty class with R_i(x) = x a_i + c_i, R*(x) = min_j R_j(x), A_i = R_i/R*. If
    every R_j is positive at lo and hi and x in [lo, hi], then A_i(x) <= max(A_i(lo), A_i(hi)).
- alias: thm_5_3_ratio_le_max_literal
  label: "Theorem 5.3"
  grade: side result
  back_translation: |
    Same class. For 0 < xlo <= x <= xhi with every R_j positive at 1/xhi and 1/xlo: A_i(1/x) <=
    max(A_i(1/xhi), A_i(1/xlo)). The previous bound in the reciprocal parameter.
- alias: thm_5_3_worst_regret
  label: "Theorem 5.3"
  grade: matched
  back_translation: |
    Same class, lo <= hi, every R_j positive at lo and hi: sup over [lo, hi] of A_i equals
    max(A_i(lo), A_i(hi)) for every i.
- alias: thm_5_3_argmin_iff
  label: "Theorem 5.3"
  grade: matched
  back_translation: |
    Same hypotheses: a member minimises sup over [lo, hi] of A_i if and only if it minimises
    max(A_i(lo), A_i(hi)).
- alias: thm_5_3_calibration
  label: "Theorem 5.3"
  grade: side result
  back_translation: |
    For L > 0 and any psi, graph and clustering: psi S + L b_n^2 = L ((psi/L) S + b_n^2).
- alias: thm_5_3
  label: "Theorem 5.3"
  grade: matched
  back_translation: |
    n > 0, a finite nonempty family of clusterings, 0 < lo <= hi, R(c; x) = x S(c) + b_n(c)^2
    and oracle min over the family: a member minimises sup over x in [lo, hi] of R(c; x)/min R
    if and only if it minimises the larger of the two endpoint ratios. Finite upper endpoint
    only.
- alias: thm_5_3_infinite
  label: "Theorem 5.3"
  grade: matched
  back_translation: |
    Affine class with lo > 0, all a_j > 0 and c_j >= 0 (the design objective has this form): sup
    over x >= lo of A_i(x) = max(A_i(lo), a_i/min_j a_j). This is the infinite upper endpoint,
    the second term being the limit of the ratio; the argmin equivalence follows from the
    equality but is not stated.
- alias: thm_5_3_literal_xi_misranks
  label: "Theorem 5.3"
  grade: side result
  back_translation: |
    Two units joined by an edge: B*(one cluster; 1, 4) < B*(two singletons; 1, 4) while
    R(singletons; 4) < R(one cluster; 4), with R(c; x) = x S + b_n^2.
- alias: thm_B_1_bias
  label: "Theorem B.1"
  grade: side result
  back_translation: |
    For outcomes Y_i(d, w) with w drawn from a finite law independent of the coins: E tauhat_Y -
    tau(mu) equals the design bias of the mean outcomes mu_i(d) = E Y_i(d). No class assumption
    and no supremum.
- alias: thm_B_1_var
  label: "Theorem B.1"
  grade: side result
  back_translation: |
    Proof step (the finite-support case, from which the thm_B_1_worst aliases are derived).
    Outcomes driven by finite-support noise independent of assignment, means in M, E Y_i(d)^2 =
    g(E Y_i(d)), and |sum_{i != j} x_i x_j Cov(Y_i(d), Y_j(d))| <= delta sum_i x_i^2 Var Y_i(d).
    psiL < psiR, |psiL| <= psiR, 0 <= phi <= psiR - psiL,
    delta >= 0, g maximal at psiR on the
    range, g(psiR) - g(x) <= Lg (psiR - x),
    g(psiR) >= psiR^2, n > 0. T = psibar S + (4 g(psiR)
    - psibar)/n, kappa = ((18 Psi + Lg) phi m + delta g(psiR))/Psi^2. Every such model has Var
    <= T (1 + kappa); every such model whose means equal the paper's attaining mean outcome has
    Var >= T (1 - kappa). No existence of the latter is claimed.
- alias: thm_B_1_mse_finite
  label: "Theorem B.1"
  grade: side result
  back_translation: |
    Proof step (the finite-support case, from which the thm_B_1_worst aliases are derived).
    Same class and hypotheses and lambda >= 0, Tm = T + lambda phi^2 b_n^2. Every model has Var
    + lambda bias^2 <= Tm (1 + kappa); every model with the attaining means has |bias| = phi b_n
    and Var + lambda bias^2 >= Tm (1 - kappa). Finite-support noise only; no existence claim.
- alias: thm_B_1
  label: "Theorem B.1"
  grade: side result
  back_translation: |
    Proof step (the finite-support case, from which the thm_B_1_worst aliases are derived).
    Sequences with phi_n m_n to 0 and delta_n to 0 under the same hypotheses; c = (18 Psi + Lg +
    g(psiR))/Psi^2. For every eta > 0, eventually every model with finite-support noise has Var
    + lambda bias^2 <= Tm_n (1 + c eta), and every one with the attaining means has |bias| =
    phi_n b_n and Var + lambda bias^2 >= Tm_n (1 - c eta). No existence claim.
- alias: thm_B_1_worst_bias
  label: "Theorem B.1"
  grade: regularity
  back_translation: |
    Laws: any probability space, Y_i(d) in L^2, means mu in M, E Y_i(d)^2 = g(mu_i(d)), and
    |sum_{i != j} x_i x_j Cov(Y_i(d), Y_j(d))| <= delta sum_i x_i^2 Var Y_i(d); Y independent of the
    coins. (H): psiL is below psiR, |psiL| is at most psiR, phi is in [0, psiR - psiL], delta and Lg
    are nonnegative, there is at least one unit, and for x in [psiL, psiR]: g(x) is at least x^2 and
    at most g(psiR), and g(psiR) - g(x) is at most Lg (psiR - x).
    Under (H), the supremum over these laws of |E tauhat - tau| equals phi b_n.
- alias: thm_B_1_worst_finite
  label: "Theorem B.1"
  grade: regularity
  back_translation: |
    Same laws and (H), lambda >= 0. V = sup over laws of Var tauhat + lambda (E tauhat - tau)^2,
    T = 4 Psi^2 S + (4 g(psiR) - 4 Psi^2)/n + lambda phi^2 b_n^2 > 0. Then
    |V/T - 1| <= ((18 Psi + Lg) phi min(n, Nmax^2) + delta g(psiR))/Psi^2, with
    Nmax = max(1, max degree).
- alias: thm_B_1_mse_identity
  label: "Theorem B.1"
  grade: side result
  back_translation: |
    For every law in the class, Var tauhat + 1 (E tauhat - tau)^2 = E (tauhat - tau)^2, with E over
    the coins and the outcomes. (Added after the review, at the reviewer's suggestion.)
- alias: thm_B_1_worst
  label: "Theorem B.1"
  grade: regularity
  back_translation: |
    Sequences of graphs, clusterings, phi_n, delta_n with psiL, psiR, g, Lg, lambda fixed and (H)
    for every n. If phi_n min(n, Nmax_n^2) -> 0 and delta_n -> 0, then V_n/T_n -> 1. lambda = 0 is
    the worst-case variance and lambda = 1 the worst-case Var + bias^2, the mean squared error.
- alias: thm_het_bias_le
  label: "Theorem worst_case_heterogeneous"
  grade: matched
  back_translation: |
    Class H: local dependence, psiL_i <= mu_i(d) <= psiR_i, and the spillover bounds with phi
    alpha_i. b_alpha = (1/n) sum_i alpha_i (cut neighbours of i)/deg_i. If mu in H and phi
    alpha_i >= 0 then |bias| <= phi b_alpha.
- alias: thm_het_bias_attained
  label: "Theorem worst_case_heterogeneous"
  grade: side result
  back_translation: |
    For any psiR_i, phi, alpha_i, the outcome psiR_i - phi alpha_i (untreated neighbours of
    i)/deg_i has bias exactly -phi b_alpha. Membership in H is not part of the statement.
- alias: thm_het_var
  label: "Theorem worst_case_heterogeneous"
  grade: side result
  back_translation: |
    psiL_i < psiR_i, one of |psiL_i| <= |psiR_i| for all i or the reverse, 0 <= phi <= psiR_i -
    psiL_i, alpha_i in [0,1], n > 0, M a bound on the number of units dependent on any unit,
    pb_i = 2 max(|psiL_i|, |psiR_i|), Lh = (1/n^2) sum_k (sum_{i in k} pb_i)^2, e = 10 phi M
    (sum_i pb_i)/n^2. Every mu in H has |bias| <= phi b_alpha and Var <= Lh + e; some mu in H
    has |bias| = phi b_alpha and Var >= Lh - e. No uniform bound on the ranges.
- alias: thm_het_mse_rel
  label: "Theorem worst_case_heterogeneous"
  grade: matched
  back_translation: |
    Hypotheses of thm_het_var on ranges, signs, phi and alpha_i; lambda >= 0, K > 0, every n_k
    <= gamma n/K, 0 < low <= average of pb_i. With kappa = 40 gamma phi m/low and Bh = Lh +
    lambda phi^2 b_alpha^2: every mu in H has |bias| <= phi b_alpha, Var <= Lh (1 + kappa) and
    Var + lambda bias^2 <= Bh (1 + kappa); some mu in H has |bias| = phi b_alpha,
    Var >= Lh (1 -
    kappa) and Var + lambda bias^2 >= Bh (1 - kappa).
- alias: thm_het_mse_asymptotic
  label: "Theorem worst_case_heterogeneous"
  grade: matched
  back_translation: |
    Sequences satisfying the hypotheses of thm_het_mse_rel with constants gamma, low, lambda >=
    0 and limsup phi_n m_n <= eps. For every
    eta > 0 the conclusions of thm_het_mse_rel hold
    eventually with kappa = 40 gamma (eps+eta)/low. Only the average of pb_i is bounded, and
    only from below.
- alias: thm_het_mixed_sign
  label: "Theorem worst_case_heterogeneous"
  grade: side result
  back_translation: |
    Two units, no edges, one cluster, ranges [0,1] and [-1,0], alpha = 1, phi = 0: every mu in H
    has Var <= 1 while Lh = 4. The sign hypothesis is needed.
```

## Proof sketches

```yaml
- label: "Lemma 3.1"
  sketch: |
    For one unit, the estimation error is the expectation of Y = (D_i/p)(mu_i - m_i1) - ((1 -
    D_i)/(1 - p))(mu_i - m_i0), where m_i1 and m_i0 are the all-treated and all-control
    outcomes. The spillover restriction bounds |Y| pointwise by phi times the number of
    discordant neighbors over |N_i|, and the design expectation of that bound is phi times the
    share of neighbors in other clusters (abs_E_unit_sub_le). Summing with the triangle
    inequality gives phi b_n, for any p in (0, 1). Attainment uses a linear exposure outcome
    with no direct effect and spillover slope phi, whose bias is computed exactly
    (bias_linearOutcome_equal).
- label: "Lemma B.1"
  sketch: |
    Each summand depends only on the draws of the clusters that meet the unit's closed
    neighborhood (summand_congr). If two units' cluster sets are disjoint, the summands are
    functions of disjoint blocks of independent cluster draws, so they are independent
    (indepFun_prodDesign_of_depends_on_disjoint_blocks) and uncorrelated
    (Cov_prod_disjoint_zero). The independence alias is pairwise; the joint condition that a
    dependency graph needs is proved inside the Theorem 5.1 bound through
    Saturation.blockDepGraph.
- label: "Lemma B.2"
  sketch: |
    Write each summand as a base term, which uses the all-treated or all-control outcome, minus
    a remainder bounded by phi (remTerm). Expand the covariance bilinearly and bound each of the
    three cross terms by Cauchy-Schwarz (abs_cov_le_mul), with the base terms bounded by Psi.
    The total error is at most 2 Psi phi + phi^2.
- label: "Lemma 3.2"
  sketch: |
    The variance is 4/n^2 times the double sum of summand covariances. Independent pairs vanish,
    and on dependent pairs Lemma B.2 replaces each covariance by that of the base terms, so the
    variance is within 4 (2 Psi phi + phi^2) D / n^2 of the leading term V0, where D counts
    dependent pairs. The counts D <= n^2 and D <= 4 N_max^2 sum n_k^2 give the explicit relative
    error 17 phi min(n, N_max^2) / Psi, with no condition on K or cluster sizes. V0 is at most 4
    Psi^2 sum n_k^2 / n^2, and an explicit outcome (the paper's first branch or its negation)
    reaches V0 >= (2 Psi - phi)^2 sum n_k^2 / n^2. The asymptotic form applies the finite bound
    eventually, with locRate <= epsilon + eta. A one-unit counterexample (line1792_eq_false)
    shows that line 1792's equality fails for an isolated unit.
- label: "Theorem 3.3"
  sketch: |
    Add the finite variance bounds of Lemma 3.2 to lambda times the squared bias bound of Lemma
    3.1 (worstMSE_bounds). The lower bound uses one outcome that has |bias| = phi b_n and a
    leading variance term of at least (2 Psi - phi)^2 sum n_k^2 / n^2 (exists_attainer). When
    |psi_L| > psi_R, Lean obtains that outcome by negating the construction on the mirrored
    range, and it separately checks the paper's own second branch (worstOutcomeL_attains). The
    asymptotic form holds with remainder O(epsilon + o(1)).
- label: "Theorem 3.4"
  sketch: |
    When every unit has a neighbor, the Bernoulli design has b_n = 1 and surrogate MSE psi_bar /
    n + lambda phi^2. Subtracting the clustered surrogate and dividing by psi_bar gives an exact
    equivalence (rule_of_thumb_iff), which keeps the term -1/n. The printed condition is that
    inequality without -1/n, rewritten through gamma / K = sum n_k^2 / n^2 (gammaUnder_div), so
    it is sufficient and not necessary.
- label: "Theorem 4.1"
  sketch: |
    For the cluster membership matrix, the trace against the all-ones matrix is the sum of
    squared cluster sizes (trace_ones_member), and the trace against the row-normalized
    adjacency matrix counts within-cluster neighbor pairs, which gives the cut share
    (trace_normAdj_cut). The program value follows from the fact that the 2 by 2 matrix [[t, z],
    [z, 1]] is positive semidefinite exactly when z^2 <= t (posSemidef_two_iff), so the smallest
    feasible t is z^2. So for each clustering the program value is R_n(c; psi_bar / (lambda
    phi^2)), which is B*(c) divided by lambda phi^2 (worstMSE_eq_mul_sdpR). Division by a
    positive constant keeps the order, which gives the argmin equivalence over any set of
    clusterings (trace_program_argmin_iff).
- label: "SDP relaxation"
  sketch: |
    The member matrix of a clustering is a Gram matrix M M^T of the one-hot membership matrix,
    hence positive semidefinite (posSemidef_self_mul_conjTranspose). Its diagonal entries are 1
    and its entries lie in [0, 1], and together with the trace identities this makes it feasible
    with z = b_n and t = b_n^2. Its trace against the all-ones matrix is sum n_k^2, which is at
    least n^2/K by Cauchy-Schwarz and at most gamma n^2/K when every cluster has at most gamma
    n/K units, so the optional constraints hold too (memberGram_feasible_optional).
- label: "Approximation certificate"
  sketch: |
    Every clustering's Gram matrix is feasible for the relaxation, so the relaxation value v is
    at most the surrogate objective of any clustering that satisfies the constraint predicate P.
    Dividing the objective of the chosen clustering by v therefore bounds its ratio to the best
    one; the worst-MSE form multiplies through by lambda phi^2 (worstMSE_eq_mul_sdpR). For the
    form with a minimum over K, a clustering with K clusters is feasible for the K-th
    relaxation, so its objective is at least v_K and hence at least the smallest of the v_K
    (sdp_certificate_min). Under the cluster size bound, Cauchy-Schwarz and the size bound give
    n^2/K <= sum n_k^2 <= gamma n^2/K (memberGram_trace_bounds).
- label: "Lemma B.4"
  sketch: |
    Write F(t) = Phi((t - b)/nu) - Phi((-t - b)/nu), the probability that |b + nu Z| <= t, so
    F(chi) = 1 - alpha. The second term is nonnegative, so Phi((chi - b)/nu) >= 1 - alpha, which
    is the lower bound. For alpha <= 1/2 this gives chi >= b >= 0, so the second term is at most
    Phi(-(chi - b)/nu) = 1 - Phi((chi - b)/nu). Then 1 - alpha >= 2 Phi((chi - b)/nu) - 1, which
    is the upper bound.
- label: "Lemma B.5"
  sketch: |
    In the bias: for fixed t > 0 the coverage P(|b + nu Z| <= t) is strictly decreasing in b >=
    0, so the critical value must rise. This uses no condition on alpha. In the scale, for alpha
    <= 1/2: by Lemma B.4 the critical value c satisfies c >= b, so both endpoints (c - b)/nu >=
    0 and (c + b)/nu > 0 move inward when nu rises; coverage at c falls and the critical value
    rises. For alpha > 1/2 and b > 0, chi(b, nu) is close to b when nu is small. At t slightly
    below b a moderate nu gives coverage above 1 - alpha, because Phi((t - b)/nu) - Phi((-t -
    b)/nu) can be made close to 1/2 there (exists_scale_cdf_lt), so chi falls from near b to
    below t (chi_not_mono_scale).
- label: "Theorem 5.1"
  sketch: |
    Split on whether sd(tau_hat) is below a sigma_bar, with a = q_{1-alpha} sqrt(delta)
    (miss_le_max). Below it, the lower bound chi >= b + q sigma and Chebyshev give a miss
    probability at most delta. Above it, Rinott's Kolmogorov bound on the cluster dependency
    graph (blockDepGraph, with dependency degree at most (d+1)^2 s) and monotonicity of chi in
    bias and scale give at most alpha + 2 R (miss_le_normal). The rate N_max^8 / K -> 0 sends R
    to 0, so liminf coverage is at least 1 - alpha. Lean needs alpha < 1/2 because q_{1-alpha}
    must be positive; finding A shows that the statement fails without it.
- label: "Theorem 5.2"
  sketch: |
    chi is positively homogeneous, chi(c b, c nu) = c chi(b, nu) (chi_smul), and for alpha <=
    1/2 it is nondecreasing in |b| and in nu (chi_mono_bias, chi_mono_scale). Every model has
    bias at most b* and standard deviation at most sigma* sqrt(1 + kappa), so its length is at
    most sqrt(1 + kappa) times 2 chi(b*, sigma*); the attaining outcome of Lemma 3.2 gives the
    factor sqrt(1 - kappa) from below (ciLength_bounds). This replaces the paper's additive
    O(epsilon) step, which does not yield a relative error when sigma* -> 0. No condition on
    kappa is needed: when kappa >= 1 the lower factor is 0. The restriction alpha <= 1/2 is
    needed, because chi is not monotone in nu above it (chi_not_mono_scale).
- label: "Theorem 5.3"
  sketch: |
    Each design's objective is affine in xi, so the oracle minimum is concave and the regret
    ratio is at most its larger value at the two endpoints (regretRatio_le_max,
    oracleObj_interp). The worst regret over a finite interval is therefore the maximum of the
    two endpoint ratios, which gives the argmin equivalence. For an infinite upper endpoint the
    ratio tends to a_i / min_j a_j and the supremum is the maximum of that limit and the lower
    endpoint ratio (worstRegret_Ici_eq). The calibration B* = lambda phi^2 R(C; psi_bar /
    (lambda phi^2)) identifies xi, and a single-edge example shows that the inverted xi of line
    1082 changes the ranking (literal_xi_misranks).
- label: "Theorem B.1"
  sketch: |
    Outcomes are drawn from a finite noise law independent of the assignment (mixDesign), so the
    bias is that of the mean outcomes (bias_tauRand). The law of total variance (var_mixDesign)
    splits the variance into the Lemma 3.2 variance of the means and an expected noise variance.
    The noise variance is bounded by its diagonal part plus delta times itself, and the diagonal
    part combines with the leading term through an algebraic identity and the bounds on g
    (mainVar_add_noise_le, randVar_bounds). The lower bound holds for every model in the class
    whose means are the attaining outcome. For a general square-integrable law, the bias and
    variance of the estimator depend only on first and second moments (moments_eq), and mean plus
    a covariance square root times independent signs is a finite law with the same moments
    (exists_finite_match), so the finite bounds transfer (randObj_bounds). A law with the
    attaining means exists when x^2 <= g(x) on the range: put independent signs of size
    sqrt(g(mu) - mu^2) around the means (exists_worstLaw). The suprema follow
    (randWorstBias_eq, abs_randWorst_div_sub_one_le, randWorst_tendsto).
- label: "Theorem worst_case_heterogeneous"
  sketch: |
    The bias bound applies Lemma 3.1 unit by unit with spillover size phi alpha_i, and one
    explicit outcome attains it (hetOutcome), with the reversed sign case handled by negation.
    For the variance, write each summand as a base term bounded by psibar_i / 2 minus a
    remainder bounded by phi. On a dependent pair the covariance error is at most phi (psibar_i
    + psibar_j) / 2 + phi^2, and phi <= psibar_i for every i. Summing over pairs, with at most M
    units dependent on any unit, gives |Var - V0| <= 8 phi M (sum psibar_i) / n^2
    (abs_varHalf_sub_mainVar_het_le), and the attaining outcome has V0 >= L - 2 phi M (sum
    psibar_i) / n^2 (mainVar_hetOutcome_ge). Assumption 4 and the count of units within reach
    bound M by a multiple of min(n, N_max^2) gamma n / K (exists_dep_bound), and Cauchy-Schwarz
    gives L >= low^2 / K, so the error is at most kappa L with kappa = 40 gamma locRate / low
    (het_rel). The asymptotic form applies this eventually. A two-unit example shows that the
    sign condition is needed (mixed_sign_counterexample).
```
