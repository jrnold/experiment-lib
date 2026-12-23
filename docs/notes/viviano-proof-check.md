# Proof check: Viviano et al., "Causal clustering"

**Date:** 2026-12-23 (JRN-714). The check of v4 (2026-09-27 to 2026-12-22) is in `viviano-v4.md`.
**Source:** arXiv:2310.14983 v5 (2026-12-10), LaTeX `main_Dec2026_v4.tex` from the arXiv e-print. Line
numbers below refer to that file. Licence CC0 1.0.

Read from: LaTeX source

**Method.**

- Sections 2 to 4 and Appendix B were read by hand while formalizing them.
- Appendix C (Theorems C.2 to C.5), the minimax section, Lemmas B.1, B.4 and B.7, and the coverage and
  interval-length proofs were refereed separately, by hand and with scripts that compute the worst case
  exactly on small graphs (`~/data/experiment-lib/viviano-v5/appendix-check/report.md`).
- `tests/test_exact_viviano.py` enumerates the finite-sample statements in exact arithmetic.

## Summary

**Every numbered result of v5 is correct except Theorem 4.2, which needs `α ≤ 1/2`.** v5 is a
substantial rewrite. Its main theorem (3.2) no longer needs vanishing spillovers: v4 assumed
`φ̄ₙ min(n, N_max²)` small, while v5 lets `φ` stay fixed and gives the rate `K_n^{-1/2}`. Lean proves it, with
the explicit relative error `3 γ̄/√(λK)`.

The comparison with the best possible estimator (Theorem 3.5, Corollary 3.3, and Lemma B.3) is new in v5.
It is correct and proved in Lean, with the paper's constant `C = 1 + 16π²`, about 159, in the lower bound.
With that constant the remainder in Lean's explicit bound falls below 1 only when `K` exceeds about
`4·10⁶ γ̄⁴`, so it says nothing at usual experiment sizes. This is a property of the paper's constant, not of
the result: choosing the bandwidth optimally in `sampling_risk_ge` lowers the constant to about 10, and `K`
to about `1100 γ̄²` (computed in review, not in Lean).

1. **Theorem 4.2 prints no range for `α`** and is false for `1/2 < α < 1` (minor). Its proof fixes
   `α ≤ 1/2`, and Lean proves that case. The text after it says `χ` increases in both arguments, which also
   needs `α ≤ 1/2`.
2. **The remark on an unobserved network** names the wrong quantity and leaves the objective open (nit).
3. Three nits: Lemma B.1 states pairwise independence where joint independence is used, Theorem C.5's
   convention for an empty arm appears only in the proof, and there are typos.

**What v5 fixed.** Theorem 5.1 of v4 (now 4.1) states `α ∈ (0, 1/2)`. The wrong additive step in the
interval-length proof is gone. The variance estimator can no longer be negative. The saturation bias
counts only units with neighbors. The graph has no self-loops by assumption. The inverted `ξ` in the
regret section and the `φ̄` in the unobserved-network remark are corrected.

**What v5 dropped.** Random outcomes (v4's Theorem C.1, which the library calls B.1), endogenous effects
(Lemma C.6), v4's Lemma 3.2 on the worst-case variance alone, and Assumption 3 on vanishing spillovers.
Whatever the library had proved of these stays, untagged; `viviano-v4.md` has the findings, grades, and
sketches.

## Paper outline

Written on 2026-12-23 from the LaTeX. Statements are the source lines with TeX comments and leading
whitespace removed; the paper's macros are left unexpanded. Labels are the paper's own numbers, except
for the unnumbered definitions.

```yaml
estimand: "tau_n = (1/n) sum_i [Y_i(1) - Y_i(0)], the global average treatment effect"
settings:
  design-based:
    random: "the cluster treatment assignments only"
    fixed: "the graph A, the potential outcomes, and the clustering"
    law: "one independent Bernoulli(0.5) draw per cluster, copied to its units"
    results: ["Setup: notation and estimand", "Assumption 1", "Assumption 2", "Assumption 3", "Objective B_n", "Difference estimator", "Definition of b_n", "Lemma 3.1", "Theorem 3.2", "Corollary 3.1", "Theorem 3.3", "Definition 3.1", "Algorithm 1", "Theorem 3.4", "Algorithm 3", "Corollary 3.2", "Minimax risk", "Theorem 3.5", "Corollary 3.3", "Bias-aware interval", "Theorem 4.1", "Theorem 4.2", "Regret criterion", "Theorem 4.3", "Lemma B.1", "Lemma B.2", "Lemma B.3", "Lemma B.8", "Assumption 4", "Theorem C.1", "Theorem C.2", "Theorem C.4", "Theorem C.5"]
  saturation:
    random: "the cluster treatment probabilities and the unit treatments"
    fixed: "the graph A, the potential outcomes, and the clustering"
    law: "Assumption 5: each cluster draws q_0 or q_1 = 1 - q_0 with probability 1/2, then units are independent Bernoulli"
    results: ["Assumption 5", "Theorem C.3"]
  general-variables:
    random: "the variables X_1, ..., X_n of a dependency graph"
    fixed: "the bounds b_n and sigma_n"
    law: "a dependency graph in the sense of Ross (2011), Theorem 3.5"
    results: ["Lemma B.4"]
  critical-value:
    random: "nothing; chi(b, nu) is the (1 - alpha) quantile of |b + nu Z|, Z standard normal"
    fixed: "alpha, b, and nu"
    law: "none"
    results: ["Lemma B.5", "Lemma B.6", "Lemma B.7"]
results:
  - label: "Setup: notation and estimand"
    kind: "definition"
    source: "own"
    statement: |
      We consider a setting with $i \in \{1, \cdots, n\}$ units. Let $Y_i \in \mathbb{R}$ denote the observed outcome of interest for individual $i$, $D_i \in \{0,1\}$ denote a binary treatment assignment, and $\mathbf{D} \in \{0,1\}^n$ the vector of treatment assignments of each unit. Define $\mathbf{A}$ a symmetric adjacency matrix with $\mathbf{A}_{i,j} \in \{0,1\}, \mathbf{A}_{i,i} = 0$, and
      $
      Y_i(\mathbf{d}), \mathbf{d} \in \{0,1\}^n
      $
      the potential outcome as a function of the entire vector of treatment assignments, with $Y_i = Y_i(\mathbf{D})$. We implicitly condition on $\mathbf{A}$, observed to the researchers, and (unobserved) potential outcomes $Y(\mathbf{d})$ (taking therefore a design-based perspective), unless otherwise
      specified (see Remark \ref{rem:unobserved_a} for an extension with unobserved $\mathbf{A}$). We define
      $\mathcal{N}_i = \{j: \mathbf{A}_{i,j} = 1\}$ the set of individuals connected to $i$. To avoid dividing by zero, we define $|\mathcal{N}_i| = \sum_j \mathbf{A}_{i,j}$, with the convention that $0/0 = 0$.
      We focus on estimating the global average treatment effect (GATE),
      \begin{equation} \label{eqn:overall}
      \small
      \begin{aligned}
      \tau_n = \frac{1}{n} \sum_{i=1}^n \Big[Y_i(\mathbf{1}) - Y_i(\mathbf{0})\Big].
      \end{aligned}
      \end{equation}
    inherits: []
    depends_on: []
    readings:
      - choice: "degree of a unit with no neighbors"
        reading: "0/0 = 0, so such a unit contributes nothing to b_n and has no spillovers"
        evidence: "line 338 states the convention"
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
      \begin{ass}[Class of potential outcome functions] \label{ass:exposure_restriction} The potential outcomes $\mu = (\mu_1, \cdots, \mu_n) \in \mathcal{M}  = \otimes_{i=1}^n \mathcal{M}_i$ where $\mathcal{M}_i$ is the set such that $\mu_i(1, \cdot) \in \mathcal{M}_{1, i}, \mu_i(0, \cdot) \in \mathcal{M}_{0, i}$. For all $i \in \{1, \cdots, n\}$, $d \in \{0,1\}$, the function class $\mathcal{M}_{d,i}$ is the class of functions that include functions $\mu_i(d, \cdot)$ all satisfying condition (i) and (ii) below:
      \begin{itemize}
      \item[(i)] $\mu_i(d, \cdot)\in [\psi_L, \psi_R]$ for some constants $-\infty < \psi_L < \psi_R < \infty$. Write $\bar\psi:=4\max\{|\psi_L|,|\psi_R|\}^2$;
      \item[(ii)] for all $\mathbf{d}, \mathbf{d}' \in \{0,1\}^{|\mathcal{N}_i|}, d_i \in \{0,1\}$,  for some $0 < \phi \le \psi_R - \psi_L$
      \begin{equation} \label{eqn:interference}
      \small
      \begin{aligned}
      \Big|\mu_i(d_i, \mathbf{d}) - \mu_i(d_i, \mathbf{d}')\Big| & \le  \frac{\phi}{|\mathcal{N}_i|} \Big|\sum_{k \in \mathcal{N}_i} \Big(\mathbf{d}_k - \mathbf{d}_k'\Big)\Big|.
      \end{aligned}
      \end{equation}
      \end{itemize}
      \end{ass}
    inherits: ["Assumption 1"]
    depends_on: []
    readings:
      - choice: "what the Lipschitz condition compares"
        reading: "two neighbor assignments with the same own treatment; the bound is phi times the change in the share of treated neighbors, so mu_i depends on neighbors only through that share"
        evidence: "the absolute value is outside the sum in eq. eqn:interference"
  - label: "Assumption 3"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{ass}[Cluster designs] \label{ass:clusters} Let $\mathbf{A}$ and $\{Y_i(\mathbf{d})\}_{i \in \{1, \cdots, n\} \mathbf{d} \in \{0,1\}^n}$ be fixed (non-random). Assume that $\mathcal{C}_{ n}$ is a deterministic function of $\mathbf{A}$ and is such that the number of units in cluster $k$ is $n_k = \gamma_k \frac{n}{K_n}$ with $\max_k \gamma_k \le \bar{\gamma} < \infty$, for some $\bar{\gamma} < \infty$. Assume that $D_i = \tilde{D}_{c(i)}$ almost surely, for independent random variables $(\tilde{D}_1, \cdots, \tilde{D}_{K_n})$ where for $k \in \{1, \cdots, K_n\}$, $\tilde{D}_{k} \sim \mathrm{Bern}(0.5)$.
      \end{ass}
    inherits: []
    depends_on: []
    readings: []
  - label: "Objective B_n"
    kind: "definition"
    source: "own"
    statement: |
      Next, we introduce our main objective function. Denote $\mathbb{E}_{\mu, \mathcal{C}_n}[\cdot]$ the expectation for given potential outcome functions $\mu$ (conditional on $\mathbf{A}$) and choice of the clustering $\mathcal{C}_n$.
      For a given estimator $\hat{\tau}_n$, we write
      \begin{equation} \label{eqn:worst-case}
      \small
      \begin{aligned}
      \mathcal{B}_n(\mathcal{C}_{ n}, \lambda; \hat{\tau}_n) = \sup_{\mu \in \mathcal{M}} \left\{\mathbb{E}_{\mu, \mathcal{C}_n}\Big[\Big(\hat{\tau}_n - \mathbb{E}_\mu[\hat{\tau}_n]\Big)^2\Big] + \lambda \Big(\tau_{n,\mu} - \mathbb{E}_{\mu, \mathcal{C}_n}[\hat{\tau}_n]\Big)^2 \right\}, \qquad \lambda \ge 1
      \end{aligned}
      \end{equation}
      where the supremum is intended over $(\mu_i)_{i=1}^n$, and $\mathcal{M}$ is as in Assumption \ref{ass:exposure_restriction}. The user may specify $\lambda$, with $\lambda = 1$ our recommended default, corresponding to minimizing the MSE. Whenever clear from the context we will omit $(\mu,\mathcal{C}_n)$ in the subscript of the expectation operator. We also study minimizing the length of confidence intervals in Section \ref{sec:bias_aware_inferece}.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: []
    readings: []
  - label: "Difference estimator"
    kind: "definition"
    source: "own"
    statement: |
      \begin{equation} \label{eqn:estimatormain}
      \small
      \begin{aligned}
      \hat{\tau}_n^{\mathrm{D}} = \frac{2}{n} \sum_{i=1}^n \Big[D_i Y_i - (1 - D_i) Y_i  \Big]  = \frac{2}{n}\sum_{i=1}^{n}(2D_i - 1)Y_i.
      \end{aligned}
      \end{equation}
    inherits: ["Assumption 3"]
    depends_on: []
    readings: []
  - label: "Definition of b_n"
    kind: "definition"
    source: "own"
    statement: |
      \begin{equation}\label{eq:bn}
      \small
      \begin{aligned}
      b_n(\mathcal{C}_n) = \frac{1}{n}\sum_{i=1}^n\frac{1}{|\mathcal{N}_i|} \Big|\mathcal{N}_i \bigcap \Big\{j: c(i) \neq c(j)\Big\} \Big|
      \end{aligned}
      \end{equation}
      and $\Big\{j: c(i) \neq c(j)\Big\}$ denotes the set of units $j$ in a different cluster from unit $i$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma 3.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}[Worst-case bias] \label{lem:worst_case_bias}  Let Assumptions \ref{ass:first_order}, \ref{ass:exposure_restriction},  \ref{ass:clusters} hold. Then
      $
      \sup_{\mu \in \mathcal{M} } \Big|\tau_{n, \mu} - \mathbb{E}_\mu[\hat{\tau}_n^{\mathrm{D}}]\Big| = \phi b_n(\mathcal{C}_n).
      $
      \end{lem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Definition of b_n", "Difference estimator"]
    readings: []
  - label: "Theorem 3.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm} \label{thm:Bn_Bnstar} Suppose that Assumptions \ref{ass:first_order}, \ref{ass:exposure_restriction}, \ref{ass:clusters} hold.  Then as $K_n \rightarrow \infty, \lambda \ge 1$
      \begin{equation}\label{eqn:bound2}
      \small
      \begin{aligned}
      \frac{\mathcal{B}_n(\mathcal{C}_{ n}, \lambda; \hat{\tau}_n^{\mathrm{D}})}{ \mathcal{B}_n^*(\mathcal{C}_{ n}, \lambda)} = 1 + \mathcal{O}(K_n^{-1/2}), \qquad \mathcal{B}_n^*(\mathcal{C}_{ n}, \lambda) := \bar{\psi}\cdot \frac{1}{n^2} \sum_{k=1}^{K_n} n_k^2  + (\lambda \phi^2) \cdot b_n^2(\mathcal{C}_n).
      \end{aligned}
      \end{equation}
      \end{thm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Objective B_n", "Lemma 3.1", "Lemma B.2"]
    readings:
      - choice: "the constant in O(K_n^{-1/2})"
        reading: "uniform over graphs, clusterings, and phi, depending on gamma bar and lambda only"
        evidence: "line 526 defines O as uniform over the designs"
      - choice: "lambda"
        reading: "fixed, at least 1"
        evidence: "the theorem writes 'lambda >= 1' beside the limit"
  - label: "Corollary 3.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{cor}[Rule of thumb] \label{thm:thumb} Suppose that Assumptions \ref{ass:first_order},  \ref{ass:exposure_restriction}, \ref{ass:clusters} hold.  Let $\underline{\gamma} = \frac{1}{K_n} \sum_{k=1}^{K_n} \gamma_k^2$, where $\gamma_k = n_k K_n/n$. Suppose that each individual has at least one connection. Then
      $
      \frac{\mathcal{B}_n^{*}(\mathcal{C}_{\mathrm{B},n}, \lambda)}{\mathcal{B}_n^{*}(\mathcal{C}_{ n}, \lambda)} \ge 1 \quad  \text{ if }   \quad  (\lambda \phi^2/\bar{\psi})^{-1} \le \frac{K_n(1 -
      b_n(\mathcal{C}_n)^2) }{\underline{\gamma} }.
      $
      \end{cor}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Theorem 3.2"]
    readings:
      - choice: "which objective is compared"
        reading: "the surrogate B*, not the true worst case"
        evidence: "the display is in B*"
  - label: "Theorem 3.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm}[Trace-optimization program]
      \label{thm:opt1}
      Fix \(K\ge 2\), and let \(\mathfrak C_K \neq \emptyset\) denote the set of clusterings with \(K\) nonempty clusters with each cluster $k$ having size $n_k \le \bar{\gamma} n/K$ for given $\bar{\gamma}$ in Assumption \ref{ass:clusters}.
      A clustering \(c^\star\in\mathfrak C_K\) minimizes
      \(\mathcal B_n^*(\mathcal C_n,\lambda)\) if and only if
      \[
      \begin{aligned}
      \min_{c \in \mathfrak C_K,z,t}\quad
      &  \frac{\xi }{n^2} \mathrm{Trace}\left( \mathbf{1} \mathbf{1}_n^\top \mathbf{M}_c(K) \mathbf{M}_c(K)^\top \right)+ t, \\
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
    inherits: ["Assumption 3"]
    depends_on: ["Theorem 3.2"]
    readings:
      - choice: "the 'if and only if' and the display"
        reading: "c* minimizes B* over the class if and only if c*, with some (z, t), solves the displayed program"
        evidence: "the display is a program, not a condition"
      - choice: "K"
        reading: "fixed, with every cluster nonempty"
        evidence: "the definition of the class"
  - label: "Definition 3.1"
    kind: "definition"
    source: "own"
    statement: |
      \begin{defn}[Semi-definite convex relaxation]  Let
      \begin{equation}
      \label{eq:SDP}
      \small
      \begin{aligned}
      \underline R_{n,K}^{\mathrm{sdp}}(\xi)
      =
      \min_{\mathbf X,z,t}\quad
      &
      \frac{\xi }{n^2}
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
      \mathbf{X}_{ii}=1,\quad i=1,\ldots,n, \qquad  \mathbf{X}_{ij} \ge 0
      \quad i,j=1,\ldots,n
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
      \bar{\gamma} \frac{n^2}{K}.
      \end{aligned}
      \end{equation}
      \end{defn}
    inherits: ["Assumption 3"]
    depends_on: ["Theorem 3.3"]
    readings:
      - choice: "'min' in the relaxation"
        reading: "the infimum; no statement here needs it to be attained"
        evidence: "none is claimed"
  - label: "Algorithm 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{algorithm}[!ht]
      \caption{Semi-definite relaxation for Causal Clustering}
      \label{alg:1}
      \begin{algorithmic}[1]
      \Require Adjacency matrix \(\mathbf A\), smallest and largest number of clusters
      \(\underline K,\bar K\), parameter $\bar{\gamma}$ (default is $\bar{\gamma} = 10$), and calibration \(\xi=(\lambda\phi^2/\bar\psi)^{-1}\). Boolean ``$K$-constraint''.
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
      R_n(\widehat{\mathcal C}_{n,K};\xi)
      =
      \frac{\xi}{n^2}\sum_{k=1}^{K}\widehat n_k^2
      +
      b_n(\widehat{\mathcal C}_{n,K})^2 .
      $
      \State If the resulting clustering violates
      $1\leq n_k\leq\lfloor\bar\gamma n/K\rfloor$ for some $k$,
      apply constrained $K$-means imposing these restrictions.
      Denote the resulting clustering by $\widehat{\mathcal C}_{n,K}$.
      \end{algsubstates}
      \EndFor
      \State Denote the chosen clustering and the approximation error from discretization as
      \[
      \mathcal C_n^\star
      \in
      \arg\min_{\widehat{\mathcal C}_{n,K}:K\in\{\underline K,\ldots,\bar K\}}
      R_n(\widehat{\mathcal C}_{n,K};\xi), \qquad \Gamma_n := R_n(\mathcal{C}_n^\star;\xi)\Big/\min_{K\in\{\underline K,\ldots,\bar K\}}
      \underline R_{n,K}^{\mathrm{sdp}}(\xi).
      \]
      \State \textit{If} the optional constraints in Equation \eqref{eq:SDP} are not attained by $\mathcal{C}_n^\star$, re-run the algorithm with K-constraint set to true.
      \Return \(\mathcal C_n^\star\), and  $\Gamma_n$
      \end{algorithmic}
      \end{algorithm}
    inherits: []
    depends_on: ["Definition 3.1"]
    readings: []
  - label: "Theorem 3.4"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm}[Observable error bound]
      \label{thm:observable_approximation_error}
      Let \(\Gamma_n\) be the observed approximation error from discretization of the SDP solution reported by Algorithm \ref{alg:1} and \(\mathcal C_n^\star\) be the corresponding clustering returned by Algorithm
      \ref{alg:1}. Let $\xi = (\lambda \phi^2/\bar{\psi})^{-1}$. Let \(\bar{\mathfrak C}\) denote the set of clusterings with \(K \in \{\underline{K}, \cdots, \bar{K}\}\) nonempty clusters with each cluster $k$ having size $n_k \le \bar{\gamma} n/K$ for given $\bar{\gamma}$ in Assumption \ref{ass:clusters}.   Then
      $
      \frac{
      \mathcal B_n^*(\mathcal C_n^\star,\lambda)
      }{
      \min_{\mathcal C_n \in \bar{\mathfrak C}}
      \mathcal B_n^*(\mathcal C_n,\lambda)
      }
      \le
      \Gamma_n.
      $
      \end{thm}
    inherits: ["Assumption 3"]
    depends_on: ["Algorithm 1", "Definition 3.1"]
    readings:
      - choice: "existence of admissible clusterings"
        reading: "for each K in the searched range the class is nonempty"
        evidence: "Algorithm 1 returns a clustering for each K"
  - label: "Algorithm 3"
    kind: "definition"
    source: "own"
    statement: |
      \label{alg:clustering_tolerance}
      \small
      \begin{algorithmic}[1]
      \Require Inputs of Algorithm~\ref{alg:1} and relative tolerance \(\epsilon>0\).
      \State Apply the SDP and rounding steps of Algorithm~\ref{alg:1} for each admissible \(K\), enforcing \(1\le n_k\le\lfloor\bar\gamma n/K\rfloor\) in the \(K\)-means assignment step. Retain each \(\widehat{\mathcal C}_{n,K}\) and the best clustering \(\mathcal C_n^\star\).
      \State For each \(K\), initialize \(\underline R_{n,K}\gets
      \max\{\underline R_{n,K}^{\mathrm{sdp}}(\xi),\,\xi/K\}\).
      \While{\(R_n(\mathcal C_n^\star;\xi)>(1+\epsilon)\min_K\underline R_{n,K}\)}
      \State Choose a \(K\) attaining the smallest \(\underline R_{n,K}\). Start the MIQP of Theorem~\ref{thm:opt1} at the feasible clustering \(\widehat{\mathcal C}_{n,K}\).
      \Repeat
      \State Advance the solver. Retain any improvement to \(\widehat{\mathcal C}_{n,K}\) and update \(\mathcal C_n^\star\) accordingly.
      \State Raise \(\underline R_{n,K}\) if the solver reports a larger lower bound.
      \Until{\(R_n(\mathcal C_n^\star;\xi)\le(1+\epsilon)\underline R_{n,K}\)}
      \EndWhile
      \State \Return \(\mathcal C_n^\star\) and \(R_n(\mathcal C_n^\star;\xi)/\min_K\underline R_{n,K}\).
      \end{algorithmic}
    inherits: []
    depends_on: ["Algorithm 1"]
    readings:
      - choice: "a reported lower bound"
        reading: "any number at most the minimum of R_n over the class with K clusters"
        evidence: "line 910 defines the lower bounds this way"
  - label: "Corollary 3.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{cor}[$\epsilon$-optimality for refined Branch-and-Bound] \label{cor:epsilon} The solution of Algorithm \ref{alg:clustering_tolerance} satisfies $\frac{
      \mathcal B_n^*(\mathcal C_n^\star,\lambda)
      }{
      \min_{\mathcal C_n \in \bar{\mathfrak C}}
      \mathcal B_n^*(\mathcal C_n,\lambda)
      } \le 1 + \epsilon$.
      \end{cor}
    inherits: ["Assumption 3"]
    depends_on: ["Algorithm 3", "Theorem 3.4"]
    readings:
      - choice: "'the solution of Algorithm 3'"
        reading: "the clustering held when the stopping rule is met; termination is not claimed"
        evidence: "the proof starts 'At termination'"
  - label: "Minimax risk"
    kind: "definition"
    source: "own"
    statement: |
      \begin{equation} \label{eqn:minimax}
      \mathcal B_n^{\mathrm M}(\mathcal C_n,\lambda) = \inf_{\delta} \sup_{\mu \in \mathcal{M}} \left\{\mathbb{E}_{\mu, \mathcal{C}_n}\Big[\Big(\delta(\mathbf{D},\mathbf{Y}) - \mathbb{E}_\mu[\delta(\mathbf{D},\mathbf{Y})]\Big)^2\Big] + \lambda \Big(\tau_{n,\mu} - \mathbb{E}_{\mu, \mathcal{C}_n}[\delta(\mathbf{D},\mathbf{Y})]\Big)^2 \right\}
      \end{equation}
      where $\delta$ is any measurable function of the vectors of realized outcomes and treatments of all units $(\mathbf{D},\mathbf{Y})$ (and potentially of $\mathbf{A}$ and the clustering).
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: []
    readings:
      - choice: "measurable functions delta"
        reading: "every function of the assignments and the outcomes for the given graph and clustering"
        evidence: "line 937 lets delta depend on both"
  - label: "Theorem 3.5"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm}[Comparison with minimax solution]
      \label{thm:minimax_comparison}
      Suppose that Assumptions~\ref{ass:first_order},
      \ref{ass:exposure_restriction}, and~\ref{ass:clusters} hold. For $\eta\in[0,1]$, let $E_\eta$ be the event that,
      for every individual $i$ with neighbors outside her cluster, at least
      a fraction $(1-\eta)/2$ of those neighbors receive the treatment
      opposite to $D_i$. Write $p_\eta=\mathbb P_{\mathcal C_n}(E_\eta)$ and let
      \[
      U_n(\mathcal C_n,\lambda)
      =\frac{\lambda\phi^2 b_n^2(\mathcal C_n)}
      {\mathcal B_n^*(\mathcal C_n,\lambda)}
      \left[1-\max_{0\leq\eta\leq1}
      (1-\eta)^2\,\frac{p_\eta}{p_\eta+\lambda(1-p_\eta)}\right].
      \]
      Suppose that $\psi_L = -\psi_R$.
      Then, as $K_n\to\infty, \lambda \ge 1$,
      \[
      \small
      \begin{aligned}
      &1 -U_n(\mathcal{C}_n, \lambda)
      -\mathcal O(K_n^{-1/3})
      \le
      \frac{\mathcal B_n^{\mathrm M}(\mathcal C_n,\lambda)}
      {\mathcal B_n^*(\mathcal C_n,\lambda)}
      \le 1+\mathcal O(K_n^{-1/2}).
      \end{aligned}
      \]
      In addition, the term $U_n(\mathcal{C}_n, \lambda)$ can be computed in finite sample as a function of observables $\mathcal{C}_n, \mathbf{A}, \lambda, \phi$ and $\bar{\psi}$.
      \end{thm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Minimax risk", "Theorem 3.2", "Lemma B.3"]
    readings:
      - choice: "dependence of delta on the data"
        reading: "delta sees D and Y"
        evidence: "line 937"
  - label: "Corollary 3.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{cor}[Sharpness when outside neighbors are spread across clusters]
      \label{thm:minimax_gap_outside_neighbors}
      Let the conditions in Theorem \ref{thm:minimax_comparison} hold with fixed $\lambda \ge 1$. For a clustering
      $\mathcal C_n=\{c_1,\ldots,c_{K_n}\}$, define
      \[
      a_n(\mathcal{C}_n) =
      \max_{i:\,\mathcal N_i\setminus c(i)\ne\varnothing}
      \ \max_{k:\,c_k\ne c(i)}
      \frac{|\mathcal N_i\cap c_k|}{|\mathcal N_i\setminus c(i)|},
      \]
      with $a_n=0$ if all individuals have their neighbors in their own
      cluster. Thus $a_n$ is the largest share of an individual's outside
      neighbors who belong to a single other cluster.
      If $a_n\log n\to 0$, it follows that
      $\frac{\mathcal B_n(\mathcal C_n,\lambda;\hat{\tau}^{\mathrm M})}
      {\mathcal B_n^*(\mathcal C_n,\lambda)} \rightarrow 1$.
      \end{cor}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Theorem 3.5"]
    readings:
      - choice: "the numerator, printed with an undefined tau-hat^M"
        reading: "the minimax objective of eq. eqn:minimax"
        evidence: "the corollary bounds the ratio of Theorem 3.5, and tau-hat^M appears nowhere else"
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
      \beta_n(\mu) = \tau_{n,\mu} - \mathbb{E}_\mu[\hat{\tau}_n^{\mathrm{D}}], \quad \nu_n(\mu) = \sqrt{\mathbb{E}_\mu\left[\Big(\mathbb{E}_\mu[\hat{\tau}_n^{\mathrm{D}}] - \hat{\tau}_n^{\mathrm{D}}\Big)^2\right]}, \quad \sigma_{*,n}^2 =  \frac{\bar{\psi}}{n^2} \sum_{k=1}^{K_n} n_k^2.
      \end{aligned}
      $$
    inherits: []
    depends_on: ["Difference estimator"]
    readings: []
  - label: "Theorem 4.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm} \label{thm:inference1} Suppose that Assumptions \ref{ass:first_order}, \ref{ass:exposure_restriction}, \ref{ass:clusters} hold. Let $\mathcal{N}_{n, \max} := \max_i |\mathcal{N}_i| + 1 = o(K_n^{1/8})$.
      For any $\mu$ and sequences $\bar{b}_n, \bar{\sigma}_n$ such that $|\beta_n(\mu)| \le \bar{b}_n$, $\nu_n(\mu) \le \bar{\sigma}_n$, with $\bar{\sigma}_n^2 \ge \frac{\underline{h} + o(1)}{K_n}$ for some $\underline{h} > 0$, it follows that
      $
      \liminf_{n \rightarrow \infty} \mathbb{P}(\tau_{n, \mu} \in \mathcal{I}_{\ea}(\bar{b}_n, \bar{\sigma}_n)) \ge 1 - \alpha
      $ for $\alpha \in (0,1/2)$.
      \end{thm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Bias-aware interval", "Lemma B.1", "Lemma B.4"]
    readings: []
  - label: "Theorem 4.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm} \label{thm:worst_case_inference} Suppose that Assumptions \ref{ass:first_order}, \ref{ass:exposure_restriction}, \ref{ass:clusters} hold. Suppose in addition that $\frac1n\sum_j |\mathcal N_j|^3=O(1)$. Then as $K_n \rightarrow \infty$
      $$
      \small
      \begin{aligned}
      \lim_{n\rightarrow \infty} \frac{\sup_{\mu \in \mathcal{M}} |\mathcal{I}_{\ea}(\beta_n(\mu), \nu_n(\mu))|}{|\mathcal{I}_{\ea}^*|} = 1 + o(1), \quad
      |\mathcal{I}_{\ea}^*| = 2\left|\chi\Big(\phi b(\mathcal{C}_n), \sigma_{*,n}\Big)\right|
      \end{aligned}
      $$
      \end{thm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Bias-aware interval", "Lemma B.6", "Lemma B.8"]
    readings:
      - choice: "the range of alpha"
        reading: "0 < alpha <= 1/2"
        evidence: "line 2542, in the proof; the statement gives no range (finding 1)"
      - choice: "'lim = 1 + o(1)'"
        reading: "the limit is 1"
        evidence: "a limit has no remainder"
  - label: "Regret criterion"
    kind: "definition"
    source: "own"
    statement: |
      Specifically, for any feasible clustering $\mathcal C_n$, define its relative
      loss at a given value of $\xi = (\lambda \phi^2/\bar{\psi})^{-1}$ by the regret in terms of MSE-ratio for a given range of values $\xi \in [\underline{\xi}, \bar{\xi}]$
      $$
      \small
      \begin{aligned}
      \mathcal{A}_{\xi}(\mathcal{C}_n) := \frac{
      \frac{\xi}{n^2}\sum_{k=1}^{K_n}n_k^2
      +
      b_n(\mathcal C_n)^2
      }{
      \inf_{\widetilde{\mathcal C}_n}
      \left\{
      \frac{\xi}{n^2}\sum_{k=1}^{| \widetilde{\mathcal C}_n| }\widetilde n_k^2
      +
      b_n(\widetilde{\mathcal C}_n)^2
      \right\}
      },\qquad \bar{\mathcal{A}}(\mathcal{C}_n) = \sup_{\xi \in [\underline{\xi}, \bar{\xi}]} \mathcal{A}_{\xi}(\mathcal{C}_n)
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
      R_n(\widetilde{\mathcal C}_n;\xi).
      \end{aligned}
      $$
    inherits: []
    depends_on: ["Theorem 3.2"]
    readings: []
  - label: "Theorem 4.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm} \label{thm:adaptation_regret} Let $\mathcal{C}_n^\star \in \mathrm{arg} \min_{\mathcal{C}_n} \bar{\mathcal{A}}(\mathcal{C}_n)$ and $\infty > \bar{\xi} >\underline{\xi} > 0$. Then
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
    depends_on: ["Regret criterion"]
    readings:
      - choice: "the class of clusterings"
        reading: "a finite nonempty set"
        evidence: "the clusterings of n units are finite in number"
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
    inherits: ["Assumption 1", "Assumption 3"]
    depends_on: []
    readings:
      - choice: "independence"
        reading: "pairwise in the statement; the dependency graph at line 2517 needs independence from the whole set of non-neighbors, which the proof delivers"
        evidence: "lines 2512 to 2517"
  - label: "Lemma B.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}\label{lem:Bn_Bnstar_moments}
      Under Assumptions~\ref{ass:first_order}, \ref{ass:exposure_restriction},
      and~\ref{ass:clusters}, for every
      $\mu\in\mathcal M$,
      \[
      \mathbb E[H^2]\leq\phi^2 b^2+2m\phi^2 b,
      \qquad
      |\mathbb E[LH]|\leq 2\sqrt{\bar\psi}\,m\phi b .
      \]
      \end{lem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: []
    readings:
      - choice: "m, b, L, and H"
        reading: "m = max_k n_k/n, b = b_n, and L + H the decomposition of the estimation error at line 1717"
        evidence: "the proof of Theorem 3.2 defines them"
  - label: "Lemma B.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}[Sampling error under cluster randomization]
      \label{lem:minimax_comparison_sampling}
      Suppose that treatments are assigned according to
      Assumption~\ref{ass:clusters}. For each cluster $k$, we observe
      $\tilde D_k$ and $x_{k,\tilde D_k}$ for an unknown pair
      $x_{k0},x_{k1}\in\{0,1\}$. For any fixed nonnegative weights $\zeta_k$, define
      $\bar\tau(x)$, $Q$ and $\zeta_*$ as above. Then every estimator $\delta$
      based on these observations satisfies
      \[
      \sup_x\mathbb E_{\mathcal C_n}\bigl[(\delta-\bar\tau(x))^2\bigr]
      \geq Q-C(\zeta_*Q)^{2/3}
      \]
      for a universal constant $0 < C < \infty$.
      \end{lem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Minimax risk"]
    readings: []
  - label: "Lemma B.4"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}\label{thm:CBA_CLT}
      Let $X_1, \ldots, X_n$ be a set of random variables whose dependency graph has degree $g_i$ for variable $X_i$, with the dependency graph as denoted in Theorem 3.5 in \cite{ross2011fundamentals}.
      Let $g_{\max} = \max_{i}g_i + 1$. Assume that
      $\max_{i}|X_i|\le B,$
      for some constant $B$ that does not depend on $n$, and
      $\left|\frac{1}{n} \sum_{i=1}^{n}\E[X_i]\right|\le b_n, \quad \Var\lb \frac{1}{n} \sum_{i=1}^{n}X_i\rb \le \sigma_n^2,$
      for some deterministic sequences $b_n, \sigma_n$ that depend on $n$. Further assume that, as $n\rightarrow \infty$,
      \begin{equation}
      \label{eq:rate_mmax}
      \frac{1}{\sigma_n^3} \frac{g_{\max}^2}{n^2} + \frac{1}{\sigma_n^2} \frac{g_{\max}^{3/2}}{n^{3/2}} = o(1).
      \end{equation}
      Then
      $\liminf_{n\rightarrow \infty}\P\lb \left|\frac{1}{n} \sum_{i=1}^{n}X_i\right|\le \chi(b_n, \sigma_n)\rb\ge 1- \alpha$ for $0 < \alpha < 1/2$.
      \end{lem}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma B.5"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}\label{lem:upper_lower_bound}
      For $b,\nu\geq 0$,
      $
      b+q_{1-\alpha}\nu\leq\chi(b,\nu)\leq b+q_{1-\alpha/2}\nu .
      $
      \end{lem}
    inherits: []
    depends_on: ["Bias-aware interval"]
    readings:
      - choice: "alpha"
        reading: "0 < alpha <= 1/2"
        evidence: "fixed at line 2542 for the subsection"
  - label: "Lemma B.6"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}\label{lem:monotonicity}
      $\chi(b,\nu)$ is nondecreasing in each argument for $b,\nu\geq0$.
      \end{lem}
    inherits: []
    depends_on: ["Lemma B.5"]
    readings:
      - choice: "alpha"
        reading: "0 < alpha <= 1/2"
        evidence: "fixed at line 2542"
  - label: "Lemma B.7"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}\label{lem:lipschitz}
      $\chi(b,\nu)$ is Lipschitz in $(b,\nu)$ on $[0,\infty)^2$ with a
      constant $L_\alpha$ that depends only on $\alpha$.
      \end{lem}
    inherits: []
    depends_on: ["Lemma B.5"]
    readings:
      - choice: "alpha"
        reading: "0 < alpha <= 1/2"
        evidence: "fixed at line 2542"
  - label: "Lemma B.8"
    kind: "result"
    source: "own"
    statement: |
      \begin{lem}\label{lem:ci_variance_degree}
      Under Assumptions~\ref{ass:first_order}, \ref{ass:exposure_restriction},
      and~\ref{ass:clusters}, for every $\mu\in\mathcal M$,
      \[
      \nu_n^2(\mu)\leq \sigma^2+2\sqrt{\bar\psi}\,m B
      +m\phi^2\left(b\,\frac1n\sum_{j=1}^n|\mathcal N_j|^3\right)^{1/2}.
      \]
      \end{lem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: []
    readings: []
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{ass} \label{ass:exposure_restriction_heterogeneous} The potential outcomes $\mu = (\mu_1, \cdots, \mu_n) \in \mathcal{M}  = \otimes_{i=1}^n \mathcal{M}_i$ where $\mathcal{M}_i$ is the set such that $\mu_i(1, \cdot) \in \mathcal{M}_{1, i}, \mu_i(0, \cdot) \in \mathcal{M}_{0, i}$. For all $i \in \{1, \cdots, n\}$, $d \in \{0,1\}$, the function classes $\mathcal{M}_{d,i}$ is the class of functions that include $\mu_i(d,\cdot)$ all satisfying (i) and (ii) below:
      \begin{itemize}
      \item[(i)] $\mu_i(d, \cdot)\in [\psi_{Li}, \psi_{Ri}]$ for some $-\infty < \psi_{Li} < \psi_{Ri} < \infty$;
      \item[(ii)] for all $\mathbf{d}, \mathbf{d}' \in \{0,1\}^{|\mathcal{N}_i|}, d \in \{0,1\}$, for some (unknown) $\alpha_i \in [\underline{\alpha},1], \underline{\alpha} > 0$, with $\max_i \alpha_i = 1$,
      \begin{equation} \label{eqn:interference_heterogeneous}
      \small
      \begin{aligned}
      \Big|\mu_i(d, \mathbf{d}) - \mu_i(d, \mathbf{d'})\Big| & \le \phi \frac{\alpha_i}{|\mathcal{N}_i|} \Big|\sum_{k \in \mathcal{N}_i} \Big(\mathbf{d}_k - \mathbf{d}_k'\Big)\Big|,
      \end{aligned}
      \end{equation}
      for some $\phi \le \min_{i}\{\psi_{Ri} - \psi_{Li}\}$.
      \end{itemize}
      \end{ass}
    inherits: ["Assumption 1"]
    depends_on: []
    readings: []
  - label: "Theorem C.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm}\label{thm:worst_case_heterogeneous}
      Suppose that Assumptions~\ref{ass:first_order}, \ref{ass:clusters},
      and~\ref{ass:exposure_restriction_heterogeneous} hold, with
      $(\alpha_i)_{i=1}^n$ fixed in the definition of $\mathcal M$. Then
      \[
      \sup_{\mu\in\mathcal M}
      \left|\tau_{n,\mu}-\mathbb E_\mu[\hat\tau_n^{\mathrm D}]\right|
      =\phi b_{n,\alpha}(\mathcal C_n),\qquad
      b_{n,\alpha}(\mathcal C_n)
      =\frac1n\sum_{i=1}^n
      \alpha_i\frac{|\mathcal N_i\setminus c(i)|}{|\mathcal N_i|}.
      \]
      Suppose further that $|\psi_{Ri}|\geq|\psi_{Li}|$ for all $i$, or that
      $|\psi_{Li}|\geq|\psi_{Ri}|$ for all $i$. Let
      $\bar\psi_i=2\max\{|\psi_{Ri}|,|\psi_{Li}|\}$ being uniformly bounded and assume that
      $\underline\psi\leq n^{-1}\sum_{i=1}^n\bar\psi_i\leq\bar\psi$ for
      constants $0<\underline\psi<\bar\psi<\infty$. Then as $K_n\to\infty$, the worst-case MSE satisfies
      \[
      \sup_{\mu\in\mathcal M}
      \mathbb E_\mu[(\hat\tau_n^{\mathrm D}-\tau_{n,\mu})^2]
      =
      \left\{\phi^2 b_{n,\alpha}(\mathcal C_n)^2
      +\frac{1}{n^2}\sum_{k=1}^{K_n}
      \left(\sum_{i\in c_k}\bar\psi_i\right)^2\right\}
      \big(1+\mathcal O(K_n^{-1/2})\big).
      \]
      \end{thm}
    inherits: ["Assumption 1", "Assumption 3", "Assumption 4"]
    depends_on: ["Theorem 3.2"]
    readings:
      - choice: "'uniformly bounded' for psi bar_i"
        reading: "one constant bounds psi bar_i for every i and n"
        evidence: "the usual meaning; the proof uses max_k s_k = O(1/K_n)"
  - label: "Theorem C.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm}[Worst-case MSE of the trimming estimator]
      \label{thm:weighted_estimator}\label{thm:worst_case_mse_trimming}
      Let Assumptions~\ref{ass:first_order}, \ref{ass:exposure_restriction}
      and~\ref{ass:clusters} hold.
      Then, as $K_n\to\infty$, for $\lambda\geq1$,
      \[
      \frac4{19}-\mathcal O\big((\lambda K_n)^{-1/2}\big)
      \ \leq\
      \frac{\mathcal B_n(\mathcal C_n,\lambda;\hat\tau_n^w)}
      {\mathcal B_n^*(\mathcal C_n,a,\lambda)}
      \ \leq\ 1+\mathcal O\big((\lambda K_n)^{-1/2}\big).
      \]
      \end{thm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: []
    readings: []
  - label: "Assumption 5"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{ass}[Treatment assignments]\label{ass:arbitrary_treatments}
      Fix $0<q_0<1/2<q_1<1$ with $q_0+q_1=1$. Independently across clusters,
      $p_k$ equals $q_0$ or $q_1$ with probability $1/2$ each. Conditional on
      $(p_1,\ldots,p_{K_n})$, the assignments $D_1,\ldots,D_n$ are independent,
      with $D_i\sim\mathrm{Bern}(p_{c(i)})$.
      \end{ass}
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem C.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm}\label{thm:saturation}
      Suppose that Assumptions~\ref{ass:first_order},
      \ref{ass:exposure_restriction}, and~\ref{ass:clusters} hold, with
      treatment assigned according to Assumption~\ref{ass:arbitrary_treatments}.
      Let
      \[
      b_{n,q}(\mathcal C_n)
      =(q_1-q_0)^2 b_n(\mathcal C_n)
      +\frac{4q_0q_1}{n}\sum_{i=1}^n
      \mathbf 1\{\mathcal N_i\ne\varnothing\}.
      \]
      Then
      as $K_n\to\infty$, the worst-case MSE satisfies
      \begin{equation}\label{eq:saturation_mse}
      \begin{aligned}
      &\sup_{\mu\in\mathcal M}
      \mathbb E_\mu[(\hat\tau_n^{\mathrm{D}}(\mathcal C_n)-\tau_{n,\mu})^2] =
      \left\{\phi^2 b_{n,q}(\mathcal C_n)^2+
      \bar\psi\left[(q_1-q_0)^2\sum_{k=1}^{K_n}\frac{n_k^2}{n^2}
      +\frac{4q_0q_1}{n}\right]\right\}
      \big(1+\mathcal O(K_n^{-1/2})\big).
      \end{aligned}
      \end{equation}
      \end{thm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 5"]
    depends_on: []
    readings: []
  - label: "Theorem C.4"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm}\label{thm:variance_estimator}
      Suppose that Assumptions~\ref{ass:first_order}, \ref{ass:exposure_restriction},
      and~\ref{ass:clusters} hold, $K_n\to\infty$, and
      $\mathcal N_{n,\max}=o(K_n^{1/8})$. Then $\delta_n=o(K_n^{-1})$ and,
      for every sequence of potential outcomes in $\mathcal M$,
      $
      \mathbb P_{\mu,\mathcal C_n}\!
      \left\{\hat\sigma_{\mathrm C}^2(\mathcal C_n)\geq\nu_n^2(\mu)\right\}
      \longrightarrow1 .
      $
      For any fixed $0<\alpha<1/2$, the ex post bias-aware interval
      \[
      \mathcal I_{\ep}
      =\left[\hat\tau_n^{\mathrm D}\ \pm\
      \chi\!\left(\phi b_n(\mathcal C_n),
      \sqrt{\hat\sigma_{\mathrm C}^2(\mathcal C_n)}\right)\right]
      \]
      satisfies $\liminf_n\mathbb P_{\mu,\mathcal C_n}
      (\tau_{n,\mu}\in\mathcal I_{\ep})\geq 1-\alpha$.
      \end{thm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Lemma B.1", "Theorem 4.1"]
    readings: []
  - label: "Theorem C.5"
    kind: "result"
    source: "own"
    statement: |
      \begin{thm}[Worst-case MSE of the standardized difference in means]
      \label{thm:standardized_difference}
      Suppose that Assumptions~\ref{ass:first_order}, \ref{ass:exposure_restriction},
      and~\ref{ass:clusters} hold with $\psi_L = -\psi_R$. For each fixed $\lambda\geq1$, as $K_n\to\infty$,
      \[
      \frac{\mathcal B_n(\mathcal C_n,\lambda;\hat\tau_n^{\mathrm{DM}})}
      {V_n(\mathcal C_n)+\lambda\phi^2 b_n^2(\mathcal C_n)}
      =1+\mathcal O(K_n^{-1/2}).
      \]
      \end{thm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: []
    readings:
      - choice: "an empty arm"
        reading: "its mean is set to 0"
        evidence: "lines 3564 to 3565, in the proof"
symbols:
  - name: "psi bar"
    meaning: "4 max{|psi_L|, |psi_R|}^2 (Assumption 2); in Theorem C.1 psi bar_i = 2 max{|psi_Li|, |psi_Ri|} is on the outcome scale, and psi bar without a subscript bounds their mean"
  - name: "xi"
    meaning: "(lambda phi^2 / psi bar)^{-1} (line 647)"
  - name: "B_n and B_n star"
    meaning: "B_n is the supremum of variance plus lambda times squared bias; B_n star is its closed-form surrogate in Theorem 3.2"
  - name: "gamma bar and gamma underline"
    meaning: "gamma bar bounds gamma_k = n_k K_n / n (Assumption 3); gamma underline is the mean of gamma_k^2 (Corollary 3.1)"
  - name: "N_n,max"
    meaning: "max_i |N_i| + 1 in Theorem 4.1; Lean uses max{1, max_i |N_i|}, which is no larger, so its rate condition is implied"
```

## Findings

### 1. Theorem 4.2 omits `α ≤ 1/2` (minor)

The statement (lines 1074 to 1082) gives no range for `α`. "Fix `0 < α ≤ 1/2`" appears only at line 2542, in
the proof. The theorem is false for every `1/2 < α < 1`. Take `n/2` disjoint edges with singleton clusters,
outcomes in `[−1, 1]`, `φ = c/√n` for a constant `c`, and `μ_i(d) = φ(d_partner − 1/2)`. Then `b_n = 1`,
`|bias| = φ`, `Var τ̂ = 2φ²/n`, and `σ_* = 2/√n`. By homogeneity this outcome's interval length over `|I*|` is
`χ(c, c√(2/n))/χ(c, 2)`, which tends to `c/χ(c, 2)`. That exceeds 1 exactly when `P(|c + 2Z| ≤ c) = Φ(c) − 1/2`
exceeds `1 − α`, that is when `Φ(c) > 3/2 − α`. Such a `c` exists for every `α > 1/2`. The theorem says that
the supremum tends to 1. The model with the small variance has the longer interval.

With `c = 1` and `α = 0.9` the ratio is 2.88 at `n = 100` and 3.45 at `10⁴`, but `c = 1` works only for
`α > 0.659`. With `c = 10` the limit is 1.005 at `α = 0.51` and 1.053 at `α = 0.6`.

The referee found a second counterexample with `φ` fixed: singleton clusters, `φ = 2`, and `√K/2` linked
pairs among isolated units give ratios of 1.197, 2.390, and 4.752 at `K = 10⁸` for `α` = 0.6, 0.8, and 0.9.
This one works only for `α` above about 0.523.

Evidence: hand derivation, moments enumerated exactly, `χ` computed numerically
(`test_v5_theorem_4_2_above_half`). The cause, that `χ(b, ·)` is not increasing for `α > 1/2`, is proved in Lean
(`chi_not_mono_scale`), which also refutes the unqualified sentence at line 1088. For `α ≤ 1/2` Lean proves
the theorem (`worstLen_tendsto`). It is minor because nobody reports an interval with coverage below 1/2.

### 2. The remark on an unobserved network (nit)

Lines 572 to 575 say that "the worst-case expected bias is replaced by `φ² E_A[b_n²]`". That is the expected
worst-case squared bias. If the outcomes are chosen after the network is drawn, the formula is right,
because Theorem 3.2 applies network by network with a uniform error. If one outcome model must serve
every network, it is only an upper bound: in an exact example the criterion tends to 0.625 of it. The
remark does not say which is meant. Evidence: exact computation (`appendix-check/unobserved_A.py`).

### 3. Smaller points

- **Lemma B.1 (nit).** The statement gives pairwise independence. The dependency graph used at line 2517
  needs independence from the whole set of non-neighbors. It holds, because the units read disjoint sets
  of cluster draws, and Lean proves it inside `thm_4_1_kolmogorov`.
- **Theorem 3.3 (nit).** The "if and only if" is followed by a program, not a condition. Lean reads it as
  "`c★` solves the program".
- **Corollary 3.1 (remark).** The printed rule is sufficient, not necessary: the exact comparison keeps a
  `−ψ̄/n` term (`rule_of_thumb_iff`).
- **Theorem 3.4 (remark).** The certificate is relative to the surrogate `B*`. Without the optional
  constraints it covers every clustering, and can be loose.
- **Corollary 3.3 (nit).** The numerator is printed `B_n(C, λ; τ̂^M)`, and `τ̂^M` is never defined. It is read
  as the minimax objective of line 935.
- **Text after Corollary 3.3 (nit).** Line 1018 says that a "(potentially very slowly) growing degree" is
  enough. The condition it rests on needs the degree to grow faster than `log n`. Whether slower growth
  fails was not checked.
- **Theorem C.2 (remark).** The constant `4/19` is valid; it can't be raised above `1/4`, by an explicit
  sequence with ratio 0.2500002 at `K = 4·10⁶` (computation).
- **Theorem C.3 (remark).** The constant in `O(K_n^{-1/2})` depends on `q₀`. At `q₀ = 1/100` the ratio is still
  0.688 at `K = 1024`.
- **Theorem C.4 (remark).** At moderate `K` the coverage guarantee comes from the added term `δ_n`, and small
  designs can undercover: four isolated units with outcome 1 on every unit have coverage 0.875 at
  `α = 0.05`.
- **Theorem C.5 (nit).** An empty arm's mean is set to 0, which only the proof says (lines 3564 to 3565).
- **Minimax design section (nit, remark).** Line 3052 allows `φ = 0`, which Assumption 2 excludes and at which
  the count of functions is `4ⁿ`, not `16ⁿ`. `|G|` (lines 3069 to 3071) counts indices, not distinct constraints.
- **Typos.** Line 1078, "lim = 1 + o(1)"; line 2524, `η` for the theorem's `h`; line 2919, `p_c(i)`.

## Results

| Result | Verdict | Checked by | Lean |
| --- | --- | --- | --- |
| Lemma 3.1, worst-case bias `φ b_n` | Correct | Lean; enumeration | `abs_bias_le_lip`, `exists_abs_bias_eq_lip` |
| Theorem 3.2, worst-case objective | Correct | Lean; enumeration | `worstObj_isBigO`, `abs_worstObj_div_sub_one_le` |
| Corollary 3.1, rule of thumb | Correct | Lean; hand | `rule_of_thumb_paper`, `rule_of_thumb_iff` |
| Theorem 3.3, trace program | Correct | Lean | `trace_program_admissible` |
| Theorem 3.4, observable error bound | Correct | Lean | `observable_error_bound`, `sdpValue_le`, `memberGram_feasible_optional` |
| Corollary 3.2, `ε`-optimality | Correct | Lean; enumeration | `branch_and_bound_optimality` |
| Theorem 3.5, comparison with the minimax estimator | Correct | Lean; enumeration of `U_n` | `minimax_comparison_measurable`, `ratio_bounds` |
| Corollary 3.3, spread-out neighbors | Correct, with a typo | Lean; enumeration | `minimax_ratio_tendsto_one_measurable` |
| Lemma B.3, sampling lower bound | Correct | Lean | `sampling_lemma` |
| Theorem 4.1, coverage | Correct | Lean; hand | `coverage_liminf` |
| Theorem 4.2, interval length | Correct for `α ≤ 1/2` (finding 1) | Lean; computation | `worstLen_tendsto`, `worstLen_bounds` |
| Theorem 4.3, regret | Correct | Lean | `sdpR_regret_argmin_iff`, `worstRegret_eq` |
| Lemma B.1 | Correct, small gap | Lean; enumeration | `indepFun_summand` |
| Lemma B.2 | Correct | Lean; enumeration | `E_spillPart_sq_le`, `abs_E_linPart_mul_spillPart_le` |
| Lemmas B.5, B.6 | Correct | Lean | `chi_mem_Icc_of_nonneg`, `chi_mono` |
| Lemma B.8 | Correct | Lean; enumeration | `varHalf_le_degree` |
| Theorem C.1, unit-specific ranges | Correct | Lean; enumeration | `hetWorstObj_isBigO`, `abs_hetWorstObj_div_sub_one_le` |
| Lemmas B.4, B.7; Theorems C.2 to C.5 | No error found | hand; computation | not formalized |

## Assumption ledger

Hypotheses of the Lean theorems that the paper does not state, or states differently.

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 4.2 | `0 < α ≤ 1/2` | `χ` must increase in `ν` | Omitted by the statement; false without it (finding 1), so the verdict is `corrected` |
| Theorem 4.1 | `N_max` is `max{1, max_i |N_i|}` | The rate condition | No larger than the paper's `max_i |N_i| + 1`, so weaker |
| All results in the class | `0 ≤ φ` in place of `0 < φ` | None | Weaker than Assumption 2 |
| Every asymptotic result | Each population is nonempty | Division by `n` | Presupposed by the setting |
| Theorem 3.4, Corollary 3.2 | Every `K` in the searched range is positive, and in Theorem 3.4 has an admissible clustering | `Γ_n` is a ratio of positive numbers | Implied by the algorithms, which return one clustering for each `K` |
| Corollary 3.2 | `ε > 0`, `ψ̄ > 0`, `λφ² > 0` | `ξ` is defined and positive | Stated in the algorithm and the setting |
| Corollary 3.1, Theorems 3.3 and 3.4 | `ψ̄ > 0`, `λφ² > 0` | `ξ = ψ̄/(λφ²)` is defined and positive | Presupposed by `ξ` |
| Theorem 4.3 | A finite nonempty family of clusterings | The minimum exists | Implied by finite `n` |
| Theorem C.1 | One bound on every `ψ̄_i` | The cross term | The paper's "uniformly bounded" |
| Theorem 3.5, Corollary 3.3 | `φ` may vary with `n`, and in Theorem 3.5 so may `λ`; `φ = 0` is allowed | None | Weaker than the paper |

## What is not formalized, and why

- **Algorithm 1** is a heuristic; its guarantee is Theorem 3.4.
- **Lemma B.4** for general variables. Theorem 4.1 needs it only for `τ̂`, which Lean proves at finite `n`.
- **Lemma B.7**, that `χ` is Lipschitz. The paper uses it for Theorem 4.2, which Lean proves from
  `χ(cb, cν) = c χ(b, ν)`.
- **Theorems C.2 to C.5** (trimming, saturation, variance estimation, and the standardized difference in
  means). They were refereed and no error was found; no upstream tool is claimed to be missing.


## Upstream search

Logs in `~/data/experiment-lib/logs/upstream-search/`: `2026-12-21-viviano-rederiv{2,3}.txt`,
`2026-12-21-viviano-fixes.txt`, and `2026-12-23-viviano.txt`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| `χ` as a quantile of `\|b + νZ\|`, and its homogeneity | present, not used | TauCeti `Probability/Distributions/FoldedNormal/Quantile.lean`, found after `chi` was written; every statement here is in terms of `chi` |
| Monotonicity of `χ` in `b` and `ν` | partial | The same file has monotonicity in the level, not in the location or the scale. Proved in `Chi.lean` |
| Berry–Esseen bound for a dependency graph | present, used | Causalean's `DepGraph.abs_map_depSum_Iic_sub_le` (`Mathlib/Probability/SteinMethod/DepGraphCLT.lean`, Rinott's theorem), applied in `kolmogorov_tauHat` |
| Semidefinite relaxation of a clustering problem | partial | PaperLib `Optimization/Combinatorial/MaxCutSDP.lean` treats max-cut |
| Regret ratio of an affine family is largest at an endpoint | partial, not used | PaperLib `quasiconvexOn_div_of_convexOn_concaveOn` (`Optimization/NonsmoothOptimization/StrongQuasiconvex.lean`) and Mathlib's `quasiconvexOn_iff_le_max` give the endpoint bound for one ratio, once the minimum over the family is shown concave. `Regret.lean` predates the find and proves the bound directly by a short argument, together with the argmin claim. Found in review |
| Moments of products of independent signs (Lemma B.2) | present, not used | TauCeti `expect_walsh_mul_walsh` (`Analysis/Fourier/BooleanCube/Walsh.lean`), on its own cube; the statements here are about `FiniteDesign`, where the computation is short (`FairCoins.lean`). Found in review |
| Hoeffding's inequality (Corollary 3.3) | present, used | Mathlib `Probability/Moments/SubGaussian.lean`, `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` |
| Van Trees inequality (Lemma B.3) | present, not used | PaperLib `InformationTheory.vanTrees_inequality_of_psi` (`InformationTheory/FisherInformation/VanTrees.lean`) bounds the error for any differentiable function of the parameter. Projecting the effect on the parameter and the data, then a triangle inequality, gives Lemma B.3 with `C = 5/4 + 16π²` (by hand and numerically, in review). The direct proof is kept because it gives the paper's constant `1 + 16π²`. Terms and log: `2026-12-23-viviano-v5-minimax-review.txt` |
| Two-point minimax lower bounds | partial | PaperLib `two_hypotheses_tv_lower_bound` and `le_cam_estimatorRisk_add_ge_tv`, TauCeti `minimaxRisk_ge_of_tvDist`, and cslib-frontier `leCam_measure_add_ge` bound one risk by a distance between two laws. None gives the factor `p/(p + λ(1 − p))` or adds to the sampling term. Same log |
| Minimax risk | partial | Mathlib `ProbabilityTheory.minimaxRisk` covers only `λ = 1`, where the objective is the expected loss |

## Use in this project

- `ψ̄` bounds outcome levels, not noise: a constant outcome attains the full variance term. The surrogate
  is informative only for centered or regression-adjusted outcomes.
- `clustersel` should use the exact comparison behind the rule of thumb (`rule_of_thumb_iff`).
- Theorem 3.2 now covers spillovers that do not vanish, so the surrogate can be used without v4's sparsity
  condition.

## Review

Four independent agent reviews on 2026-12-23, with reports in `~/data/experiment-lib/viviano-v5/review/`.

- **Re-derivation** (`rederivation.md`, `rederivation-minimax.md`). The main-text results, Lemmas B.1 to B.3,
  B.5, B.6 and B.8, and Theorem C.1 were re-derived from the LaTeX. Theorem 4.2 is false as printed for
  `α > 1/2`, and the others are correct. The review found that this note's first counterexample to Theorem 4.2
  covered only `α > 0.659`, and that three upstream verdicts were wrong. All are fixed above. The
  sketches below are the reviewers'.
- **Back-translation** (`backtranslation.md`, `backtranslation-minimax.md`). Docstrings were visible, so
  the reading was not strictly blind. It found that Lemma B.8 used `max(1, |N_j|)` where the paper has
  `|N_j|`, and that the attainment half of Theorem C.1 did not say that the outcome is in the class. Both
  statements were changed and graded again.

After the reviews, the witness of Theorem 3.4 was replaced by one with `b_n = 1`, and the counterexample to
Theorem 4.2 was generalized to every `α > 1/2`. Those two changes have had no second reader.

Theorems C.2 to C.5 were refereed once, by hand and by computation (`appendix-check/report.md`).

## Statement grades

```yaml
- alias: lemma_3_1
  label: "Lemma 3.1"
  grade: matched
  back_translation: |
    For every p in (0,1), clustering and outcome mu that is bounded in [psiL, psiR] and, for fixed own treatment, changes by at most phi/max(1,deg) times the absolute net change in the number of treated neighbours: the bias of the difference estimator has absolute value at most phi b_n.
- alias: lemma_3_1_attained
  label: "Lemma 3.1"
  grade: matched
  back_translation: |
    If 0 is at most phi and phi at most psiR minus psiL, then for every p in (0,1) some outcome in that class has absolute bias exactly phi b_n.
- alias: thm_3_2
  label: "Theorem 3.2"
  grade: matched
  back_translation: |
    Along any sequence of nonempty graphs and clusterings with all cluster sizes at most gamma n/K_n, with psiL below psiR, lambda at least 1 and phi_n in [0, psiR - psiL]: sup over the outcome class of (Var + lambda bias^2), divided by psibar sum n_k^2/n^2 + lambda phi_n^2 b_n^2, is 1 + O(K_n^(-1/2)).
- alias: thm_3_2_finite
  label: "Theorem 3.2"
  grade: matched
  back_translation: |
    At fixed n, under the same conditions, that ratio differs from 1 by at most 3 gamma / sqrt(lambda K).
- alias: cor_3_1
  label: "Corollary 3.1"
  grade: matched
  back_translation: |
    If psibar and lambda phi^2 are positive, every unit has a neighbour and g = (1/K) sum (n_k K/n)^2, then (lambda phi^2/psibar)^(-1) at most K (1 - b_n^2)/g implies B* of the clustering is at most B* of singleton clusters.
- alias: cor_3_1_iff
  label: "Corollary 3.1"
  grade: matched
  back_translation: |
    With psi positive, every unit having a neighbour and n positive (any weight L): B* of the clustering is at most B* of singletons if and only if sum n_k^2/n^2 - 1/n is at most (L/psi)(1 - b_n^2). This implies the printed sufficient condition.
- alias: thm_3_3
  label: "Theorem 3.3"
  grade: matched
  back_translation: |
    For lambda phi^2 positive and c in F_K (K surjective labels, sizes at most gamma n/K): c minimizes B* over F_K if and only if some (z,t) is feasible for c in the trace program and its objective (xi/n^2) Tr(11' M M') + t, xi = psibar/(lambda phi^2), is at most that of every feasible triple over F_K.
- alias: thm_3_3_trace_ones
  label: "Theorem 3.3"
  grade: side result
  back_translation: |
    Tr(11' M M') equals the sum of squared cluster sizes.
- alias: thm_3_3_trace_cut
  label: "Theorem 3.3"
  grade: side result
  back_translation: |
    (1/n) Tr((V^(-1) A)' (11' - M M')) equals b_n, with V the diagonal of max(1,deg).
- alias: thm_3_3_program_value
  label: "Theorem 3.3"
  grade: side result
  back_translation: |
    For a fixed clustering and any xi, every feasible (z,t) has objective at least R_n = (xi/n^2) sum n_k^2 + b_n^2, and z = b_n, t = b_n^2 is feasible with objective R_n.
- alias: thm_3_4
  label: "Theorem 3.4"
  grade: regularity
  back_translation: |
    Let psibar and lambda phi^2 be positive, U nonempty, Ks a finite nonempty set of positive cluster numbers each with F_K nonempty, and m the minimum of B* over the union of the F_K. For any clustering C* whatever, B*(C*)/m is at most R_n(C*; xi) divided by the smallest over K in Ks of the infimum of the relaxation (with or without the optional trace constraints).
- alias: thm_3_4_feasible
  label: "Theorem 3.4"
  grade: side result
  back_translation: |
    Take a clustering into K labels, K at least 1, with every cluster of size at most gamma n over K, and any real xi. With X = M M transpose, M the membership matrix: X is positive semidefinite with unit diagonal; z = b_n equals (1/n) trace(L transpose (J minus X)), where J is all ones and L the degree-normalized adjacency; the 2 by 2 matrix with rows (b_n squared, b_n) and (b_n, 1) is positive semidefinite; every entry of X lies in [0,1]; trace(J X) equals the sum of squared cluster sizes, which lies between n squared over K and gamma n squared over K; and (xi/n squared) trace(J X) + b_n squared equals R_n(C; xi).
- alias: thm_3_4_lower_bound
  label: "Theorem 3.4"
  grade: side result
  back_translation: |
    For xi at least 0, K positive and c in F_K, the infimum of the relaxation for K is at most R_n(c; xi).
- alias: cor_3_2
  label: "Corollary 3.2"
  grade: regularity
  back_translation: |
    Take lower bounds v_K started at max(relaxation value, xi/K) and raised any number of times by valid lower bounds of R_n over F_K. If a clustering C* has R_n(C*) at most (1 + eps) times the smallest v_K over Ks, and m is the minimum of B* over the union of the F_K, then B*(C*)/m is at most 1 + eps. Partial correctness at the stopping state; termination is not stated.
- alias: thm_3_5
  label: "Theorem 3.5"
  grade: matched
  back_translation: |
    For each n let G_n be an undirected graph on a finite nonempty unit set, clustered into K_n cluster labels, each cluster of size at most gamma times n over K_n. Fix psiR positive and psiL equal to minus psiR, and sequences phi_n in the interval from 0 to 2 psiR and lambda_n at least 1. Each cluster is treated independently with probability one half. The class M holds all outcomes in the interval from psiL to psiR that, for fixed own treatment, move by at most phi_n times the change in the treated share of neighbors. B^M is the infimum, over estimators measurable in the outcomes (for each cluster assignment), of the supremum over M of Var(delta) + lambda_n (tau minus E delta) squared. B* = psibar times the sum of squared cluster sizes over n squared, plus lambda_n phi_n squared b_n squared, with psibar = 4 psiR squared. E_eta is the event that every unit with neighbors outside its cluster has at least a share (1 minus eta)/2 of them treated opposite to itself, p_eta its probability, and U_n = (lambda_n phi_n squared b_n squared / B*) times [1 minus the supremum over eta in [0,1] of (1 minus eta) squared p_eta/(p_eta + lambda_n (1 minus p_eta))].
    Then there are sequences r_n = O(K_n to the power minus 1/3) and s_n = O(K_n to the power minus 1/2) with 1 minus U_n minus r_n at most B^M/B* at most 1 + s_n for every n.
- alias: thm_3_5_all
  label: "Theorem 3.5"
  grade: side result
  back_translation: |
    Same setting and same two bounds as thm_3_5, with B^M taken as the infimum over all functions of the cluster assignment and the outcome vector, with no measurability requirement. This is a variant of the printed infimum over measurable estimators.
- alias: thm_3_5_max
  label: "Theorem 3.5"
  grade: side result
  back_translation: |
    For any finite graph and clustering and any lambda at least 1, the function (1 minus eta) squared p_eta/(p_eta + lambda (1 minus p_eta)) of eta in [0,1] attains its maximum on [0,1].
- alias: cor_3_3
  label: "Corollary 3.3"
  grade: matched
  back_translation: |
    In the setting of thm_3_5 with lambda at least 1 fixed, let a_n be the largest share, over units i with outside neighbors and clusters k other than the cluster of i, of the outside neighbors of i that lie in k (zero when no unit has outside neighbors). If K_n tends to infinity and a_n log n_n tends to 0, where n_n is the number of units, then B^M/B* tends to 1, with B^M the infimum over measurable estimators.
- alias: cor_3_3_all
  label: "Corollary 3.3"
  grade: side result
  back_translation: |
    The limit of cor_3_3 with B^M taken as the infimum over all functions of the cluster assignment and the outcomes.
- alias: lemma_B_3
  label: "Lemma B.3"
  grade: matched
  back_translation: |
    Let there be finitely many clusters with nonnegative weights zeta_k, each at most a nonnegative number Z, and fair independent coins D_k. For every function delta of the coins and of the observed bits x_{k,D_k} there is a choice of binary pairs (x_{k0}, x_{k1}) such that the mean over the coins of (delta minus the sum of zeta_k (x_{k1} minus x_{k0})) squared is at least Q minus (1 + 16 pi squared) (Z Q) to the power 2/3, where Q is the sum of the squared weights.
- alias: thm_4_1
  label: "Theorem 4.1"
  grade: matched
  back_translation: |
    Along sequences of nonempty graphs, clusterings with sizes at most gamma n/K_n and outcomes satisfying local interference, boundedness and the two corner spillover bounds (a class containing the paper's), with N_max^8/K_n tending to 0, deterministic b_n at least the absolute bias, sigma_n at least the standard deviation, sigma_n^2 at least eta/K_n eventually for some positive eta, and alpha in (0,1/2): for every delta, eventually P(|estimate - GATE| at most chi(b_n, sigma_n)) is at least 1 - alpha - delta.
- alias: thm_4_1_kolmogorov
  label: "Theorem 4.1"
  grade: side result
  back_translation: |
    At fixed n, if sd nu of the estimator is positive and each unit depends on at most k units, the standardized estimator is within the explicit Rinott error rinott(k, n, 4 Psi/(n nu)) of the standard normal CDF uniformly.
- alias: thm_4_1_miss
  label: "Theorem 4.1"
  grade: side result
  back_translation: |
    At fixed n with b at least the absolute bias, sigma at least sd and positive, a positive and alpha in (0,1/2), the probability that |estimate - GATE| exceeds chi(b, sigma) is at most the larger of (a/q_(1-alpha))^2 and alpha + 2 rinott(k, n, 4 Psi/(n a sigma)).
- alias: thm_4_2
  label: "Theorem 4.2"
  grade: repair
  back_translation: |
    Along graphs and clusterings with cluster sizes at most gamma n over K_n, K_n tending to infinity, average cubed degree bounded by a constant, psiL less than psiR, phi_n between 0 and psiR minus psiL, and a fixed alpha with 0 less than alpha at most 1/2: let chi(b, v) be the (1 minus alpha) quantile of |b + v Z| with Z standard normal (|b| when v = 0). The supremum over the outcome class of 2 chi(|bias|, standard deviation of the difference estimator), divided by 2 chi(phi_n b_n, sqrt(psibar times the sum of squared cluster sizes over n squared)), tends to 1. The printed theorem states no range for alpha.
- alias: thm_4_2_finite
  label: "Theorem 4.2"
  grade: repair
  back_translation: |
    For one graph and clustering with n at least 1, cluster sizes at most gamma n over K, psiL less than psiR, phi between 0 and psiR minus psiL, and alpha in (0, 1/2]: put B = phi b_n, sigma squared = psibar times the sum of squared cluster sizes over n squared, kappa = gamma (2 + sqrt(A)) sqrt(phi b_n / sqrt(psibar)) with A the average cubed degree, W the supremum over the class of the interval length, and q the standard normal (1 minus alpha/2) quantile. Then W is at most sqrt(1 + kappa) times 2 chi(B, sigma); W is at least sqrt(1 minus kappa) times 2 chi(B, sigma) (the square root is zero when kappa exceeds 1); W is at most 2 (B + q sigma sqrt(1 + kappa)); and W is at least 2B.
- alias: thm_4_2_scale_false
  label: "Theorem 4.2"
  grade: side result
  back_translation: |
    For alpha in (1/2,1) and b positive there are standard deviations nu below nu2, both positive, with chi(b, nu2) strictly smaller than chi(b, nu).
- alias: thm_4_3
  label: "Theorem 4.3"
  grade: matched
  back_translation: |
    For a finite nonempty family of clusterings of a nonempty population and 0 below lo at most hi: R_n(C; xi) is affine in xi, and a member minimizes the supremum over [lo, hi] of R_n(C; xi)/min_j R_n(j; xi) if and only if it minimizes the larger of the two endpoint ratios.
- alias: thm_4_3_worst_regret
  label: "Theorem 4.3"
  grade: side result
  back_translation: |
    For finitely many affine functions xi a_i + c_i all positive at lo and hi (lo at most hi), the supremum over [lo, hi] of f_i divided by the pointwise minimum is the larger endpoint value.
- alias: thm_4_3_calibration
  label: "Theorem 4.3"
  grade: side result
  back_translation: |
    If L is positive, psi sum n_k^2/n^2 + L b_n^2 equals L times R_n(C; psi/L).
- alias: lemma_B_1
  label: "Lemma B.1"
  grade: matched
  back_translation: |
    If each outcome depends only on own and neighbours' treatments and the cluster sets of the closed neighbourhoods of i and j are disjoint, the summands (2 D_i - 1) Y_i and (2 D_j - 1) Y_j are independent under fair cluster coins.
- alias: lemma_B_1_cov
  label: "Lemma B.1"
  grade: side result
  back_translation: |
    Under the same hypotheses the covariance of the two summands is zero.
- alias: lemma_B_2
  label: "Lemma B.2"
  grade: matched
  back_translation: |
    For phi at least 0, outcomes in the class and every cluster share at most m: E[H^2] is at most phi^2 b_n^2 + 2 m phi^2 b_n, where H = (2/n) sum (2 D_i - 1)(mu_i(D) - mu_i(D_i times all ones)).
- alias: lemma_B_2_cross
  label: "Lemma B.2"
  grade: matched
  back_translation: |
    Under the same hypotheses with n positive: |E[L H]| is at most 4 Psi m phi b_n, where L is the sum over clusters of p_k (2 coin_k - 1), p_k = (1/n) sum over the cluster of mu_i(all 1) + mu_i(all 0).
- alias: lemma_B_5
  label: "Lemma B.5"
  grade: matched
  back_translation: |
    For alpha in (0,1/2] and b, nu at least 0: chi(b, nu), the 1 - alpha quantile of |b + nu Z|, lies between b + q_(1-alpha) nu and b + q_(1-alpha/2) nu.
- alias: lemma_B_6
  label: "Lemma B.6"
  grade: matched
  back_translation: |
    For alpha in (0,1/2], chi is nondecreasing in each argument on nonnegative b and nu.
- alias: lemma_B_8
  label: "Lemma B.8"
  grade: matched
  back_translation: |
    For a finite graph on n units (n at least 1), any clustering with every cluster of size at most m n, fair independent cluster coins, phi nonnegative, and any outcome in the class with range [psiL, psiR] and spillover bound phi: the variance of the difference estimator is at most psibar times the sum of squared cluster sizes over n squared, plus 2 sqrt(psibar) m phi b_n, plus m phi squared times the square root of b_n times the average cubed degree, where psibar = 4 max(|psiL|, |psiR|) squared.
- alias: thm_C_1
  label: "Theorem C.1"
  grade: matched
  back_translation: |
    Along sequences with unit ranges and weights alpha_i in [0,1], v5-type Lipschitz constant phi_n alpha_i, one sign condition for all units at each n, 0 at most phi_n at most psiR_i - psiL_i, sizes at most gamma n/K_n, psibar_i bounded by M with average at least a positive constant, and lambda at least 1: sup of (Var + lambda bias^2) over (1/n^2) sum_k (sum of psibar_i in k)^2 + lambda phi_n^2 b_alpha^2 is 1 + O(K_n^(-1/2)).
- alias: thm_C_1_finite
  label: "Theorem C.1"
  grade: matched
  back_translation: |
    At fixed n the same ratio differs from 1 by at most 3 gamma M/(psi_low sqrt(lambda K)).
- alias: thm_C_1_bias
  label: "Theorem C.1"
  grade: matched
  back_translation: |
    For outcomes in the heterogeneous class with phi alpha_i at least 0, the absolute bias at p = 1/2 is at most phi b_alpha.
- alias: thm_C_1_bias_attained
  label: "Theorem C.1"
  grade: matched
  back_translation: |
    Let phi be nonnegative and at most every unit's range width psiR_i minus psiL_i, and each weight alpha_i in [0,1]. Then there is an outcome in the class with unit ranges [psiL_i, psiR_i], in which unit i moves by at most phi alpha_i times the change in its treated neighbor share for fixed own treatment, such that the absolute bias of the difference estimator under fair cluster coins equals phi times (1/n) times the sum of alpha_i times the share of the neighbors of i outside its cluster.
- alias: thm_C_1_mixed_sign
  label: "Theorem C.1"
  grade: side result
  back_translation: |
    Take two units with no edges in one cluster, unit ranges [0,1] and [-1,0], all weights 1 and phi = 0. Every outcome in the one-sided heterogeneous class (which contains the Lipschitz class) has difference-estimator variance at most 1, while the leading variance term (1/n squared) times the squared sum of 2 max(|psiL_i|, |psiR_i|) equals 4. This is a single instance.
```

## Proof sketches

```yaml
- label: "Lemma 3.1"
  sketch: |
    Upper bound (`abs_bias_le_lip`, any p in (0,1)): the v5 class sits inside `InClass` (local
    dependence, bounded, and the two corner spillover bounds), so `abs_bias_le` applies: conditional
    on its own arm each unit's mean outcome is within phi times its share of cross-cluster neighbors
    of the corner outcome. Attainment (`exists_abs_bias_eq_lip`): for 0 at most phi at most
    psiR - psiL, a linear exposure outcome (`worstOutcome`) lies in the class and
    `bias_linearOutcome_equal` gives bias exactly -phi b_n for every p. The paper instead builds the
    attaining outcome by cases on which end of the range is larger in absolute value.
- label: "Theorem 3.2"
  sketch: |
    Write the error as L + H (`tauHat_eq_gate_add`), L linear in the cluster signs and H the
    spillover part. `E_spillPart_sq_le` and `abs_E_linPart_mul_spillPart_le` (Lemma B.2) with
    the bias bound and lambda at least 1 give objective at most B* + 6 sqrt(psibar) m phi b_n
    (`mse_le`). The least favorable outcome `lipWorst` or its mirror (`exists_var_ge`) has
    E[LH] = 0 by flipping all coins, which gives the lower bound. Since each of K labels has share
    at most gamma/K and the size share is at least 1/K (`one_div_card_le_sizeShare`), the relative
    error is at most 3 gamma/sqrt(lambda K) (`abs_worstObj_div_sub_one_le`), hence
    O(K_n^(-1/2)) along sequences (`worstObj_isBigO`).
- label: "Corollary 3.1"
  sketch: |
    With every unit having a neighbor, singleton clusters have b_n = 1, so B* there is psibar/n plus
    lambda phi^2. Subtracting B* of the clustering gives the exact condition of `rule_of_thumb_iff`,
    which keeps a -1/n term. `rule_of_thumb_paper` rewrites the mean squared relative size as
    K times the sum of squared shares (`gammaUnder_div`) and drops the -1/n, so the printed rule is
    sufficient and not necessary.
- label: "Theorem 3.3"
  sketch: |
    The member Gram matrix turns the sum of squared cluster sizes and b_n into traces
    (`trace_ones_member`, `trace_normAdj_cut`). The 2 by 2 positive semidefinite constraint says t is
    at least z^2 (`posSemidef_two_iff`), so for a fixed clustering the minimum over (z, t) is R_n
    (`sdp_program_value`), and B* equals lambda phi^2 times R_n with xi = psibar/(lambda phi^2).
    Hence a clustering in the admissible class minimizes B* if and only if it solves the program
    (`trace_program_admissible`, through `trace_program_argmin_iff`). Lean reads the printed
    "if and only if" followed by a program this way, and allows any K.
- label: "Theorem 3.4"
  sketch: |
    The Gram matrix of an admissible clustering is feasible for the relaxation, meets the optional
    trace constraints, and has objective R_n (`memberGram_feasible_optional`), so the infimum of the
    relaxation for K clusters is a lower bound on R_n over that class (`sdpValue_le`). It is positive
    (`sdpValue_pos`). Dividing B* = lambda phi^2 R_n of the returned clustering by the smallest B*
    over the searched K and using the smallest relaxation value gives the certificate
    (`observable_error_bound`). The returned clustering can be any clustering, and the bound is
    relative to the surrogate B*, not to the true worst-case objective.
- label: "Corollary 3.2"
  sketch: |
    The branch-and-bound state is modeled by the inductive predicate `BnBBounds`: each bound starts
    at the larger of the relaxation value and xi/K and is only raised by valid lower bounds of R_n.
    By induction each stays positive and below R_n on its class (`BnBBounds.valid`, using
    `sdpValue_le` and `div_le_sdpR`). If the stopping rule holds, `ratio_le_of_lowerBounds` converts
    the bound on R_n into B*(C)/min B* at most 1 + eps (`branch_and_bound_optimality`). Termination
    of the algorithm is not claimed.
- label: "Theorem 3.5"
  sketch: |
    For the upper bound, the difference estimator is a measurable estimator, so the infimum is at most its worst case (`minimaxObjMeas_le_worstObj`), and Theorem 3.2 (`abs_worstObj_div_sub_one_le`) gives the ratio at most 1 + 3 γ̄/√(λK). For the lower bound, fix η and binary x and set h_i = (1 − η) e_i/2: the two outcomes of `twoPoint` lie in the class (`twoPoint_inLipClass`), give the same data on E_η, and have effects τ̄(x) ± (1 − η) φ b_n (`gate_twoPoint`). Averaging their two objectives splits them into the mean squared error of the half sum and the objective of the half difference (`two_risk_ge`); the half difference vanishes on E_η, so its part is at least λ B² p/(p + λ(1 − p)) with B = (1 − η) φ b_n (`var_add_bias_ge`), and `sampling_lemma` picks an x at which the first part is at least Q − C(ZQ)^{2/3} with Z = 2 ψ_R m, m being the largest cluster share. Bounding Q from both sides (`twoPointWt_bounds`) gives `le_minimaxObj`, and dividing by B* leaves a remainder γ̄/√(λK) + C γ̄^{4/3} K^{-1/3} that does not depend on η, so the supremum over η can be taken (`ratio_bounds`). The supremum in U_n is attained because there are finitely many events E_η and the smallest η giving each one does best (`exists_isMaxOn_spreadGain`).
- label: "Corollary 3.3"
  sketch: |
    A unit fails the condition of E_η only if the weighted sum of its outside clusters' signs, taken relative to its own cluster's sign, is at least η. The weights are the shares of its outside neighbors, so their squares sum to at most a_n, and Hoeffding's inequality for fair coins (`pr_fair_sum_ge_le`, from Mathlib's sub-Gaussian bound) with a union bound gives 1 − p_η at most n exp(−η²/(2 a_n)) (`one_sub_spreadProb_le`). At η_n = 2√(a_n log n) this is at most 1/n, so once η_n is at most 1 the gap U_n is at most 1 − (1 − η_n)²(1 − λ/n) (`minimaxGap_le`). Because K_n tends to infinity and clusters have at most γ̄ n/K_n units, 1/n also tends to zero, and the two bounds of Theorem 3.5 squeeze the ratio to 1.
- label: "Lemma B.3"
  sketch: |
    The proof keeps the paper's prior: θ on (0, h) with density proportional to sin²(πθ/h), and independent pairs that equal (x_{k0}, x_{k1}) = (0, 1) with probability θ ζ_k and (0, 0) or (1, 1) otherwise. In place of integration by parts and Cauchy-Schwarz, for each θ and coin draw it expands the nonnegative mean of (α(δ − τ̄) − (2β + α S))², with S the score of the observations, α = sin(πθ/h), and β its derivative (`pairPrior_risk_ge`). This says that an explicit function of θ, built from sin²(πθ/h) times the bias of the estimator's mean against θQ, is nonincreasing on [0, h]; comparing its endpoints, where the sine vanishes, gives a worst-case risk of at least Q(1 − 2hZ) − 4π²/h² whenever hZ is at most 1/2 (`sampling_risk_ge`). Taking h = 1/(2(ZQ)^{1/3}) gives the constant 1 + 16π², and the cases where this h is not admissible, possible only when Z exceeds the largest weight, have a nonpositive right side (`sampling_lemma`).
- label: "Theorem 4.1"
  sketch: |
    At fixed n the summands (2D_i - 1)Y_i have a dependency graph on the cluster neighborhoods
    (`Saturation.blockDepGraph`), and Rinott's bound from Causalean
    (`DepGraph.abs_map_depSum_Iic_sub_le`) gives `kolmogorov_tauHat`. If the standard deviation is
    below a times sigma_n, Chebyshev bounds the miss probability (`miss_le_chebyshev`), and otherwise
    the normal approximation does (`miss_le_normal`); `miss_le_max` takes the larger. The rate
    N_max^8/K_n to 0 and sigma_n^2 at least eta/K_n make the Rinott error vanish
    (`tendsto_rinottErr`), and a is chosen so the Chebyshev branch is below any delta
    (`coverage_liminf`). Lean proves it directly for the estimator, not through the general Lemma B.4,
    and for a class containing the paper's.
- label: "Theorem 4.2"
  sketch: |
    Lemma B.8 (`varHalf_le_degree`) and the least favorable outcome (`exists_var_ge`) pin the worst
    variance to sigma^2(1 plus or minus kappa) with kappa of order sqrt(phi b_n), and monotonicity
    with chi(cb, cnu) = c chi(b, nu) turns that into two-sided bounds on the worst length, with
    additive bounds 2B at most length at most 2(B + q sigma sqrt(1 + kappa)) (`worstLen_bounds`).
    Along sequences sigma_n tends to 0: for small B_n the relative bounds give ratio 1, and for B_n
    bounded away from 0 the additive ones do (`ratio_tendsto_one`, `worstLen_tendsto`). The paper uses
    the Lipschitz property of chi instead. The statement needs alpha at most 1/2: on n/2 disjoint edges
    with singleton clusters, range [-1, 1], phi = c/sqrt(n) and mu_i = phi(d_partner - 1/2), the bias
    is phi and the variance 2 phi^2/n, and for 1/2 below alpha with Phi(c) above 3/2 - alpha this one
    outcome's interval is longer than the benchmark in the limit. That counterexample is by hand and
    computation, not in Lean; `chi_not_mono_scale` proves only the failure of monotonicity behind it.
- label: "Theorem 4.3"
  sketch: |
    R_n(C; xi) is affine in xi (`sdpR_eq_affine`), and the oracle value, a finite minimum of affine
    functions, is concave (`oracleObj_interp`). So the regret ratio on [lo, hi] is at most its larger
    endpoint value (`regretRatio_le_max`), the worst regret equals that maximum (`worstRegret_eq`),
    and the two minimizers coincide (`regret_argmin_iff`, `sdpR_regret_argmin_iff`). The calibration
    B* = lambda phi^2 R_n(C; psibar/(lambda phi^2)) is `worstMSE_eq_mul_sdpR`. The family of
    clusterings is finite and nonempty.
- label: "Lemma B.1"
  sketch: |
    The summand of unit i reads only the coins of the clusters meeting its closed neighborhood. If two
    units' cluster sets are disjoint, the summands depend on disjoint blocks of independent coins
    (`indepFun_prodDesign_of_depends_on_disjoint_blocks`), giving `indepFun_summand`, and their
    covariance is zero (`cov_summand_eq_zero`). Disjointness of cluster sets is the paper's condition
    j outside B_i and G_i.
- label: "Lemma B.2"
  sketch: |
    The spillover part is at most 2 phi times the average share of neighbors in clusters with the
    opposite coin, whose mean is b_n/2 and whose variance is at most m b_n/2 (`var_avgOpp_le`, from
    fourth moments of the signs, `E_sgn_four`); this gives E[H^2] at most phi^2 b_n^2 + 2 m phi^2 b_n
    (`E_spillPart_sq_le`). For the cross term, flipping the coin of cluster k shows that
    E[sign_k times H_i] is at most phi times the share of i's neighbors linked through k
    (`sum_abs_E_sgn_mul_spillTerm_le`), and each cluster coefficient is at most 2 Psi m
    (`abs_clusCoef_le`), so |E[LH]| is at most 4 Psi m phi b_n (`abs_E_linPart_mul_spillPart_le`).
- label: "Lemma B.5"
  sketch: |
    For alpha at most 1/2 the two tails in the definition of chi sum to alpha with the upper one
    between alpha/2 and alpha, which places chi between b + q_(1-alpha) nu and
    b + q_(1-alpha/2) nu (`chi_mem_Icc`, with nu = 0 handled directly in `chi_mem_Icc_of_nonneg`).
- label: "Lemma B.6"
  sketch: |
    Lean compares coverage probabilities instead of differentiating: the probability that
    |b + nu Z| is at most t falls as |b| grows (`chiCover_anti_bias`, from `cover_strictAntiOn`) and,
    for t at least |b|, falls as nu grows (`chiCover_anti_scale`), so the sets defining the quantile
    are nested (`chi_mono_bias`, `chi_mono_scale`, `chi_mono`). The second step uses alpha at most 1/2.
- label: "Lemma B.8"
  sketch: |
    Flipping the coin of cluster k moves the estimator by at most twice
    sqrt(psibar) n_k/n + (phi/n) sum of r_j over j in k, where r_j sums 1/|N_i| over cross-cluster
    neighbors i of j (`abs_tauHat_flipAt_le`). The Efron-Stein bound (`var_fair_le_sum_sq`) then sums
    the squares. The cross term uses sum over k of these weights equal to b_n (`sum_clusIn`), and the
    square term uses Cauchy-Schwarz with r_j at most |N_j| (`inWt_le`, `avg_inWt_sq_le`), where |N_j|
    is the true degree.
- label: "Theorem C.1"
  sketch: |
    The bias bound reduces the heterogeneous class to the homogeneous one unit by unit
    (`InLipClassHet.unit`, `abs_biasHalf_hetLip_le`), and `hetLipWorst` is in the class with bias
    -phi b_alpha (`exists_abs_biasHalf_hetLip_eq`). The MSE follows the Theorem 3.2 argument with
    weights alpha_i: `E_spillPart_sq_het_le` and `abs_E_linPart_mul_spillPart_het_le` bound it above
    (`het_mse_le`), and under the common sign condition the least favorable outcome or its mirror
    bounds it below (`exists_var_het_ge`). The leading term is at least of order 1/K, giving relative
    error 3 gamma M/(psi_low sqrt(lambda K)) (`abs_hetWorstObj_div_sub_one_le`,
    `hetWorstObj_isBigO`). Lean allows lambda at least 1 and alpha_i in [0, 1]. Without the sign
    condition the printed leading term can fail to be attained (`mixed_sign_counterexample`, two units
    with ranges [0, 1] and [-1, 0]).
```
