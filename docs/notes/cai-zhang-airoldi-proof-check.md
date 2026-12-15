# Proof check: Cai, Zhang & Airoldi, "Independent-Set Design of Experiments for Estimating Treatment and Spillover Effects under Network Interference" (arXiv:2312.04026v1)

Source: arXiv 2312.04026v1 (submitted 7 December 2023; v1 is the only version), LaTeX source
`main.tex` in `~/data/experiment-lib/papers/2312.04026/src` (e-print `src.tar.gz` beside it),
licence CC BY 4.0. Numerical checks of Theorem 1 are in
`~/data/experiment-lib/papers/2312.04026/checks/`.

Read from: LaTeX source (arXiv 2312.04026v1, `main.tex`; every statement and proof, Sections 2
and 3 and Appendices A to D)

Lean: `ExperimentLib/Papers/CaiZhangAiroldi/` (namespace `ExperimentLib.CaiZhangAiroldi`).
Python mirror: `tests/test_exact_cai_zhang_airoldi.py`.

## Summary

The paper's main design result is wrong in part of its stated regime, and three of its four
theorems hold only for a different estimand or conditioning than the one printed.

1. **Theorem 1 is false for part of its regime (major; verified by hand and numerically, not in
   Lean).** For `s = n/log n`, which satisfies the stated `s = Ω(log n)` and `s = o(n)`, the
   greedy independent set on `G(n, s/n)` has size at least `n log s/s` with probability tending
   to 0, at rate `O(1/log n)`. The proof's error term beats its margin only for `s ≪ n^{1/9}`.
2. **Theorem 2's bias bound fails for the printed estimand (moderate; Lean counterexample).**
   With `τ̄^{(d)}` the average over all `n` units, as Section 2.1 defines it, the bias can be
   `1/3` when the bound is `0`. The bound holds, with an absolute value, for the average over
   `V_I`, which the proof uses. The variance bound holds as printed.
3. **Theorems 3 and 4 condition on the wrong thing (minor; Lean counterexamples).** Given the
   potential outcomes the regression errors are fixed, so the conditional mean is the estimate
   itself and the conditional variance is 0. With the design fixed and the errors random
   (homoskedastic, uncorrelated, mean zero) both theorems' means, variances and Theorem 4's lower
   bound hold (Lean). Appendix D's claim that the bound is attained at `Z_I = ρ_I` is wrong (the
   design is singular there); a binary `Z_I` attains it.
4. **The remark after (4) says "below" for "above" (minor; Lean).** The objective is at most
   `n_I/4` on `[0, 1]^{n_I}`, not at least, and `n_I/4` is not the centering matrix's largest
   eigenvalue (that is 1).

Everything else (Equation (1), Assumption 1, the identity `ρ_I = Γ Z_A`, the remark after (2))
is formalized as stated. Theorem 1 is the only result not formalized.

## Paper outline

Written from `main.tex` before any Lean. The paper numbers Assumptions 1 to 3, Theorems 1 to 4,
Algorithm 1 and Equations (1) to (5) (`eq:def-interference`, `eq:opt-direct`, `eq:est-direct`,
`eq:opt-variance`, `eq:linear-model`); everything else is unnumbered. Three unnumbered claims in
Section 2 with mathematical content are included under their own labels. Section 4
(simulations) and Table 1 make no claim beyond Theorem 1 and are not outlined.

```yaml
estimand: |
  average effects over the n units, \bar\tau(z, \rho, z', \rho') := n^{-1}\sum_{i=1}^n\tau_i(z,\rho, z',\rho'),
  with \tau_i(z,\rho, z',\rho') := Y_i(z,\rho) - Y_i(z', \rho'); the direct effect
  \bar\tau^{(d)}(\rho) (Theorem 2), the spillover effect \bar\tau^{(i)}(z, 1, 0) (Theorem 3) and
  the total effect \bar\tau^{(t)} = \bar\tau(1, 1, 0, 0) (Theorem 4), estimated from the
  independent set V_I only
settings:
  graph-algebra:
    random: "nothing: a fixed graph and fixed assignments"
    fixed: "the interference graph G = (V, E) on n units, a partition V = V_I + V_A with V_I independent, and the treatment vector Z = (Z_I, Z_A)"
    law: "none (deterministic identities and bounds)"
    results: ["Equation (1)", "Section 2.2 (rho_I = Gamma Z_A)", "Remark after Equation (2)", "Remark after Equation (4)"]
  greedy-er:
    random: "the Erdos-Renyi graph G(n, p) with p = s/n and the uniform choices of Algorithm 1"
    fixed: "n and s, with s = o(n) and s in Omega(log n), n tending to infinity"
    law: "each pair of units is an edge independently with probability p = s/n; Algorithm 1 picks a uniformly random remaining vertex at each step"
    results: ["Algorithm 1", "Theorem 1"]
  direct-crd:
    random: "Z_I only: a completely randomized design on V_I with n_I/2 units treated"
    fixed: "the potential outcomes table Y, the graph G, the partition (V_I, V_A) and Z_A (the theorem conditions on Y, G and Z_A)"
    law: "complete randomization of half of V_I; rho_I = Gamma Z_A is then fixed"
    results: ["Equation (3)", "Theorem 2"]
  linear-regression:
    random: "the outcome noise epsilon_i in the linear model (5); the paper also conditions on the potential outcomes table Y"
    fixed: "G, Z_A and Z_I (the design matrix X = [1, Z_I, rho_I])"
    law: "Y_i = alpha + beta Z_i + gamma rho_i + epsilon_i with Var[epsilon_i] = sigma^2, epsilon i.i.d. across units (Assumption 2); OLS of Y_I on X"
    results: ["Equation (5)", "Theorem 3", "Theorem 4"]
results:
  - label: "Equation (1)"
    kind: definition
    source: own
    statement: |
      \rho_i:= |\mathcal N_i|^{-1}\sum_{j\in\mathcal N_i}Z_j.
    inherits: []
    depends_on: []
    readings:
      - choice: "the value when unit i has no neighbors"
        reading: "rho_i = 0 when N_i is empty (0/0 = 0)"
        evidence: "the paper leaves the case out (a commented-out case in the source sets rho_i = Z_i); the results that use rho_i assume a connected network (Section 3.2), so d_i > 0"
  - label: "Assumption 1"
    kind: assumption
    source: own
    statement: |
      [interference on the proportion of treated neighbors]
      Let $\bm z$ and $\bm z'$ be two treatment vectors, and let $Y_i(\bm Z)$ be the potential
      outcome of unit $i$. We assume
      \[
      Y_i(\bm z)=Y_i(\bm z')\quad\text{whenever } z_i=z_i'\text{ and }\rho_i=\rho_i',
      \]
      where $\rho_i$ and $\rho_i'$ are the proportion of treated neighbors induced from $\bm z$
      and $\bm z'$, correspondingly.
    inherits: []
    depends_on: ["Equation (1)"]
    readings:
      - choice: "how outcomes are written after the assumption"
        reading: "Y_i(Z) = Y_i(Z_i, rho_i(Z)) for a function Y_i : {0,1} x [0,1] -> R"
        evidence: "the text right before the assumption: we simply write Y_i(Z_i, rho_i) as the potential outcome of unit i"
  - label: "Section 2.2 (rho_I = Gamma Z_A)"
    kind: result
    source: own
    statement: |
      Define the $|V_I|\times |V_A| $ interference matrix $\bm \Gamma$ between $V_I$ and $V_A$
      by $[\bm \Gamma]_{ij}:=d_i^{-1}\mathbb I\{(i,j)\in E\}$, for all $i\in V_I, j\in V_A$,
      where $d_i$ is the degree of unit $i$ in $\mathcal G$, and $\mathbb I\{\cdot\}$ is the
      indicator function. The interference vector on independent set
      $\bm \rho_I:=(\rho_i)_{i\in V_I}$ is given by $\bm\rho_I = \bm\Gamma \bm Z_A$.
      Because $\bm\Gamma$ is a constant matrix when the graph $\mathcal G$ is observed,
      $\bm\rho_I$ is determined by the treatment vector $\bm Z_A$ of the auxiliary set.
    inherits: []
    depends_on: ["Equation (1)"]
    readings:
      - choice: "what makes rho_I independent of Z_I"
        reading: "V_I is an independent set (E_I is empty), so every neighbor of a unit in V_I lies in V_A"
        evidence: "the paragraph before requires G_I to be a null graph"
  - label: "Algorithm 1"
    kind: definition
    source: own
    statement: |
      Greedy algorithm for finding independent set. Input: graph $\mathcal G=(V, E)$. Output:
      independent set $V_I$.
      $V_I\leftarrow \varnothing$; while $|V|>0$: choose $i$ from $V$ uniformly;
      $V_I\leftarrow V_I\cup\{i\}$; $V\leftarrow V\setminus \{j\in V: (i,j)\in E\text{ or }i=j\}$.
      Return $V_I$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (2)"
    kind: definition
    source: own
    statement: |
      \min_{\bm Z_A\in\{0,1\}^{n_A}}\ \|\bm\Gamma \bm Z_A - \rho\bm 1\|_1.
    inherits: []
    depends_on: ["Section 2.2 (rho_I = Gamma Z_A)"]
    readings: []
  - label: "Remark after Equation (2)"
    kind: result
    source: own
    statement: |
      When $\rho=0$ or $1$, the optimization \eqref{eq:opt-direct} has a trivial but perfect
      solution as $\bm Z_A=\rho\bm 1$ such that all the interference of independent units
      matches $\rho$ exactly. However, for general $0<\rho<1$, this lower bound is not
      attainable.
    inherits: []
    depends_on: ["Equation (2)", "Section 2.2 (rho_I = Gamma Z_A)"]
    readings:
      - choice: "units of V_I without neighbors"
        reading: "the claim for rho = 1 is for independent units with d_i > 0"
        evidence: "Gamma has rows d_i^{-1}, undefined at d_i = 0, and Section 3.2 assumes a connected network"
      - choice: "'not attainable for general 0 < rho < 1'"
        reading: "not attainable for every graph; it is attainable on some (e.g. rho = 1/2 when every independent unit has two neighbors, one treated)"
        evidence: "the hedge 'general'"
  - label: "Equation (3)"
    kind: definition
    source: own
    statement: |
      \hat\tau^{(d)}(\rho)=\frac{1}{n_I/2}\sum_{i\in V_I}Y_i^{(obs)}Z_i-\frac{1}{n_I/2}\sum_{i\in V_I}Y_i^{(obs)}(1-Z_i),
    inherits: ["Assumption 1"]
    depends_on: []
    readings:
      - choice: "the design of Z_I"
        reading: "complete randomization of exactly n_I/2 of the n_I independent units, n_I even"
        evidence: "the sentence before: a completely randomized design such that half of the units are randomly assigned to treated"
  - label: "Equation (4)"
    kind: definition
    source: own
    statement: |
      \max_{\bm Z_A\in\{0,1\}^{n_A}}\ \bm Z_A^T\bm\Gamma^T\left[\bm I - \frac{1}{n_I}\bm 1\bm 1^T\right]\bm\Gamma\bm Z_A.
    inherits: []
    depends_on: ["Section 2.2 (rho_I = Gamma Z_A)"]
    readings: []
  - label: "Remark after Equation (4)"
    kind: result
    source: own
    statement: |
      The above optimization is a concave quadratic programming, and the support can be
      expanded to its convex hull: $[0, 1]^{n_A}$ while keeping the same solution.
      The objective function in \eqref{eq:opt-variance} is bounded below by $n_I/4$, the
      largest eigenvalue of $\bm I-n_I^{-1}\bm1\bm1^T$, by taking
      $\bm\Gamma\bm Z_A=(1,\dots, 1,0,\dots, 0)$. The optimum may not be attainable when it is
      outside the manifold of $\bm\Gamma$.
    inherits: []
    depends_on: ["Equation (4)", "Section 2.2 (rho_I = Gamma Z_A)"]
    readings:
      - choice: "what the n_I/4 bound bounds"
        reading: "the objective, equal to n_I times the variance of rho_I, over rho_I in [0,1]^{n_I}"
        evidence: "the witness (1,...,1,0,...,0) is the maximizer of that variance, which makes 'below' a slip for 'above'; the theorem text after Theorem 4 says the variance is maximized"
  - label: "Assumption 2"
    kind: assumption
    source: own
    statement: |
      [super-population perspective]
      We view the $n$ units from the super-population perspective such that their potential
      outcomes are i.i.d. from some super-population distribution.
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 3"
    kind: assumption
    source: own
    statement: |
      [unconfoundedness of network]
      We assume the observed network $\mathcal G$ is a realization of random network, which is
      unconfounded with the units' potential outcomes such that $\mathcal G \indep \mathcal Y$,
      where $\mathcal Y:=\{Y_i(Z_i, \rho_i): i\in[n], Z_i\in\{0,1\}, \rho_i\in[0, 1]\}$ is the
      table of potential outcomes.
    inherits: []
    depends_on: []
    readings:
      - choice: "whether the graph law is exchangeable"
        reading: "not assumed: only independence of G and Y is stated"
        evidence: "the assumption's text; Section 3.2 adds Erdos-Renyi only for Theorem 1"
  - label: "Theorem 1"
    kind: result
    source: own
    statement: |
      [lower bound on the greedy algorithm]
      Consider an Erd\"os-R\'enyi random graph $\mathcal G$ with $n$ vertices and edge
      probability $p=s/n$ for $s\in \Omega(\log n)$. Then with high probability, the
      independent set $V_I$ from the greedy algorithm yields a size at least
      $\frac{\log s}{s}n$.
    inherits: ["Algorithm 1"]
    depends_on: ["Algorithm 1"]
    readings:
      - choice: "the regime"
        reading: "n tends to infinity with s = s(n), s in Omega(log n) and s = o(n)"
        evidence: "the paragraph before the theorem: we assume s = o(n) for sparsity and s = Omega(log n) for connectivity"
      - choice: "'with high probability'"
        reading: "P(|V_I| >= n log(s)/s) tends to 1"
        evidence: "the proof's conclusion: with probability at least 1 - O(n^{-12})"
      - choice: "log"
        reading: "natural logarithm"
        evidence: "the proof's ODE solution z(t) = -(1-p)/s + (1+(1-p)/s) e^{-st}"
  - label: "Theorem 2"
    kind: result
    source: own
    statement: |
      [bias and variance for estimating direct effects]
      Suppose Assumptions~\ref{assump:interference}, \ref{assump:random-graph} and
      \ref{assump:unconfoundedness} hold, and the potential outcomes $Y_i(z,\rho)$ is uniformly
      Lipschitz in $\rho$ such that there exists $L>0$ satisfying
      $|Y_i(z, \rho_1)-Y_i(z,\rho_2)|\leq L|\rho_1-\rho_2|$, for all
      $i\in[n], z\in\{0,1\}$ and $\rho_1,\rho_2\in[0, 1]$. Consider the estimator in
      \eqref{eq:est-direct}. We have
      \begin{gather*}
          \mathbb E[\hat\tau^{(d)}(\rho)-\bar\tau^{(d)}(\rho)\mid \mathcal Y, \mathcal G, \bm Z_A]\leq \frac{2L}{n_I}\|\bm\Delta\|_1,\quad \text{and}\\
      \left|\mathrm{Var}[\hat\tau^{(d)}(\rho)\mid\mathcal Y, \mathcal G, \bm Z_A]-\frac{1}{n_I}\mathbb S_I[Y_i(1,\rho)+Y_i(0,\rho)]\right|\leq \frac{4}{n_I(n_I-1)}\left(LY_{max}\|\bm\Delta\|_1 + L^2\|\bm\Delta\|_1^2\right),
      \end{gather*}
      where $\bm\Delta=\bm\Gamma\bm Z_A-\rho\bm 1$ is the deviation of interference from the
      target $\rho$, $\mathbb S_I[Y_i(1,\rho)+Y_i(0,\rho)]=(n_I-1)^{-1}\sum_{i\in V_I}(Y_i(1,\rho)+Y_i(0,\rho)- \bar Y(1,\rho)-\bar Y(0,\rho))^2$
      with $\bar Y(z,\rho)=n_I^{-1}\sum_{i\in V_I}Y_i(z,\rho)$ is the sample variance of the
      potential outcomes on $V_I$, and
      $Y_{max}=\max_{i\in V_I}\ |Y_i(1,\rho)+Y_i(0,\rho)- \bar Y(1,\rho)-\bar Y(0,\rho)|$ is the
      maximum deviation of potential outcomes from their mean on $V_I$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Equation (3)"]
    depends_on: ["Equation (3)", "Section 2.2 (rho_I = Gamma Z_A)"]
    readings:
      - choice: "the estimand \\bar\\tau^{(d)}(\\rho)"
        reading: "the average over all n units, n^{-1} sum_{i=1}^n tau_i^{(d)}(rho), as Section 2.1 defines it; the proof instead uses the average over V_I"
        evidence: "the definition in Section 2.1; the theorem invokes Assumptions 2 and 3, which the paper uses (after Assumption 2) to relate the V_I average to the full average. The two readings differ and the printed bound holds only for the V_I average (finding 2)"
      - choice: "what is random"
        reading: "Z_I only, given Y, G and Z_A"
        evidence: "the conditioning in the display and the proof's first line 'We fix the potential outcomes, the graph and the assignment Z_A'"
      - choice: "the design"
        reading: "complete randomization with n_I/2 treated, n_I even and at least 2"
        evidence: "Equation (3) and the proof's Var[Z_i] = 1/4, Cov[Z_i, Z_j] = -1/(4(n_I - 1))"
  - label: "Equation (5)"
    kind: definition
    source: own
    statement: |
      Y_i(Z_i,\rho_i)=\alpha + \beta Z_i + \gamma \rho_i + \epsilon_i,
      where $\epsilon_i$ represents the heterogeneity in potential outcomes and we assume
      $\mathrm{Var}[\epsilon_i]=\sigma^2$.
    inherits: ["Assumption 1"]
    depends_on: []
    readings:
      - choice: "the law of the noise"
        reading: "epsilon_i uncorrelated across units with common variance sigma^2 (i.i.d. under Assumption 2), independent of the design; E[epsilon_i] = 0 after absorbing the mean into alpha"
        evidence: "the proofs of Theorems 3 and 4 use Cov[(alpha, beta, gamma)-hat] = sigma^2 (X^T X)^{-1}, which needs exactly this"
  - label: "Theorem 3"
    kind: result
    source: own
    statement: |
      [bias and variance for estimating spillover effects]
      Assume Assumptions~\ref{assump:interference}, \ref{assump:random-graph} and
      \ref{assump:unconfoundedness}. Consider a linear regression over the parametric potential
      outcome model \eqref{eq:linear-model} with estimated parameters $\hat\beta, \hat\gamma$.
      Set $V_I=z\bm 1$ and let $\hat\tau^{(i)}(z, 1, 0)=\hat\gamma$. Then we have
      \[
          \mathbb E[\hat\tau^{(i)}(z, 1, 0)\mid \mathcal Y] = \bar\tau^{(i)}(z, 1, 0)\qquad\text{and}\qquad
          \mathrm{Var}[\hat\tau^{(i)}(z, 1, 0)\mid \mathcal Y, \mathcal G, \bm Z_A]=\frac{\sigma^2}{n_I\mathrm{Var}[\bm\rho_I]}.
      \]
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Equation (5)"]
    depends_on: ["Equation (5)", "Section 2.2 (rho_I = Gamma Z_A)"]
    readings:
      - choice: "'Set V_I = z 1'"
        reading: "Z_I = z 1 (every independent unit gets treatment z)"
        evidence: "Section 3.3.2: 'We set Z_I to z for estimating the spillover effect'; V_I is a set"
      - choice: "the regression when Z_I is constant"
        reading: "OLS of Y_I on [1, rho_I] (the design [1, Z_I, rho_I] is singular), gamma-hat its slope"
        evidence: "Appendix C: the regression is equivalent to Y_i ~ alpha-tilde + gamma rho_i"
      - choice: "Var[rho_I]"
        reading: "the population variance n_I^{-1} sum (rho_i - rho-bar)^2 of the entries of rho_I"
        evidence: "Appendix D writes X^T X with blocks n_I Var[Z_I], n_I Cov, n_I Var[rho_I], which is the 1/n_I convention"
      - choice: "what the expectation and variance average over"
        reading: "printed: given Y (which fixes epsilon) the mean averages over G and the algorithm; given (Y, G, Z_A) nothing is random. The proof's reading: over epsilon, given the design"
        evidence: "the conditioning bars in the display against the proof's appeal to univariate linear regression; the two readings differ (finding 3)"
  - label: "Theorem 4"
    kind: result
    source: own
    statement: |
      [bias and variance for estimating total treatment effects]
      Assume Assumptions~\ref{assump:interference}, \ref{assump:random-graph} and
      \ref{assump:unconfoundedness}. Consider a linear regression over the parametric potential
      outcome model \eqref{eq:linear-model} with estimated parameters $\hat\beta, \hat\gamma$.
      Let $\hat\tau^{(t)}=\hat\beta+\hat\gamma$. If $|\mathrm{Corr}(\bm Z_I,\bm \rho_I)|< 1$, we have
      \[
      \mathbb E[\hat\tau^{(t)}\mid\mathcal Y]=\bar\tau^{(t)},\quad\text{ and }\quad \mathrm{Var}[\hat\tau^{(t)}\mid \mathcal G, \bm Z_A, \bm Z_I]=\frac{\sigma^2}{n_I}\frac{\mathrm{Var}[\bm Z_I-\bm \rho_I]}{\mathrm{Var}[\bm Z_I]\mathrm{Var}[\bm \rho_I]-\mathrm{Cov}^2[\bm Z_I,\bm \rho_I]}.
      \]
      The variance is lower bounded by $\sigma^2/(n_I\mathrm{Var}[\bm\rho_I])$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Equation (5)"]
    depends_on: ["Equation (5)", "Section 2.2 (rho_I = Gamma Z_A)"]
    readings:
      - choice: "Var, Cov and Corr of vectors"
        reading: "population (1/n_I) moments of the entries of Z_I and rho_I"
        evidence: "Appendix D's X^T X"
      - choice: "|Corr| < 1"
        reading: "Var[Z_I] Var[rho_I] - Cov^2[Z_I, rho_I] > 0 (both variances positive and the vectors not collinear), so X^T X is invertible"
        evidence: "Corr is undefined when a variance is 0; S is the determinant the proof divides by"
      - choice: "what the expectation averages over"
        reading: "printed: given Y (which fixes epsilon), over G, Z_A and Z_I; the proof's reading: over epsilon, given the design"
        evidence: "as for Theorem 3 (finding 3)"
symbols:
  - name: "\\mathbb S_I"
    meaning: "sample variance over V_I with divisor n_I - 1 (Theorem 2)"
  - name: "Var[v], Cov[u, v] of a vector"
    meaning: "population moments of the entries, divisor n_I (Theorems 3 and 4, Appendix D)"
  - name: "\\Delta"
    meaning: "Gamma Z_A - rho 1, the deviation of the independent units' interference from the target; written Delta_I in Appendix B"
  - name: "\\epsilon (Appendix A)"
    meaning: "a small exponent in the error term n^{epsilon + 2/3}, unrelated to the noise epsilon_i of Equation (5)"
```

## Findings

### 1. Theorem 1 fails for `s = n/log n` (major; verified by hand and numerically)

**Printed.** For `G(n, p)` with `p = s/n`, `s = Ω(log n)` (and `s = o(n)`, from the paragraph
before), the greedy independent set has size at least `n log s/s` with high probability.

**What is true.** Run Algorithm 1 by deferred decisions: after `t` picks, the `X_t` vertices still
available are those not adjacent to any picked vertex, and each pick reveals only the edges from
the picked vertex. So `X_0 = n`, `X_{t+1} ~ Bin(X_t − 1, q)` with `q = 1 − p`, and `|V_I| = T`,
the hitting time of 0. (The mirror test checks that the exact law of `|V_I|` over all graphs and
all choice sequences equals the chain's law for `n = 3, 4`.) Then
`E[X_{t+1} + q/p | X_t] = q(X_t + q/p)`, so `M_t = q^{−t}(X_t + q/p)` is a martingale up to `T`,
with `Var(M_{(k−1)∧T}) ≤ n(q^{−(k−1)} − 1)`. On `{T ≥ k}`, `X_{k−1} ≥ 1`, so
`M_{k−1} − M_0 ≥ g := q^{−(k−1)}/p − n − q/p`, and Chebyshev gives
`P(T ≥ k) ≤ n q^{−(k−1)}/g²` when `g > 0`. For `s = n/log n` and `k = n log s/s`,
`kp = log s` and `k p²/2 → 1/2`, so `q^{−k} ≈ e^{1/2} n/log n`, `g ≈ (e^{1/2} − 1) n`, and
`P(|V_I| ≥ n log s/s) ≤ (e^{1/2}/(e^{1/2} − 1)² + o(1))/log n → 0`.

Exact recursion on the chain (`checks/thm1_chain.py`) gives `P(T ≥ k)` = 0.142, 0.115, 0.081,
0.054 at `n` = 1000, 3000, 10000, 30000 for `s = n/log n`; about 0.46 for `s = √n` and about 0.92
for `s = n^{1/3}`. A Monte Carlo of Algorithm 1 itself on `G(300, p)` (16000 replications, seed
7, `checks/thm1_mc.py`) agrees with the chain: 0.5095 ± 0.0040 against 0.5132 at `s = √300`, and
0.2338 ± 0.0033 against 0.2372 at `s = 300/log 300`. The test checks the `n = 1000` value.

**Where the proof fails.** Appendix A applies the differential-equation method with error
`O(n^{2/3+ε}(s + log n))` and needs it below `n z(log s/s) ≈ n/s²`, which holds only for
`s ≪ n^{1/9}`; it also approximates the discrete decay `q^t` by `e^{−st/n}`, and the gap
`k p²/2` is what pushes the size below `n log s/s` once `s² log s ≳ 2n`. Smaller slips: the
initial condition `z(0) = X(0) = n` should be `z(0) = 1` after scaling, the bound in (P2) is
`e²(s + log n) − 1`, not `2(s + log n) − 1`, and (P3) conditions on the event `E` without saying
so.

**Severity.** Major: the theorem is the paper's main design guarantee and the comparison with
ego-clusters in Table 1 rests on its `log s` factor. For `s ≤ n^{1/3}` the numerics suggest the
claim holds; for `s = √n` the probability seems to stay near 1/2 (suspected from numerics, not
proved). Not formalized (below).

### 2. Theorem 2's bias bound is false for the population estimand (moderate; Lean)

**Printed.** `E[τ̂^{(d)}(ρ) − τ̄^{(d)}(ρ) | 𝒴, 𝒢, Z_A] ≤ (2L/n_I)‖Δ‖₁`, with `τ̄^{(d)}(ρ)` the
average direct effect over all `n` units (Section 2.1).

**Counterexample.** `population_bias_counterexample`: the path `0 - 1 - 2`, `V_I = {0, 2}`,
`Z_1 = 0`, target `ρ = 0`. Then `Δ = 0`, so the bound is 0 for every `L`. Outcomes constant in
`ρ` (so `L`-Lipschitz for every `L`) with direct effect 0 at units 0 and 2 and `−1` at unit 1
give `E τ̂ − τ̄^{(d)}(0) = 1/3`. The mirror test repeats it.

**What is true.** The proof works with the average over `V_I`, `τ̄_I(ρ)`. For that estimand
`direct_bias_le` proves the two-sided bound `|E τ̂ − τ̄_I(ρ)| ≤ (2L/n_I)‖Δ‖₁`, stronger than the
printed one-sided one. The paper's Assumptions 2 and 3 make `τ̄_I` and `τ̄` equal in expectation
over the super-population, but not given `𝒴`, which the display conditions on. The variance
bound (`direct_variance_le`) holds as printed, for any `M ≥ Y_max`, and needs no sign on `L`.
`E_tauHat` and `Var_tauHat` give the exact mean and variance at the realized `ρ_I`.

**Slips in the proof (nit).** Appendix B writes `Y_i(0, ρ_i) − Y_i(1, ρ)` where it needs
`Y_i(0, ρ_i) − Y_i(0, ρ)`, flips the sign of `δ_i` once, and has a garbled line
`2S_I[…] − S_I`. None changes the result.

**Severity.** Moderate: the bound is right for the estimand the proof uses, and wrong only by the
choice of average; a reader computing the bias for `τ̄` over all units would be misled.

### 3. Theorems 3 and 4 condition on the potential outcomes (minor; Lean)

**Printed.** Theorem 3: `E[γ̂ | 𝒴] = τ̄^{(i)}(z, 1, 0)` and
`Var[γ̂ | 𝒴, 𝒢, Z_A] = σ²/(n_I Var[ρ_I])`. Theorem 4: `E[β̂ + γ̂ | 𝒴] = τ̄^{(t)}` and
`Var[β̂ + γ̂ | 𝒢, Z_A, Z_I] = (σ²/n_I) Var[Z_I − ρ_I]/(Var Z_I Var ρ_I − Cov²)`, at least
`σ²/(n_I Var ρ_I)`.

**What fails.** Under model (5), `𝒴` fixes `α, β, γ` and every `ε_i`. Given `(𝒴, 𝒢, Z_A)` nothing
is random, so the variance is 0. `E[γ̂ | 𝒴]` averages only over the graph and the algorithm, and
Assumption 3 (independence of `𝒢` and `𝒴`) does not make it `γ`: with a point-mass graph law,
`spillover_given_outcomes_counterexample` gives `γ̂ = γ + 1` (`ρ_I = (0, 1)`, `ε = (0, 1)`), and
`total_given_outcomes_counterexample` gives `β̂ + γ̂ = β + γ + 1` (`Z_I = (0, 0, 1)`,
`ρ_I = (0, 1/2, 1)`, `ε = (0, 0, 1)`). Unbiasedness given `𝒴` would need an exchangeable graph law
and a procedure that treats units symmetrically, which the paper does not assume.

**What is true.** The proofs cite the textbook OLS facts, which hold with the design fixed and
the errors random. `spillover_mean_variance` and `total_mean_variance` prove the printed means
and variances in that reading, from a general `contrast_mean_variance` (for any full-rank design,
`v ⬝ β̂` has mean `v ⬝ β` and variance `σ² vᵀ(XᵀX)⁻¹v`). `total_variance_ge` proves the lower
bound; it is `(b − c)² ≥ 0` with `b = Var ρ_I`, `c = Cov(Z_I, ρ_I)`.

**Other slips.** "Set `V_I = z1`" means `Z_I = z1`; then the design `[1, Z_I, ρ_I]` is singular
(`design3_const_not_injective`), and the regression is Appendix C's, on `[1, ρ_I]`. Appendix D
says the bound is attained at `Z_I = ρ_I`, where the design is singular
(`design3_self_not_injective`); it is attained when `Cov(Z_I, ρ_I) = Var ρ_I`, for example
`Z_I = (0, 0, 1)`, `ρ_I = (0, 1/2, 1)` (`total_lower_bound_attained`).

**Severity.** Minor: the repair is the reading the proofs use, and the formulas survive it.

### 4. The remark after (4): "bounded below" should be "bounded above" (minor; Lean)

**Printed.** The objective of (4) "is bounded below by `n_I/4`, the largest eigenvalue of
`I − n_I⁻¹11ᵀ`", and (4) is a "concave quadratic programming".

**What is true.** The objective is `∑(ρ_i − ρ̄)²` with `ρ_I = Γ Z_A` (`centering_quadForm`). On
`[0, 1]^{n_I}` it is at most `n_I/4` (`sum_sq_dev_le_card_div_four`), attained at
`(1, …, 1, 0, …, 0)` (`objective_bound_attained`); `Z_A = 0` gives 0
(`objective_lower_bound_counterexample`). The centering matrix's largest eigenvalue is 1. The
problem maximizes a convex quadratic, which is why the relaxation to `[0, 1]^{n_A}` keeps the
optimum at a vertex; the relaxation claim is right, the word "concave" is not.

**Severity.** Minor: a direction and naming slip in a remark.

### 5. The remark after (2) needs `d_i > 0` (remark; Lean)

`Z_A = 1` gives `ρ_i = 1` only at independent units with a neighbor (`rho_eq_one_of_aux_true`);
an isolated unit has `ρ_i = 0` whatever the assignment (`rho_eq_zero_of_isolated`). Section 3.2
assumes a connected network, which rules this out. `Z_A = 0` gives `ρ_I = 0`
(`rho_eq_zero_of_aux_false`).

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Equation (1) | `ρ_i = 0` when `N_i` is empty | `ρ_i` is `0/0` otherwise | omitted by the paper (a commented-out line sets `ρ_i = Z_i`); Section 3.2 assumes a connected network |
| Section 2.2, Remark after (2) | `IsIndep G V_I` | every neighbor of `i ∈ V_I` lies in `V_A` | stated (`G_I` null) |
| Remark after (2) | `(G.N i).Nonempty` for `ρ = 1` | `Γ` has rows `d_i⁻¹` | implied by the connected-network assumption |
| Theorem 2 | `n_I` even, `n_I ≥ 2` | half of `V_I` is treated; `S_I` divides by `n_I − 1` | implied by the design |
| Theorem 2 | `ρ ∈ [0, 1]` and the Lipschitz condition only on `[0, 1]` | as printed | stated |
| Theorem 2 | `M` bounds the deviations of `Y_i(1, ρ) + Y_i(0, ρ)` | the printed `Y_max` is one such `M` | stated (weaker in Lean) |
| Theorem 2 | estimand averaged over `V_I` | the printed estimand fails (finding 2) | finding |
| Theorems 3, 4 | design fixed; errors square-integrable, mean zero, variance `σ²`, uncorrelated (`HomoskedasticErrors`) | OLS mean and variance | regularity the proofs presuppose (Equation (5), Assumption 2); replaces the printed conditioning (finding 3) |
| Theorem 3 | `Var ρ_I > 0` | the formula divides by it | implied by the formula |
| Theorem 4 | `Var Z_I Var ρ_I − Cov²(Z_I, ρ_I) > 0` | `XᵀX` invertible | equivalent to the printed `|Corr| < 1` with both variances positive |
| Theorems 2 to 4 | Assumptions 2 and 3 not used | the Lean results are conditional on the graph and design | the paper invokes them but its proofs do not use them |

## What is formalized

| Label | Lean | Verdict | Severity |
|---|---|---|---|
| Equation (1) | `rho` | asStated | none |
| Assumption 1 | `InterferenceOnProportion`, `exists_factor_of_interferenceOnProportion` | asStated | none |
| Section 2.2 (rho_I = Gamma Z_A) | `rho_eq_sum_gammaMat`, `rho_eq_of_eqOn_compl` | asStated | none |
| Remark after Equation (2) | `rho_eq_one_of_aux_true`, `rho_eq_zero_of_aux_false`, `rho_eq_zero_of_isolated` | asStated | remark |
| Remark after Equation (4) | `objective_lower_bound_counterexample`, `sum_sq_dev_le_card_div_four`, `objective_bound_attained`, `centering_quadForm` | corrected | minor |
| Equation (3) | `tauHatG` | asStated | none |
| Theorem 2 | `population_bias_counterexample`, `direct_bias_le`, `direct_variance_le`, `E_tauHat`, `Var_tauHat` | corrected | moderate |
| Equation (5) | `linPO` | asStated | none |
| Theorem 3 | `spillover_mean_variance`, `avg_spillover_linPO`, `spillover_given_outcomes_counterexample`, `design3_const_not_injective` | corrected | minor |
| Theorem 4 | `total_mean_variance`, `total_variance_ge`, `avg_total_linPO`, `total_given_outcomes_counterexample`, `total_lower_bound_attained`, `design3_self_not_injective` | corrected | minor |

Files: `Setting.lean` (Equation (1), Assumption 1, Section 2.2, the remark after (2)),
`Direct.lean` (Equation (3), Theorem 2), `Regression.lean` (Equation (5), Theorems 3 and 4, the
remark after (4)), `Paper.lean` (tags).

## What is not formalized, and why

- **Theorem 1** (`paper_not_formalized`, severity major). The claim is false in part of its
  regime (finding 1), so the formalizable content is the counterexample, an asymptotic statement
  about the greedy process on `G(n, s/n)`. It needs the reduction of Algorithm 1 to the chain
  `X_{t+1} ~ Bin(X_t − 1, q)` (a deferred-decisions coupling on random graphs), which nothing
  upstream provides (see below), and then the martingale Chebyshev bound. The hand argument and
  the numerics are in finding 1; the mirror test checks the reduction exactly for `n = 3, 4`.
- Assumptions 2 and 3, Algorithm 1, and Equations (2) and (4) are outline entries of kind
  assumption or definition. Algorithm 1 is not defined in Lean; Equations (2) and (4) enter
  through `delta` and `centering_quadForm`.

## Upstream search

Searches with `scripts/find-upstream.py -s cai-zhang-airoldi`, log
`~/data/experiment-lib/logs/upstream-search/2026-12-15-cai-zhang-airoldi.txt` (the 14:32 run
holds all terms: `greedy independent|random greedy|independence number`, `deferred decisions?`,
`Erd.s.?R.nyi`, `IsIndepSet`, `differential equations? method|Wormald`, `Gauss.?Markov`,
`multipleOlsEstimate`, `complete(ly)? randomi[sz]`, `difference.in.means`, `homoskedastic`).
Earlier runs that day also searched `complete randomization`, `Neyman`, `simple random
sampling`, `Frisch.?Waugh`, `simple linear regression`, `Frieze|Karo.ski`, and `Chernoff`; the
script overwrites the day's log, so only the last run is on disk.

- **Completely randomized design, mean and variance of a linear statistic: present.**
  `crdOn_prob` and `Var_crdOn_linear` in `ExperimentLib/Statistics/DesignBased/CompleteRandomization.lean`
  and Causalean's `crdOn`; used for `E_tauHat` and `Var_tauHat`. Causalean's
  `Var_diffInMeans_eq_neyman` (TwoStageInterference/DesignBasedDifferenceInMeans) is the
  no-interference case; it does not fit because the outcomes here are evaluated at unit-specific
  `ρ_i`, so `Var_crdOn_linear` was applied to the weights directly.
- **OLS normal equations: present.** `multipleOlsEstimate`, `gramMatrix_mulVec_multipleOlsEstimate`,
  `gramMatrix_transpose` in `PaperLib/Statistics/LinearModel/MultipleOLS.lean`; used.
- **OLS mean and covariance under homoskedastic errors: partial.**
  `PaperLib/Statistics/LinearModel/GaussMarkov.lean` (`IsGaussMarkovError`,
  `estimatorCov_linear`) fails to build on Lean v4.37 ("Numeric projections are disallowed",
  line 511), and `cov_glsEstimator` in `GeneralizedLeastSquares.lean` gives coordinate
  covariances of the GLS estimator for positive definite `Ω`, but its module is not built here and
  pulls in `Bayesian/UniversalKriging`; using it would also need `glsEstimator = multipleOlsEstimate`
  at `Ω = σ²I` and a bilinear expansion for the contrast `β̂ + γ̂`. `HomoskedasticErrors` restates
  `IsGaussMarkovError P u σ² 1` and `contrast_mean_variance` proves the contrast case from Mathlib's
  covariance API (`covariance_fun_sum_fun_sum`, `covariance_const_add_left`). MultipleOLS's
  two-predictor Cramer formulas are for an uncentered design without intercept; the centered
  solutions `solve2`, `solve3` are proved directly.
- **Greedy independent set on `G(n, p)` and its binomial-chain law: absent.** Terms
  `greedy independent|random greedy|independence number`, `deferred decisions?`, `IsIndepSet`,
  `Erd.s.?R.nyi`; the hits are independence-number results for fixed graphs,
  `PaperLib/Probability/Percolation/AdaptiveDeferred.lean` (deferred decisions for percolation,
  not graph processes), `PaperLib/Combinatorics/SimpleGraph/RandomGraph.lean` (clique
  asymptotics) and `ExperimentLib/Core/Design/ErdosRenyi.lean` (Erdős–Rényi as a product design).
- **Differential-equation method: partial.** `PaperLib/Probability/Combinatorics/WormaldMethod.lean`
  and `DifferentialEquationMethod.lean` (Warnke's version) state the method, but Theorem 1 is
  false in part of its regime, so the method would not prove the printed statement.
- **Independent sets: present.** Mathlib's `SimpleGraph.IsIndepSet`; not used, because the
  library's `ExperimentLib.Graph` (neighbor finsets) is the graph type of the design results, and
  `IsIndep` is a one-line predicate on it.
- **Proportion of treated neighbors: present, in another paper folder.** `fracTreated` in
  `ExperimentLib/Papers/LiWager/Setting.lean` is `rho` here. Papers cannot import each other, so
  `rho` duplicates it; moving it to `Core/` is a follow-up.

## Statement grades

<!-- Written by the step-9 back-translation reviewer. -->

```yaml
[]
```

## Proof sketches

<!-- Written by the step-9 re-derivation reviewer. -->

```yaml
[]
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.CaiZhangAiroldi.Paper`: builds, no `sorry`.
- `scripts/axcheck.sh CaiZhangAiroldi`: 29 of 29 aliases use only `propext`, `Classical.choice`,
  `Quot.sound`.
- `tests/test_exact_cai_zhang_airoldi.py` (14 tests, exact `Fraction` arithmetic except the
  `n = 1000` chain tail): `ρ_I = Γ Z_A` on a six-unit graph; Theorem 2's exact mean and variance
  and both bounds on a four-unit example, and the population counterexample; Theorems 3 and 4's
  weights, means, variances and lower bound on three designs, both conditioning counterexamples,
  the binary attainment and the singular designs; the remark after (4) on a grid; the greedy law
  equals the chain law for `n = 3, 4`; and the chain tail 0.142 at `n = 1000`, `s = n/log n`.
- `typos`: clean. Outline and coverage checks: see the commit.
- Review (step 9): not yet done.

## Upstream results used

- Causalean: `FiniteDesign`, `crdOn`, `FiniteDesign.E_congr`, `FiniteDesign.Var_congr`,
  `FiniteDesign.E_sum`.
- ExperimentLib: `ExperimentLib.Graph` (`Core/Graph.lean`), `crdOn_prob`, `Var_crdOn_linear`
  (`Statistics/DesignBased/CompleteRandomization.lean`).
- PaperLib: `multipleOlsEstimate`, `gramMatrix`, `gramMatrix_mulVec_multipleOlsEstimate`,
  `gramMatrix_transpose` (`Statistics/LinearModel/MultipleOLS.lean`).
- Mathlib: `covariance_fun_sum_fun_sum`, `covariance_const_add_left`,
  `covariance_const_add_right`, `covariance_const_mul_left`, `covariance_const_mul_right`,
  `covariance_self`, `Matrix.mulVec_surjective_iff_isUnit`, `Matrix.isUnit_iff_isUnit_det`.
