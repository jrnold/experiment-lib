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
   to 0 (Chebyshev gives `O(1/log n)`, an upper bound on the rate). `log` is the natural log, as
   the proof's ODE shows. The failure is in the exact constant, not the order: `|V_I|` falls short
   of `n log s/s` by `O(log s)` or so, and a `(1 − o(1))` version is plausible. The proof's error
   term beats its margin only for `s ≪ n^{1/9}`.
2. **Theorem 2's bias bound fails for the printed estimand (moderate; Lean counterexample).**
   With `τ̄^{(d)}` the average over all `n` units, as Section 2.1 defines it, the bias can be
   `1/3` when the bound is `0`. The bound holds, with an absolute value, for the average over
   `V_I`, which the proof uses. The variance bound holds as printed.
3. **Theorems 3 and 4 condition their means on the potential outcomes (minor; Lean arithmetic,
   conditioning argued here).** Given the potential outcomes the regression errors are fixed, so
   the conditional mean is the estimate itself; for Theorem 3, whose variance also conditions on
   `𝒴`, the conditional variance is 0. Theorem 4's variance conditions on `(𝒢, Z_A, Z_I)` only and
   holds as printed. With the design fixed and the errors random (homoskedastic, uncorrelated,
   mean zero) both theorems' means, variances and Theorem 4's lower bound hold (Lean). Appendix D's claim that the bound is attained at `Z_I = ρ_I` is wrong (the
   design is singular there); a binary `Z_I` attains it.
4. **The remark after (4) says "below" for "above" (minor; Lean).** The objective is at most
   `n_I/4` on `[0, 1]^{n_I}` (attained for even `n_I`), not at least, and `n_I/4` is not the
   centering matrix's largest eigenvalue (that is 1).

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

**Which log.** `log` is the natural log: the proof's ODE solution
`z(t) = −(1 − p)/s + (1 + (1 − p)/s) e^{−st}` fixes it. With base 10 the target `n log₁₀ s/s` is
smaller by a factor `ln 10`, and the claim would not fail at `s = n/ln n`.

**Constant, not order.** The failure is in the exact constant. The re-derivation reviewer's
heuristic, suspected and not proved, is `T ≈ k + n/s² − (ln s)/2 + 1` with standard deviation
about `√(n/s)`, where `k = n ln s/s`; so `T = k − O(log s)` in the sparse part of the regime and a
`(1 − o(1)) n log s/s` version of the theorem is plausible. The same heuristic gives about 0.45 at
`s = √n`, `n = 3·10⁴` (the recursion gives about 0.46), and suggests that the printed claim fails
for `s ≳ n^{1/3}` and that the probability tends to 0 once `s ≫ n/ln² s`. The `O(1/log n)` above
is only the Chebyshev bound, not the true rate of decay.

**Severity.** Major: a main claim is false as printed (README, "Severities"), and the comparison
with ego-clusters in Table 1 rests on its `log s` factor; the order `n log s/s` survives. For
`s ≤ n^{1/3}` the numerics suggest the claim holds; for `s = √n` the probability seems to stay
near 1/2 (suspected from numerics, not proved). Not formalized (below).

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
choice of average; a reader computing the bias for `τ̄` over all units would be misled, and
Section 3.1 invokes Assumptions 2 and 3 to relate the two averages. Minor is arguable, since the
proof's first line already uses the `V_I` average, which makes the slip plain to a reader of the
appendix.

### 3. Theorems 3 and 4 condition their means on the potential outcomes (minor; Lean)

**Printed.** Theorem 3: `E[γ̂ | 𝒴] = τ̄^{(i)}(z, 1, 0)` and
`Var[γ̂ | 𝒴, 𝒢, Z_A] = σ²/(n_I Var[ρ_I])`. Theorem 4: `E[β̂ + γ̂ | 𝒴] = τ̄^{(t)}` and
`Var[β̂ + γ̂ | 𝒢, Z_A, Z_I] = (σ²/n_I) Var[Z_I − ρ_I]/(Var Z_I Var ρ_I − Cov²)`, at least
`σ²/(n_I Var ρ_I)`.

**What fails.** Under model (5), `𝒴` fixes `α, β, γ` and every `ε_i`. So both means, and Theorem
3's variance, are taken with the errors fixed. Given `(𝒴, 𝒢, Z_A)` nothing is random, so Theorem
3's conditional variance is 0. `E[γ̂ | 𝒴]` averages only over the graph and the algorithm, and
Assumption 3 (independence of `𝒢` and `𝒴`) does not make it `γ`: under a graph law with one point
mass the design is fixed, the estimate is a fixed number, and it can differ from the effect.
`spillover_given_outcomes_counterexample` gives `γ̂ = γ + 1` (`ρ_I = (0, 1)`, `ε = (0, 1)`), and
`total_given_outcomes_counterexample` gives `β̂ + γ̂ = β + γ + 1` (`Z_I = (0, 0, 1)`,
`ρ_I = (0, 1/2, 1)`, `ε = (0, 0, 1)`). These two Lean statements (`Regression.lean`, lines 515 and
527 at review) formalize only the arithmetic; the conditioning step that turns them into
counterexamples is the argument in this paragraph. Unbiasedness given `𝒴` would need an
exchangeable graph law and a procedure that treats units symmetrically, which the paper does not
assume. Theorem 4's variance conditions on `(𝒢, Z_A, Z_I)` without `𝒴`, so the errors stay random
and it holds as printed.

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
`I − n_I⁻¹11ᵀ`, by taking `ΓZ_A = (1, …, 1, 0, …, 0)`. The optimum may not be attainable when it is
outside the manifold of `Γ`."

**Reading.** Read literally, "bounded below" is a universal lower bound over `[0, 1]^{n_I}`, which
is false. The alternative reading, "the maximum is at least `n_I/4`, witnessed by
`(1, …, 1, 0, …, 0)`", is true but trivial. The next sentence, that the optimum may not be
attainable, makes sense only if `n_I/4` bounds the optimum from above. So "below" is a slip for
"above"; the Lean refutes the literal reading and proves the corrected one.

**What is true.** The objective is `∑(ρ_i − ρ̄)²` with `ρ_I = Γ Z_A` (`centering_quadForm`). On
`[0, 1]^{n_I}` it is at most `n_I/4` (`sum_sq_dev_le_card_div_four`), attained at
`(1, …, 1, 0, …, 0)` with equal halves when `n_I` is even (`objective_bound_attained`, the
`n_I = 2` instance); for odd `n_I` the maximum is `(n_I² − 1)/(4 n_I)`. `Z_A = 0` gives 0
(`objective_lower_bound_counterexample`, also `n_I = 2`). The centering matrix's largest
eigenvalue is 1, not `n_I/4`. The paper's "concave quadratic programming" is the standard name for
this problem (maximizing a convex quadratic is minimizing a concave one), and the relaxation to
`[0, 1]^{n_A}` keeps the optimum at a vertex, as the paper says.

**Severity.** Minor: a direction slip and a wrong eigenvalue in a remark.

### 5. The remark after (2) needs `d_i > 0` (remark; Lean)

`Z_A = 1` gives `ρ_i = 1` only at independent units with a neighbor (`rho_eq_one_of_aux_true`);
an isolated unit has `ρ_i = 0` whatever the assignment (`rho_eq_zero_of_isolated`). Section 3.2
assumes a connected network, which rules this out. `Z_A = 0` gives `ρ_I = 0`
(`rho_eq_zero_of_aux_false`). The remark's second sentence, that for general `0 < ρ < 1` the
bound is not attainable, is not formalized.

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
| Assumption 1, Theorems 2 to 4 | outcomes given as `Y : V → Bool → ℝ → ℝ`, a function of `(Z_i, ρ_i)` | Assumption 1 is built into the type | equivalent to `InterferenceOnProportion` by `assumption_1_factor` (`exists_factor_of_interferenceOnProportion`) |
| Remark after (4) | `n_I` even for the attainment of `n_I/4` | for odd `n_I` the maximum is `(n_I² − 1)/(4 n_I)` | omitted by the paper; `remark_eq_4_counterexample` and `remark_eq_4_attained` (`Regression.lean`, lines 592 and 599 at review) are `n_I = 2` instances |
| Remark after (2) | second sentence (not attainable for `0 < ρ < 1`) | none | not formalized |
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
  upstream provides (PaperLib's greedy-independent-set files work on a fixed graph; see below),
  and then the martingale Chebyshev bound. The hand argument and
  the numerics are in finding 1; the mirror test checks the reduction exactly for `n = 3, 4`.
- The second sentence of the remark after (2) (no exact match for general `0 < ρ < 1`) is not
  formalized; it is hedged by "general", and on some graphs the match is exact.
- Assumptions 2 and 3, Algorithm 1, and Equations (2) and (4) are outline entries of kind
  assumption or definition. Algorithm 1 is not defined in Lean; Equations (2) and (4) enter
  through `delta` and `centering_quadForm`.

## Upstream search

The step-9 reviewer reran the search with its own terms; that log is
`~/data/experiment-lib/logs/upstream-search/2026-12-15-cai-zhang-airoldi-review.txt` (terms
include `random greedy|greedy (algorithm|independent|matching)`, `greedy independent set`,
`G\(n,? ?p\)|binomial random graph`, `covariance of (the )?(OLS|least squares)|OLS covariance`,
`hitting time`, `binomial chain|Markov chain.*binomial|branching`). Its findings are folded in
below. Original searches with `scripts/find-upstream.py -s cai-zhang-airoldi`, log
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
  `ExperimentLib/Statistics/Regression/OLSCovariance.lean` (now on `main`) overlaps the variance
  half: `cov_multipleOlsEstimate` gives `Cov(β̂_j, β̂_k) = (A Σ Aᵀ)_{jk}` with `A = olsMap X`, and
  `olsMap_mul_transpose` gives `A Aᵀ = (XᵀX)⁻¹`. With `Σ = σ²I` the contrast variance follows by
  a bilinear expansion over coordinates; that file has no mean statement.
  `contrast_mean_variance` was written before the file reached the branch and is kept: it proves
  the contrast's mean and variance together, and routing the variance through
  `cov_multipleOlsEstimate` would replace a short `dotProduct` computation by the coordinate
  expansion. Its module docstring cites the overlap.
- **Greedy independent set: partial.** `PaperLib/Combinatorics/SimpleGraph/GreedyIndepSet/Basic.lean`
  and `LowerBound.lean` define `randomGreedyIndepSet` (random-order greedy on a fixed finite
  graph) and `residualGraph`, and prove the first-choice recursion (`randomGreedyIndepSet_of_first`,
  `greedyIndepMean_eq_average`), `card_residualVerts_eq`, the mean and variance, and Chebyshev and
  Cantelli bounds (found by the step-9 reviewer). They have no `G(n, p)` law and no binomial chain
  `Bin(X − 1, q)`, which is what Theorem 1 needs. The original search (terms
  `greedy independent|random greedy|independence number`, `deferred decisions?`, `IsIndepSet`,
  `Erd.s.?R.nyi`) missed them; its other hits are independence-number results for fixed graphs,
  `PaperLib/Probability/Percolation/AdaptiveDeferred.lean` (deferred decisions for percolation),
  `PaperLib/Combinatorics/SimpleGraph/RandomGraph.lean` (clique asymptotics) and
  `ExperimentLib/Core/Design/ErdosRenyi.lean` (Erdős–Rényi as a product design).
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

Written by the step-9 back-translation reviewer, who read only the Lean.

```yaml
- alias: eq_1_rho
  label: "Equation (1)"
  grade: regularity
  back_translation: |
    For a graph G on a finite unit type V, an assignment z : V -> Bool and a unit i,
    rho_i = (sum_{j in N_i} 1{z_j = true}) / |N_i|, with the Lean convention x/0 = 0, so rho_i = 0
    when N_i is empty. The paper's formula is identical when d_i > 0; for d_i = 0 it is undefined
    (the paper leaves the case out), and the convention fills it. Nothing is random.
- alias: assumption_1
  label: "Assumption 1"
  grade: regularity
  back_translation: |
    For a graph G and outcome table Y : V -> (V -> Bool) -> R: for every unit i and every pair of
    assignments z, z', if z_i = z'_i and rho_i(z) = rho_i(z') then Y_i(z) = Y_i(z'). This is the
    paper's assumption verbatim. The only addition is the 0/0 = 0 convention for isolated units
    inside rho, which the paper's setting presupposes away.
- alias: assumption_1_factor
  label: "Assumption 1"
  grade: matched
  back_translation: |
    If Y satisfies the interference assumption, there is f_i : Bool x R -> R for each unit with
    Y_i(z) = f_i(z_i, rho_i(z)) for every z. This is the reading "we write Y_i(Z_i, rho_i)" the
    outline records. f is defined on all of R rather than [0, 1], which loses nothing (restrict
    it). Only the forward direction is proved; the converse is immediate.
- alias: sec_2_2_rho_eq_gamma
  label: "Section 2.2 (rho_I = Gamma Z_A)"
  grade: regularity
  back_translation: |
    For an independent set V_I (no i, j in V_I with j in N_i), a unit i in V_I and any assignment
    z: rho_i = sum over j not in V_I of Gamma_ij * 1{z_j}, where Gamma_ij = 1/|N_i| if j not in V_I
    and j in N_i, else 0. This is rho_I = Gamma Z_A with Gamma extended by zero off V_I x V_A.
    The paper's Gamma is undefined at d_i = 0; Lean's row is then zero and rho_i = 0, consistent
    with the rho convention.
- alias: sec_2_2_rho_indep_ZI
  label: "Section 2.2 (rho_I = Gamma Z_A)"
  grade: matched
  back_translation: |
    For an independent set V_I, i in V_I, and two assignments z, z' that agree on every unit
    outside V_I, rho_i(z) = rho_i(z'). This is "rho_I is determined by Z_A".
- alias: remark_eq_2_one
  label: "Remark after Equation (2)"
  grade: regularity
  back_translation: |
    For an independent set V_I, i in V_I with N_i nonempty, and an assignment with every unit
    outside V_I treated, rho_i = 1. This is the rho = 1 half of "Z_A = rho 1 matches exactly",
    with the side condition d_i > 0 that the paper's Gamma and Section 3.2 presuppose.
- alias: remark_eq_2_zero
  label: "Remark after Equation (2)"
  grade: matched
  back_translation: |
    For an independent set V_I, i in V_I, and an assignment with no unit outside V_I treated,
    rho_i = 0 (no neighbor condition needed). This is the rho = 0 half of the remark.
- alias: remark_eq_2_isolated
  label: "Remark after Equation (2)"
  grade: side result
  back_translation: |
    If N_i is empty then rho_i = 0 under every assignment. This shows the d_i > 0 condition in
    remark_eq_2_one is needed; it is not a version of the paper's claim.
- alias: remark_eq_4_counterexample
  label: "Remark after Equation (4)"
  grade: counterexample
  back_translation: |
    There is x : Fin 2 -> R with every x_i in [0, 1] and sum_i (x_i - xbar)^2 < 2/4 (take
    x = 0, objective 0). So "the objective is bounded below by n_I/4 on [0, 1]^{n_I}" fails.
    The statement is about a free vector x, not about x = Gamma Z_A for a graph; the link
    (Z_A = 0 gives rho_I = 0, by remark_eq_2_zero) and the identification of the objective with
    sum (x_i - xbar)^2 (centering_quadForm) are in other declarations. It refutes only the
    reading "universal lower bound over [0, 1]^{n_I}", which the outline adopts.
- alias: remark_eq_4_upper
  label: "Remark after Equation (4)"
  grade: repair
  back_translation: |
    For a finite index type and x with every x_i in [0, 1], sum_i (x_i - xbar)^2 <= n/4. This is
    the corrected remark (an upper bound), matching the finding. The eigenvalue half of the
    printed sentence ("n_I/4 is the largest eigenvalue of I - 11^T/n_I", in fact 1) is not
    stated in Lean.
- alias: remark_eq_4_attained
  label: "Remark after Equation (4)"
  grade: side result
  back_translation: |
    For x = (1, 0) on Fin 2, sum_i (x_i - xbar)^2 = 2/4. This is the n = 2 instance of the
    paper's witness (1, ..., 1, 0, ..., 0); the general even-n_I attainment is not stated in Lean.
- alias: remark_eq_4_quadForm
  label: "Remark after Equation (4)"
  grade: side result
  back_translation: |
    For any x : iota -> R, x^T (I - n^{-1} 1 1^T) x = sum_i (x_i - xbar)^2. With x = Gamma Z_A
    (sec_2_2_rho_eq_gamma) this identifies the objective of (4) with n_I Var[rho_I]. A proof step
    behind the remark, not a version of its claim.
- alias: eq_3_estimator
  label: "Equation (3)"
  grade: matched
  back_translation: |
    On a graph G with a set V_I, fixed Z_A and a function Y : V -> Bool -> R -> R giving
    Y_i(z, rho), the estimator at an assignment Z_I of V_I is
    (2/n_I) sum_{i in V_I} Y_i(Z_i, rho_i) Z_i - (2/n_I) sum_{i in V_I} Y_i(Z_i, rho_i)(1 - Z_i),
    where Z = (Z_I, Z_A) glued and rho_i = rho_i(Z). This is Equation (3) with
    Y^obs_i = Y_i(Z_i, rho_i). The estimator is defined for every Z_I; the half-treated design
    enters only in the theorems.
- alias: thm_2_population_counterexample
  label: "Theorem 2"
  grade: counterexample
  back_translation: |
    On the path 0 - 1 - 2 there are V_I = {0, 2} (independent, size 2), Z_A = 0 and Y with
    |Y_i(b, x) - Y_i(b, y)| ≤ 0 * |x - y| (so L-Lipschitz for every L ≥ 0), Delta_i = 0 on V_I
    at target rho = 0, and E[tau-hat] - (1/3) sum over all three units (Y_i(1, 0) - Y_i(0, 0))
    = 1/3, E over complete randomization of one of the two units of V_I. So the printed bias bound
    (right side 0) fails for the average over all n = 3 units. It is a genuine counterexample
    to the printed estimand (Section 2.1). It does not use Assumptions 2 and 3, which the
    theorem invokes; the outline notes these are only used to relate the two averages.
    Y has no randomness here (the table is conditioned on).
- alias: thm_2_bias
  label: "Theorem 2"
  grade: repair
  back_translation: |
    On a graph with independent set V_I of even size >= 2, any Z_A, outcomes L-Lipschitz in rho
    on [0, 1] (for all units, both treatments) and target rho in [0, 1]:
    |E[tau-hat] - (1/n_I) sum_{i in V_I}(Y_i(1, rho) - Y_i(0, rho))| <= (2L/n_I) sum_{i in V_I}|Delta_i|,
    with Delta = Gamma Z_A - rho 1, E over complete randomization of n_I/2 of V_I. This is the
    printed bound with the estimand changed from the all-units average to the V_I average
    (the proof's estimand) and with an absolute value (stronger than printed). Graded against
    the finding, not the printed text. Evenness, n_I >= 2 and Lipschitz on [0, 1] are the
    paper's implicit design and assumption.
- alias: thm_2_variance
  label: "Theorem 2"
  grade: matched
  back_translation: |
    Same setting and hypotheses as thm_2_bias, plus M with |Y_i(1, rho) + Y_i(0, rho) - mean| <= M
    on V_I: |Var[tau-hat] - S_I[Y(1, rho) + Y(0, rho)]/n_I| <= 4/(n_I(n_I - 1)) (L M ||Delta||_1 +
    L^2 ||Delta||_1^2), S_I with divisor n_I - 1. Taking M = Y_max gives the printed bound; any
    larger M gives a weaker bound that the printed one implies (L >= 0). The variance does not
    involve the estimand, so the printed statement holds as written. Matched, so the label's
    verdict `corrected` rests on thm_2_bias.
- alias: thm_2_mean_exact
  label: "Theorem 2"
  grade: side result
  back_translation: |
    For independent units with fixed interference r_i, under complete randomization of n_I/2 of
    them (n_I even, >= 2): E[tau-hat] = (1/n_I) sum_i (Y_i(1, r_i) - Y_i(0, r_i)). The exact mean
    behind the bias bound (Appendix B), not a version of the printed claim.
- alias: thm_2_variance_exact
  label: "Theorem 2"
  grade: side result
  back_translation: |
    Same design: Var[tau-hat] = S_I[Y(1, r) + Y(0, r)]/n_I with S_I the divisor-(n_I - 1) sample
    variance of Y_i(1, r_i) + Y_i(0, r_i). The exact variance behind the variance bound, not a
    version of the printed claim.
- alias: eq_5_linear_model
  label: "Equation (5)"
  grade: matched
  back_translation: |
    linPO alpha beta gamma eps i z rho = alpha + beta z + gamma rho + eps_i: the outcome of unit i
    at treatment z and interference rho under the linear model. This is the functional form of
    (5). The noise law (Var eps_i = sigma^2, uncorrelated across units, here also mean zero) is
    not part of this definition: it lives in the separate, untagged structure
    HomoskedasticErrors (mean zero, finite variance sigma^2, pairwise uncorrelated), which is
    weaker than the paper's i.i.d. noise and costs nothing since alpha is free.
- alias: thm_3
  label: "Theorem 3"
  grade: repair
  back_translation: |
    Let rho_I be a fixed vector with population variance Var[rho_I] > 0, let every independent
    unit have treatment z, and let Y_i = alpha + beta z + gamma rho_i + u_i with u random,
    square-integrable, mean zero, common variance sigma^2, pairwise uncorrelated. Then the OLS
    slope of Y on [1, rho_I] has mean gamma and variance sigma^2/(n_I Var[rho_I]). This is the
    printed conclusion with the randomness moved from (graph, algorithm) given Y to the errors
    given the design. Printed (conditional on Y, which fixes the errors) it fails; graded against
    the finding. Var[rho_I] > 0 is presupposed by the printed formula.
- alias: thm_3_estimand
  label: "Theorem 3"
  grade: matched
  back_translation: |
    For any nonempty finite index set and the linear model (5), the average over units of
    Y_i(z, 1) - Y_i(z, 0) is gamma (the errors cancel). This identifies the estimand
    tau-bar^{(i)}(z, 1, 0) with gamma, as the theorem presupposes.
- alias: thm_3_given_outcomes_counterexample
  label: "Theorem 3"
  grade: counterexample
  back_translation: |
    For two units with rho = (0, 1) and errors eps = (0, 1) (equal to rho), the OLS slope of
    Y_i = a + gamma rho_i + eps_i on [1, rho] equals gamma + 1. The Lean statement is only this
    arithmetic fact. That it refutes the printed theorem rests on prose: conditional on Y the
    errors are fixed, a point-mass graph law satisfies Assumption 3, so E[gamma-hat | Y] =
    gamma-hat = gamma + 1 != gamma = tau-bar^{(i)}. Those steps (and that the design is then
    deterministic given the point mass) are not in Lean. The counterexample is valid on that
    reading, but a reader must take the conditioning argument from the note.
- alias: thm_3_design_singular
  label: "Theorem 3"
  grade: side result
  back_translation: |
    With Z_I = z 1 constant, the design [1, Z_I, rho_I] has dependent columns (its mulVec is not
    injective). Supports the reading that the regression is on [1, rho_I]; not a version of the
    claim.
- alias: thm_4
  label: "Theorem 4"
  grade: repair
  back_translation: |
    For fixed Z_I, rho_I with Var Z Var rho - Cov^2 > 0 (equivalently both variances positive and
    |Corr| < 1) and Y_i = alpha + beta Z_i + gamma rho_i + u_i with the same homoskedastic,
    uncorrelated, mean-zero errors: E[beta-hat + gamma-hat] = beta + gamma and
    Var[beta-hat + gamma-hat] = (sigma^2/n_I) Var[Z - rho]/(Var Z Var rho - Cov^2), moments with
    divisor n_I. The variance is the printed one (conditioning on G, Z_A, Z_I leaves the errors
    random, so it was correct as printed); the mean is repaired from conditioning on Y to
    conditioning on the design. Graded against the finding.
- alias: thm_4_lower_bound
  label: "Theorem 4"
  grade: matched
  back_translation: |
    Under the hypotheses of thm_4, Var[beta-hat + gamma-hat] >= sigma^2/(n_I Var[rho_I]). This is
    the printed lower bound, with the variance as an actual variance of the estimator rather than
    the displayed formula; the two coincide by thm_4. Needs Var[rho_I] > 0, which the hypothesis
    gives.
- alias: thm_4_estimand
  label: "Theorem 4"
  grade: matched
  back_translation: |
    For any nonempty index set under (5), the average over units of Y_i(1, 1) - Y_i(0, 0) is
    beta + gamma. This identifies tau-bar^{(t)} = tau-bar(1, 1, 0, 0) with beta + gamma.
- alias: thm_4_given_outcomes_counterexample
  label: "Theorem 4"
  grade: counterexample
  back_translation: |
    For Z_I = (0, 0, 1), rho_I = (0, 1/2, 1) and errors eps = Z_I, the OLS value beta-hat +
    gamma-hat equals beta + gamma + 1. Same status as thm_3_given_outcomes_counterexample: the
    Lean statement is the arithmetic; the conditioning on Y and the point-mass graph law that
    make it a counterexample to E[tau-hat | Y] = tau-bar^{(t)} are in prose.
- alias: thm_4_bound_attained
  label: "Theorem 4"
  grade: side result
  back_translation: |
    For Z_I = (0, 0, 1), rho_I = (0, 1/2, 1): Var[Z - rho]/(Var Z Var rho - Cov^2) = 1/Var[rho].
    So the lower bound is attained with binary Z_I. A related example (the paper's Appendix D
    claims attainment at Z_I = rho_I); not a version of the theorem.
- alias: thm_4_attainment_singular
  label: "Theorem 4"
  grade: side result
  back_translation: |
    With Z_I = rho_I, the design [1, Z_I, rho_I] has dependent columns (mulVec not injective),
    so S = 0 and the variance formula is undefined there. A check on Appendix D's attainment
    claim, not a version of the theorem.
```

## Proof sketches

Written by the step-9 re-derivation reviewer. Theorem 1 has no sketch (not formalized).

```yaml
- label: "Equation (1)"
  sketch: |
    `rho G z i` is the sum of `treatInd (z j)` over the neighbors `j` of `i`, divided by the number of
    neighbors; Lean's `x / 0 = 0` gives `ρ_i = 0` for a unit without neighbors, a case the paper
    leaves out. The only proof is `rho_mem_Icc`: each indicator is at most 1, so the sum is at most
    the degree and the quotient lies in `[0, 1]`.
- label: "Assumption 1"
  sketch: |
    `InterferenceOnProportion G Y` states the assumption verbatim: two assignments that agree at
    unit `i` and give it the same `ρ_i` give the same `Y_i`. `exists_factor_of_interferenceOnProportion`
    builds `f_i(b, r)` as `Y_i` at a chosen assignment `z'` with `z'_i = b` and `ρ_i(z') = r` (and 0
    when there is none). For a given `z` the witness set contains `z` itself, so the chosen `z'`
    agrees with `z` at `i` and has the same `ρ_i`, and the assumption gives `Y_i(z') = Y_i(z)`. This
    is the paper's notation `Y_i(Z_i, ρ_i)`; only the forward direction is proved.
- label: "Section 2.2 (rho_I = Gamma Z_A)"
  sketch: |
    For `i` in an independent set `V_I`, `IsIndep` puts every neighbor of `i` outside `V_I`, so
    `N_i` is a subset of the complement. `rho_eq_sum_gammaMat` extends the sum over `N_i` to the whole
    complement with `sum_subset` (`gammaMat` is zero off `N_i`), then pulls out the common factor
    `1/|N_i|`; this is `ρ_I = Γ Z_A`. `rho_eq_of_eqOn_compl` applies that identity to two assignments
    that agree off `V_I` and compares the sums term by term, so `ρ_I` depends on `Z_A` alone.
- label: "Remark after Equation (2)"
  sketch: |
    All three results are consequences of the identity `ρ_i = Σ_{j ∈ V_A} Γ_ij Z_j`. With `Z_A = 0`
    every summand vanishes (`rho_eq_zero_of_aux_false`, no condition on `N_i`). With `Z_A = 1` every
    neighbor of `i` lies off `V_I` and is treated, so the numerator equals `|N_i|` and the quotient
    is 1 when `N_i` is nonempty (`rho_eq_one_of_aux_true`). An isolated unit has an empty sum and
    `0/0 = 0`, so `ρ_i = 0` under every assignment (`rho_eq_zero_of_isolated`), which is why the
    paper's `ρ = 1` claim needs `d_i > 0`. The second sentence of the remark (the bound is not
    attainable for general `0 < ρ < 1`) is not formalized.
- label: "Remark after Equation (4)"
  sketch: |
    `centering_quadForm` shows `(I − n⁻¹11ᵀ)x = x − x̄1`, so the objective of (4) is
    `Σ(x_i − x̄)²` with `x = Γ Z_A`. On `[0, 1]^n` use `x_i² ≤ x_i`, so
    `Σ(x_i − x̄)² = Σx_i² − n x̄² ≤ n(x̄ − x̄²) ≤ n/4`, the last step from `n(x̄ − 1/2)² ≥ 0`
    (`sum_sq_dev_le_card_div_four`). So `n_I/4` is an upper bound, attained at `(1, 0)` for `n = 2`
    (`objective_bound_attained`; in general at a 0/1 vector with `n/2` ones, so `n_I` even), and the
    printed "bounded below by `n_I/4`" fails: `x = 0` gives objective 0
    (`objective_lower_bound_counterexample`, read as a universal bound over the box). The eigenvalue
    clause is also wrong (the largest eigenvalue of `I − n⁻¹11ᵀ` is 1; it is not formalized).
    The paper's own remark that the optimum may not be attainable fits the upper-bound reading.
- label: "Equation (3)"
  sketch: |
    `tauHat` is the difference in means over the independent units with the interference `r_i`
    held fixed, and `tauHatG` is the same estimator on a graph with `Y_i` evaluated at
    `(Z_i, ρ_i)` of the glued assignment. `tauHatG_eq` shows the two agree: `glue` returns `Z_I` on
    `V_I`, and `rho_eq_of_eqOn_compl` shows `ρ_i` of the glued assignment equals `ρ_i(Z_A)` for
    `i ∈ V_I`, so the only randomness left is `Z_I`.
- label: "Theorem 2"
  sketch: |
    Since `ρ_I = Γ Z_A` is fixed, `τ̂` is an affine function of the treatment indicators of a
    completely randomized design with `K = n_I/2`. The mean follows from `crdOn_prob`
    (`P(Z_i = 1) = K/n_I = 1/2`) and linearity (`E_tauHat`). The variance follows from
    `Var_crdOn_linear`, `Var(Σ c_j Z_j) = K(N − K)/(N(N − 1)) · Σ(c_j − c̄)²` with
    `c_j = (2/n_I)(Y_j(1, r_j) + Y_j(0, r_j))`, which gives `S_I[Y(1, r) + Y(0, r)]/n_I`
    (`Var_tauHat`). Bias: `E τ̂ − τ̄_I(ρ)` is `n_I⁻¹ Σ [(Y_i(1, r_i) − Y_i(1, ρ)) − (Y_i(0, r_i) −
    Y_i(0, ρ))]`, bounded termwise by `2L|r_i − ρ|` using the Lipschitz condition twice
    (`abs_E_tauHat_sub_tauBarI_le`, `direct_bias_le`), an absolute-value bound for the average over
    `V_I`. Variance bound: with `a = Y(1, r) + Y(0, r)`, `b = Y(1, ρ) + Y(0, ρ)` and `d = a − b`,
    `Σ(a − ā)² − Σ(b − b̄)² = Σd² + 2Σd(b − b̄) − n d̄²`; the cross term is at most `MΣ|d|`,
    `n d̄² ≤ Σd² ≤ (Σ|d|)²`, and `Σ|d| ≤ 2LΣ|Δ_i|`; dividing by `n_I(n_I − 1)` gives the printed
    bound with any `M ≥ Y_max` (`abs_sum_sq_dev_sub_le`, `direct_variance_le`). This replaces the
    printed derivation, whose last equality (`2S_I − S_I`) and sign of `δ_i` are garbled. The
    printed estimand `τ̄^{(d)}` averages over all `n` units and the bias bound fails for it:
    on the path `0 - 1 - 2` with `V_I = {0, 2}`, `Z_1 = 0`, `ρ = 0`, outcomes constant in `ρ` with
    direct effect 0 at units 0 and 2 and −1 at unit 1, `Δ = 0` but `E τ̂ − τ̄^{(d)}(0) = 1/3`
    (`population_bias_counterexample`).
- label: "Equation (5)"
  sketch: |
    `linPO α β γ ε i z ρ = α + β z + γ ρ + ε_i` is the linear potential-outcome model. It has no
    proof of its own; `avg_spillover_linPO` and `avg_total_linPO` (the `ε_i` cancel in the
    differences) identify the average spillover effect as `γ` and the average total effect as
    `β + γ`.
- label: "Theorem 3"
  sketch: |
    `contrast_mean_variance`: if `XᵀX w = v` then `v ⬝ β̂ = (X w) ⬝ y`
    (`dotProduct_multipleOlsEstimate`, from the normal equations
    `gramMatrix_mulVec_multipleOlsEstimate`); for `y = X b + u` this is `v ⬝ b + (X w) ⬝ u`, so with
    mean-zero, uncorrelated errors of variance `σ²` (`HomoskedasticErrors`, via
    `covariance_fun_sum_fun_sum`) the mean is `v ⬝ b` and the variance `σ² ‖X w‖² = σ² (w ⬝ v)`.
    For `Z_I = z1` the regression is on `[1, ρ_I]` (Appendix C), `v = (0, 1)`, and `solve2` gives
    `w = (−ρ̄, 1)/(n Var ρ_I)`, so `E γ̂ = γ = τ̄^{(i)}(z, 1, 0)` and
    `Var γ̂ = σ²/(n_I Var ρ_I)` (`spillover_mean_variance`), with the design fixed and the errors
    random. As printed, the statement conditions on `𝒴`, which fixes the errors: `γ̂` is then the
    linear statistic `Σ (ρ_i − ρ̄)/(n Var ρ) y_i` (`gammaHat_eq`), a fixed number, and for
    `ρ_I = (0, 1)`, `ε = (0, 1)` it equals `γ + 1` (`spillover_given_outcomes_counterexample`); the
    conditional variance is 0. With `Z_I = z1` the three-column design has dependent columns
    (`design3_const_not_injective`).
- label: "Theorem 4"
  sketch: |
    Same route as Theorem 3 with design `[1, Z_I, ρ_I]` and `v = (0, 1, 1)`. `solve3` solves the
    Gram system by Cramer's rule on the centered columns, giving the weights
    `((Var ρ − C)(Z_i − Z̄) + (Var Z − C)(ρ_i − ρ̄))/(n S)` with `C = Cov(Z_I, ρ_I)` and
    `S = Var Z Var ρ − C²` (`tauTotalHat_eq`). Hence `E(β̂ + γ̂) = β + γ` and
    `Var = (σ²/n_I)(Var Z + Var ρ − 2C)/S`, and `pvar_sub` identifies the numerator with
    `Var[Z_I − ρ_I]` (`total_mean_variance`). Lower bound: `Var ρ (Var Z + Var ρ − 2C) − S =
    (Var ρ − C)² ≥ 0`, so the ratio is at least `1/Var ρ` with equality iff `C = Var ρ`
    (`one_div_le_var_ratio`, `total_variance_ge`), the same condition the paper's calculus in `λ`
    reaches. The printed attainment at `Z_I = ρ_I` fails: the design has dependent columns and
    `S = 0` (`design3_self_not_injective`); the bound is attained at a binary `Z_I`, for example
    `Z_I = (0, 0, 1)`, `ρ_I = (0, 1/2, 1)`, where `C = Var ρ = 1/6` and `S = 1/108`
    (`total_lower_bound_attained`). The printed mean conditions on `𝒴`; with the errors fixed by
    `𝒴` the weights applied to `ε = (0, 0, 1)` give `β̂ + γ̂ = β + γ + 1` at that design
    (`total_given_outcomes_counterexample`). The printed variance conditions on `(𝒢, Z_A, Z_I)`
    only, so it is the design-fixed reading and holds as printed.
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
- Review (step 9): a back-translation reviewer graded every alias from the Lean alone (no
  `drift` or `assumed crux`), and a re-derivation reviewer re-derived findings 1 to 4 from the
  LaTeX and wrote the proof sketches. Their corrections are in: finding 3 narrowed to the means
  and Theorem 3's variance, the reading of the remark after (4) recorded and the "concave"
  complaint dropped, the Theorem 1 constant-versus-order and natural-log points, the ledger rows,
  and the greedy-independent-set and OLS-covariance upstream entries.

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
