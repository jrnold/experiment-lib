# Proof check: Liu, Hu & Zhang, "Estimating Treatment and Spillover Effects with the Ego-Cluster Experimental Design" (arXiv:2605.00534v1)

Source: arXiv v1, LaTeX source (`~/data/experiment-lib/papers/2605.00534/src/main.tex`; Figure 1
read from `src/figure/egoC_example.pdf`), licence arXiv non-exclusive distribution 1.0. The arXiv
source contains only the main text. The supplement (Lemma S1, the proofs of Theorems 1 to 5, the
Figure 1 calculations of Supplement S1 and the variance forms of Supplement 2.3) is not part of the
source, so no printed proof was available to check.

Read from: LaTeX source

## Summary

Lean: `ExperimentLib/Papers/LiuHuZhang/` (namespace `ExperimentLib.LiuHuZhang`), indexed by
`Paper.lean`. Python mirror: `tests/test_exact_liu_hu_zhang_ego_cluster.py`.

Everything in the main text that can be checked exactly holds. The asymptotic variances of
Theorem 2, `σ²_{τ,n} = 4σ²_ε(r̄_n²/b_n + 1)` and `σ²_{γ,n} = 4σ²_ε/b_n`, are right: re-derived
independently, the limiting Gram matrix `M` of `(T, ρ)` under ego-level Bernoulli(1/2) has
`det M = b_n/16`, `(M⁻¹)_{ρρ} = 4/b_n` and `(1,1) M⁻¹ (1,1)ᵀ = 4(r̄_n²/b_n + 1)` (Lean, and exact
enumeration in Python). The alter-reassignment formulas of §4.2 for `R*`, `r*`, `r̄*_n` and `b*_n`
are exact. The bounds in the text (`b_n ≤ r̄_n(2 − r̄_n)`, the Cauchy–Schwarz bound, the complete
randomization reductions, `N_i ⊆ 𝒩(i;4)`, the Assumption 5 sufficient conditions) hold. Theorems 1
to 5 are asymptotic statements whose proofs are in a supplement that is not in the arXiv source;
they are not formalized and their proofs were not checked.

Findings, most severe first:

1. **Assumption 6(a) is too weak for a dependency graph (minor, confirmed).** It asks only that
   `ε_i ⊥ ε_j` for each far-apart pair. The dependency-graph property behind Stein's method needs
   `ε_i` independent of the whole family `{ε_j : j far from i}` (and pairs independent of their
   joint complement, PaperLib's `ProbabilityTheory.IsPairDependencyNeighborhood`). Pairwise
   independence is strictly weaker (three-variable parity), so Assumption 6(a) does not make
   `G_Λ` a dependency graph for the errors. Whether the proof of Theorem 5 needs more than
   pairwise independence is unknown, since the proof is in the unavailable supplement.
2. **Figure 1's `N₁` omits unit 1 (nit, verified in Lean).** The paper defines `N_i = {j : Λ_ij
   = 1}` with `Λ_ii = 1`, so `1 ∈ N₁`; the printed list `{2, 3, 4, 5, 6, 7, 8, 10}` is `N₁ \ {1}`
   (`Fig1.fig1_depSet`, `Fig1.fig1_depSet_ne_printed`).
3. **Assumption 6(c1) adds nothing to Assumption 3 (remark, verified in Lean).** Every unit within
   graph distance 2 of `i` lies in `N_i` (`ball_two_subset_depSet`), so under the uniform reading
   of (b) (variances bounded uniformly in `n`) `∑ᵢ ∑_{j ∈ 𝒩(i;2)\{i}} |ν_ij| ≤ M ∑ᵢ |N_i| = o(n²)` (`sum_abs_cov_le`).
4. **Theorems 2, 3 and 5 omit Assumption 3, which Assumption 5 implies (remark, verified in
   Lean).** `(n⁻¹ ∑ |N_i|)² ≤ n⁻¹ ∑ |N_i|²` (`sq_avg_card_depSet_le`), so
   `n⁻¹ ∑ |N_i|² = o(√n)` gives `n⁻¹ ∑ |N_i| = o(n^{1/4})`. The omission is harmless.
5. **Degenerate cases (remark).** Isolated units (`D_i = 0`) make `ρ_i`, `R_ik` and `r_i`
   undefined; every statement needs `D_i ≥ 1`. The Cauchy–Schwarz bound after Assumption 4 reads
   `0/0` when `|𝒦_i| = 1`; its division-free form holds (`sq_lossRate_le_qOut_mul`).

## Paper outline

```yaml
estimand: "tau = beta + gamma (global treatment effect) and gamma (spillover effect) in the linear-in-means model Y_i = alpha + beta T_i + gamma rho_i + eps_i"
settings:
  ego-cluster-design:
    random: "the ego assignments T^E_1, ..., T^E_{K_n} (and, in Theorems 1 to 5, the errors eps)"
    fixed: "the network A, the ego-cluster partition E (cluster map e), and the model coefficients"
    law: "T^E_k i.i.d. Bernoulli(1/2) given (A, E); T_i = T^E_{e(i)}; errors independent of T"
    results: ["Section 2.2 interference matrix", "Section 2.3 decomposition", "Section 3.1 dependency graph", "Figure 1 example", "Text after Assumption 3", "Text after Assumption 4", "Text after Assumption 5", "Theorem 1", "Theorem 2", "Text after Theorem 2", "Theorem 3", "Theorem 4", "Theorem 5", "Section 4.2 update formulas"]
  potential-outcomes:
    random: "the errors eps_i (super-population draw)"
    fixed: "alpha, beta, gamma"
    law: "Y_i(T) = alpha + beta T_i + gamma rho_i(T, A) + eps_i with E(eps_i | A, T) = 0"
    results: ["Section 2.1 estimands"]
results:
  - label: "Section 2.1 estimands"
    kind: "result"
    source: "own"
    statement: |
      $\tau_{GTE} = \frac{1}{n}\sum_{i=1}^n \E\{Y_i(1,1)-Y_i(0,0)\}$, $\tau_{SE} =
      \frac{1}{n}\sum_{i=1}^n \E\{Y_i(t,1)-Y_i(t,0)\}$, $t\in\{0,1\}$. Under model (2), it can be
      shown that $\tau=\tau_{GTE}$ and $\gamma=\tau_{SE}$.
    inherits: []
    depends_on: []
    readings:
      - choice: "what Y_i(t, rho) means"
        reading: "Y_i(t, rho) = alpha + beta t + gamma rho + eps_i, the model with (T_i, rho_i) = (t, rho)"
        evidence: "the text says Y_i(T) depends on T only through (T_i, rho_i) and writes Y_i(T) = Y_i(T_i, rho_i)"
  - label: "Section 2.2 interference matrix"
    kind: "result"
    source: "own"
    statement: |
      $R_{ik}=|\mathcal{N}_i\cap E_k|/D_i$ ... It follows directly that
      $R=\text{diag}(D_1,\ldots,D_n)^{-1}AC$ ... $r_i=1-R_{ie(i)}$ ... Under the special case of
      complete randomization, we have $C=I_{n\times n}$ and $r_i=1$. ... we can express $\rho_i$
      ... as $\rho_i=\sum_{k=1}^{K_n}R_{ik}T^\mathcal{E}_k$. [Section 2.2:] Under the special
      case of complete randomization, $\mathcal{K}_i = \mathcal{N}(i;1)$.
    inherits: []
    depends_on: []
    readings:
      - choice: "units with no neighbours (D_i = 0)"
        reading: "every unit has at least one neighbour; with D_i = 0 the quantities rho_i, R_ik and r_i divide by zero"
        evidence: "the paper divides by D_i throughout and never mentions isolated units"
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      The sizes of ego-clusters satisfy $\max_{1\leqslant k\leqslant K_n}|E_k|=o(n)$. Conditional
      on $(A,\mathcal{E})$, the treatment assignments of egos ... are i.i.d. Bernoulli $(1/2)$, and
      $T_i=T_{e(i)}^\mathcal{E}$ for all $i\in[n]$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 2.3 decomposition"
    kind: "result"
    source: "own"
    statement: |
      if $r_i=0$ for all units ... we have $\rho_i=T_i$. This is true because
      $\rho_i=(1-r_i)T^\mathcal{E}_{e(i)}+\sum_{k\neq e(i)}^{K_n}R_{ik}T^\mathcal{E}_k$ and
      $R_{ik}=0$ for $k\neq e(i)$ in this case.
    inherits: []
    depends_on: ["Section 2.2 interference matrix"]
    readings: []
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |
      Given $A$ and $\mathcal{E}$, the error terms $\epsilon_1,\ldots,\epsilon_n$ are i.i.d. with
      mean $0$ and variance $\sigma_\epsilon^2$, and are independent of $T$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 3.1 dependency graph"
    kind: "result"
    source: "own"
    statement: |
      $(i,j)\in L_{\Lambda}$ if and only if $|\mathcal{K}_i \cap \mathcal{K}_j| > 0$ ...
      Consequently, $(Y_i,T_i, \rho_i)$ and $(Y_j,T_j, \rho_j)$ are dependent if and only if
      $\Lambda_{ij}=1$ ... By definition, the matrix $\Lambda$ is symmetric and $\Lambda_{ii}=1$.
      ... $N_i=\{j\in V: \Lambda_{ij}=1\}$, such that $(Y_i,T_i, \rho_i)$ is independent of
      $\{(Y_j,T_j, \rho_j)\}_{j\notin N_{i}}$. ... Under the special case of complete
      randomization, it holds that $K_n=n$ and $\Lambda_{ij}=I(A_{ij}+\max_k A_{ik}A_{kj})$ for
      $i\neq j$.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Section 2.2 interference matrix"]
    readings:
      - choice: "what independence of (T_i, rho_i) from the far units rests on"
        reading: "(T_i, rho_i) is a function of the ego assignments on K_i only; independence then follows from the product design"
        evidence: "the text derives the dependency graph from the sets K_i"
  - label: "Figure 1 example"
    kind: "result"
    source: "own"
    statement: |
      For example, $e(1)=e(2)=e(3)=1$ and $e(4)=e(5)=e(6)=e(7)=2$. ... In Figure 1,
      $\mathcal{K}_7=\{2,4\}$ ... For example, in Figure~\ref{fig:egoC}, the dependence set for
      unit $1$ is $N_{1}=\{2,3,4,5,6,7,8,10\}$.
    inherits: []
    depends_on: ["Section 3.1 dependency graph"]
    readings:
      - choice: "the edges of Figure 1"
        reading: "1-2, 1-3, 2-3, 1-4, 4-5, 5-6, 5-7, 5-8, 7-10, 8-9, 8-11, 8-12, 9-12, 11-12, 10-13, 10-14, 10-15; E1 = {1,2,3}, E2 = {4,5,6,7}, E3 = {8,9,11,12}, E4 = {10,13,14,15}"
        evidence: "read from the figure image (src/figure/egoC_example.pdf)"
  - label: "Assumption 3"
    kind: "assumption"
    source: "own"
    statement: |
      $\sum_{i=1}^{n}|N_i|/n=o(n)$.
    inherits: []
    depends_on: ["Section 3.1 dependency graph"]
    readings: []
  - label: "Text after Assumption 3"
    kind: "result"
    source: "own"
    statement: |
      By construction, the maximum graph distance between unit $i$ and any $j\in N_{i}$ is $4$,
      which occurs when units $i$ and $j$ are connected to two different alters in a common third
      ego-cluster. As such, $|N_{i}|$ can be upper bounded by $|\mathcal{N}(i;4)|$.
    inherits: []
    depends_on: ["Section 3.1 dependency graph"]
    readings:
      - choice: "what makes a partition an ego-cluster partition"
        reading: "each cluster E_k has an ego in E_k, and every other member of E_k is a neighbour of that ego"
        evidence: "Section 2.2: an ego-cluster consists of a focal unit and a subset of its neighbours"
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    statement: |
      Assume there exists a positive constant $c_0$, such that
      $\max\Big\{\frac{1}{n}\sum_{i=1}^{n}\sum_{k\neq e(i)}^{K_n}R_{ik}^2\,\,,\,\,
      \frac{1}{n}\sum_{i=1}^{n}(r_i-\bar{r}_n)^2\Big\}>c_0.$
    inherits: []
    depends_on: ["Section 2.2 interference matrix"]
    readings: []
  - label: "Text after Assumption 4"
    kind: "result"
    source: "own"
    statement: |
      By $r_i=\sum_{k\neq e(i)}^{K_n}R_{ik}$ and the Cauchy–Schwarz inequality, it holds that
      $n^{-1}\sum_{i=1}^{n}\sum_{k\neq e(i)}^{K_n}R_{ik}^2\geqslant
      n^{-1}\sum_{i=1}^{n}r_i^2/(|\mathcal{K}_i|-1)$. ... Under complete randomization, each unit
      has a loss rate of 1 and $R_{ik}=1/D_i$ for $k\in \mathcal{N}_i$. Consequently, the first
      term reduces to $\sum_{i=1}^n (1/D_i)/n$, while the second term equals $0$. ... the term in
      Assumption~\ref{ass:net} admits a natural upper bound that is $\max\{
      \sum_{i=1}^{n}r_i^2/n,\sum_{i=1}^{n}(r_i-\bar{r}_n)^2/n\}$, which is uniformly upper bounded
      as $0 \leqslant r_i \leqslant 1$.
    inherits: []
    depends_on: ["Section 2.2 interference matrix", "Assumption 4"]
    readings:
      - choice: "units with |K_i| = 1"
        reading: "the Cauchy-Schwarz bound is read as r_i^2 <= (|K_i| - 1) sum_{k != e(i)} R_ik^2, which needs no division"
        evidence: "|K_i| = 1 forces r_i = 0, where the printed fraction is 0/0"
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      Suppose Assumptions~\ref{ass:design}-~\ref{ass:net} hold, then
      $\hat{\tau}\stackrel{P}{\rightarrow}\tau$ and $\hat{\gamma}\stackrel{P}{\rightarrow}\gamma$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: []
    readings: []
  - label: "Assumption 5"
    kind: "assumption"
    source: "own"
    statement: |
      $\sum_{i=1}^{n}|N_i|^2/n=o(\sqrt{n})$, $\sum_{i=1}^{n}|N_i|^3/n=o(n)$,
      $\sum_{i,j=1}^{n}(\Lambda^3)_{ij}/n=o(n)$.
    inherits: []
    depends_on: ["Section 3.1 dependency graph"]
    readings: []
  - label: "Text after Assumption 5"
    kind: "result"
    source: "own"
    statement: |
      It is easy to verify that $\sum_{i=1}^{n}|N_i|^2/n\leqslant (\max_i |N_i|)^2$,
      $\sum_{i=1}^{n}|N_i|^3/n\leqslant (\max_i |N_i|)^3$ and
      $\sum_{i,j=1}^{n}(\Lambda^3)_{ij}/n\leqslant (\max_i |N_i|)^3$.
    inherits: []
    depends_on: ["Assumption 5"]
    readings: []
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      Suppose Assumptions~\ref{ass:design},~\ref{ass:erroriid},~\ref{ass:net}
      and~\ref{ass:omax} hold. Write
      $b_n=\sum_{i=1}^{n}\sum_{k\neq e(i)}^{K_n}R_{ik}^2/n+\sum_{i=1}^{n}(r_i-\bar{r}_n)^2/n$.
      If $\max_i\E(\epsilon_i^4|A,\mathcal{E})<\infty$ then
      $\sigma_{\tau,n}^{-1}\sqrt{n}(\hat{\tau}-\tau)\stackrel{d}{\rightarrow}\mathcal{N}(0,1)$,
      $\sigma_{\gamma,n}^{-1}\sqrt{n}(\hat{\gamma}-\gamma)\stackrel{d}{\rightarrow}\mathcal{N}(0,1)$,
      where $\sigma_{\tau,n}^{2}=4\sigma_\epsilon^2(\bar{r}_n^2/b_n+1)$,
      $\sigma_{\gamma,n}^{2}=4\sigma_\epsilon^2/b_n$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 4", "Assumption 5"]
    depends_on: ["Section 2.2 interference matrix"]
    readings:
      - choice: "where the asymptotic variance comes from"
        reading: "sigma^2 times the (beta, gamma) block of M^{-1}, M the design expectation of the centred sample second-moment matrix of (T, rho)"
        evidence: "standard OLS sandwich with homoskedastic errors independent of T; the proof is in the unavailable supplement"
  - label: "Text after Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      Recall that $b_n\leqslant \sum_{i=1}^{n}r_i^2/n+\sum_{i=1}^{n}(r_i-\bar{r}_n)^2/n$. Since
      $0 \le r_i \le 1$ implies $r_i^2 \le r_i$, ... it holds that
      $b_n\le2\bar r_n - \bar r_n^2= \bar r_n(2 - \bar r_n)\le2\bar r_n$.
    inherits: []
    depends_on: ["Theorem 2", "Text after Assumption 4"]
    readings: []
  - label: "Remark 3.1"
    kind: "result"
    source: "own"
    statement: |
      the ego-clustering algorithm in Section \ref{sec:alg} depends only on the network structure
      $A$ and not on the observed outcomes $Y$ or treatment $T$. Consequently, the partition
      $\mathcal{E}$ is fixed before any outcomes are realized, and the asymptotic results in
      Theorems \ref{thm:consistency} and \ref{thm:normal} apply directly without requiring
      sample splitting between design and inference.
    inherits: []
    depends_on: ["Theorem 1", "Theorem 2"]
    readings: []
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |
      Suppose assumptions in Theorem~\ref{thm:normal} hold. Then
      $\hat{\sigma}_{\epsilon}^2\stackrel{P}{\rightarrow}\sigma_{\epsilon}^2$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 4", "Assumption 5"]
    depends_on: ["Theorem 2"]
    readings: []
  - label: "Assumption 6"
    kind: "assumption"
    source: "own"
    statement: |
      For any given $A$ and $\mathcal{E}$, consider the following assumptions:
      (a) $\epsilon_i\perp \epsilon_j$ if $A_{ij}=\max_k A_{ik}A_{kj}=0$ for $i\neq j$;
      (b) $\epsilon\perp T$, $\E(\epsilon)=0$, $\max_{1\leqslant i\leqslant n}\nu_{i}^2<\infty$;
      (c1) $\sum_{i=1}^{n}\sum_{j\in \mathcal{N}(i;2)/\{i\}}\nu_{ij}/n=o(n)$;
      (c2) $\sum_{i=1}^{n}\sum_{j\in \mathcal{N}(i;2)/\{i\}}\nu_{ij}/n=O(1)$.
    inherits: []
    depends_on: []
    readings:
      - choice: "whether max_i nu_i^2 < infinity is uniform in n"
        reading: "uniform: sup_n max_i nu_i^2 < infinity"
        evidence: "for a fixed n the maximum of finitely many finite variances is always finite, so only the uniform reading says anything"
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      Suppose Assumptions~\ref{ass:design},~\ref{ass:omean},~\ref{ass:net},~\ref{ass:error}(a)-(c1)
      hold, then $\hat{\tau}\stackrel{P}{\rightarrow}\tau$ and
      $\hat{\gamma}\stackrel{P}{\rightarrow}\gamma$.
    inherits: ["Assumption 1", "Assumption 3", "Assumption 4", "Assumption 6"]
    depends_on: []
    readings: []
  - label: "Theorem 5"
    kind: "result"
    source: "own"
    statement: |
      Suppose Assumptions~\ref{ass:design},~\ref{ass:net},~\ref{ass:omax} and~\ref{ass:error}
      hold. If $\max_i\E(\epsilon_i^4|A,\mathcal{E})<\infty$, then
      $\sigma_{\tau,n}^{-1}\sqrt{n}(\hat{\tau}-\tau)\stackrel{d}{\rightarrow}\mathcal{N}(0,1)$,
      $\sigma_{\gamma,n}^{-1}\sqrt{n}(\hat{\gamma}-\gamma)\stackrel{d}{\rightarrow}\mathcal{N}(0,1)$,
      where the explicit forms of $\sigma_{\tau,n}^2$ and $\sigma_{\gamma,n}^2$ are provided in
      Supplement 2.3.
    inherits: ["Assumption 1", "Assumption 4", "Assumption 5", "Assumption 6"]
    depends_on: []
    readings: []
  - label: "Algorithm 1"
    kind: "definition"
    source: "own"
    statement: |
      Ego Selection Algorithm: starting from C = I_n, repeatedly draw a candidate ego from the
      unassigned units, group it with its unassigned neighbours, and accept the cluster if the
      objective decreases.
    inherits: []
    depends_on: []
    readings: []
  - label: "Algorithm 2"
    kind: "definition"
    source: "own"
    statement: |
      Alter reassignment: for each alter connected to two or more egos, move it to another
      connected ego's cluster when the objective decreases; repeat until no alter is reassigned.
    inherits: []
    depends_on: ["Section 4.2 update formulas"]
    readings: []
  - label: "Section 4.2 update formulas"
    kind: "result"
    source: "own"
    statement: |
      $R_{hk_1}^\ast=R_{hk_1}-\frac{1}{D_h},\quad R_{hk_2}^\ast=R_{hk_2}+\frac{1}{D_h}, \quad
      \text{for }h\in \mathcal{N}_m.$ These adjustments to $R$ lead to corresponding updates in
      the loss rates: $r_{h}^\ast=r_{h}+\frac{1}{D_h}$ for $h\in E_{k_1}\cap\mathcal{N}_m$;
      $r_{h}^\ast=r_{h}-\frac{1}{D_h}$ for $h\in E_{k_2}\cap\mathcal{N}_m$; and
      $r_{m}^\ast=r_{m}+\frac{|\mathcal{N}_m\cap E_{k_1}|}{D_m}-\frac{|\mathcal{N}_m\cap E_{k_2}|}{D_m}$.
      $\bar{r}^\ast_n=\bar{r}_n+\frac{1}{n}\left(\sum_{h\in E_{k_1}\cap\mathcal{N}_m}\frac{1}{D_h}
      -\sum_{h\in E_{k_2}\cap\mathcal{N}_m}\frac{1}{D_h}+\frac{|\mathcal{N}_m\cap E_{k_1}|
      -|\mathcal{N}_m\cap E_{k_2}|}{D_m}\right)$,
      $b_n^\ast=b_n+\frac{2}{n}\sum_{h\in \mathcal{N}_m}\left(\frac{1}{D_h^2}
      -\frac{R_{hk_1}-R_{hk_2}}{D_h}\right)+(1-\bar{r}_n)^2-(1-\bar{r}_n^\ast)^2$.
    inherits: []
    depends_on: ["Section 2.2 interference matrix", "Theorem 2"]
    readings:
      - choice: "which rows of R change"
        reading: "only rows h in N_m; the row of m itself is unchanged because m is not its own neighbour"
        evidence: "R_hk = |N_h cap E_k|/D_h changes only when m is in N_h"
symbols:
  - name: "N_i"
    meaning: "the dependence set {j : Lambda_ij = 1}, which contains i since Lambda_ii = 1; not the graph neighbourhood, which is calligraphic N_i"
  - name: "b_n"
    meaning: "this paper's b_n (Theorem 2), not Viviano et al.'s cut share; the latter equals this paper's average loss rate r-bar_n"
  - name: "D_i"
    meaning: "the degree |N_i|; the Lean uses the repo's clamped degree max(1, |N_i|), equal to D_i when D_i >= 1"
```

## Findings

### 1. Assumption 6(a): pairwise independence is too weak (minor, confirmed)

Printed: "(a) `ε_i ⊥ ε_j` if `A_ij = max_k A_ik A_kj = 0` for `i ≠ j`". The paper then says the
dependency graph `Λ` is unchanged under Assumption 6, that is, that the errors are local along
`G_Λ`. Stein's-method bounds for sums over a dependency graph (Ross 2011, the source the paper
cites) need each `X_i` independent of the whole family `{X_j : j ∉ N_i}`, and pairs `(X_i, X_j)`
independent of the family outside `N_i ∪ N_j`. PaperLib states this as
`ProbabilityTheory.IsPairDependencyNeighborhood`
(`PaperLib/Probability/SteinMethod/DependencyGraph.lean`); its parity counterexample
`ProbabilityTheory.exists_singleton_indep_not_isPairDependencyNeighborhood` shows that even
independence of each variable from its whole complement does not give the pair condition.
Pairwise independence is weaker still: three variables `ε₁, ε₂` independent fair signs and
`ε₃ = ε₁ε₂` are pairwise independent, yet `ε₃` is a function of `(ε₁, ε₂)`. So Assumption 6(a)
as printed does not make `G_Λ` a dependency graph for the errors; the intended meaning (joint
independence of far-apart errors) is plain, so this is a hypothesis slip of severity `minor`.
Confirmed by the standard parity example; not formalized, since Assumption 6 is a probabilistic
condition on the errors that enters only Theorems 4 and 5.

Whether the proof of Theorem 5 needs more than pairwise independence is unknown: the proof is in
the unavailable supplement. Parts (c1) and (c2) also sum signed covariances `ν_ij`; consistency
needs `∑ |ν_ij| = o(n²)`, which finding 3 shows follows from Assumption 3 and bounded variances.

### 2. Figure 1: `N₁` omits unit 1 (nit)

The text after the definition of `Λ` says "By definition, the matrix `Λ` is symmetric and
`Λ_ii = 1`", and defines `N_i = {j ∈ V : Λ_ij = 1}`. So `i ∈ N_i` for every `i`. For Figure 1
the paper prints `N₁ = {2, 3, 4, 5, 6, 7, 8, 10}`. With the edges read from the figure image
(listed in the outline) and `E₁ = {1, 2, 3}`, `E₂ = {4, 5, 6, 7}`, `E₃ = {8, 9, 11, 12}`,
`E₄ = {10, 13, 14, 15}`: `𝒦₁ = {1, 2}`, and the units whose closed neighbourhood meets `E₁ ∪ E₂`
are `1, …, 8` and `10`. Lean: `Fig1.fig1_depSet` (`N₁ = {1, …, 8, 10}`, by `decide`),
`Fig1.fig1_depSet_ne_printed`, `Fig1.fig1_depSet_erase` (the printed list is `N₁ \ {1}`). The
other claims of the example hold: `e(1) = e(2) = e(3) = 1`, `e(4) = … = e(7) = 2` (the
definition `Fig1.e`), `𝒦₇ = {2, 4}` (`Fig1.fig1_Kset_seven`), egos `{1, 5, 8, 10}`
(`Fig1.fig1_isEgoPartition`). Python: `test_figure_1`. Severity `nit`: the slip is in an example
and changes nothing downstream.

### 3. Assumption 6(c1) is implied by Assumption 3, under the uniform reading of (b) (remark)

For any partition, if `dist(i, j) ≤ 2` then some `u` is in both closed neighbourhoods, and
`e(u) ∈ 𝒦_i ∩ 𝒦_j`, so `Λ_ij = 1`: `𝒩(i;2) ⊆ N_i` (`ball_two_subset_depSet`). Under the uniform
reading of (b) (`sup_n max_i ν_i² ≤ M`), `|ν_ij| ≤ ν_i ν_j ≤ M`, so
`∑ᵢ ∑_{j ∈ 𝒩(i;2)\{i}} |ν_ij| ≤ M ∑ᵢ |N_i|` (`sum_abs_cov_le`), which is `o(n²)` under
Assumption 3. Theorem 4 assumes both Assumption 3 and (c1); (c1) is redundant. Python:
`test_dependency_sets` checks `𝒩(i;2) ⊆ N_i ⊆ 𝒩(i;4)`.

### 4. Theorems 2, 3 and 5 do not list Assumption 3 (remark)

Tagged with severity `remark` on Theorem 2's substitute aliases and on the
`paper_not_formalized` entries for Theorems 3 and 5.


Theorem 1 lists Assumptions 1 to 4; Theorem 2 lists 1, 2, 4 and 5, dropping 3, which consistency
of the Gram matrix needs. By Cauchy–Schwarz `(n⁻¹ ∑ |N_i|)² ≤ n⁻¹ ∑ |N_i|²`
(`sq_avg_card_depSet_le`), so the first condition of Assumption 5 gives
`n⁻¹ ∑ |N_i| = o(n^{1/4}) = o(n)`. The omission is harmless.

### 5. Degenerate cases (remark)

`ρ_i = ∑_j A_ij T_j / D_i` and `R_ik = |𝒩_i ∩ E_k|/D_i` are undefined for an isolated unit. The
Lean uses the repo's clamped degree `max(1, D_i)` and assumes `(G.N i).Nonempty` wherever the
row sums of `R` must be one. The Cauchy–Schwarz bound `∑_{k≠e(i)} R_ik² ≥ r_i²/(|𝒦_i| − 1)` is
`0/0` when `|𝒦_i| = 1` (then `r_i = 0`); the Lean proves `r_i² ≤ (|𝒦_i| − 1) ∑_{k≠e(i)} R_ik²`.

### Checked and correct

* **Theorem 2's variances.** Re-derived before reading further. With `E T_i = E ρ_i = 1/2`,
  `E T_i ρ_i = (1 − r_i)/2 + r_i/4` and `E ρ_i² = ∑_k R_ik²/4 + 1/4` (`E_treat`, `E_rho`,
  `E_treat_mul_rho`, `E_rho_sq`), the centred moment limits are `m_TT = 1/4`,
  `m_Tρ = (1 − r̄_n)/4`, `m_ρρ = n⁻¹ ∑ᵢ ∑_k R_ik²/4 = (b_n + (1 − r̄_n)²)/4` (`mTT_eq`,
  `mTrho_eq`, `mrhorho_eq`, `avg_sum_sq_R`). So `det M = b_n/16` (`det_momentMatrix`),
  `(M⁻¹)_{ρρ} = 4/b_n` (`inv_momentMatrix_gamma`) and `(1,1)M⁻¹(1,1)ᵀ = 4(r̄_n²/b_n + 1)`
  (`inv_momentMatrix_tau`). With i.i.d. homoskedastic errors independent of `T` the OLS sandwich
  collapses to `σ²_ε M⁻¹`, so the printed `σ²_{τ,n}` and `σ²_{γ,n}` are right. Python:
  `test_unit_moments`, `test_theorem_2_variances` (120 graphs and partitions, all `2^K`
  assignments). This also confirms the claim after Theorem 5 that the correlated-error variances
  reduce to Theorem 2's when `ν_ij = 0`, to the extent that it only needs the same `M`.
* **§4.2 update formulas**, all exact (`R_update_k1`, `R_update_k2`, `R_update_of_ne`,
  `lossRate_update_k1`, `lossRate_update_k2`, `lossRate_update_self`, `rbar_update`,
  `bN_update`). The `b*_n` display rests on `b_n = n⁻¹ ∑ᵢ ∑_k R_ik² − (1 − r̄_n)²`, which holds
  because `R_{ie(i)} = 1 − r_i`. Python: `test_alter_reassignment_formulas` (over 100 random
  moves).
* §2.1 (`τ_GTE = β + γ`, `τ_SE = γ`); §2.2 (`R = diag(D)⁻¹AC`, `ρ_i = ∑_k R_ik T^E_k`, complete
  randomization: `r_i = 1`, `𝒦_i = 𝒩(i;1)`); §2.3 decomposition; §3.1 (`Λ` symmetric, `Λ_ii = 1`,
  complete randomization `Λ_ij = I(A_ij + max_k A_ik A_kj)`, `(T_i, ρ_i)` a function of the egos
  in `𝒦_i`); `N_i ⊆ 𝒩(i;4)` on ego partitions; the text after Assumption 4 (complete randomization
  terms `n⁻¹ ∑ 1/D_i` and `0`, upper bound, `0 ≤ r_i ≤ 1`); after Assumption 5
  (`∑ |N_i|^p ≤ n max^p`, `∑_{ij} (Λ³)_ij ≤ n max³`); after Theorem 2
  (`b_n ≤ r̄_n(2 − r̄_n) ≤ 2r̄_n`).

Not checked: the Erdős–Rényi claim after Assumption 3 (probabilistic, about a random graph
model); the simulations and applications.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| §2.2 row sums, §2.3 `ρ_i = T_i`, moments, Theorem 2 substitutes, text bounds | `(G.N i).Nonempty` (`D_i ≥ 1`) | `ρ_i`, `R_ik`, `r_i` divide by `D_i` | regularity the paper's expressions presuppose |
| all | degree `max(1, D_i)` (`Graph.degC`) | the repo's graph convention | equal to `D_i` under the previous row |
| `mTT_eq` and the other moment results, `tauGTE_eq`, `tauSE_eq` | `Nonempty U` | averages divide by `n` | regularity |
| `inv_momentMatrix_gamma`, `inv_momentMatrix_tau` | `b_n ≠ 0` | `M` must be invertible | implied by Assumption 4 (`b_n ≥ max{…} > c₀`) |
| `depSet_subset_ball_four`, `card_depSet_le` | `IsEgoPartition` | every alter is a neighbour of its ego | stated in the setting (§2.2) |
| `sum_abs_cov_le` | `|ν_ij| ≤ M` | the bound on covariances | implied by Assumption 6(b) under the uniform reading |
| `sq_lossRate_le_qOut_mul` | division-free form | `|𝒦_i| = 1` gives `0/0` | reading (finding 5) |
| every §4.2 update lemma (`R_update*`, `lossRate_update*`, `rbar_update`, `bN_update`) | `e m = k₁` | names the cluster `m` leaves | the paper's setup; the Lean does not require `m` to be adjacent to the ego of `k₂`, so it proves more than the paper |
| `R_update_k1`, `R_update_k2`, `lossRate_update_k1`, `lossRate_update_k2`, `sum_sq_R_update`, `bN_update` | `k₁ ≠ k₂` | for `k₁ = k₂` the move changes nothing, so `b*_n = b_n`, but the printed `b*_n` display adds `(2/n) ∑_{h ∈ 𝒩_m} 1/D_h²`, positive whenever `𝒩_m` is nonempty | the paper's §4.2 move is to a different cluster; implicit |

## What is formalized

| Label | Lean | Verdict | Severity |
|---|---|---|---|
| Section 2.1 estimands | `tauGTE_eq`, `tauSE_eq` | asStated | none |
| Section 2.2 interference matrix | `R_eq_matrix`, `rho_eq_sum_R`, `lossRate_id`, `Kset_id`, `rbar_eq_bn` | asStated | none |
| Section 2.3 decomposition | `rho_eq_decomp`, `rho_eq_treat_of_forall_lossRate_eq_zero` | asStated | none |
| Section 3.1 dependency graph | `lam_symm`, `mem_depSet_self`, `lam_id_iff`, `rho_congr`, `treat_congr` | asStated | none |
| Figure 1 example | `Fig1.fig1_depSet_ne_printed`, `Fig1.fig1_depSet`, `Fig1.fig1_depSet_erase`, `Fig1.fig1_Kset_seven`, `Fig1.fig1_isEgoPartition` | corrected | nit |
| Text after Assumption 3 | `depSet_subset_ball_four`, `card_depSet_le` | asStated | none |
| Text after Assumption 4 | `sq_lossRate_le_qOut_mul`, `qOut_id`, `bN_id`, `bN_le_mean_sq_add_var`, `lossRate_nonneg`, `lossRate_le_one` | asStated | remark |
| Text after Assumption 5 | `sum_card_pow_le`, `sum_lamMat_cube_le` | asStated | none |
| Text after Theorem 2 | `bN_le_rbar_mul` | asStated | none |
| Section 4.2 update formulas | `R_update_k1`, `R_update_k2`, `R_update_of_ne`, `lossRate_update_k1`, `lossRate_update_k2`, `lossRate_update_self`, `rbar_update`, `bN_update` | asStated | none |
| Theorem 2 (substitute) | `inv_momentMatrix_gamma`, `inv_momentMatrix_tau`, `det_momentMatrix`, `sq_avg_card_depSet_le`; witness `fig1_variance` | notFormalized | remark |
| Assumption 1 (substitute) | `egoDesign` | notFormalized | none |
| Assumption 4 (substitute) | `bN` | notFormalized | none |
| Assumption 6 (substitute) | `sum_abs_cov_le`, `ball_two_subset_depSet` | notFormalized | minor |

Section 3.1 is formalized only in part. Proved: `Λ` is symmetric (`lam_symm`), `Λ_ii = 1`
(`mem_depSet_self`), the complete-randomization form `Λ_ij = I(A_ij + max_k A_ik A_kj)`
(`lam_id_iff`), and the locality of `T_i` and `ρ_i` (each is a function of the egos in `𝒦_i`:
`treat_congr`, `rho_congr`). Not formalized: the independence claims, that `(Y_i, T_i, ρ_i)` is
independent of the units outside `N_i`, and that two units are dependent if and only if
`Λ_ij = 1`. The locality lemmas are the deterministic core of the first claim. The converse of
the second is true (a shared cluster `k` gives a covariance of `R_jk/4` or `R_ik R_jk/4`, which is
positive) but is not formalized either.

Text after Assumption 3: only the bound `N_i ⊆ 𝒩(i;4)` and `|N_i| ≤ |𝒩(i;4)|` are formalized,
not that the radius 4 is attained.

`text_ass_4_upper` (`bN_le_mean_sq_add_var`) proves the sum form `b_n ≤ n⁻¹ ∑ r_i² +
n⁻¹ ∑ (r_i − r̄_n)²`, the form the paper uses after Theorem 2, rather than the bound on the
maximum of the two terms printed after Assumption 4. The sum bounds the maximum, so the tagged
statement implies the printed one; the step for the maximum's second term is the untagged lemma
`qOut_le_sq_lossRate`.

Witnesses: `fig1_variance` discharges every hypothesis of the variance identities on the Figure 1
partition (`b_n = 113/1296 > 0` by `bN_pos_of_cut`; `r̄_n = 5/36` in Python).

## What is not formalized, and why

* **Theorems 1 to 5.** Consistency and asymptotic normality of OLS with regressors that are
  dependent along a growing dependency graph, and consistency of `σ̂²_ε`. Their proofs are in the
  supplement, which is not in the arXiv source, so there is no printed argument to follow; the
  upstream OLS asymptotics assume i.i.d. rows (see below). The finite-`n` algebra that fixes
  Theorem 2's variances is formalized as its substitute.
* **Assumptions 1 to 6** are conditions on sequences of designs or on the error law, used only by
  Theorems 1 to 5. Assumptions 1, 4 and 6 have substitutes (the design, `b_n`, and finding 3).
* **The independence claims of §3.1**, that `(Y_i, T_i, ρ_i)` is independent of the units
  outside `N_i` and that two units are dependent if and only if `Λ_ij = 1`, are not formalized.
  Only symmetry, `Λ_ii = 1`, the complete-randomization form, and the locality of `T_i` and `ρ_i`
  are proved.
* **Remark 3.1** is about conditioning on `(A, ℰ)`, which every statement here already does.
* **Algorithms 1 and 2** are procedures with no claim of their own; the formulas Algorithm 2 uses
  are formalized under "Section 4.2 update formulas".

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-15-liu-hu-zhang-ego-cluster-ego.txt`
(terms `ego.?clusters?`, `Saint.?Jacques`, `egos?`, `alters?`, `loss rate`),
`…-ols.txt` (`ordinary least squares`, `OLS`, `least.?squares`, `linear.?in.?means`,
`dependency.?graph`, `Stein`, `Rinott`, and a regex for "consistent" or "consistency"), and `…-design.txt`
(`treated neighbors`, `anonymous interference`, `cluster.?randomi[sz]ation`,
`sq_sum_le_card_mul_sum_sq`, `loss.?rate`, `interference matrix`, `Leung`).

* **Cluster Bernoulli design and its pair moments: present.** Causalean `clusterDesign`,
  `clusterDesign_E_unitTreatInd`, `clusterDesign_E_unitTreatInd_pair_same`, `_pair_diff`
  (`vendor/Causalean/Experimentation/DesignBased/Designs/ClusterRandomization.lean`); used for
  `egoDesign`.
* **Graphs, closed neighbourhoods, hop balls, cut share: present.** `ExperimentLib.Graph`,
  `Graph.cnbhd`, `Graph.ball`, `Graph.mem_ball_succ`, `Graph.bn` (`ExperimentLib/Core/Graph.lean`,
  `Core/GraphBall.lean`, `Core/Exposure/Exposure.lean`); `Graph.bn` is this paper's `r̄_n`
  (`rbar_eq_bn`).
* **Cauchy–Schwarz for finite sums: present.** Mathlib `sq_sum_le_card_mul_sum_sq`
  (`Mathlib/Algebra/Order/Chebyshev.lean`), `Finset.sum_sq_le_sq_sum_of_nonneg`.
* **Ego-cluster interference matrix, loss rates, `b_n`, the update formulas: absent** (log `-ego`).
  The only matches are `Papers/SuYan`, whose ego–alter object is a weighted bipartite graph
  between two sides with a different loss weight; papers may not import it, and it is not the
  same object.
* **OLS consistency and asymptotic normality with dependent rows: partial.** PaperLib
  `ProbabilityTheory.tendsto_measureReal_streamOlsEstimate_sub` and
  `tendstoInDistribution_sqrt_streamOlsEstimate_sub_homoscedastic`
  (`PaperLib/Statistics/LinearModel/AsymptoticOLS.lean`) assume i.i.d. rows from one stream; here
  the rows `(1, T_i, ρ_i)` form a triangular array dependent along `G_Λ`. Other partial
  candidates, from the review's search (log `2026-12-15-lhz-review-ols.txt`): PaperLib
  `Statistics/LinearModel/Consistency.lean` (clustered OLS, independent clusters),
  `Statistics/LinearModel/SandwichAsymptotics.lean` (White sandwich, i.i.d.), and the building
  blocks `Probability/CentralLimitTheorem/RandomWeightLyapunov.lean` and `MatrixSlutsky.lean`.
* **Dependency-graph CLT: present for sums, not combined with OLS.** PaperLib
  `Probability/CentralLimitTheorem/NormalStein/DependencyGraphCLT.lean`,
  `Probability/SteinMethod/DependencyGraph/Rinott.lean`; Causalean
  `Mathlib/Probability/SteinMethod/DepGraphCLT.lean`; this repo's `Probability/RinottError.lean`.
  The review's search (log `2026-12-15-lhz-review-clt.txt`) adds PaperLib
  `Probability/SteinMethod/DependencyGraph.lean`, `LocalDependence.lean` and
  `LocalBerryEsseen.lean`, and, partial and copy-only since it is a paper folder,
  `ExperimentLib/Papers/KojevnikovMarmerSong/BerryEsseen.lean` (a Kolmogorov bound for
  ψ-dependent sums).
* **Leung (2020)'s regression results under network interference: absent** (log `-design`, term
  `Leung`: the matches are Leung (2022) and other papers).

## Verification

* `scripts/lake-locked.sh build ExperimentLib.Papers.LiuHuZhang.Paper`: builds, no `sorry`.
* `scripts/axcheck.sh LiuHuZhang`: 47/47 aliases use only `propext`, `Classical.choice`,
  `Quot.sound`.
* `uv run -q --with pytest … pytest tests/test_exact_liu_hu_zhang_ego_cluster.py -q`: 423 passed.
* Step-9 review done; see "Review" below.

## Upstream results used

Causalean `clusterDesign` and its first- and second-order inclusion probabilities; Mathlib
`sq_sum_le_card_mul_sum_sq`, `Finset.sum_sq_le_sq_sum_of_nonneg`, `Matrix.inv_def`,
`Matrix.adjugate_fin_two_of`, `Matrix.det_fin_two_of`; this repo's `Graph`, `Graph.ball`,
`Graph.bn`.

## Review

Independent re-derivation (Sonnet, 2026-12-15; upstream searches logged as
`~/data/experiment-lib/logs/upstream-search/2026-12-15-lhz-review-{ego,ols,clt}.txt`). Its proof
sketches are below. Changes made after the review: finding 1 is now confirmed, minor, since
Assumption 6(a)'s pairwise independence is strictly weaker than the dependency-graph property
(PaperLib's `ProbabilityTheory.IsPairDependencyNeighborhood`), while whether Theorem 5's proof
needs more remains unknown; the `paper_not_formalized` entries for Theorems 3 and 5 carry
severity `remark` (finding 4); finding 3 says "under the uniform reading of (b)"; the §3.1
independence claims are recorded as not formalized; the note says that `text_ass_4_upper` proves
the sum form printed after Theorem 2; and `k₁ ≠ k₂` is in the assumption ledger.

Back-translation (Sonnet, fresh context, 2026-12-15): 46 aliases graded (the witness
`wit_thm_2` gets no grade), 22 matched, 9 regularity, 8 substitute, 5 side result, 1 repair and
1 counterexample, with no drift or assumed crux.

## Statement grades

Back-translated from the Lean alone (step 9, before opening the paper), then compared with the
"Paper outline" and the LaTeX source. Notation: `U` is the unit set with `n = |U|`, `G.N i` is the
neighbour set `𝒩_i`, `G.cnbhd i = insert i (G.N i)` is `𝒩(i;1)`, `G.ball r i` is `𝒩(i;r)`
(`ball 0 = {i}`, `ball (r+1) i = ⋃_{u ∈ ball r i} cnbhd u`), `e : U → C` is the cluster map,
`degC i = max(1, |𝒩_i|)` equals `D_i` whenever `D_i ≥ 1`, `z : C → Bool` is an ego assignment, and
`treatInd k z = 1` if `z k` and `0` otherwise. Every statement is for a fixed (deterministic) ego
assignment `z`, so it holds for every draw of the egos. The Lean degree is clamped, so definitions
that divide by `degC` agree with the paper wherever the paper's expressions are defined
(`D_i ≥ 1`); where an alias states a hypothesis `∀ i, (G.N i).Nonempty` it is graded
`regularity`. Aliases whose label is `notFormalized` are graded `substitute`. The witness
`wit_thm_2` is a `paper_witness`, not a `paper_result`, so it has no entry.

```yaml
- alias: "sec_2_1_tauGTE"
  label: "Section 2.1 estimands"
  grade: "regularity"
  back_translation: |
    Let U be nonempty and α, β, γ real, ε : U → ℝ. Put Y_i(t, ρ) = α + β t + γ ρ + ε_i. Then
    τ_GTE := n⁻¹ ∑_i (Y_i(1,1) − Y_i(0,0)) equals β + γ, for every ε. The paper's τ_GTE takes an
    expectation of the same difference; the errors cancel unit by unit, so the expectation is
    the same number. The paper's "τ = τ_GTE" with τ = β + γ is this identity. The only addition
    is Nonempty U (an average over n units).
- alias: "sec_2_1_tauSE"
  label: "Section 2.1 estimands"
  grade: "regularity"
  back_translation: |
    Under the same model, for every real t, τ_SE(t) := n⁻¹ ∑_i (Y_i(t,1) − Y_i(t,0)) = γ, for
    every ε. The paper's "γ = τ_SE" for t in {0,1}; Lean allows every real t. Adds only
    Nonempty U.
- alias: "sec_2_2_R_matrix"
  label: "Section 2.2 interference matrix"
  grade: "matched"
  back_translation: |
    For a graph with adjacency A_ij = 1[j ∈ 𝒩_i] and membership matrix C_jk = 1[e(j) = k], and
    R_ik := |𝒩_i ∩ E_k| / D_i (clamped degree): R_ik = (1/D_i) ∑_j A_ij C_jk, i.e.
    R = diag(D)⁻¹ A C entrywise. No hypothesis; the clamped degree only extends the statement to
    isolated units, where the paper's R is undefined.
- alias: "sec_2_2_rho"
  label: "Section 2.2 interference matrix"
  grade: "matched"
  back_translation: |
    For every ego assignment z and unit i, ρ_i := ∑_{j ∈ 𝒩_i} T^E_{e(j)} / D_i (the fraction of
    treated neighbours, every unit taking its cluster's treatment) equals ∑_k R_ik T^E_k. No
    hypothesis.
- alias: "sec_2_2_cr_lossRate"
  label: "Section 2.2 interference matrix"
  grade: "matched"
  back_translation: |
    Under complete randomization (e = id), the loss rate r_i = 1 − R_{i e(i)} equals 1 for every
    unit i. No hypothesis (an isolated unit also gets 1 under the clamp). The paper: "r_i = 1".
- alias: "sec_2_2_cr_Kset"
  label: "Section 2.2 interference matrix"
  grade: "matched"
  back_translation: |
    With 𝒦_i := {e(u) : u ∈ 𝒩(i;1)} (the clusters meeting the closed neighbourhood), e = id
    gives 𝒦_i = 𝒩(i;1). The paper defines 𝒦_i = {k : 𝒩(i;1) ∩ E_k ≠ ∅}, the same set.
- alias: "sec_2_2_rbar_eq_bn"
  label: "Section 2.2 interference matrix"
  grade: "side result"
  back_translation: |
    If every unit has a neighbour, the average loss rate r̄_n = n⁻¹ ∑ (1 − R_{i e(i)}) equals
    the repo's cut share bn = n⁻¹ ∑ |{j ∈ 𝒩_i : e(j) ≠ e(i)}| / D_i. A cross-reference to
    another paper's quantity (Viviano et al.), not a claim of Liu, Hu and Zhang.
- alias: "assumption_1_design"
  label: "Assumption 1"
  grade: "substitute"
  back_translation: |
    The product measure on assignments z : C → Bool in which every cluster is treated
    independently with probability 1/2 (Causalean's clusterDesign with all probabilities 1/2).
    This is the distributional half of Assumption 1 (ego assignments i.i.d. Bernoulli(1/2),
    T_i = T^E_{e(i)}); the condition max_k |E_k| = o(n) is a condition on a sequence of designs
    and is not stated.
- alias: "sec_2_3_decomp"
  label: "Section 2.3 decomposition"
  grade: "matched"
  back_translation: |
    For every z and i, ρ_i = (1 − r_i) T^E_{e(i)} + ∑_{k ≠ e(i)} R_ik T^E_k. No hypothesis.
    The paper's displayed decomposition.
- alias: "sec_2_3_rho_eq_T"
  label: "Section 2.3 decomposition"
  grade: "regularity"
  back_translation: |
    If every unit has a neighbour and r_i = 0 for all i, then for every z and i, ρ_i = T_i
    (= T^E_{e(i)}). The paper: "if r_i = 0 for all units then ρ_i = T_i". The neighbour
    hypothesis is implied by r_i = 0 under the clamp (an isolated unit has r_i = 1), so it is a
    harmless regularity condition that the paper's divisions presuppose.
- alias: "sec_3_1_symm"
  label: "Section 3.1 dependency graph"
  grade: "matched"
  back_translation: |
    Λ_ij = 1 iff 𝒦_i ∩ 𝒦_j ≠ ∅. Then Λ_ij = 1 iff Λ_ji = 1: Λ is symmetric. The paper's
    "by definition Λ is symmetric".
- alias: "sec_3_1_self"
  label: "Section 3.1 dependency graph"
  grade: "matched"
  back_translation: |
    For every unit i, Λ_ii = 1 (i ∈ N_i), because e(i) ∈ 𝒦_i. The paper's "Λ_ii = 1".
- alias: "sec_3_1_cr"
  label: "Section 3.1 dependency graph"
  grade: "matched"
  back_translation: |
    Under complete randomization (e = id), for i ≠ j: Λ_ij = 1 iff j ∈ 𝒩_i or some k has
    k ∈ 𝒩_i and j ∈ 𝒩_k. That is Λ_ij = I(A_ij + max_k A_ik A_kj), the paper's formula.
- alias: "sec_3_1_rho_local"
  label: "Section 3.1 dependency graph"
  grade: "side result"
  back_translation: |
    If two ego assignments z, z' agree on every cluster in 𝒦_i, then ρ_i(z) = ρ_i(z'). A
    deterministic locality fact, the combinatorial core behind the paper's "(Y_i, T_i, ρ_i) is
    independent of {(Y_j, T_j, ρ_j)}_{j ∉ N_i}". The independence itself (product measure,
    disjoint 𝒦's, independent errors) and the converse "dependent iff Λ_ij = 1" are not stated.
- alias: "sec_3_1_T_local"
  label: "Section 3.1 dependency graph"
  grade: "side result"
  back_translation: |
    If z and z' agree on 𝒦_i then T_i(z) = T_i(z') (T_i = T^E_{e(i)} and e(i) ∈ 𝒦_i). The same
    locality fact for T_i; see sec_3_1_rho_local.
- alias: "fig1_counterexample"
  label: "Figure 1 example"
  grade: "counterexample"
  back_translation: |
    On the 15-unit network with the listed edges and cluster map (units numbered from 0), the
    dependence set of unit 0 (paper unit 1) is not {1,2,3,4,5,6,7,9} (paper {2,3,4,5,6,7,8,10}).
    The edges and clusters were compared with the figure image and match. The printed list fails
    because Λ_11 = 1 puts unit 1 in N_1, as the paper's own definition requires.
- alias: "fig1_depSet"
  label: "Figure 1 example"
  grade: "repair"
  back_translation: |
    On the same network, the dependence set of unit 0 is {0,1,2,3,4,5,6,7,9}, i.e. paper
    N_1 = {1,2,3,4,5,6,7,8,10}. The corrected statement of the finding; checked by hand:
    𝒦_1 = {E_1, E_2}, and the units whose closed neighbourhood meets E_1 ∪ E_2 are 1..8 and 10.
- alias: "fig1_depSet_erase"
  label: "Figure 1 example"
  grade: "side result"
  back_translation: |
    Removing unit 0 from the dependence set of unit 0 gives {1,2,3,4,5,6,7,9}, the printed
    list. Diagnoses the slip (the printed N_1 omits i itself); not a version of a paper claim.
- alias: "fig1_Kset_seven"
  label: "Figure 1 example"
  grade: "matched"
  back_translation: |
    On the Figure 1 network, 𝒦 of unit 6 (paper unit 7) is {1,3} (paper clusters {2,4}). The
    paper: 𝒦_7 = {2,4}. Matches the printed claim.
- alias: "fig1_isEgoPartition"
  label: "Figure 1 example"
  grade: "matched"
  back_translation: |
    With ego map [0,4,7,9] (paper egos 1,5,8,10), every cluster k contains its ego, and every
    unit is in the closed neighbourhood of its cluster's ego. Figure 1 is an ego-cluster
    partition with egos {1,5,8,10}, as the caption says (the definition of ego-cluster partition
    is the outline's reading).
- alias: "text_ass_3_dist"
  label: "Text after Assumption 3"
  grade: "matched"
  back_translation: |
    If e is an ego-cluster partition (a map ego with e(ego k) = k and every a in the closed
    neighbourhood of ego(e(a))), then for every i, N_i ⊆ 𝒩(i;4): each j ∈ N_i is within graph
    distance 4 of i (i, a, ego, b, j). The paper: the maximum distance is 4, so |N_i| is bounded
    by |𝒩(i;4)|.
- alias: "text_ass_3_card"
  label: "Text after Assumption 3"
  grade: "matched"
  back_translation: |
    On an ego-cluster partition, |N_i| ≤ |𝒩(i;4)| for every i. The paper's bound.
- alias: "assumption_4_bN"
  label: "Assumption 4"
  grade: "substitute"
  back_translation: |
    b_n := n⁻¹ ∑_i ∑_{k ≠ e(i)} R_ik² + n⁻¹ ∑_i (r_i − r̄_n)², with r̄_n the mean loss rate. This
    is Theorem 2's b_n, the sum of Assumption 4's two terms; the positive lower bound c_0 along a
    sequence of designs is not stated.
- alias: "text_ass_4_cs"
  label: "Text after Assumption 4"
  grade: "regularity"
  back_translation: |
    If unit i has a neighbour, then r_i² ≤ (|𝒦_i| − 1) ∑_{k ≠ e(i)} R_ik². This is the printed
    inequality ∑_{k ≠ e(i)} R_ik² ≥ r_i²/(|𝒦_i| − 1) cleared of its denominator (it is 0/0 when
    |𝒦_i| = 1, where r_i = 0), stated per unit; averaging over units gives the printed average
    form whenever |𝒦_i| ≥ 2. Adds the neighbour hypothesis the paper's divisions presuppose.
- alias: "text_ass_4_cr_q"
  label: "Text after Assumption 4"
  grade: "regularity"
  back_translation: |
    Under complete randomization, if unit i has a neighbour, ∑_{k ≠ i} R_ik² = 1/D_i. The
    paper: R_ik = 1/D_i on 𝒩_i, so the first term of Assumption 4 reduces to n⁻¹ ∑ 1/D_i. This
    is the per-unit identity; the neighbour hypothesis is presupposed by 1/D_i.
- alias: "text_ass_4_cr"
  label: "Text after Assumption 4"
  grade: "regularity"
  back_translation: |
    Under complete randomization, if every unit has a neighbour: n⁻¹ ∑ (r_i − r̄_n)² = 0 and
    b_n = n⁻¹ ∑ 1/D_i. The paper: the second term equals 0 and the first reduces to
    n⁻¹ ∑ 1/D_i. Adds the neighbour hypothesis.
- alias: "text_ass_4_upper"
  label: "Text after Assumption 4"
  grade: "regularity"
  back_translation: |
    If every unit has a neighbour, b_n ≤ n⁻¹ ∑ r_i² + n⁻¹ ∑ (r_i − r̄_n)². This is the sum form
    printed as "Recall that b_n ≤ ..." after Theorem 2. The text after Assumption 4 states the
    max form: the Assumption 4 quantity is at most max{n⁻¹ ∑ r_i², n⁻¹ ∑ (r_i − r̄_n)²}. The sum
    form implies the max form: the variance term is common to both sides, so the first term is
    at most n⁻¹ ∑ r_i², and max is monotone. So Lean implies the paper, and Lean is the paper's
    own recalled statement. Adds the neighbour hypothesis.
- alias: "text_ass_4_r_nonneg"
  label: "Text after Assumption 4"
  grade: "regularity"
  back_translation: |
    If unit i has a neighbour, 0 ≤ r_i. The paper's "0 ≤ r_i"; the neighbour hypothesis is
    needed because the clamped r_i would otherwise not be a share of neighbours.
- alias: "text_ass_4_r_le_one"
  label: "Text after Assumption 4"
  grade: "matched"
  back_translation: |
    For every unit i, r_i ≤ 1 (R_{i e(i)} ≥ 0). The paper's "r_i ≤ 1". No hypothesis.
- alias: "text_ass_5_pow"
  label: "Text after Assumption 5"
  grade: "matched"
  back_translation: |
    For every natural p, ∑_i |N_i|^p ≤ n (max_i |N_i|)^p. The paper states n⁻¹ ∑ |N_i|^p ≤
    (max_i |N_i|)^p for p = 2, 3; Lean covers every p.
- alias: "text_ass_5_cube"
  label: "Text after Assumption 5"
  grade: "matched"
  back_translation: |
    For the 0/1 matrix Λ (Λ_ij = 1 iff 𝒦_i ∩ 𝒦_j ≠ ∅, so Λ_ii = 1), ∑_{i,j} (Λ³)_ij ≤
    n (max_i |N_i|)³. The paper: n⁻¹ ∑_{i,j} (Λ³)_ij ≤ (max_i |N_i|)³.
- alias: "thm_2_substitute_gamma"
  label: "Theorem 2"
  grade: "substitute"
  back_translation: |
    Under the Bernoulli(1/2) ego design, let M be the matrix with entries
    m_TT = n⁻¹ ∑ E T_i² − (n⁻¹ ∑ E T_i)², m_Tρ = n⁻¹ ∑ E T_i ρ_i − (n⁻¹ ∑ E T_i)(n⁻¹ ∑ E ρ_i),
    m_ρρ = n⁻¹ ∑ E ρ_i² − (n⁻¹ ∑ E ρ_i)² (the design limit of the centred sample moment of
    (T, ρ)). If every unit has a neighbour and b_n ≠ 0, then (M⁻¹)_{ρρ} = 4/b_n. So
    σ²_{γ,n} = 4σ²_ε/b_n is σ²_ε (M⁻¹)_{ρρ}, as printed. The CLT itself is not stated.
- alias: "thm_2_substitute_tau"
  label: "Theorem 2"
  grade: "substitute"
  back_translation: |
    Under the same hypotheses, the sum of all four entries of M⁻¹ equals
    4 (r̄_n²/b_n + 1), i.e. (1,1) M⁻¹ (1,1)ᵀ, so σ²_{τ,n} = 4σ²_ε (r̄_n²/b_n + 1) for
    τ̂ = β̂ + γ̂, as printed. The CLT is not stated.
- alias: "thm_2_substitute_det"
  label: "Theorem 2"
  grade: "substitute"
  back_translation: |
    If every unit has a neighbour (and U is nonempty), det M = b_n / 16, so Assumption 4 keeps
    M invertible. A side computation behind Theorem 2, not a claim of the paper.
- alias: "thm_2_substitute_ass_3"
  label: "Theorem 2"
  grade: "substitute"
  back_translation: |
    (n⁻¹ ∑ |N_i|)² ≤ n⁻¹ ∑ |N_i|² (Cauchy–Schwarz), so Assumption 5's first condition implies
    Assumption 3, which Theorem 2 does not list. A remark about the hypotheses, not Theorem 2.
- alias: "text_thm_2"
  label: "Text after Theorem 2"
  grade: "regularity"
  back_translation: |
    If every unit has a neighbour, b_n ≤ r̄_n (2 − r̄_n) and r̄_n (2 − r̄_n) ≤ 2 r̄_n. The
    paper: b_n ≤ 2 r̄_n − r̄_n² = r̄_n (2 − r̄_n) ≤ 2 r̄_n. Adds the neighbour hypothesis.
- alias: "assumption_6_c1"
  label: "Assumption 6"
  grade: "substitute"
  back_translation: |
    For any ν : U → U → ℝ with |ν_ij| ≤ M for all i, j: ∑_i ∑_{j ∈ 𝒩(i;2) \ {i}} |ν_ij| ≤
    M ∑_i |N_i|. So (c1), read with absolute values and a uniform bound M, is implied by
    Assumption 3. The probabilistic Assumption 6 is not stated.
- alias: "assumption_6_ball"
  label: "Assumption 6"
  grade: "substitute"
  back_translation: |
    For every partition, 𝒩(i;2) ⊆ N_i: units within graph distance 2 are dependent. A
    combinatorial fact used for the previous alias, not a statement of Assumption 6.
- alias: "sec_4_2_R_k1"
  label: "Section 4.2 update formulas"
  grade: "matched"
  back_translation: |
    Move a unit m with e(m) = k₁ to cluster k₂ ≠ k₁ (new map = update e m k₂). For h ∈ 𝒩_m,
    the new R_{h k₁} equals R_{h k₁} − 1/D_h. The paper's formula; Lean allows any unit m, not
    only an alter connected to several egos.
- alias: "sec_4_2_R_k2"
  label: "Section 4.2 update formulas"
  grade: "matched"
  back_translation: |
    Same move: for h ∈ 𝒩_m, new R_{h k₂} = R_{h k₂} + 1/D_h.
- alias: "sec_4_2_R_other"
  label: "Section 4.2 update formulas"
  grade: "side result"
  back_translation: |
    Same move: R_{hk} is unchanged whenever h ∉ 𝒩_m, or k ∉ {k₁, k₂}. The paper prints only
    the changed entries; this is the outline's reading that only rows in 𝒩_m change.
- alias: "sec_4_2_r_k1"
  label: "Section 4.2 update formulas"
  grade: "matched"
  back_translation: |
    Same move (k₁ ≠ k₂): for h ∈ 𝒩_m with e(h) = k₁, the new loss rate is r_h + 1/D_h. The
    paper: r*_h = r_h + 1/D_h for h ∈ E_{k₁} ∩ 𝒩_m.
- alias: "sec_4_2_r_k2"
  label: "Section 4.2 update formulas"
  grade: "matched"
  back_translation: |
    Same move: for h ∈ 𝒩_m with e(h) = k₂, the new loss rate is r_h − 1/D_h. The paper's
    r*_h = r_h − 1/D_h for h ∈ E_{k₂} ∩ 𝒩_m.
- alias: "sec_4_2_r_m"
  label: "Section 4.2 update formulas"
  grade: "matched"
  back_translation: |
    Same move: the new loss rate of m is r_m + |𝒩_m ∩ E_{k₁}|/D_m − |𝒩_m ∩ E_{k₂}|/D_m (the
    difference taken in the reals). The paper's r*_m.
- alias: "sec_4_2_rbar"
  label: "Section 4.2 update formulas"
  grade: "matched"
  back_translation: |
    Same move: r̄* = r̄ + n⁻¹ (∑_{h ∈ 𝒩_m, e(h) = k₁} 1/D_h − ∑_{h ∈ 𝒩_m, e(h) = k₂} 1/D_h
    + (|𝒩_m ∩ E_{k₁}| − |𝒩_m ∩ E_{k₂}|)/D_m). The paper's display for r̄*_n.
- alias: "sec_4_2_bN"
  label: "Section 4.2 update formulas"
  grade: "matched"
  back_translation: |
    Same move: b* = b + (2/n) ∑_{h ∈ 𝒩_m} (1/D_h² − (R_{hk₁} − R_{hk₂})/D_h) + (1 − r̄)² −
    (1 − r̄*)². The paper's display for b*_n.
```

## Proof sketches

```yaml
- label: "Section 2.1 estimands"
  sketch: |
    Unfold the potential outcome `po α β γ ε i t ρ = α + β t + γ ρ + ε_i` (`tauGTE_eq`, `tauSE_eq`). In each
    summand `Y_i(1,1) − Y_i(0,0)` the intercept and the unit's own error `ε_i` cancel, leaving `β + γ`,
    and `Y_i(t,1) − Y_i(t,0)` leaves `γ`, both by `ring`. The sum of a constant over `n` units divided
    by `n` is that constant (`n ≠ 0` from `Nonempty U`). The Lean statement holds for every draw of
    the errors, so the paper's expectation `E{·}` and the assumption `E(ε_i | A, T) = 0` are not
    needed; the paper gives no proof ("it can be shown").

- label: "Section 2.2 interference matrix"
  sketch: |
    `R_eq_matrix` rewrites the count `|N_i ∩ E_k|` as the sum `∑_j A_ij C_jk` of indicators
    (`Finset.natCast_card_filter`, `Finset.sum_filter`), which is `R = diag(D)⁻¹ A C` entrywise.
    `rho_eq_sum_R` groups the neighbour sum `∑_{j ∈ N_i} T^E_{e(j)}` by the cluster of `j`
    (`Finset.sum_fiberwise_of_maps_to`) and divides by `D_i`. Under complete randomization (`e = id`)
    the loss rate is 1 because `nbrIn i i = ∅` (no self-loops, `Graph.irrefl`; `lossRate_id`), and
    `𝒦_i = id '' N[i] = N[i]` (`Kset_id`). `rbar_eq_bn` splits `|N_i| = |N_i ∩ E_{e(i)}| + cut_i`, so
    `r_i = cut_i / D_i` and `r̄_n` is the library's cut share `Graph.bn` (the clamped degree
    `degC` equals `D_i` once every unit has a neighbour).

- label: "Section 2.3 decomposition"
  sketch: |
    `rho_eq_decomp` takes `ρ_i = ∑_k R_ik T^E_k`, removes the `k = e(i)` term with
    `Finset.add_sum_erase`, and uses `R_{i e(i)} = 1 − r_i` (the definition of the loss rate). For
    `ρ_i = T_i` when `r_i = 0`: the rows of `R` sum to one (`sum_R_eq_one`, by
    `Finset.card_eq_sum_card_fiberwise`), so `r_i = ∑_{k ≠ e(i)} R_ik` (`lossRate_eq_sum`), a sum of
    nonnegative terms that vanishes only if each term does. Then the decomposition collapses to
    `ρ_i = T^E_{e(i)}`. The Lean route is the paper's own two-line argument.

- label: "Section 3.1 dependency graph"
  sketch: |
    `Lam G e i j` is `𝒦_i ∩ 𝒦_j ≠ ∅`, with `𝒦_i = e '' N[i]` (`Kset`). Symmetry is `Finset.inter_comm`
    (`lam_symm`) and `Λ_ii = 1` holds because `e i ∈ 𝒦_i` (`mem_depSet_self`). `lam_iff` rewrites
    `Λ_ij` as "some `a ∈ N[i]` and `b ∈ N[j]` share a cluster"; with `e = id` this forces `a = b`, and a
    case split on `a = i` or `a ∈ N_i` and `b = j` or `b ∈ N_j` gives `A_ij = 1` or a common neighbour
    (`lam_id_iff`, using `i ≠ j`). `rho_congr` and `treat_congr` show that `ρ_i` and `T_i` are unchanged
    when two ego assignments agree on `𝒦_i`, since every `e(j)` with `j ∈ N[i]` lies in `𝒦_i`. Under the
    product design this is the "if `Λ_ij = 0` then independent" direction that a dependency-graph CLT
    uses; the paper's converse ("dependent only if ... iff") is not formalized, and independence
    itself is not stated in Lean, only the locality that gives it.

- label: "Figure 1 example"
  sketch: |
    The network (edges read from the figure image, checked against it in this review) and the
    partition are finite data on `Fin 15`, so each claim is closed by `decide` after unfolding
    `depSet`, `Lam`, `Kset` and `Graph.cnbhd` (`fig1_depSet`, `fig1_Kset_seven`,
    `fig1_isEgoPartition`). The computed dependence set of unit 1 is `{1, …, 8, 10}`; the printed list
    `{2, …, 8, 10}` differs from it exactly by unit 1 (`fig1_depSet_ne_printed`,
    `fig1_depSet_erase`), which belongs to `N_1` because `Λ_11 = 1` by the paper's own definition.
    This is a notational slip in an example, and nothing downstream uses it.

- label: "Text after Assumption 3"
  sketch: |
    From `lam_iff`, `j ∈ N_i` gives `a ∈ N[i]`, `b ∈ N[j]` with `e a = e b`. On an ego partition both `a`
    and `b` lie in `N[ego(e a)]` (`IsEgoPartition`), so the walk `i, a, ego, b, j` has four steps and `j`
    lies in `Graph.ball 4 i`, built one step at a time with `Graph.mem_ball_succ`
    (`depSet_subset_ball_four`). The cardinality bound is `Finset.card_le_card` (`card_depSet_le`).
    Only the upper bound is formalized; the remark that distance 4 is attained is not.

- label: "Text after Assumption 4"
  sketch: |
    `R_ik = 0` outside `𝒦_i`, so `r_i = ∑_{k ∈ 𝒦_i \ {e(i)}} R_ik` is a sum over `|𝒦_i| − 1` terms, and
    Mathlib's `sq_sum_le_card_mul_sum_sq` gives `r_i² ≤ (|𝒦_i| − 1) ∑_{k ≠ e(i)} R_ik²`
    (`sq_lossRate_le_qOut_mul`). This is the paper's Cauchy-Schwarz bound written without division,
    which avoids the printed `0/0` when `|𝒦_i| = 1`. The upper bound uses
    `∑_{k ≠ e(i)} R_ik² ≤ (∑_{k ≠ e(i)} R_ik)² = r_i²` (`Finset.sum_sq_le_sq_sum_of_nonneg`,
    `bN_le_mean_sq_add_var`), applied to the first term of `b_n`; `0 ≤ r_i ≤ 1` follows from the
    nonnegative row sum and `R_{i e(i)} ≥ 0`. Under complete randomization `R_ik = 1/D_i` on
    neighbours (`R_id`), so `qOut = D_i · D_i⁻² = 1/D_i`, `r̄_n = 1` and the variance term is zero
    (`qOut_id`, `bN_id`). The statement tagged here bounds the sum `b_n`, as the text after Theorem 2
    does, rather than the maximum printed after Assumption 4; the maximum version is the same
    termwise bound (`qOut_le_sq_lossRate`) and is not tagged separately.

- label: "Text after Assumption 5"
  sketch: |
    `∑_i |N_i|^p ≤ n (max_i |N_i|)^p` is the termwise bound `|N_i| ≤ maxDep` raised to the `p`-th power
    (`pow_le_pow_left₀`) and summed (`sum_card_pow_le`). For `Λ³`, the row sums of the 0/1 matrix `Λ`
    are `|N_i|` (`sum_lamMat_row`), and multiplying a nonnegative matrix whose row sums are at most
    `s` by `Λ` gives row sums at most `maxDep · s` (`lamMat_mul_row_le`, by exchanging the two sums).
    Applying this twice to `Λ³ = Λ(ΛΛ)` bounds every row sum by `maxDep³`, and summing the `n` rows
    gives `sum_lamMat_cube_le`. The paper says "easy to verify" and the Lean route is that argument.

- label: "Text after Theorem 2"
  sketch: |
    Since `0 ≤ r_i ≤ 1`, `r_i² ≤ r_i`, so `n⁻¹ ∑ r_i² ≤ r̄_n` (`nlinarith`). The variance identity
    `n⁻¹ ∑ (r_i − r̄_n)² = n⁻¹ ∑ r_i² − r̄_n²` is `mean_sq_dev_eq`. With `bN_le_mean_sq_add_var`
    (`b_n ≤ n⁻¹ ∑ r_i² + n⁻¹ ∑ (r_i − r̄_n)²`) this gives `b_n ≤ 2 r̄_n − r̄_n² = r̄_n (2 − r̄_n)`, and
    `r̄_n (2 − r̄_n) ≤ 2 r̄_n` because `r̄_n ≥ 0`. The empty unit set is handled separately. The route
    is the paper's.

- label: "Section 4.2 update formulas"
  sketch: |
    Moving `m` from `k₁ = e m` to `k₂` replaces `e` by `Function.update e m k₂`; only the count of
    `N_h ∩ E_k` changes, by `[m ∈ N_h]([k₂ = k] − [k₁ = k])` (`card_filter_update`), while the degrees
    do not. This gives the exact update `R_update`, whose special cases are `R_update_k1`,
    `R_update_k2` and `R_update_of_ne` (using `m ∈ N_h ↔ h ∈ N_m`). Loss rates follow from
    `r_h = 1 − R_{h e(h)}`: for `h ≠ m` the change is `±1/D_h` according to `e(h) ∈ {k₁, k₂}`
    (`lossRate_update_k1`, `lossRate_update_k2`), and for `m` itself the row is unchanged because
    `m ∉ N_m`, so `r*_m = 1 − R_{m k₂} = r_m + R_{m k₁} − R_{m k₂}` (`lossRate_update_self`).
    `rbar_update` sums the single formula `lossRate_update_sub` over all units, regrouping
    the sum over `{h : m ∈ N_h}` as a sum over `N_m` (`sum_ite_mem_N`). For `b*_n`, only columns `k₁`
    and `k₂` of rows `h ∈ N_m` change, so `∑_k R_hk²` changes by `2(1/D_h² − (R_{hk₁} − R_{hk₂})/D_h)`
    (`sum_sq_R_update`, needing `k₁ ≠ k₂`); the identity `n⁻¹ ∑_i ∑_k R_ik² = b_n + (1 − r̄_n)²`
    (`avg_sum_sq_R`, from `R_{i e(i)} = 1 − r_i`) turns that into the printed display with the
    correction `(1 − r̄_n)² − (1 − r̄*_n)²` (`bN_update`). The paper states the formulas without proof.

- label: "Theorem 2"
  sketch: |
    This is the substitute for the not-formalized CLT: the finite-`n` algebra that fixes its
    variances. `egoDesign` is Causalean's `clusterDesign` with every probability `1/2`, whose first and
    second inclusion probabilities give `E T_i = 1/2` and `E T_i T_j` (`E_ind_mul`). With `ρ_i = ∑_k R_ik T^E_k`
    and rows summing to one, `E ρ_i = 1/2`, `E T_i ρ_i = (1 − r_i)/2 + r_i/4` and
    `E ρ_i² = ∑_k R_ik²/4 + 1/4` (`E_rho`, `E_treat_mul_rho`, `E_rho_sq`). The centred averages are
    `m_TT = 1/4`, `m_Tρ = (1 − r̄_n)/4` and `m_ρρ = (b_n + (1 − r̄_n)²)/4`
    (`mTT_eq`, `mTrho_eq`, `mrhorho_eq`, `avg_sum_sq_R`), so `det M = b_n/16`. `Matrix.inv_def` with
    `Matrix.adjugate_fin_two_of` then gives `(M⁻¹)_{ρρ} = 4/b_n` and
    `(1,1) M⁻¹ (1,1)ᵀ = 4(r̄_n²/b_n + 1)`, the printed `σ²_{γ,n}` and `σ²_{τ,n}` up to the factor `σ²_ε`.
    The step from `M⁻¹` to the limiting variance (the OLS sandwich with homoskedastic errors) and the
    CLT itself are not formalized. `sq_avg_card_depSet_le` is Cauchy-Schwarz
    (`sq_sum_le_card_mul_sum_sq`) showing that Assumption 5 implies Assumption 3.

- label: "Assumption 1"
  sketch: |
    Only the design is formalized: `egoDesign` is `clusterDesign` with constant probability `1/2` on
    `C → Bool`, so ego assignments are independent Bernoulli(1/2) and `T_i = T^E_{e(i)}`. The
    condition `max_k |E_k| = o(n)` is a condition on a sequence of designs that only Theorems 1 to 5
    use, so it is not stated in Lean.

- label: "Assumption 4"
  sketch: |
    The substitute is the finite-`n` quantity `bN`, the sum of the two terms of Assumption 4. Since the
    sum is at least the maximum, Assumption 4 gives `b_n > c_0`, and `det_momentMatrix` shows that
    `b_n ≠ 0` is exactly what keeps the limiting Gram matrix invertible. The "exists `c_0` along a
    sequence of designs" is not formalized.

- label: "Assumption 6"
  sketch: |
    The substitute shows that (c1) adds nothing to Assumption 3 when variances are uniformly bounded.
    Units within distance 2 of `i` are in `N_i` (`ball_two_subset_depSet`): `j ∈ 𝒩(i;2)` gives `u ∈ N[i]`
    with `j ∈ N[u]`, and `a = b = u` witnesses `lam_iff`. If every `|ν_ij| ≤ M` (which `|ν_ij| ≤ ν_i ν_j`
    gives under the uniform reading of (b)), each of the at most `|N_i|` terms of the inner sum is at
    most `M`, so `∑_i ∑_{j ∈ 𝒩(i;2) \ {i}} |ν_ij| ≤ M ∑_i |N_i|` (`sum_abs_cov_le`), which is `o(n²)` under
    Assumption 3. Assumption 6 itself, a probabilistic condition on the errors, is not formalized.
```
