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

1. **Assumption 6(a) is stated as pairwise independence (suspected, minor).** A dependency-graph
   CLT needs `ε_i` independent of the whole family `{ε_j : j far from i}`, not of each `ε_j`
   separately. Without the supplement it is not known whether the proof of Theorem 5 uses only
   the pairwise form. Not verified.
2. **Figure 1's `N₁` omits unit 1 (nit, verified in Lean).** The paper defines `N_i = {j : Λ_ij
   = 1}` with `Λ_ii = 1`, so `1 ∈ N₁`; the printed list `{2, 3, 4, 5, 6, 7, 8, 10}` is `N₁ \ {1}`
   (`Fig1.fig1_depSet`, `Fig1.fig1_depSet_ne_printed`).
3. **Assumption 6(c1) adds nothing to Assumption 3 (remark, verified in Lean).** Every unit within
   graph distance 2 of `i` lies in `N_i` (`ball_two_subset_depSet`), so with uniformly bounded
   variances `∑ᵢ ∑_{j ∈ 𝒩(i;2)\{i}} |ν_ij| ≤ M ∑ᵢ |N_i| = o(n²)` (`sum_abs_cov_le`).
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

### 1. Assumption 6(a): pairwise independence (suspected, minor)

Printed: "(a) `ε_i ⊥ ε_j` if `A_ij = max_k A_ik A_kj = 0` for `i ≠ j`". Stein's-method bounds for
sums over a dependency graph (Ross 2011, the source the paper cites; PaperLib's
`DependencyGraphCLT`) require that `X_i` be independent of the collection
`{X_j : j ∉ N_i}` jointly. Pairwise independence does not give that. Theorem 5's proof, which would
show which form is used, is in the unavailable supplement, so this is recorded as suspected. The
intended meaning (joint independence of far-apart errors) is plain, so if the proof uses it this
is a hypothesis slip of severity `minor` or `nit`. Parts (c1) and (c2) also sum signed covariances
`ν_ij`; consistency needs `∑ |ν_ij| = o(n²)` (finding 3 shows this follows from Assumption 3 and
bounded variances anyway). Not formalized: Assumption 6 is a probabilistic condition on the errors
and enters only Theorems 4 and 5.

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

### 3. Assumption 6(c1) is implied by Assumption 3 (remark)

For any partition, if `dist(i, j) ≤ 2` then some `u` is in both closed neighbourhoods, and
`e(u) ∈ 𝒦_i ∩ 𝒦_j`, so `Λ_ij = 1`: `𝒩(i;2) ⊆ N_i` (`ball_two_subset_depSet`). Under the uniform
reading of (b) (`sup_n max_i ν_i² ≤ M`), `|ν_ij| ≤ ν_i ν_j ≤ M`, so
`∑ᵢ ∑_{j ∈ 𝒩(i;2)\{i}} |ν_ij| ≤ M ∑ᵢ |N_i|` (`sum_abs_cov_le`), which is `o(n²)` under
Assumption 3. Theorem 4 assumes both Assumption 3 and (c1); (c1) is redundant. Python:
`test_dependency_sets` checks `𝒩(i;2) ⊆ N_i ⊆ 𝒩(i;4)`.

### 4. Theorems 2, 3 and 5 do not list Assumption 3 (remark)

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
| `mTT_eq` and the other moment results, `tauGTE_eq` | `Nonempty U` | averages divide by `n` | regularity |
| `inv_momentMatrix_gamma`, `inv_momentMatrix_tau` | `b_n ≠ 0` | `M` must be invertible | implied by Assumption 4 (`b_n ≥ max{…} > c₀`) |
| `depSet_subset_ball_four`, `card_depSet_le` | `IsEgoPartition` | every alter is a neighbour of its ego | stated in the setting (§2.2) |
| `sum_abs_cov_le` | `|ν_ij| ≤ M` | the bound on covariances | implied by Assumption 6(b) under the uniform reading |
| `sq_lossRate_le_qOut_mul` | division-free form | `|𝒦_i| = 1` gives `0/0` | reading (finding 5) |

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
| Assumption 6 (substitute) | `sum_abs_cov_le`, `ball_two_subset_depSet` | notFormalized | remark |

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
  the rows `(1, T_i, ρ_i)` form a triangular array dependent along `G_Λ`.
* **Dependency-graph CLT: present for sums, not combined with OLS.** PaperLib
  `Probability/CentralLimitTheorem/NormalStein/DependencyGraphCLT.lean`,
  `Probability/SteinMethod/DependencyGraph/Rinott.lean`; Causalean
  `Mathlib/Probability/SteinMethod/DepGraphCLT.lean`; this repo's `Probability/RinottError.lean`.
* **Leung (2020)'s regression results under network interference: absent** (log `-design`, term
  `Leung`: the matches are Leung (2022) and other papers).

## Verification

* `scripts/lake-locked.sh build ExperimentLib.Papers.LiuHuZhang.Paper`: builds, no `sorry`.
* `scripts/axcheck.sh LiuHuZhang`: 47/47 aliases use only `propext`, `Classical.choice`,
  `Quot.sound`.
* `uv run -q --with pytest … pytest tests/test_exact_liu_hu_zhang_ego_cluster.py -q`: 423 passed.
* Review (step 9) not yet done; the "Statement grades" section is added by that review.

## Upstream results used

Causalean `clusterDesign` and its first- and second-order inclusion probabilities; Mathlib
`sq_sum_le_card_mul_sum_sq`, `Finset.sum_sq_le_sq_sum_of_nonneg`, `Matrix.inv_def`,
`Matrix.adjugate_fin_two_of`, `Matrix.det_fin_two_of`; this repo's `Graph`, `Graph.ball`,
`Graph.bn`.
