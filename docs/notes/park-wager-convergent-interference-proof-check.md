# Proof check: Park & Wager, "Treatment effect estimation under convergent network interference" (arXiv:2603.25032)

Lean: `ExperimentLib/Papers/ParkWager/` (namespace `ExperimentLib.ParkWager`), with the general
anonymous-interference setting, the linearization and the HT central limit theorem in
`ExperimentLib/Statistics/DesignBased/AnonymousInterference/` (namespace
`ExperimentLib.Statistics.DesignBased.AnonymousInterference`), which Li & Wager's formalization
also uses (moved out of the paper folder in JRN-755; the old names remain as deprecated aliases in
`Papers/ParkWager/Deprecated.lean`). It has no `sorry`. `#print axioms` on every
`Paper.lean` alias and witness shows only `propext`, `Classical.choice` and
`Quot.sound`. The `ExperimentLib.Papers.ParkWager.+` glob in `lakefile.toml` builds it. `Paper.lean` indexes the results by the paper's numbering
(`Paper.thm_1_ht`, `Paper.lemma_4`, `Paper.lemma_16_ht`, ...). Python mirror:
`tests/test_exact_park_wager.py` (exact `Fraction` enumeration of Bernoulli designs on small
graphs, and the closed-form moments of the simulation).

Source: arXiv v2 (revised 2026-06-15; v1 2026-03-26), LaTeX source, arXiv non-exclusive
distribution licence 1.0. A copy is in `~/data/experiment-lib/papers/2603.25032/`.

Read from: LaTeX source. The outline backfill read the LaTeX on 2026-12-22; the original check also
records reading the LaTeX source (the Source paragraph above).

Lemmas, the proposition and the corollary share one counter, and the appendix does not reset it:
Lemmas 1–4, Proposition 5 (`wager_main`), Lemma 6 (`coupling_lemma`), Lemma 7 (`move`),
Corollary 8 (`clarify`), then appendix Lemmas 9 (unnamed), 10 (`interpret`), 11 (`rare`),
12 (`exp`), 13 (`concentration_deg`), 14 (`move_Haj`), 15 (`coupling_lemma_Haj`) and
16 (`permutation`). The earlier Lean (M33) called `interpret` "Lemma 5" and `permutation`
"Lemma 10"; both labels are corrected.

## Summary

The paper is sound as far as it was checked. No numbered result is false. The main finding is
about Theorem 1's proof architecture, not its truth. The paper proves the CLT by a transfer
argument: it couples the deterministic population `(Gₙ, vₙ)` with Li & Wager's random graph
`(Lₙ, ℓₙ)` and borrows their superpopulation CLT. A direct, design-based route also works. It
linearizes `τ̂_HT − τ̄` (Lemma 7), bounds the remainder by Efron–Stein, and applies Lyapunov's
CLT to the independent summands `ψᵢ(Wᵢ − π)`. That route uses only Conditions 1(a) and 3 and the
class `ℱ` up to second derivatives. It needs one more input, that `π(1 − π)(1/n) ∑ᵢ ψᵢ²`
converges. The graphon part of the paper, Lemma 1, Proposition 5, Lemma 6 and Corollary 8,
serves only to identify that limit as `V^HT_{L,ℓ,π}`. Lean proves Theorem 1 for HT in this
form (`tendstoInDistribution_htPW_of_var`), with explicit rates. The identification and the Hájek half are not
formalized.

The other findings are nits and remarks:

- Lemma 2's construction makes self-loops when `L(u, u) = 1`. With every loop present HT is off
  the displayed estimand by `1/n`.
- Lemma 4 keeps cut-norm convergence but can break Condition 3(b).
- The half graph, and all three simulation settings, violate Condition 3(b). The paper says so.
- The Hájek estimator is undefined when every unit lands in one arm.
- `ℱ` asks for third derivatives. The direct proof needs only two; the Li and Wager linearization
  that the paper cites uses three.
- The simulation's HT variance is printed as 0.199, but `2395/12000 = 0.19958` rounds to 0.200.

Definitions 2 and 3, the remarks after Definition 3 and Condition 3, Lemma 4, §4.2, Lemma 10 and
Lemma 16 are proved for the paper's own objects. Theorem 1 (HT) and Lemma 7 (HT) are partial.

## Paper outline

```yaml
estimand: "average direct effect \\overline\\tau_n(G_n,v_n) = (1/n) sum_i E_pi[f_i(1,R_i(G_n)) - f_i(0,R_i(G_n)) | G_n, v_n]"
settings:
  design:
    random: "the Bernoulli assignment W only"
    fixed: "the sequence (G_n, v_n), the relabelings phi_n"
    law: "W_i i.i.d. Ber(pi), pi in (0, 1)"
    results: ["§2.1", "Theorem 1 (HT)", "Theorem 1 (Hájek)", "Theorem 1: identification of the variance", "Lemma 7 (HT)", "Lemma 14", "Lemma 16", "§5 simulations"]
  superpopulation:
    random: "latent U_i, edges of L_n, and W"
    fixed: "the kernel L, the map ell, rho_n"
    law: "U_i i.i.d. uniform; edges independent given U with probability min(1, rho_n L(U_i, U_j)); W independent of U"
    results: ["Lemma 1", "Remark after Lemma 1", "Proposition 5", "Lemma 6", "Lemma 7 (HT)", "Lemma 11", "Lemma 12", "Lemma 13", "Lemma 15", "Lemma 16"]
  conditional-graph:
    random: "W, conditionally on the realized (L_n, ell_n)"
    fixed: "one realization of the sequence (L_n, ell_n)"
    law: "Ber(pi) assignment; the statement holds for almost every realization"
    results: ["Corollary 8"]
  thinning:
    random: "which edges of A_n are kept"
    fixed: "the graphs A_n, the graphon L, rho_n"
    law: "each edge kept independently with probability rho_n"
    results: ["Lemma 3"]
  deterministic:
    random: "nothing"
    fixed: "graphs, kernels, potential outcome vectors and scale factors"
    law: "none"
    results: ["Remark after Definition 3", "Lemma 2", "§3.1.2 half graph", "Lemma 4", "Remark after Condition 3", "Remark after Condition 3: Condition 2(a)", "Lemma 9", "Lemma 10", "Eq. (useful)"]
  limit-variance:
    random: "the latent positions in the definitions of R_i and Q_i"
    fixed: "the kernel L, the map ell, pi"
    law: "U_i i.i.d. uniform on [0, 1]"
    results: ["§4.2"]
results:
  - label: "§2.1"
    kind: "definition"
    source: "own"
    statement: |2
      We study Bernoulli treatment assignment under anonymous interference. In order to perform asymptotic analysis, we embed the given population in an infinite sequence of growing finite populations \citep{Lin,lumley2010asymp}. For each population size $n$, let $[n]=\{1,2,\dots,n\}$ represent units. For each $i\in[n]$, we posit potential outcomes $\{Y_i(w):w\in\{0,1\}^n\}$ so that
      \begin{align}
          \{Y_i(w): i\in [n], w\in\{0,1\}^n\} \label{eq:general_fp}
      \end{align}
      describes the $n$th finite population. Let $W=(W_1,\dots,W_n)$ denote the random treatment vector, where $W_i \overset{\mathrm{i.i.d.}}{\sim} \mathrm{Ber}(\pi)$ and $\pi\in(0,1).$ For each unit $i\in[n]$, we let
      $$
      Y_i=Y_i(W)=Y_i(W_1,\dots,W_n)
      $$
      denote the observed outcome of unit $i$ under treatment assignment $W$.

      Under anonymous interference, we assume that $Y_i(W_1,\dots,W_n)$ depends on $W$ only through unit $i$'s own treatment status and the fraction of its treated neighbors in an exposure graph. This allows a structural description of \eqref{eq:general_fp}. Formally, let $G_n$ denote a simple undirected exposure graph and write
      $$
      R_i(G_n)=\frac{\sum_{j\sim i} W_j}{d_i(G_n)},
      \qquad
      d_i(G_n)=\deg_{G_n}(i)\vee 1,
      $$
      where $j\sim i$ means that $i,j$ are neighbors in the graph $G_n$. We assume that
      \[
      Y_i(W_1,\dots,W_n)=f_i\bigl(W_i,R_i(G_n)\bigr)
      \]
      We thus summarize the $n$th finite population \eqref{eq:general_fp} by the pair $(G_n,v_n)$, where $G_n$ also denotes the adjacency matrix of the exposure graph and $v_n:[n]\to\mathcal{F}$ is the map $i\mapsto f_i$ describing the vector $(f_1,\dots, f_n)$. The design-based perspective views $(G_n,v_n)$ as deterministic, whereas the superpopulation perspective views $(G_n,v_n)$ as random. Following \citet{Savje} and \citet{Hu}, we define the average direct effect (ADE) as
      $$ \overline\tau_n(G_n,v_n) = \frac{1}{n}\sum_{i=1}^n \E_\pi\left[f_i(1,R_i(G_n))-f_i(0,R_i(G_n))\mid G_n, v_n\right].$$
      We consider the Horvitz--Thompson (HT) estimator
      $$  \hat\tau_n^{\HT}(G_n, v_n) = \frac{1}{n}\sum_{i=1}^n\left(\frac{W_i}{\pi}-\frac{1-W_i}{1-\pi}\right)Y_i$$
      along with the H\'{a}jek estimator
      $$  \hat\tau_n^{\Haj}(G_n, v_n) = \frac{\sum_{i=1}^n W_i Y_i}{\sum_{i=1}^n W_i} -  \frac{\sum_{i=1}^n (1-W_i) Y_i}{\sum_{i=1}^n (1 - W_i)}.$$
      When the estimator and finite population are clear, we write $\hat\tau_n,\overline\tau_n$ for simplicity. As we adopt a design-based perspective, the fixed population sequence $\{(G_n,v_n)\}_{n=1}^\infty$ is the central object of our asymptotic framework. The next sections build towards a notion of convergence that captures structural regularity of such sequences.
    inherits: []
    depends_on: ["§2.1 class ℱ"]
    readings:
      - choice: "whether the graph can have self-loops"
        reading: "G_n is simple, so no unit is its own neighbour"
        evidence: "line 139 says 'a simple undirected exposure graph'"
      - choice: "whether unbiasedness of HT is claimed"
        reading: "§2.1 only defines the estimand and estimators; it states no unbiasedness result"
        evidence: "the word does not occur in the source"
      - choice: "the Hajek estimator when one arm is empty"
        reading: "not defined by the paper"
        evidence: "the display divides by the arm counts and states no convention"
  - label: "§2.1 class ℱ"
    kind: "definition"
    source: "own"
    statement: |2
      for some function $f_i\in\mathcal{F}$, where
      \begin{align}
      \mathcal{F}
      =
      \left\{
      f:\{0,1\}\times[0,1]\to\mathbb{R}
      \ \text{such that}\
      |f^{(k)}(w,x)|\le C
      \ \text{for } k\in\{0,1,2,3\}
      \right\},\label{eq:tech_potential}
      \end{align}
      $C$ is a constant, and the derivatives are taken with respect to $x$. For each unit $i\in [n]$, we refer to $f_i$ as its potential outcome function and $(W_i,R_i(G_n))$ as its exposure.
    inherits: []
    depends_on: []
    readings:
      - choice: "domain of the bound and existence of derivatives"
        reading: "f(w, .) is three times differentiable on [0, 1] with |f^(k)(w, x)| <= C for k = 0, 1, 2, 3"
        evidence: "the display bounds f^(k) and line 159 says derivatives are in x"
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    statement: |2
      \begin{definition}[Convergence of $(a_n,b_n)$]\label{fin_convg}
      \normalfont
          Let $\{(a_n,b_n)\}_{n=1}^\infty$ be a sequence of finite populations under SUTVA and let $\ell_0,\ell_1$ be integrable functions on $[0,1].$ Let $\norm{\cdot}_1$ denote the $L^1$ norm for integrable functions on $[0,1]$. We say that
          $$(a_n,b_n)\to (\ell_0,\ell_1)$$
          as $n\to\infty$ if there is a sequence of permutations $\varphi_n\in S_n$ so that $\norm{a_n^\varphi-\ell_0}_1\to 0$ and $\norm{b_n^\varphi-\ell_1}_1\to 0.$
      \end{definition}
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition 2"
    kind: "definition"
    source: "own"
    statement: |2
      \begin{definition}[Cut norm]\label{Cut norm}
      \normalfont
          Given any integrable $A: [0,1]^2\to \R$, we define the cut norm as
          $$\norm{A}_\square = \sup_{S,T\subseteq [0,1]}\left|\int_{S\times T}A(u,v)\,d\lambda(u,v)\right|$$
          where $S,T$ are measurable and $\lambda$ is the Lebesgue measure on $[0,1]^2$.
      \end{definition}

      As an example, consider any two graphs $A_n,B_n$ on $n$ vertices. We see that
      \begin{align*}
          \left|\frac{1}{n^2}\sum_{i\in S}\sum_{j\in T}\big(A_n(i,j)-B_n(i,j)\big)\right|\leq \norm{A_n-B_n}_\square
      \end{align*}
      for any $S,T\subseteq [n].$ In other words, $\norm{A_n-B_n}_\square$ uniformly controls discrepancies in the total edge mass between any two large vertex subsets. Indeed, only subsets of linear size matter due to the $n^{-2}$ normalization. Equipped with the cut norm, we use the following definition of graph convergence \citep{graphon, key}, which allows both vertex relabeling and graph rescaling.
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition 3"
    kind: "definition"
    source: "own"
    statement: |2
      \begin{definition}[Graph convergence at scale $\rho_n$]\label{Conv}
      \normalfont
          Let $\{A_n\}_{n=1}^\infty$ be a sequence of simple undirected graphs and $\{\rho_n\}_{n=1}^\infty$ be a sequence of scale factors in $(0,1]$. Let $A$ be a kernel. We say that $$A_n\lims A$$ as $n\to\infty$ if there is a sequence of permutations $\varphi_n\in S_n$ so that $\norm{\rho_n^{-1}A_n^{\varphi}-A}_\square\to 0.$
      \end{definition}
    inherits: []
    depends_on: ["Definition 2"]
    readings: []
  - label: "Remark after Definition 3"
    kind: "result"
    source: "own"
    statement: |2
      If $A_n\lims A,$ it follows from Definition \ref{Cut norm} that $\norm{A_n}_1/\rho_n\to \norm{A}_1$ where $\norm{\cdot}_1$ is the $L^1$ norm for integrable functions on $[0,1]^2.$ In particular, if $\norm{A}_1>0$, then $\rho_n$ must be of the same order as the edge densities $\norm{A_n}_1$. For this reason, instead of considering arbitrary scale factors, we consider $\rho_n=1$ (dense graphs) or $\rho_n\to 0$ and $n\rho_n\to\infty$ (sparse graphs). In the dense case $\rho_n=1,$ we assume that the limit $A$ is a graphon since entries of $A_n$ are in $\{0,1\}$. Moreover, note that our sparse case still requires growing average degrees.
    inherits: []
    depends_on: ["Definition 2", "Definition 3"]
    readings:
      - choice: "sign of A_n and the limit"
        reading: "A_n is an adjacency matrix and A a kernel, both nonnegative, so the L1 norms are total integrals"
        evidence: "line 212 defines kernels as nonnegative"
  - label: "Definition 4"
    kind: "definition"
    source: "own"
    statement: |2
      \begin{definition}[Convergence of $(G_n,v_n)$ at scale $\rho_n$]\label{Mine}
      \normalfont
           Let $\{(G_n, v_n)\}_{n=1}^\infty$ be a sequence of finite populations under anonymous interference. Let $\L$ be a kernel and $\ell: [0,1]\to \F$ be measurable. Finally, let $\{\rho_n\}_{n=1}^\infty$ be a sequence of scale factors in $(0,1]$. We say that $$(G_n,v_n)\lims (\L,\ell)$$ as $n\to\infty$ if there is a sequence of permutations $\varphi_n\in S_n$ so that
          \begin{enumerate}[label=(\alph*)]
              \item $\norm{\rho_n^{-1}G_n^\varphi - \L}_\square\to 0,$
              \item $\norm{v_n^\varphi(\cdot, w, x) - \ell(\cdot, w, x)}_1\to 0$
          for each $(w,x)\in \{0,1\}\times [0,1],$
          \end{enumerate}
          where $v_n^\varphi(i) = v_n(\varphi_n(i))$ and $\ell(t,w,x)=\ell(t)(w,x).$
      \end{definition}
    inherits: ["§2.1", "§2.1 class ℱ"]
    depends_on: ["Definition 2", "Definition 3"]
    readings: []
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    statement: |2
      \subsubsection{Randomly Generated Examples}\label{stochastic_example}
      As mentioned in Section \ref{intro_sec}, the random-graph model of \cite{Wager} is one example that produces such convergent sequences of populations. The design-based framework incorporates random graphs by conditioning on their realizations and only considering randomness from the treatment assignment. Let $\L$ be any kernel and $\ell:[0,1]\to \F$ be measurable. Let $U_i\overset{\text{i.i.d.}}{\sim}U[0,1]$ and let $\{\rho_n\}_{n=1}^\infty$ denote a sequence of scale factors. Following Li and Wager, we can define a random exposure graph $L_n$ and a random vector of potential outcome functions $\ell_n$ by
      \begin{align}
          L_n= G(n,\L,\rho_n),\qquad \ell_n=\left(\ell(U_1),\dots, \ell(U_n)\right). \label{random_pop}
      \end{align}
      Concretely, $G(n,\L,\rho_n)$ is the random graph drawn from $\L$ at density $\rho_n$, generated as follows. Given $\{U_i\}_{i=1}^n$, for each unordered pair of vertices $\{i,j\}$, we add an edge independently with probability $\min\{1, \rho_n\cdot \L(U_i,U_j)\}.$

      The random population $(L_n,\ell_n)$ can be viewed as a discrete approximation of $(\L,\ell)$ along random evaluation points $U_1,\dots, U_n.$ The following result shows that $(L_n,\ell_n)\lims (\L,\ell)$ almost surely.

      \begin{lemma}\label{random_order}
      Assume that either $\rho_n=1$ and $\L$ is a graphon, or that $\rho_n\to 0,$ $n\rho_n\to\infty,$ and $\L$ is a kernel. Next, let $\ell:[0,1]\to\F$ be measurable and let $\sigma_n$ denote the permutation that orders $U_1,\dots, U_n,$ namely $U_{\sigma_n(1)}\leq \cdots\leq U_{\sigma_n(n)}.$ Then, almost surely, we have
              \begin{enumerate}[label=(\alph*)]
              \item $\norm{\rho_n^{-1}L_n^\sigma - \L}_\square\to 0$,
              \item $\norm{\ell_n^\sigma(\cdot,w,x) - \ell(\cdot,w,x)}_{1}\to 0$
          for each $(w,x)\in \{0,1\}\times [0,1].$
          \end{enumerate}
      \end{lemma}
    inherits: ["§2.1", "§2.1 class ℱ"]
    depends_on: ["Definition 4"]
    readings: []
  - label: "Remark after Lemma 1"
    kind: "result"
    source: "own"
    statement: |2
      A special case of Lemma \ref{random_order} is the Erd\H{o}s--R\'{e}nyi graph $G(n,p),$ where each unordered pair of vertices is independently connected with probability $p.$ If $L_n=G(n,p)$ and $\L$ is the constant graphon with value $p,$ then we have $\norm{L_n^\sigma-\L}_\square\to 0$ almost surely.
    inherits: []
    depends_on: ["Lemma 1"]
    readings: []
  - label: "Lemma 2"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}\label{det_point}
          Let $\L$ be a Riemann integrable graphon with range $\{0,1\}.$ Let $\ell(\cdot,w,x)$ be Riemann integrable for each $(w,x)\in\{0,1\}\times[0,1].$ Define $(G_n,v_n)$ by
          $$G_n(i,j) = \L(i/n,j/n), \qquad v_n(i) = \ell(i/n).$$ Then, we have
          \begin{enumerate}[label=(\alph*)]
              \item $\norm{G_n - \L}_1\to 0$ and thus $\norm{G_n-\L}_\square\to 0$,
              \item $\norm{v_n(\cdot,w,x) - \ell(\cdot,w,x)}_{1}\to 0$
          for each $(w,x)\in \{0,1\}\times [0,1].$
          \end{enumerate}
      \end{lemma}
    inherits: ["§2.1", "§2.1 class ℱ"]
    depends_on: ["Definition 2"]
    readings:
      - choice: "diagonal of G_n"
        reading: "as printed G_n(i, i) = L(i/n, i/n), which can be 1, although §2.1 asks for a simple graph"
        evidence: "the display has no i != j factor; the half-graph example adds one"
  - label: "§3.1.2 half graph"
    kind: "result"
    source: "own"
    statement: |2
      Assuming $\norm{\L}_1>0,$ the above result implies that $G_n$ is dense. For instance, a special case of Lemma \ref{det_point} is the half graph $H_n$ given by $H_n(i,j) = 1_{i\neq j}\cdot 1_{i+j>n}$. Letting $\L$ denote the graphon $\L(u,v) = 1_{u\neq v}\cdot 1_{u+v>1},$ we have $\norm{H_n-\L}_1\to 0$. For sparse $G_n$, a similar result can be obtained by thinning a deterministic sequence of convergent dense graphs. Here, the convergence is no longer necessarily in the $L^1$ norm.
    inherits: []
    depends_on: ["Lemma 2"]
    readings:
      - choice: "where Condition 3(b) is addressed"
        reading: "§3.1.2 claims only the L1 limit; the failure of Conditions 2(b) and 3(b) is stated in §5"
        evidence: "lines 286 and §5"
  - label: "Lemma 3"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}\label{thinning}
          Let $\{A_n\}_{n=1}^\infty$ denote a sequence of graphs satisfying $\norm{A_n-\L}_\square\to 0$ where $\L$ is a graphon. Let $\{\rho_n\}_{n=1}^\infty$ denote a sequence of scale factors satisfying $\rho_n\to 0$ and $n\rho_n\to\infty$. Finally, let $G_n$ denote the graph that independently keeps each edge of $A_n$ with probability $\rho_n.$ Then, we have
          \begin{align*}
              \norm{\rho_n^{-1}G_n - \L}_\square\to 0
          \end{align*}
          almost surely.
      \end{lemma}
    inherits: []
    depends_on: ["Definition 2"]
    readings: []
  - label: "Lemma 4"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}\label{perturb}
          Let $\{A_n\}_{n=1}^\infty$ denote a sequence of graphs satisfying
          $$\norm{\rho_n^{-1}A_n - \L}_{\square}\to 0$$
          for a sequence of scale factors $\{\rho_n\}_{n=1}^\infty.$ If $B_n$ differs from $A_n$ on $o(n^2\rho_n)$ many unordered pairs of vertices,
          $$\norm{\rho_n^{-1}B_n - \L}_{\square}\to 0.$$
      \end{lemma}
    inherits: []
    depends_on: ["Definition 2"]
    readings:
      - choice: "the limit L"
        reading: "a fixed kernel on the unit square, with no relabeling in the display"
        evidence: "the display compares rho_n^{-1} A_n with L directly"
      - choice: "edges of B_n"
        reading: "B_n is a sequence of simple graphs on the same n vertices"
        evidence: "it differs from A_n on unordered pairs of vertices"
  - label: "Condition 1"
    kind: "assumption"
    source: "own"
    statement: |2
      \begin{condition}[Scale Factors]\label{Scale}
      \normalfont We require
      \leavevmode
          \begin{enumerate}[label=(\alph*), ref=\thecondition(\alph*)]
              \item\label{Scalea} $\rho_n=1$ (dense case) or $\rho_n\to 0$ and $n\rho_n\to\infty$ (sparse case),
              \item\label{Scaleb} $\liminf\limits_{n\to\infty} \log\rho_n/\log n > -1.$
          \end{enumerate}
      \end{condition}
    inherits: []
    depends_on: []
    readings: []
  - label: "Condition 2"
    kind: "assumption"
    source: "own"
    statement: |2
      \begin{condition}[Kernel]\label{Kernel}
      \normalfont We require
      \leavevmode
          \begin{enumerate}[label=(\alph*), ref=\thecondition(\alph*)]
              \item\label{Kernela} $\mathcal{L}\in L^4([0,1]^2),$
              \item\label{Kernelb} $\int_0^1 \min\{1,\L(u,v)\}\,dv\geq c$ for any $u\in[0,1]$ where $c>0$ is a constant.
          \end{enumerate}
      \end{condition}
    inherits: []
    depends_on: []
    readings: []
  - label: "Condition 3"
    kind: "assumption"
    source: "own"
    statement: |2
      \begin{condition}[Degree Profile]\label{Deg}
      \normalfont We require
      \leavevmode
          \begin{enumerate}[label=(\alph*), ref=\thecondition(\alph*)]
              \item\label{Dega} $\sum_{i=1}^n d_i^4 = O(n^5\rho_n^4),$
              \item\label{Degb} $\min\limits_{1\leq i\leq n} d_i =\Omega(n\rho_n),$
          \end{enumerate}
          where $d_i=\deg_{G_n}(i)$.
      \end{condition}
    inherits: []
    depends_on: []
    readings:
      - choice: "degree convention"
        reading: "d_i is deg_{G_n}(i) here, without the maximum with 1 used in §2.1; the two agree for large n under 3(b)"
        evidence: "line 343 and Lemma 10"
  - label: "Remark after Condition 3"
    kind: "result"
    source: "own"
    statement: |2
      Condition \ref{Deg} controls the relative growth of the units' neighborhoods, while Condition \ref{Kernel} imposes analogous regularity on the limiting object $\L$. In sparse regimes, Condition \ref{Scaleb} rules out edge densities that decay too quickly. As shown in Lemma \ref{interpret} of the \hyperref[app]{Appendix}, there exists $\alpha > - 1$ such that $\rho_n\geq n^\alpha$ for all large enough $n.$ In the dense regime where $\rho_n=1,$ the limit object $\L$ is a graphon, so Conditions \ref{Kernela} and \ref{Dega} are automatically satisfied. We now state our main theorem.
    inherits: ["Condition 2", "Condition 3"]
    depends_on: []
    readings:
      - choice: "scope of 'automatically satisfied'"
        reading: "with rho_n = 1 and L a graphon, Conditions 2(a) and 3(a) hold"
        evidence: "the sentence names Kernela and Dega only"
  - label: "Remark after Condition 3: Condition 2(a)"
    kind: "result"
    source: "own"
    statement: |2
      Condition \ref{Deg} controls the relative growth of the units' neighborhoods, while Condition \ref{Kernel} imposes analogous regularity on the limiting object $\L$. In sparse regimes, Condition \ref{Scaleb} rules out edge densities that decay too quickly. As shown in Lemma \ref{interpret} of the \hyperref[app]{Appendix}, there exists $\alpha > - 1$ such that $\rho_n\geq n^\alpha$ for all large enough $n.$ In the dense regime where $\rho_n=1,$ the limit object $\L$ is a graphon, so Conditions \ref{Kernela} and \ref{Dega} are automatically satisfied. We now state our main theorem.
    inherits: ["Condition 2"]
    depends_on: ["Remark after Condition 3"]
    readings: []
  - label: "Theorem 1 (HT)"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}
      \label{Main}
          Let $\{(G_n, v_n)\}_{n=1}^\infty$ be a deterministic sequence of finite populations under anonymous interference. Let $\mathcal{L}$ be a kernel and $\ell: [0,1]\to \F$ be measurable. Finally, let $\{\rho_n\}_{n=1}^\infty$ denote a sequence of scale factors in $(0,1]$. Assign treatments $W_i\overset{\text{i.i.d.}}{\sim} \text{Ber}(\pi)$ where $\pi\in(0,1).$ Under Conditions \ref{Scale}--\ref{Deg}, if
          $$(G_n,v_n)\lims (\L,\ell),$$
          then we have
          \begin{align*}
              \sqrt{n}(\hat\tau_n^{\HT}(G_n,v_n) - \overline\tau_n(G_n,v_n))&\limd N(0, V^{\HT}_{\L,\ell,\pi}),\\
              \sqrt{n}(\hat\tau_n^{\Haj}(G_n,v_n) - \overline\tau_n(G_n,v_n))&\limd N(0, V^{\Haj}_{\L,\ell,\pi}).
          \end{align*}
          Moreover, the asymptotic variances are given by
          \begin{align}
              V^{\HT}_{\L,\ell,\pi} &= \pi(1-\pi)\E[(\mathcal{R}_i + \mathcal{Q}_i)^2],\qquad
              V^{\Haj}_{\L,\ell,\pi} = \pi(1-\pi)\left(\Var(\mathcal{R}_i+\mathcal{Q}_i) + \left(\E[\mathcal{Q}_i]\right)^2\right)\label{eq:lim_var}
          \end{align}
          where $U_i\overset{\text{i.i.d.}}{\sim} U[0,1]$,
          \begin{align*}
              \mathcal{R}_i &= \frac{\ell(U_i,1,\pi)}{\pi} + \frac{\ell(U_i,0,\pi)}{1-\pi},\qquad
              \mathcal{Q}_i = \E\left[\left.\frac{\mathcal{L}(U_i,U_j)\left(\ell'(U_j,1,\pi) - \ell'(U_j,0,\pi)\right)}{\int_{[0,1]}\L(u,U_j)\,du}\right| U_i\right],
          \end{align*}
          and the derivatives are with respect to the third argument.
      \end{theorem}
    inherits: ["§2.1", "§2.1 class ℱ"]
    depends_on: ["Condition 1", "Condition 2", "Condition 3", "Definition 4"]
    readings:
      - choice: "what is random"
        reading: "only W; (G_n, v_n) is a deterministic sequence"
        evidence: "statement and the paragraph after it"
  - label: "Theorem 1 (Hájek)"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}
      \label{Main}
          Let $\{(G_n, v_n)\}_{n=1}^\infty$ be a deterministic sequence of finite populations under anonymous interference. Let $\mathcal{L}$ be a kernel and $\ell: [0,1]\to \F$ be measurable. Finally, let $\{\rho_n\}_{n=1}^\infty$ denote a sequence of scale factors in $(0,1]$. Assign treatments $W_i\overset{\text{i.i.d.}}{\sim} \text{Ber}(\pi)$ where $\pi\in(0,1).$ Under Conditions \ref{Scale}--\ref{Deg}, if
          $$(G_n,v_n)\lims (\L,\ell),$$
          then we have
          \begin{align*}
              \sqrt{n}(\hat\tau_n^{\HT}(G_n,v_n) - \overline\tau_n(G_n,v_n))&\limd N(0, V^{\HT}_{\L,\ell,\pi}),\\
              \sqrt{n}(\hat\tau_n^{\Haj}(G_n,v_n) - \overline\tau_n(G_n,v_n))&\limd N(0, V^{\Haj}_{\L,\ell,\pi}).
          \end{align*}
          Moreover, the asymptotic variances are given by
          \begin{align}
              V^{\HT}_{\L,\ell,\pi} &= \pi(1-\pi)\E[(\mathcal{R}_i + \mathcal{Q}_i)^2],\qquad
              V^{\Haj}_{\L,\ell,\pi} = \pi(1-\pi)\left(\Var(\mathcal{R}_i+\mathcal{Q}_i) + \left(\E[\mathcal{Q}_i]\right)^2\right)\label{eq:lim_var}
          \end{align}
          where $U_i\overset{\text{i.i.d.}}{\sim} U[0,1]$,
          \begin{align*}
              \mathcal{R}_i &= \frac{\ell(U_i,1,\pi)}{\pi} + \frac{\ell(U_i,0,\pi)}{1-\pi},\qquad
              \mathcal{Q}_i = \E\left[\left.\frac{\mathcal{L}(U_i,U_j)\left(\ell'(U_j,1,\pi) - \ell'(U_j,0,\pi)\right)}{\int_{[0,1]}\L(u,U_j)\,du}\right| U_i\right],
          \end{align*}
          and the derivatives are with respect to the third argument.
      \end{theorem}
    inherits: ["§2.1", "§2.1 class ℱ"]
    depends_on: ["Condition 1", "Condition 2", "Condition 3", "Definition 4"]
    readings:
      - choice: "what is random"
        reading: "only W; (G_n, v_n) is a deterministic sequence"
        evidence: "statement and the paragraph after it"
  - label: "Theorem 1: identification of the variance"
    kind: "result"
    source: "own"
    statement: |2
          Moreover, the asymptotic variances are given by
          \begin{align}
              V^{\HT}_{\L,\ell,\pi} &= \pi(1-\pi)\E[(\mathcal{R}_i + \mathcal{Q}_i)^2],\qquad
              V^{\Haj}_{\L,\ell,\pi} = \pi(1-\pi)\left(\Var(\mathcal{R}_i+\mathcal{Q}_i) + \left(\E[\mathcal{Q}_i]\right)^2\right)\label{eq:lim_var}
          \end{align}
          where $U_i\overset{\text{i.i.d.}}{\sim} U[0,1]$,
          \begin{align*}
              \mathcal{R}_i &= \frac{\ell(U_i,1,\pi)}{\pi} + \frac{\ell(U_i,0,\pi)}{1-\pi},\qquad
              \mathcal{Q}_i = \E\left[\left.\frac{\mathcal{L}(U_i,U_j)\left(\ell'(U_j,1,\pi) - \ell'(U_j,0,\pi)\right)}{\int_{[0,1]}\L(u,U_j)\,du}\right| U_i\right],
          \end{align*}
          and the derivatives are with respect to the third argument.
      \end{theorem}
    inherits: ["§2.1", "§2.1 class ℱ", "Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Theorem 1 (HT)", "Definition 4"]
    readings: []
  - label: "Proposition 5"
    kind: "result"
    source: "cited: Li and Wager, Theorem 4"
    statement: |2
      \begin{proposition}\label{wager_main}
          Under Conditions \ref{Scale}--\ref{Kernel}, we have
          \begin{align*}
          \sqrt{n}(\hat\tau_n(L_n,\ell_n) - \overline\tau_n(L_n,\ell_n))\limd N\left(0,V^{\HT}_{\L,\ell,\pi}\right)
      \end{align*}
      where $V^{\HT}_{\L,\ell,\pi}$ equals the expression given in \eqref{eq:lim_var} of Theorem \ref{Main}.
      \end{proposition}
    inherits: ["§2.1", "§2.1 class ℱ"]
    depends_on: ["Condition 1", "Condition 2", "Theorem 1: identification of the variance"]
    readings: []
  - label: "Lemma 6"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}\label{coupling_lemma}
          Under the same treatments $W_1,\dots, W_n,$ we have
      \begin{align*}
          \hat\tau_n(G_n^\varphi, v^\varphi_n) - \overline\tau_n(G_n^\varphi, v_n^\varphi)  = \hat\tau_n(L_n^\sigma,\ell_n^\sigma) - \overline\tau_n(L_n^\sigma,\ell_n^\sigma) +  o_p(1/\sqrt{n}).
      \end{align*}
      \end{lemma}
    inherits: ["§2.1", "§2.1 class ℱ", "Condition 1", "Condition 2", "Condition 3", "Definition 4"]
    depends_on: ["Lemma 1"]
    readings:
      - choice: "relabelings"
        reading: "phi_n is any deterministic sequence realizing Definition 4 and sigma_n sorts the U_i"
        evidence: "line 396"
  - label: "Lemma 7 (HT)"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}\label{move}
      For any finite population $(A_n,u_n),$ write
          \begin{align*}
              \psi_i(A_n,u_n) = \frac{u_n(i,1,\pi)}{\pi} + \frac{u_n(i,0,\pi)}{1-\pi} + \sum_{j=1}^n \frac{A_n(i,j)}{d_j(A_n)}\big(u_n'(j,1,\pi) - u_n'(j,0,\pi)\big)
          \end{align*}
          where $u_n(i,1,\pi)=u_n(i)(1,\pi)$ and the derivatives are with respect to the third argument. Then, Conditions \ref{Scale}--\ref{Deg} give
          \begin{align*}
              \hat\tau_n(G_n^\varphi, v_n^\varphi) - \overline\tau_n(G_n^\varphi, v_n^\varphi) &= \frac{1}{n}\sum_{i=1}^n \psi_i(G_n^\varphi,v_n^\varphi)(W_i - \pi) + o_p(1/\sqrt{n}),\\
              \hat\tau_n(L_n^\sigma, \ell_n^\sigma) - \overline\tau_n(L_n^\sigma,\ell_n^\sigma) &= \frac{1}{n}\sum_{i=1}^n \psi_i(L_n^\sigma,\ell_n^\sigma)(W_i - \pi) + o_p(1/\sqrt{n}).
          \end{align*}
      \end{lemma}
    inherits: ["§2.1", "§2.1 class ℱ"]
    depends_on: ["Condition 1", "Condition 2", "Condition 3"]
    readings:
      - choice: "populations covered"
        reading: "the two displays are for the relabeled deterministic population and for the relabeled random one"
        evidence: "both displays are printed"
  - label: "Corollary 8"
    kind: "result"
    source: "own"
    statement: |2
      \begin{corollary}\label{clarify}
          Let $\L$ be a kernel, $\ell:[0,1]\to\F$ be measurable, and assume Conditions \ref{Scale}--\ref{Kernel}. Then, for almost every realization of $\{(L_n,\ell_n)\}_{n=1}^\infty$, we have
          \begin{align*}
              \sqrt{n}(\hat\tau_n^{\HT}(L_n,\ell_n) - \overline\tau_n(L_n,\ell_n))&\limd N(0, V^{\HT}_{\L,\ell,\pi}),\\
              \sqrt{n}(\hat\tau_n^{\Haj}(L_n,\ell_n) - \overline\tau_n(L_n,\ell_n))&\limd N(0, V^{\Haj}_{\L,\ell,\pi}),
          \end{align*}
          conditionally on the realized $\{(L_n,\ell_n)\}_{n=1}^\infty.$ Moreover, the asymptotic variances match \eqref{eq:lim_var} of Theorem \ref{Main}.
      \end{corollary}
    inherits: ["§2.1", "§2.1 class ℱ"]
    depends_on: ["Condition 1", "Condition 2", "Theorem 1: identification of the variance"]
    readings: []
  - label: "§4.2"
    kind: "result"
    source: "own"
    statement: |2
      To conclude, we compare the limiting variances $V^{\HT}_{\L,\ell,\pi}$ and $V^{\Haj}_{\L,\ell,\pi}$. Recalling $\mathcal{R}_i,\mathcal{Q}_i$ from Theorem \ref{Main}, note that
      \begin{align*}
      \E[(\mathcal{R}_i+\mathcal{Q}_i)^2] = \Var(\mathcal{R}_i+\mathcal{Q}_i) + \left(\E[\mathcal{R}_i+\mathcal{Q}_i]\right)^2.
      \end{align*}
      As discussed in \cite{Wager} as well, we see that $V^{\HT}_{\L,\ell,\pi}\geq V^{\Haj}_{\L,\ell,\pi}$ if and only if
      $$ \left(\E[\mathcal{R}_i+\mathcal{Q}_i]\right)^2\geq \left(\E[\mathcal{Q}_i]\right)^2.$$
      Under no-interference, we have $\mathcal{Q}_i=0$, recovering the fact that the H\'{a}jek estimator has smaller limiting variance. Under interference, however, we see that it is possible for the HT estimator to have smaller limiting variance, namely when $ \left(\E[\mathcal{R}_i+\mathcal{Q}_i]\right)^2< \left(\E[\mathcal{Q}_i]\right)^2.$
    inherits: ["§2.1", "§2.1 class ℱ"]
    depends_on: ["Theorem 1: identification of the variance"]
    readings: []
  - label: "§5 simulations"
    kind: "result"
    source: "own"
    statement: |2
      \begin{align*}
          \L(u,v)&=1_{u\neq v}\cdot 1_{u+v>1},\\
          \ell(t,w,x)&= t + (1+4t)w + (2+2t)x + 5x^2 + 4wx.
      \end{align*}
      We display the results in Figure \ref{fig:plot}. In each plot, we overlay the theoretical limit implied by Theorem \ref{Main}. Namely, we compute the limiting variance and center the corresponding Gaussian curve on the empirical mean. We give a short derivation of the limiting variances in the \hyperref[app]{Appendix}. For each setting, we also include the $R^2$ of the QQ plot against the standard normal distribution to check approximate normality.

      Dividing the true limiting variances by $n$ gives $0.199$ and $0.021$ respectively for the HT and H\'{a}jek estimators.
    inherits: []
    depends_on: ["Theorem 1 (HT)"]
    readings:
      - choice: "the printed variances"
        reading: "0.199 and 0.021 are the figure caption's values of the limiting variances divided by n = 1000; the appendix says to estimate the variances by Monte Carlo"
        evidence: "caption and the appendix section on simulation details"
  - label: "Lemma 9"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}
          Let $\{(a_n,b_n)\}_{n=1}^\infty$ be a sequence of finite populations under SUTVA such that
          $(a_n,b_n)\to (\ell_0,\ell_1)$ where $\ell_0,\ell_1$ are integrable functions on $[0,1].$ Let $U\sim U[0,1]$ and let $F$ denote the law of $(\ell_0(U),\ell_1(U)).$ Then, we have $F_n\Rightarrow F.$
      \end{lemma}
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "Lemma 10"
    kind: "result"
    source: "own"
    statement: |2
          \begin{lemma}\label{interpret}
              Recall that $d_i(G)= \deg_{G_n}(i)\lor 1.$ Then, under Conditions \ref{Scale} and \ref{Deg}, there are constants $\alpha>-1$ and $c', C'>0$ so that for all large enough $n,$ we have
              \begin{enumerate}[label=(\alph*)]
                  \item $\rho_n\geq n^\alpha,$
                  \item $\min\limits_{1\leq i\leq n}d_i(G)\geq c'\cdot  n\rho_n,$
                  \item $\sum_{i=1}^n d_i(G)^4\leq C'n^5\rho_n^4,$
                  \item $\sum_{i=1}^n d_i(G)^2\leq \sqrt{C'}n^3\rho_n^2,$
                  \item $\sum_{i=1}^n d_i(G) \leq (C')^{1/4}n^2\rho_n.$
              \end{enumerate}
          \end{lemma}
    inherits: ["Condition 1", "Condition 3"]
    depends_on: ["§2.1"]
    readings: []
  - label: "Lemma 11"
    kind: "result"
    source: "own"
    statement: |2
          \begin{lemma}\label{rare}
              Recall that $d_i(L)=\deg_{L_n}(i)\lor 1.$ Let $E_n$ denote the event $$E_n=\left\{\min\limits_{1\leq i\leq n}d_i(L)\geq c/2\cdot n\rho_n\right\}$$ where $c$ is the constant described in Condition \ref{Kernel}. Then, under Condition \ref{Kernel}, $$\P[E_n']\leq n\exp\left(-Kn\rho_n\right)$$ where $K>0$ is a constant.
          \end{lemma}
    inherits: ["Condition 2"]
    depends_on: ["§2.1"]
    readings: []
  - label: "Lemma 12"
    kind: "result"
    source: "own"
    statement: |2
          \begin{lemma}\label{exp}
              Under Conditions \ref{Scale}--\ref{Kernel}, there are constants $D_k>0$ (depending on $\L$) where $k\in \{1,2,3,4\}$ so that
              \begin{align*}
                  \E\left[\sum_{i=1}^n d_i(L)^k\right]&\leq D_k\cdot n^{k+1}\rho_n^k.
              \end{align*}
          \end{lemma}
    inherits: ["Condition 1", "Condition 2"]
    depends_on: []
    readings: []
  - label: "Lemma 13"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}\label{concentration_deg}
          Under Conditions \ref{Scale}--\ref{Kernel}, the sequence $\{L_n\}_{n=1}^\infty$ almost surely satisfies Condition \ref{Deg}.
      \end{lemma}
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Condition 3"]
    readings: []
  - label: "Eq. (useful)"
    kind: "result"
    source: "own"
    statement: |2
          \begin{align}
              \sum_{i,j}\gamma_{i,j} &\leq \sum_{i,j}\sum_{k=1}^n 1_{k\sim i}1_{k\sim j}= \sum_{k=1}^n \sum_{i,j}1_{k\sim i}1_{k\sim j} = \sum_{k=1}^n \deg_{A_n}(k)^2\leq \sum_{k=1}^n d_k(A)^2.\label{eq:useful}
          \end{align}
    inherits: []
    depends_on: []
    readings:
      - choice: "gamma and degrees"
        reading: "gamma_{i,j} counts common neighbours k outside {i, j} (line 701 onward), and d_k(A) is the degree or 1"
        evidence: "proof of Lemma 7"
  - label: "Lemma 14"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}\label{move_Haj}
      For any finite population $(A_n,u_n),$ write
          \begin{align*}
              &\nu_i(A_n,u_n) \\
              &= \frac{u_n(i,1,\pi)}{\pi} + \frac{u_n(i,0,\pi)}{1-\pi} - \frac{1}{n}\sum_{j=1}^n \left(\frac{u_n(j,1,\pi)}{\pi} + \frac{u_n(j,0,\pi)}{1-\pi}\right) + \sum_{j=1}^n \frac{A_n(i,j)}{d_j(A_n)}\big(u_n'(j,1,\pi) - u_n'(j,0,\pi)\big)
          \end{align*}
          where $u_n(i,1,\pi)=u_n(i)(1,\pi)$ and the derivatives are with respect to the third argument. Then, Conditions \ref{Scale}--\ref{Deg} give
          \begin{align*}
              \hat\tau_n^{\Haj}(G_n^\varphi, v_n^\varphi) - \overline\tau_n(G_n^\varphi, v_n^\varphi) &= \frac{1}{n}\sum_{i=1}^n \nu_i(G_n^\varphi,v_n^\varphi)(W_i - \pi) + o_p(1/\sqrt{n}),\\
              \hat\tau_n^{\Haj}(L_n^\sigma, \ell_n^\sigma) - \overline\tau_n(L_n^\sigma,\ell_n^\sigma) &= \frac{1}{n}\sum_{i=1}^n \nu_i(L_n^\sigma,\ell_n^\sigma)(W_i - \pi) + o_p(1/\sqrt{n}).
          \end{align*}
      \end{lemma}
    inherits: ["§2.1", "§2.1 class ℱ"]
    depends_on: ["Condition 1", "Condition 2", "Condition 3"]
    readings: []
  - label: "Lemma 15"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}\label{coupling_lemma_Haj}
          Under the same treatments $W_1,\dots, W_n,$ we have
      \begin{align*}
          \hat\tau_n^{\Haj}(G_n^\varphi, v^\varphi_n) - \overline\tau_n(G_n^\varphi, v_n^\varphi)  = \hat\tau_n^{\Haj}(L_n^\sigma,\ell_n^\sigma) - \overline\tau_n(L_n^\sigma,\ell_n^\sigma) +  o_p(1/\sqrt{n}).
      \end{align*}
      \end{lemma}
    inherits: ["§2.1", "§2.1 class ℱ", "Condition 1", "Condition 2", "Condition 3", "Definition 4"]
    depends_on: ["Lemma 6"]
    readings: []
  - label: "Lemma 16"
    kind: "result"
    source: "own"
    statement: |2
      \begin{lemma}\label{permutation}
              Let $(A_n,u_n)$ describe a (possibly random) finite population under anonymous interference. Let $\xi_n\in S_n$ denote a (possibly random) permutation. If $(A_n,u_n,\xi_n)$ is independent of the treatments $\{W_i\}_{i=1}^n$, then we have
              \begin{align*}
                  \hat\tau_n^{\HT}(A_n^{\xi}, u_n^\xi) - \overline\tau_n(A_n^{\xi}, u_n^\xi) &\ed \hat\tau_n^{\HT}(A_n, u_n) - \overline\tau_n(A_n, u_n).\\
                  \hat\tau_n^{\Haj}(A_n^{\xi}, u_n^\xi) - \overline\tau_n(A_n^{\xi}, u_n^\xi) &\ed \hat\tau_n^{\Haj}(A_n, u_n) - \overline\tau_n(A_n, u_n).
              \end{align*}
      \end{lemma}
    inherits: ["§2.1", "§2.1 class ℱ"]
    depends_on: []
    readings:
      - choice: "what may be random"
        reading: "the population and the permutation may both be random, jointly independent of W"
        evidence: "statement"
symbols:
  - name: "d_i(G_n)"
    meaning: "deg(i) or 1, whichever is larger (§2.1); Condition 3 reuses d_i for deg(i)"
  - name: "\\mathcal{F}"
    meaning: "the class of potential outcome functions; macro \\F"
  - name: "\\L"
    meaning: "the limit kernel (macro for calligraphic L), distinct from the random graph L_n"
  - name: "\\limd, \\lims"
    meaning: "convergence in distribution; graph or population convergence at scale rho_n"
  - name: "R_i, \\mathcal{R}_i"
    meaning: "R_i(G_n) is the treated fraction of neighbours; calligraphic R_i = ell(U_i,1,pi)/pi + ell(U_i,0,pi)/(1-pi)"
  - name: "\\delta_n, \\gamma_{i,j}"
    meaning: "minimum degree and number of common neighbours outside {i, j} (proof of Lemma 7)"
  - name: "\\ed"
    meaning: "equality in distribution"
```

## Setting as formalized

`Statistics/DesignBased/AnonymousInterference/Setting.lean` and `Regularity.lean`; the paper's
self-loop construction is in `Papers/ParkWager/Setting.lean`.

- **Graph and exposure.** `Graph U` is a simple graph given by neighbour sets (symmetric,
  irreflexive). `share G z i = (∑_{j ∼ i} Wⱼ)/degC i` with `degC i = max 1 deg i`, the paper's
  `Rᵢ(Gₙ)`. Outcomes are `fᵢ(Wᵢ, Rᵢ)` (`anonOutcome`).
- **Design.** `bern U π` is i.i.d. Bernoulli(`π`). It is definitionally Causalean's product
  design, so `FiniteDesign.toMeasure` turns it into a product measure for the CLT.
- **Estimators and estimand.** `htPW` is Causalean's `htEst` at constant `π`, and `htPW_eq` is
  the paper's display. `hajekPW` gives an empty arm the value `0`. `adePW` is `τ̄`.
- **Class `ℱ`.** `outcomeClass C` is the paper's class, with derivatives of orders 0 to 3 bounded
  by `C` on `[0, 1]`. The proofs assume only `ClassF C h h' h''`: `h` and `h'` have derivatives
  `h'` and `h''` within `[0, 1]`, and `|h|, |h'|, |h''| ≤ C` there. Every member of `ℱ` satisfies
  it (`classF_of_mem_outcomeClass`).
- **Kernels and the cut norm.** `IsKernel` is a symmetric, non-negative, integrable function on
  `[0, 1]²`. `kernelCutNorm` is Definition 2. A graph enters as `stepFn (adj G)`, constant on
  half-open cells; the paper leaves the values on the grid lines free. On step functions
  `kernelCutNorm` equals the finite maximum `cutNorm` (`kernelCutNorm_stepFn`).
- **Asymptotics.** Units are `Fin n`. Convergence in distribution is Mathlib's
  `TendstoInDistribution`, under `(bern (Fin n) π).toMeasure` for each `n`, to `Z` with
  `HasLaw Z (gaussianReal 0 V)`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §2.1 | HT display | As stated. HT is also unbiased for the ADE on a simple graph, which the paper does not claim | `htPW_eq`; side result `htPW_unbiased`, `adePW_eq_ade` |
| §2.1 class `ℱ` | derivatives of orders 0 to 3 bounded by `C` | As stated | `outcomeClass`, `classF_of_mem_outcomeClass` |
| Def 1 | convergence of `(aₙ, bₙ)` under SUTVA | Not formalized | none |
| Def 2 | cut norm, and the display after it | As stated | `kernelCutNorm`, `abs_block_le_kernelCutNorm`, `kernelCutNorm_stepFn` |
| Def 3 | graph convergence at scale `ρₙ` | As stated | `GraphTendsto`; witness `isolateFirst_graphTendsto` |
| Remark after Def 3 | `‖Aₙ‖₁/ρₙ → ‖L‖₁` | As stated | `graphTendsto_edgeDensity`; witness `isolateFirst_edgeDensity` |
| Def 4 | convergence of `(Gₙ, vₙ)` | Not formalized | none |
| Lemma 1 (`random_order`) | `(Lₙ, ℓₙ)` converges a.s. | Not formalized | none |
| Remark after Lemma 1 | Erdős–Rényi special case | Not formalized | none |
| Lemma 2 (`det_point`) | `Gₙ(i, j) = L(i/n, j/n)` converges in `L¹` | Not formalized; only the diagonal and the loop example (finding 2) | `graphonMatrix_diag`, `loop_ht_bias` |
| §3.1.2 | half graph is Lemma 2's construction and converges in `L¹` | Partial: the construction, not the `L¹` limit; it fails Condition 3(b) | `graphonMatrix_half`, `not_minDeg_halfGraph`, `halfGraph_last` |
| Lemma 3 (`thinning`) | random thinning converges a.s. | Not formalized | none |
| Lemma 4 (`perturb`) | `o(n²ρₙ)` edits keep convergence | As stated, for any integrable limit, with a finite form | `perturb_kernel_tendsto`, `perturb_finite`; can break 3(b): `isolateFirst_breaks_minDeg` |
| Remark after Cond 3 | dense case: Condition 3(a) automatic | As stated | `sum_deg_pow_four_le` |
| Remark after Cond 3 | dense case: Condition 2(a) automatic | As stated | `memLp_four_of_graphon` |
| Thm 1 (`Main`), HT | `√n(τ̂_HT − τ̄) ⇒ N(0, V^HT)` | Partial: `π(1−π)(1/n)∑ψᵢ² → V`, which the paper proves, is assumed, and `V = V^HT` is not proved. Uses Conditions 1(a) and 3 only | `tendstoInDistribution_htPW_of_var`; steps `tendstoInDistribution_of_linear`, `n_E_remHT_sq_le`, `sum_psi_four_le`; witness `Witness.tendstoInDistribution_htPW_complete` |
| Thm 1, Hájek | `√n(τ̂_Haj − τ̄) ⇒ N(0, V^Haj)` | Not formalized (finding 4 on the empty arm) | none |
| Beside Thm 1 | `τ̂_HT − τ̄ → 0` in probability | Side result, under growing minimum degree | `ht_consistent`, `var_htPW_le_minDeg` |
| Prop 5 (`wager_main`) | Li & Wager's Theorem 4 | Cited, not formalized | none |
| Lemma 6 (`coupling_lemma`) | the two populations agree to `o_p(n^{-1/2})` | Not formalized | none |
| Lemma 7 (`move`), HT | `τ̂ − τ̄ = (1/n)∑ψᵢ(Wᵢ − π) + o_p(n^{-1/2})` | Partial: the first display only (deterministic population), under Conditions 1(a) and 3, with `n E[rem²] = O(1/(nρₙ))`. The display for the random `(Lₙ, ℓₙ)` is not proved | `htPW_decomp`, `E_remHT_sq_le`, `n_E_remHT_sq_le`, `taylorFlip_of_classF` |
| Cor 8 (`clarify`) | conditional CLT for a.e. `(Lₙ, ℓₙ)` | Not formalized | none |
| §4.2 | `V^HT ≥ V^Haj` iff `(E[R+Q])² ≥ (E Q)²`; `Q = 0` favours Hájek; HT can win | As stated, for `(L, ℓ)` under Condition 2 and `Uᵢ` uniform | `kernel_vHaj_le_vHT_iff`, `kernel_vHaj_le_vHT_of_no_interference`, `vHT_lt_vHaj_witness`, `memLp_influence` |
| §5 | limiting variances `/n` are 0.199 (HT), 0.021 (Hájek) | Not formalized. HT is `2395/12000 ≈ 0.19958` (finding 6); Hájek `64/3000 ≈ 0.0213` | Python: `test_simulation_variances` |
| Lemma 9 | SUTVA convergence gives `Fₙ ⇒ F` | Not formalized | none |
| Lemma 10 (`interpret`) | (a) to (e) from Conditions 1 and 3 | As stated | `interpret_of_conditions`; steps `interpret_a`, `sum_sq_le_of_sum_pow_four_le`, `sum_le_of_sum_pow_four_le`; witness `interpret_complete` |
| Lemma 11 (`rare`), 12 (`exp`), 13 (`concentration_deg`) | degree facts for `Lₙ` | Not formalized (random-graph side); Lemma 12's `E[deg]^k` should read `E[deg^k]` (nit) | none |
| Eq. (`useful`) | `∑ᵢⱼ γᵢⱼ ≤ ∑ₖ degₖ²` | As stated, with equality | `sum_gamma_eq`, `sum_gamma_le` |
| Lemma 14 (`move_Haj`) | Hájek linearization | Not formalized | none |
| Lemma 15 (`coupling_lemma_Haj`) | Hájek coupling | Not formalized; two proof steps on `D₃` | `d3_eq`, `d3_bound` |
| Lemma 16 (`permutation`) | relabeling leaves the laws unchanged | As stated, for a fixed population and permutation (the random case follows by conditioning) | `permutation_law_ht`, `permutation_law_hajek`, `htPW_relabel`, `hajekPW_relabel`, `adePW_relabel` |

Witness: `Witness.lean` instantiates `tendstoInDistribution_htPW_of_var` on the complete graph `Kₙ`, `π = 1/2`,
`fᵢ(1, x) = x`, `fᵢ(0, x) = 0` (in `ℱ` with `C = 1`), `ρₙ = 1`, `C′ = 1`, `c′ = 1/2`. For
`n ≥ 2`, `ψᵢ = 1 + (n − 1)/(n − 1) = 2`, so the variance hypothesis holds with `V = 1`, and
`√n(τ̂_HT − τ̄) ⇒ N(0, 1)` (`tendstoInDistribution_htPW_complete`). This matches the paper's `V^HT` for `L ≡ 1`:
`R = 1`, `Q = 1`, `π(1 − π)(R + Q)² = 1`.

## Findings

1. **Theorem 1 has a direct design-based proof; the graphon part only identifies the variance
   (remark, with a corrected statement).** Set `ψᵢ = fᵢ(1, π)/π + fᵢ(0, π)/(1 − π) + ∑_{j ∼ i}
   (fⱼ′(1, π) − fⱼ′(0, π))/dⱼ`, the paper's Lemma 7 coefficient. Lean proves the following for
   every deterministic population.
   - **Remainder.** By Efron–Stein over single flips, with the Taylor bounds from `ℱ`: `n E[(τ̂_HT
     − τ̄ − (1/n)∑ψᵢ(Wᵢ − π))²] ≤ 4[(A² + 4W²C²)/δ + A² ∑ₖ dₖ/(nδ²) + 10 W²C² ∑ₖ dₖ²/(nδ³)]`,
     where `W = 1/π + 1/(1 − π)`, `A = CW` and `δ` is the minimum degree (`E_remHT_sq_le`). Under
     Condition 3, with Lemma 10(d), (e), this is `≤ 4M₁/(nρₙ)` (`n_E_remHT_sq_le`). It vanishes
     under Condition 1(a).
   - **Lyapunov.** `|ψᵢ| ≤ CW + 2C dᵢ/δ`, so `(1/n²)∑ψᵢ⁴ ≤ M₂/n` under Condition 3
     (`sum_psi_four_le`).
   - **CLT.** PaperLib's Lyapunov CLT for the triangular array `ψᵢ(Wᵢ − π)/√n` and its Slutsky
     lemma for varying measures give `√n(τ̂ − τ̄) ⇒ N(0, V)` whenever `π(1 − π)(1/n)∑ψᵢ² → V`
     (`tendstoInDistribution_of_linear`, `tendstoInDistribution_htPW_of_var`).

   Neither Condition 1(b) nor Condition 2 is used by the direct route. The paper uses them for the
   coupling (Lemmas 6 and 11–13) and for identifying `V`: Condition 2(b) bounds the denominator `∫
   L(u, Uⱼ) du` in `𝒬ᵢ` below, and Condition 2(a) supplies the degree moments of `Lₙ` (Lemmas 12
   and 13). `L ∈ L²` with 2(b) would already make `E[(ℛᵢ + 𝒬ᵢ)²]` finite, which `memLp_influence`
   proves from Condition 2. The same rates give more than the HT half of Theorem 1 in one
   direction (by hand, not stated in Lean, since `tendstoInDistribution_htPW_of_var` needs the
   limit along all `n`): under Conditions 1(a) and 3, every subsequence along which `(1/n)∑ψᵢ²`
   converges has a Gaussian limit, with no convergence assumption on `(Gₙ, vₙ)`. It is weaker in
   the other, since it does not say what the limit is. The paper's contribution beyond this is the
   identification `V = V^HT_{L,ℓ,π}`. Basis: Lean, except the sentence on subsequences.
2. **Lemma 2's construction can create self-loops (nit).** `Gₙ(i, j) = L(i/n, j/n)` puts `L(i/n,
   i/n)` on the diagonal (`graphonMatrix_diag`). Anonymous interference with a self-loop lets `Rᵢ`
   depend on `Wᵢ`, and then `τ̄` is no longer the estimand of HT. With `L ≡ 1` and `fᵢ(w, x) = x`,
   `τ̄ = 0` but `E[τ̂_HT] = 1/n` (`loop_ht_bias`). After scaling by `√n` this bias is `1/√n → 0`,
   so in this example the CLT survives. The comparison is with the displayed `τ̄`, which holds
   `Rᵢ` fixed while `w` switches. The paper's verbal definition, a contrast that holds others'
   treatments fixed, would toggle `Wᵢ` inside `Rᵢ` as well; that contrast is `1/n` here, so HT is
   unbiased for it (`test_loop_estimands`, exact, `n = 2, 3, 5`). Theorem 1 assumes a simple
   graph, so it does not cover this case, and the construction should zero the diagonal, as the
   half-graph example does with `1{u ≠ v}`. Basis: Lean for the diagonal and for `E[τ̂_HT] = 1/n`
   against `τ̄ = 0`; exact computation for the toggled contrast.
3. **Condition 3(b) is fragile, and the examples violate it (remark).** The paper lists 3(b)
   separately and never claims that cut-norm convergence implies it; this records how far apart
   the two are.
   - Lemma 4 allows `o(n²ρₙ)` arbitrary edits. Deleting the `n − 1` edges at one vertex of `Kₙ`
     keeps `‖Bₙ − 1‖_□ → 0` but leaves an isolated vertex, so `min deg = 0` and 3(b) fails
     (`isolateFirst_breaks_minDeg`; `gap_witness` counts the edits). Convergence in the paper's
     sense therefore does not carry Condition 3(b), which Theorem 1 assumes separately.
   - The half graph has a vertex of degree 1, so it fails 3(b) (`not_minDeg_halfGraph`). The
     paper's §5 says all three settings violate Conditions 2(b) and 3(b).

   Basis: Lean for both examples; the paper's text for the simulation settings.
4. **The Hájek estimator is undefined when one arm is empty (remark).** `∑Wᵢ ∈ {0, n}` has
   probability `πⁿ + (1 − π)ⁿ`, which is exponentially small, so the CLT is unaffected under any
   convention. The Lean `hajekPW` uses `0` for an empty arm. This is a degenerate case that every
   reader excludes. Basis: hand derivation.
5. **`ℱ` asks for more smoothness than the direct route needs (remark).** The class bounds
   `|f^{(k)}|` for `k ≤ 3`. The Lean proof uses `k ≤ 2` (`ClassF`, `taylorFlip_of_classF`). The
   paper prints no Taylor expansion for Lemma 7. It cites Li and Wager's Lemma 2, whose proof
   expands to third order and uses the third-derivative bound (`appendix-interference.tex`, eq.
   `eq:taylor`). An earlier version of this note said that the paper's own linearization was of
   second order, which was wrong. Basis: Lean for the sufficiency of order 2; reading of Li and
   Wager's source for the rest.
6. **Simulation variance rounding (nit).** With `R = 16U + 15`, `Q = −4 log(1 − U)` and `π = 1/2`,
   `E[(R + Q)²] = 2395/3` and `V^HT = 2395/12 ≈ 199.58`. Divided by `n = 1000` this is `0.19958`,
   printed as 0.199; it rounds to 0.200, and 0.199 is its truncation. The caption calls the values
   the true limiting variances, but the appendix says that they are estimated by Monte Carlo, so
   0.199 may be a simulation value; the cause is undecided. `V^Haj = 64/3 ≈ 21.33` gives the
   printed 0.021. Basis: exact computation (`test_simulation_variances`).
7. **Lemma 12's display (nit).** The proof writes `E[deg_{Lₙ}(i)]^k ≤ V_k(nρₙ)^k` and then uses it
   as a bound on `E[deg^k]`. The intended statement is `E[deg^k]`. Basis: reading of the source.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`.

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Thm 1 (HT) | partialProof | remark | A direct design-based route proves the CLT under Conditions 1(a) and 3, but it assumes the variance limit, a step the paper proves, and does not identify `V` (finding 1). |
| Lemma 7 (HT) | partialProof | remark | The deterministic display, with fewer conditions and an explicit rate (finding 1); the random display is not proved. |
| Lemma 2 | notFormalized | nit | The construction makes self-loops when `L(u, u) = 1`; the CLT is unaffected in the example (finding 2). |
| Lemma 4 | asStated | remark | Cut-norm convergence survives the perturbation, Condition 3(b) need not (finding 3). |
| §3.1.2 half graph | partialProof | remark | Fails Condition 3(b), as the paper says (finding 3). |
| Thm 1 (Hájek) | notFormalized | remark | Undefined when one arm is empty, a degenerate case (finding 4). |
| §2.1 class `ℱ` | asStated | remark | The direct proof needs only two derivatives (finding 5). |
| §5 simulations | notFormalized | nit | HT's `0.19958` is printed as 0.199 (finding 6; Python). |
| Lemma 12 | notFormalized | nit | `E[deg]^k` for `E[deg^k]` (finding 7). |

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 1 (HT) | `π(1 − π)(1/n)∑ᵢ ψᵢ(Gₙ, vₙ)² → V` | It replaces `(Gₙ, vₙ) →^{ρₙ} (L, ℓ)` and Condition 2, and gives the limit a variance | A step the paper proves (Lemma 6 and Proposition 5), so the verdict is partial; witness `Witness.tendstoInDistribution_htPW_complete` |
| Theorem 1 (HT), Lemma 4 | `ρₙ > 0` for every `n` | Division by `ρₙ` | Stated: `ρₙ ∈ (0, 1]`. The upper bound is not needed |
| Theorem 1 (HT) | Conditions 3(a), 3(b) with explicit constants, for large `n` | The meaning of `O(·)` and `Ω(·)` | Stated (Condition 3) |
| Lemma 4 | `L` integrable on `[0, 1]²` | The triangle inequality for the cut norm | Stated: kernels are integrable. Symmetry and sign are not needed |
| §4.2 | `t ↦ ℓ(t, w, x)` measurable for each `(w, x)`, `ℓ(t) ∈ ℱ`, Condition 2 | `ℛᵢ + 𝒬ᵢ` must be square integrable for `V^HT` and `V^HAJ` to be finite | Implied by the setting of Theorem 1 (joint measurability of `ℓ`) |
| §4.2, no interference | `ℓ(t, w, x)` does not depend on `x` | The formal meaning of "no interference" | Stated |
| Lemma 10 | the `liminf` in Condition 1(b) is taken in the extended reals | A sequence unbounded below has `liminf = −∞` | The usual reading |
| Lemma 16 (Hájek) | the estimator gives an empty arm the value 0 | The display divides by the arm count | Regularity; a degenerate case (finding 4) |
| Lemma 16 | the population and the permutation are fixed | Lean states the law under the design alone | Implied: they are independent of `W`, so condition on them |

## Not formalized

- **The identification `V = V^HT_{L,ℓ,π}` in Theorem 1**, and the convergence of the variance that
  comes with it. It needs Li & Wager's Theorem 4 (Proposition 5), the coupling of Lemma 6, and the
  a.s. results for `G(n, L, ρₙ)` (Lemmas 1, 3, 11–13). TauCeti has bounded graphons, the cut norm,
  the cut distance, and almost-sure convergence of sampled dense graphons. Sparse graphs drawn from
  unbounded kernels were not found (see "Upstream search"). The witness checks the variance formula
  on `Kₙ`.
- **Theorem 1 for Hájek, and Lemmas 14 and 15.** It is a ratio estimator, so it needs a delta-method
  linearization with the empty-arm event. Only the relabeling law and two steps on `D₃` are proved.
- **The random half of Lemma 7**, which needs Condition 3 almost surely for `Lₙ` (Lemma 13).
- **Definitions 1 and 4 and Lemma 9** (convergence of outcome vectors, and `Fₙ ⇒ F`). No formalized
  result uses them. `GraphTendsto` covers the graph half of Definition 4.
- **Lemmas 1, 3 and Corollary 8** (random graphs, a.s. convergence), the Erdős–Rényi remark, and
  the `L¹` convergence in Lemma 2 and the half-graph example (Riemann integrability).
- **The simulations.** Only the limiting variances are checked, in Python.

## Modules

In `Statistics/DesignBased/AnonymousInterference/`, shared with Li & Wager:

- `Setting.lean`: Bernoulli design, `share`, HT, Hájek, ADE, unbiasedness.
- `Degrees.lean`: eq. (`useful`), Lemma 10 (d), (e).
- `LinearStat.lean`: moments of `(1/n)∑cᵢ(Wᵢ − π)`, `E[(Rᵢ − π)²]`, the HT weight.
- `Regularity.lean`: the class `ℱ` and its Taylor bounds.
- `Linearization.lean`: Lemma 7 for HT, exact decomposition and Efron–Stein bound.
- `CLT.lean`: the CLT for statistics close to a linear form (Lyapunov, then Slutsky).
- `HTCLT.lean`: the rates under Conditions 1(a) and 3, and `tendstoInDistribution_htPW_of_var`.
- `Examples.lean`: the `Kₙ` population with `fᵢ(1, x) = x`, `fᵢ(0, x) = 0` (`shareOutcome`).

`Graph.complete` is in `Core/GraphExamples.lean` and `Pr_le_E_sq` in
`Statistics/DesignBased/Variance.lean`. In `Papers/ParkWager/`:

- `Setting.lean`: Lemma 2's matrix and the self-loop bias.
- `Relabel.lean`: Lemma 16.
- `Degrees.lean`: the minimum degree, `lwRemainder`, relabeling invariance.
- `LinearStat.lean`: the `D₃` factorization.
- `OutcomeClass.lean`: the class `ℱ` with derivatives of orders 0 to 3.
- `CutNorm.lean`: the cut norm of a matrix, and Lemma 4 on the grid.
- `Kernel.lean`: Definitions 2 and 3, the remark after Definition 3, and Lemma 4 on `[0, 1]²`.
- `DegreeProfile.lean`: Conditions 1 and 3, Lemma 10, and two failures of Condition 3(b).
- `Gaps.lean`: the 3(b) gap and the half graph.
- `LimitVariance.lean`: Condition 2, `ℛᵢ`, `𝒬ᵢ`, and §4.2.
- `Consistency.lean`: consistency of HT, a side result.
- `Remarks.lean`: edge densities on the grid, dense Condition 3(a), the step for Lemma 10(a).
- `Witness.lean`: `Kₙ` witness for Theorem 1.
- `Paper.lean`: aliases by paper numbering.
- `Deprecated.lean`: the old `ExperimentLib.ParkWager` names of the moved declarations.

## Re-check of the triage

`formalization-triage-2026-12.md` judged Theorem 1 out of reach ("only small pieces"). That held
for the paper's transfer proof, which needs the graphon machinery. It does not hold for a
design-based core. PaperLib's Lyapunov CLT (`tendstoInDistribution_sum_of_lyapunov`) and Slutsky
for varying measures (`tendstoInDistribution_of_tendsto_measure_dist_ge`), Causalean's
`FiniteDesign.toMeasure` bridge and product-measure independence, and the Efron–Stein bound
`lw_var_le_sum_flip` (`Statistics/DesignBased/FlipBounds.lean`) together prove Theorem 1 up to the identification of the
variance. The Rinott dependency-graph bound and `GrowingDegreeCLT` were not needed: after
linearization the summands are independent.

## Upstream search

Logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-22-park-wager-convergent-interference-rederivation.txt`, the same name with `-2` and `-3`,
and the `park-wager-fixes` run of 2026-12-23. The declarations were located by reading source. None
was type-checked against this paper. `TC` is
`.lake/packages/TauCeti/TauCeti/Combinatorics/DenseGraphLimits/`.

| Ingredient | Verdict | Where |
|---|---|---|
| Graphon, cut norm of a bounded kernel | present | `TauCeti.DenseGraphLimits.cutNorm` (`TC/Kernel/CutNorm.lean`), with `cutNorm_add_le`, `cutNorm_le_integral_abs` |
| Cut norm of an integrable or `L⁴` kernel | partial | TauCeti's `SymmKernel` is uniformly bounded (field `bdd'`), and Definition 2 is for integrable functions, so `kernelCutNorm` is our own |
| Cut norm of a matrix | present, without the `1/n²` | `Matrix.cutNorm`, `Matrix.cutNorm_add_le` (`PaperLib/Probability/MatrixSampling/CutNorm.lean`). Our `cutNorm` is this divided by `n²`; it predates this search and could be rebuilt on it |
| Step graphon of a finite graph | present | `finiteGraphGraphon` (`TC/StepGraphon/FiniteGraph/Basic.lean`), bounded; `stepFn` takes any matrix |
| Cut distance with relabelings | present | `cutDist` (`TC/CutMetric/Distance.lean`), by couplings; Definition 3 uses permutations |
| Lemma 1, dense | partial | `infiniteSampleLaw_ae_tendsto_cutDist` (`TC/Sampling/AlmostSure/CutDistance.lean`): cut distance, not the sorting permutation in cut norm |
| Erdős–Rényi remark | partial | the previous theorem with `cutDist_const_right` (`TC/CutMetric/Constant.lean`); `G(n, p)` and the grid norm remain to be identified |
| Sparse or `L^p` graphons, `G(n, L, ρₙ)` | absent | `'sparse graph(on| limit)'`, `'L.?p graphon'`, `'unbounded (graphon|kernel)'`, `'W-random'` (logs `-2`, `-3`); `'L.?p (graphon|kernel)s?'`, `'sparse graph (limits?|sequences?)'` (`park-wager-fixes`) |
| Lemma 3, random thinning of edges | absent as a statement | `'random thinning'`, `'sparse graph(on| limit)'`. The nearest is `Matrix.expected_bernoulli_cutNorm_le` (PaperLib), which samples vertices, not edges, and bounds an expectation |
| Lemmas 11 and 13, degree concentration | partial | `PaperLib/Probability/Concentration/MultiplicativeChernoff.lean` and `PaperLib/Probability/Combinatorics/BinomialRandomGraph/InhomogeneousConcentration.lean`; not assembled for `Lₙ` |
| Lemma 9, `L¹` to weak convergence | present | `tendstoInMeasure_of_tendsto_eLpNorm`, `MeasureTheory.TendstoInMeasure.tendstoInDistribution` (Mathlib) |
| Ratio linearization for Hájek | partial | `PaperLib/Statistics/Asymptotic/DeltaMethod.lean`; the graph-dependent remainder is not covered |
| Li and Wager's Theorem 4 | partial | `ExperimentLib/Papers/LiWager/DirectCLT.lean` (HT, conditional on the graph, variance limit assumed); nothing upstream (`'Li.?Wager'`) |
| Riemann sums for Lemma 2 | partial | Mathlib `Analysis/BoxIntegral`; no direct sampling lemma found (Riemann integral together with sum or sampling, log `-3`) |
| Lyapunov CLT, Slutsky for varying measures | present, used | `tendstoInDistribution_sum_of_lyapunov`, `tendstoInDistribution_of_tendsto_measure_dist_ge` (PaperLib) |

## Statement grades

The back-translation grader wrote the entries whose Lean statement is unchanged, reading the Lean
before the paper. The agent that applied the review wrote the entries for the statements that are new
or changed on 2026-12-23 (`sec_2_1_classF*`, `def_2`, `def_2_display`, `def_2_step`, `def_3`,
`def_3_edge_density`, `half_graph_fails_cond_3b`, `lemma_4`, `lemma_4_breaks_cond_3b`,
`cond_2a_dense`, `sec_4_2_*`, `lemma_10`). It also regraded `lemma_4_finite`, `lemma_10_a`,
`lemma_10_d` and `lemma_10_e` from "weaker" to "side result", since a full statement now stands beside
them, `thm_1_consistency` from "weaker" to "side result", since the paper makes no such claim, and the
Lemma 2 and Lemma 15 aliases to "substitute". A separate reader then read the Lean of the new and changed statements, compared it
with the outline's quotations (2026-12-23), and agreed with every grade. That reading
did not cover the regrades of `lemma_4_finite`, `lemma_10_a`, `lemma_10_d`, and `lemma_10_e`.

```yaml
- alias: sec_2_1_ht
  label: "§2.1"
  grade: matched
  back_translation: |
    For every finite U, real pi, exposure map R: {0,1}^U → R^U, outcome functions f_i(w, x), and
    assignment z:
    HT(z) = (1/n) sum_i (W_i/pi - (1 - W_i)/(1 - pi)) f_i(z_i, R_i(z)).
- alias: sec_2_1_ht_unbiased
  label: "§2.1"
  grade: side result
  back_translation: |
    For every finite simple graph G, every f, and pi in (0,1): under Bern(pi),
    E[HT] = tau, with R the treated share of neighbours.
    Here tau holds R_i(z) fixed while w switches from 0 to 1, as in the paper's definition.
- alias: sec_2_1_classF
  label: "§2.1 class ℱ"
  grade: matched
  back_translation: |
    Definition. For a real C, the set of f(w, x), w in {0,1}, such that for each w there are functions
    g1, g2, g3 on the line with: on [0,1], f(w, .) has derivative g1, g1 has derivative g2, g2 has
    derivative g3 (within [0,1]), and |f(w, .)|, |g1|, |g2|, |g3| ≤ C.
- alias: sec_2_1_classF_order_two
  label: "§2.1 class ℱ"
  grade: side result
  back_translation: |
    If f is in that set, then for each w, f(w, .) with its derivative and second derivative within
    [0,1] satisfies ClassF(C): differentiable twice on [0,1], with orders 0 to 2 bounded by C.
- alias: def_2
  label: "Definition 2"
  grade: matched
  back_translation: |
    Definition. For A: R x R → R, the supremum over measurable S, T contained in [0,1] of
    |integral over S x T of A(u, v) d(u, v)|, with Lebesgue measure on the plane.
- alias: def_2_display
  label: "Definition 2"
  grade: matched
  back_translation: |
    For simple graphs A, B on n vertices and vertex sets S, T:
    |(1/n^2) sum_{i in S} sum_{j in T} (A_ij - B_ij)| is at most the cut norm of the difference of the
    two step functions on the n x n grid (half-open cells [i/n, (i+1)/n)).
- alias: def_2_step
  label: "Definition 2"
  grade: side result
  back_translation: |
    For every n x n real matrix M, the cut norm of its step function on the unit square equals
    max over sets S, T of indices of |sum_{i in S, j in T} M_ij| / n^2.
- alias: def_2_fractional
  label: "Definition 2"
  grade: side result
  back_translation: |
    For every matrix M on U x U and all weights s, t: U → [0,1],
    |sum_{i,j} s_i t_j M_ij| / n^2 ≤ cut(M).
- alias: def_3
  label: "Definition 3"
  grade: matched
  back_translation: |
    Definition. Graphs G_n on n vertices converge to A at scale rho_n if there are permutations phi_n of
    the n vertices such that the cut norm of rho_n^{-1} step(G_n^phi) - A tends to 0, where
    G_n^phi(i, j) = G_n(phi_n(i), phi_n(j)).
- alias: def_3_edge_density
  label: "Remark after Definition 3"
  grade: matched
  back_translation: |
    Let A be symmetric, non-negative and integrable on [0,1]^2, and let G_n converge to A at scale rho_n
    in the sense of def_3. Then (integral over [0,1]^2 of |step(G_n)|) / rho_n tends to the integral
    over [0,1]^2 of |A|.
- alias: lemma_2_diag
  label: "Lemma 2"
  grade: substitute
  back_translation: |
    Define G_n(i,j) = L((i+1)/n, (j+1)/n) for i, j in {0..n-1}. If L(u,u) = 1 for every real u,
    then G_n(i,i) = 1 for every i.
- alias: lemma_2_loop_bias
  label: "Lemma 2"
  grade: substitute
  back_translation: |
    Let U be nonempty, pi in (0,1). Let every unit be linked to every unit including itself, so
    R_i(z) = (sum_{all j} W_j) / n, and let f_i(w,x) = x. Then E[HT] = 1/n and
    tau(R, f) = 0.
    Here tau is the paper's average direct effect, which holds R_i(z) fixed while w switches from 0 to 1; with self-loops it is not the effect of toggling z_i inside R_i.
- alias: lemma_2_half_graph
  label: "§3.1.2 half graph"
  grade: weaker
  back_translation: |
    For all n and i, j in {0..n-1}: the matrix built from L(u,v) = 1{u != v and u + v > 1} at
    ((i+1)/n, (j+1)/n) equals the adjacency matrix of the half graph, where i ~ j iff i != j and
    (i+1) + (j+1) > n.
- alias: half_graph_fails_cond_3b
  label: "§3.1.2 half graph"
  grade: side result
  back_translation: |
    For the half graphs H_n there is no c > 0 such that, for all large n, every degree is at least
    c n (Condition 3(b) at rho_n = 1).
- alias: lemma_4_finite
  label: "Lemma 4"
  grade: side result
  back_translation: |
    For graphs A, B on U, any matrix L on U x U and rho > 0, with k = the number of unordered pairs
    {i != j} on which A and B differ:
    cut(rho^{-1} adj(B) - L) ≤ cut(rho^{-1} adj(A) - L) + 2k / (n^2 rho).
- alias: lemma_4
  label: "Lemma 4"
  grade: matched
  back_translation: |
    Let L be integrable on [0,1]^2, rho_n > 0, and A_n, B_n simple graphs on n vertices. If the cut norm
    of rho_n^{-1} step(A_n) - L tends to 0 and k_n / (n^2 rho_n) → 0, where k_n is the number of
    unordered pairs on which A_n and B_n differ, then the cut norm of rho_n^{-1} step(B_n) - L tends
    to 0. No symmetry or sign of L is assumed.
- alias: lemma_4_breaks_cond_3b
  label: "Lemma 4"
  grade: side result
  back_translation: |
    Let B_n be K_n with every edge at the first vertex deleted. Then the cut norm of step(B_n) - 1 tends
    to 0, and there is no c > 0 such that, for all large n, every degree of B_n is at least c n.
- alias: cond_3a_dense
  label: "Remark after Condition 3"
  grade: matched
  back_translation: |
    For every finite graph on n units: sum_i deg_i^4 ≤ 1 * n^5 * 1^4.
- alias: cond_2a_dense
  label: "Remark after Condition 3: Condition 2(a)"
  grade: matched
  back_translation: |
    If L is (almost everywhere strongly) measurable on [0,1]^2 with values in [0,1] there, then L is in
    L^4([0,1]^2). Symmetry is not assumed.
- alias: thm_1_ht
  label: "Theorem 1 (HT)"
  grade: weaker
  back_translation: |
    Let pi in (0,1). For each n let G_n be a graph on n units and f_n in ClassF(C), with C ≥ 0
    uniform in n. Let rho_n > 0 with n rho_n → infinity, C' ≥ 0 and c' > 0. Suppose that eventually
    sum_i deg_i^4 ≤ C' n^5 rho_n^4, and eventually every deg_i ≥ c' n rho_n. Suppose that for some
    V ≥ 0, pi(1-pi) (1/n) sum_i psi_i^2 → V, where psi uses d_j(w) = f_j'(w, pi). Let Z ~ N(0,V).
    Then, under Bern(pi) only (graphs and outcomes fixed), sqrt(n) (HT_n - tau_n) converges in
    distribution to Z.
    ClassF bounds derivatives up to order two. The limit V is not identified with the paper's V^HT.
- alias: thm_1_clt_step
  label: "Theorem 1 (HT)"
  grade: side result
  back_translation: |
    Let pi in (0,1), S_n any statistics of z in {0,1}^n and c_n any coefficient vectors. Suppose
    n E[(S_n - (1/n) sum_i c_ni (W_i - pi))^2] → 0, pi(1-pi) (1/n) sum_i c_ni^2 → V ≥ 0, and
    (1/n^2) sum_i c_ni^4 → 0. Then sqrt(n) S_n converges in distribution to N(0,V).
- alias: thm_1_remainder_rate
  label: "Theorem 1 (HT)"
  grade: side result
  back_translation: |
    Finite n ≥ 1. Let pi in (0,1), f in ClassF(C) with C ≥ 0, rho > 0, C' ≥ 0, c' > 0,
    sum deg_i^4 ≤ C' n^5 rho^4, and all deg_i ≥ c' n rho. Let rem = HT - tau - (1/n) sum psi_i (W_i - pi),
    W = 1/pi + 1/(1-pi), A = C W. Then
    n E[rem^2] ≤ 4 ((A^2 + 4W^2C^2)/c' + A^2 C'^{1/4}/c'^2 + 10 W^2 C^2 sqrt(C')/c'^3) / (n rho).
- alias: thm_1_lyapunov_rate
  label: "Theorem 1 (HT)"
  grade: side result
  back_translation: |
    Under the same setting (n ≥ 1, ClassF(C), rho > 0, c' > 0, the two degree bounds):
    (1/n^2) sum_i psi_i^4 ≤ (8 (C W)^4 + 128 C^4 C'/c'^4) / n.
- alias: thm_1_consistency
  label: "Theorem 1 (HT)"
  grade: side result
  back_translation: |
    Let pi in (0,1), G_n graphs on arbitrary finite sets U_n, outcome functions with |f_ni(w,pi)| ≤ C
    and |f_ni(w,x) - f_ni(w,pi)| ≤ L |x - pi| for x in [0,1]. Suppose every degree in G_n is at
    least delta_n with delta_n → infinity. Then for every eps > 0,
    Pr(|HT_n - tau_n| ≥ eps) → 0.
- alias: lemma_7_decomp
  label: "Lemma 7 (HT)"
  grade: side result
  back_translation: |
    Let pi in (0,1), G with every unit having a neighbour, any f and any numbers d_i(w). For every z:
    HT(z) = (1/n) sum_i (f_i(1,pi) - f_i(0,pi)) + (1/n) sum_i psi_i (W_i - pi)
            + (1/n) sum_i (W_i - pi) a_i (R_i - pi)
            + (1/n) sum_i omega(W_i) [f_i(W_i,R_i) - f_i(W_i,pi) - d_i(W_i)(R_i - pi)],
    with a_i = d_i(1)/pi + d_i(0)/(1-pi) and omega(w) = w/pi - (1-w)/(1-pi).
- alias: lemma_7_remainder
  label: "Lemma 7 (HT)"
  grade: weaker
  back_translation: |
    Let pi in (0,1), K ≥ 0, and suppose g_i(w,x) = f_i(w,x) - f_i(w,pi) - d_i(w)(x - pi) satisfies
    |g_i(w,x) - g_i(w,y)| ≤ K (|x-pi| + |y-pi|) |x-y| on [0,1]. Suppose all deg_i ≥ delta > 0 and
    |a_i| ≤ A. With rem = HT - tau - (1/n) sum psi_i (W_i - pi) and W = 1/pi + 1/(1-pi):
    E[rem^2] ≤ (4/n^2) sum_k [ (A^2 + 4W^2K^2)/delta + A^2 deg_k/delta^2
                                + 10 W^2 K^2 deg_k^2/delta^3 ].
- alias: lemma_7_taylor
  label: "Lemma 7 (HT)"
  grade: side result
  back_translation: |
    If each f_i(w,.) is in ClassF(C) with derivatives f', f'', and pi is in [0,1], then the
    remainders g_i with d_i(w) = f_i'(w,pi) satisfy the flip bound above with K = C.
- alias: sec_4_2_comparison
  label: "§4.2"
  grade: matched
  back_translation: |
    Let L be a kernel with Condition 2 (L in L^4, and integral of min(1, L(u, v)) dv ≥ c > 0 for u in
    [0,1]), ell(t) in the class F for t in [0,1] with t → ell(t, w, x) measurable, and pi in (0,1).
    Let R(u) = ell(u,1,pi)/pi + ell(u,0,pi)/(1-pi) and Q(u) = integral over v in [0,1] of
    L(u,v)(ell'(v,1,pi) - ell'(v,0,pi)) / (integral of L(s,v) ds), and let U be uniform on [0,1].
    With V_HT = pi(1-pi) E[(R+Q)^2] and V_HAJ = pi(1-pi)(Var(R+Q) + (E Q)^2) at U:
    V_HAJ ≤ V_HT if and only if (E Q)^2 ≤ (E[R+Q])^2.
- alias: sec_4_2_no_interference
  label: "§4.2"
  grade: matched
  back_translation: |
    With the setting and definitions of sec_4_2_comparison: if ell(t, w, x) = ell(t, w, 0) for all t, x
    in [0,1] and both w, then Q(u) = 0 for every u and V_HAJ ≤ V_HT.
- alias: sec_4_2_ht_can_win
  label: "§4.2"
  grade: matched
  back_translation: |
    L = 1 satisfies Condition 2 with c = 1, ell(t, w, x) = w(x - 1) is a measurable map into the class F
    with C = 1, and at pi = 1/2 these give V_HT = 0 and V_HAJ = 1/4.
- alias: sec_4_2_finite
  label: "§4.2"
  grade: side result
  back_translation: |
    Let L be a kernel with Condition 2 (L in L^4, and integral of min(1, L(u, v)) dv ≥ c > 0 for u in
    [0,1]), ell(t) in the class F for t in [0,1] with t → ell(t, w, x) measurable, and pi in (0,1).
    Let R(u) = ell(u,1,pi)/pi + ell(u,0,pi)/(1-pi) and Q(u) = integral over v in [0,1] of
    L(u,v)(ell'(v,1,pi) - ell'(v,0,pi)) / (integral of L(s,v) ds), and let U be uniform on [0,1].
    Then R(U) + Q(U) is square integrable.
- alias: lemma_10
  label: "Lemma 10"
  grade: matched
  back_translation: |
    Let G_n be simple graphs on n vertices and rho_n in (0,1] with: rho_n = 1 for all n, or rho_n → 0
    and n rho_n → infinity; liminf log(rho_n)/log(n) > -1 in the extended reals;
    sum_i deg_i^4 = O(n^5 rho_n^4); and, for some c > 0, every deg_i ≥ c n rho_n for large n. Then there
    are alpha > -1, c' > 0 and C' > 0 such that for all large n, with d_i = max(1, deg_i):
    rho_n ≥ n^alpha; d_i ≥ c' n rho_n for all i; sum d_i^4 ≤ C' n^5 rho_n^4;
    sum d_i^2 ≤ sqrt(C') n^3 rho_n^2; sum d_i ≤ C'^(1/4) n^2 rho_n.
- alias: lemma_10_a
  label: "Lemma 10"
  grade: side result
  back_translation: |
    For rho_n > 0 and real alpha: if eventually alpha < log(rho_n)/log(n), then eventually
    n^alpha ≤ rho_n.
- alias: lemma_10_d
  label: "Lemma 10"
  grade: side result
  back_translation: |
    For any reals d_i (i in a finite set of size n), C' ≥ 0 and real rho:
    if sum d_i^4 ≤ C' n^5 rho^4, then sum d_i^2 ≤ sqrt(C') n^3 rho^2.
- alias: lemma_10_e
  label: "Lemma 10"
  grade: side result
  back_translation: |
    Under the same hypothesis and rho ≥ 0: sum d_i ≤ sqrt(sqrt(C')) n^2 rho.
- alias: eq_useful
  label: "Eq. (useful)"
  grade: matched
  back_translation: |
    Let gamma_ij = number of k not in {i,j} adjacent to both i and j (diagonal i = j included).
    On a finite simple graph: sum_{i,j} gamma_ij = sum_k deg_k^2.
- alias: lemma_15_d3
  label: "Lemma 15"
  grade: substitute
  back_translation: |
    For any real pi, numbers c_j and assignment z:
    (1/n) sum_i ((1/n) sum_j c_j)(W_i - pi) = ((1/n) sum_j c_j) ((1/n) sum_i (W_i - pi)).
- alias: lemma_15_d3_bound
  label: "Lemma 15"
  grade: substitute
  back_translation: |
    For pi in (0,1) and any real vectors a, b:
    |(1/n) sum_j (a_j/pi + b_j/(1-pi))| ≤ ((1/n) sum |a_j|)/pi + ((1/n) sum |b_j|)/(1-pi).
- alias: lemma_16_ht
  label: "Lemma 16"
  grade: matched
  back_translation: |
    Let e: V → U be a bijection, G a graph on U, f outcome functions, pi in [0,1]. Relabel the graph
    (i ~ j iff e i ~ e j) and set f_v = f_{e v}. For every phi: R → R,
    E_V[phi(HT' - tau')] = E_U[phi(HT - tau)], each under Bern(pi).
    The graph, outcome functions and bijection are fixed; a random population independent of the assignment is not part of the statement.
- alias: lemma_16_hajek
  label: "Lemma 16"
  grade: regularity
  back_translation: |
    The same equality in law with the Hajek estimator in place of HT.
    Here too the graph, outcome functions and bijection are fixed, and an empty arm contributes 0.
```

## Proof sketches

```yaml
- label: "§2.1"
  sketch: |
    `htPW_eq` rewrites Causalean's `htEst` at a constant `π` into the displayed form, unit by unit
    over the two values of `Wᵢ`. `htPW_unbiased` (which the paper does not state) uses that on a
    simple graph the share `Rᵢ` ignores `Wᵢ` (`share_ownFree`). Causalean's `htEst_unbiased`,
    through `E_htPW`, gives the average of the own-treatment contrasts, and `adePW_eq_ade`
    identifies that average with `τ̄`.
- label: "§2.1 class ℱ"
  sketch: |
    A definition, `outcomeClass`: three successive derivatives on `[0, 1]`, all bounded by `C`. Derivatives
    within `[0, 1]` are unique, so a member satisfies the order-two class `ClassF` with its own first and
    second derivatives (`classF_of_mem_outcomeClass`). That is all the proofs of Lemma 7 and Theorem 1
    use.
- label: "Definition 2"
  sketch: |
    `kernelCutNorm` is the supremum over measurable `S, T ⊆ [0, 1]` of `|∫_{S × T} A|`. For a step
    function, `integral_stepFn` writes the integral over `S × T` as `∑ᵢⱼ sᵢ tⱼ Mᵢⱼ / n²`, where `sᵢ` and
    `tⱼ` are the shares of the cells that `S` and `T` cover. A linear form with weights in `[0, 1]` is
    largest in absolute value on the positive or the negative coefficients (`exists_abs_sum_mul_le`), so
    `abs_bilinear_le_cutNorm` bounds this by the maximum over sets of units. Unions of cells attain it
    (`kernelCutNorm_stepFn`), and the display after the definition follows from `le_cutNorm`.
- label: "Definition 3"
  sketch: |
    A definition: `GraphTendsto` asks for permutations `φₙ` along which the cut norm of
    `ρₙ⁻¹ Gₙ^φ − A` tends to 0. `isolateFirst_graphTendsto` gives a sequence that satisfies it.
- label: "Remark after Definition 3"
  sketch: |
    Take `S = T = [0, 1]` in the cut norm, so `|∫ ρₙ⁻¹ Gₙ^φ − ∫ A|` is at most the cut norm of the
    difference, which tends to 0. The integral of a step function is the average of its cells
    (`integral_unitSq_stepFn`), and relabeling does not change that average (`sum_adj_relabel`). Both
    functions are non-negative on the square, so the integrals are `L¹` norms.
- label: "Lemma 2"
  sketch: |
    Neither convergence claim is proved. `graphonMatrix_diag` reads off that the construction
    copies `L(u, u) = 1` onto the diagonal. `loop_ht_bias` takes the all-ones matrix with
    `fᵢ(w, x) = x`: each own-treatment contrast of `Yᵢ` is `1/n`, so `E[τ̂_HT] = 1/n` by `E_htPW`,
    while the paper's displayed estimand, which holds `Rᵢ` fixed, is `0`.
- label: "§3.1.2 half graph"
  sketch: |
    `graphonMatrix_half` checks cell by cell that sampling `1{u ≠ v} 1{u + v > 1}` at `i/n`
    gives `1{i ≠ j} 1{i + j > n}`. `halfGraph_first` shows that unit 1 has the single neighbor
    `n`, so no `c > 0` gives `minᵢ dᵢ ≥ c n` for large `n` (`not_minDeg_halfGraph`). The `L¹` limit is
    not proved.
- label: "Lemma 4"
  sketch: |
    Split `ρₙ⁻¹Bₙ − L = (ρₙ⁻¹Aₙ − L) + ρₙ⁻¹(Bₙ − Aₙ)` and use the triangle inequality for the cut norm
    of integrable functions (`kernelCutNorm_add_le`). The second term is a step function, so its cut norm
    is the finite one (`kernelCutNorm_stepFn`), which is at most its `L¹` norm, `2k/(n²ρₙ)` when the
    graphs differ on `k` pairs (`l1_adj_sub`, `perturb_finite`). `isolateFirst_breaks_minDeg` applies the
    lemma to `Kₙ` with the edges at one vertex deleted: the limit is still `1`, but the vertex has degree
    `0`, so Condition 3(b) fails.
- label: "Remark after Condition 3"
  sketch: |
    Every degree is at most `n`, so `∑ᵢ degᵢ⁴ ≤ n · n⁴ = n⁵`.
- label: "Remark after Condition 3: Condition 2(a)"
  sketch: |
    A graphon is measurable and bounded by 1 on the unit square, which has finite measure, so it is in
    `L⁴` (`MemLp.of_bound`).
- label: "Theorem 1 (HT)"
  sketch: |
    Lean does not use the paper's coupling with a random graph. It writes `τ̂_HT − τ̄` as
    `(1/n) ∑ ψᵢ (Wᵢ − π)` plus a remainder, shows `n E[rem²] = O(1/(nρₙ))`
    (`n_E_remHT_sq_le`) and `(1/n²) ∑ ψᵢ⁴ = O(1/n)` (`sum_psi_four_le`), and applies PaperLib's
    Lyapunov CLT to `ψᵢ (Wᵢ − π)/√n` followed by a Slutsky lemma
    (`tendstoInDistribution_of_linear`). The convergence of `π(1 − π)(1/n) ∑ ψᵢ²`, which the
    paper derives from the graph limit, is assumed, and the limit is not identified with
    `V^HT`. `ht_consistent` is a separate Chebyshev argument under a growing minimum degree.
- label: "Lemma 7 (HT)"
  sketch: |
    `htPW_decomp` expands each `fᵢ(w, Rᵢ)` to first order at `π` and swaps the sum over
    neighbors, leaving a constant, the linear term, a cross term, and a Taylor remainder term.
    `E_remHT_sq_le` notes that the remainder has mean zero and bounds its variance by
    Efron–Stein (`lw_var_le_sum_flip`): flipping `Wₖ` changes only unit `k`'s term and its
    neighbors' terms (`flip_le`). The paper instead cites Li and Wager's Lemma 2, which expands
    to third order. The Taylor bound comes from
    the class `ℱ` through the mean value inequality for `h'` (`ClassF.taylor_flip`). Only the
    deterministic population is covered.
- label: "§4.2"
  sketch: |
    From `E[X²] = Var X + (E X)²`, `V^HT − V^HAJ = π(1 − π)((E[R + Q])² − (E Q)²)` for square
    integrable `R + Q` on any probability space (`vHT_sub_vHaj`), and the comparison follows from the
    sign. `memLp_influence` supplies the square integrability. `ℛᵢ` is bounded. Condition 2(b) and symmetry
    bound the denominator of `𝒬ᵢ` below by `c`, so `|𝒬ᵢ| ≤ (2C/c) ∫ L(Uᵢ, v) dv`, and Jensen's inequality
    with `L ∈ L²` bounds its second moment. Without interference `ℓ′ = 0`, so `𝒬ᵢ = 0`. HT wins for
    `L ≡ 1`, `ℓ = w(x − 1)`, `π = 1/2`, which give `ℛᵢ = −1`, `𝒬ᵢ = 1` and `V^HT = 0 < 1/4 = V^HAJ`.
- label: "Lemma 10"
  sketch: |
    Pick a real `α` strictly between `−1` and the `liminf` in Condition 1(b). Then `log ρₙ / log n > α`
    eventually, and exponentiating gives (a) (`interpret_a`). Condition 1(a) gives `n ρₙ → ∞`, so by
    Condition 3(b) every degree is eventually at least 1 and `max 1 degᵢ = degᵢ`; (b) and (c) are then
    Condition 3. Cauchy–Schwarz gives (d) from (c), `(∑ dᵢ²)² ≤ n ∑ dᵢ⁴`, and once more gives (e),
    `(∑ dᵢ)² ≤ n ∑ dᵢ²` (`sum_degC_le_of_sum_pow_four_le`).
- label: "Eq. (useful)"
  sketch: |
    On a simple graph `γᵢⱼ` counts the `k` adjacent to both `i` and `j`, so summing over `i` and
    `j` first counts `degₖ²` for each `k`. This gives equality (`sum_gamma_eq`) where the paper
    prints an inequality, and `sum_gamma_le` then replaces `degₖ` by `max(1, degₖ)`.
- label: "Lemma 15"
  sketch: |
    Only two steps of the proof are formalized. The factor that does not depend on `i` comes out
    of the sum in `D₃` (`d3_eq`), and the triangle inequality bounds that factor by the two `L¹`
    norms (`d3_bound`). The `o_p(n^{-1/2})` conclusion is not proved.
- label: "Lemma 16"
  sketch: |
    Relabeling the graph, the outcome functions, and the assignment by the same bijection
    permutes the summands, so both estimators and `τ̄` are unchanged (`htPW_relabel`,
    `hajekPW_relabel`, `adePW_relabel`). Bernoulli assignment is exchangeable
    (`bern_E_comp_equiv`), so the centered estimator has the same expectation under every test
    function. Lean takes the population and relabeling as fixed; the random case follows by
    conditioning on them.
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.ParkWager.Paper` succeeds.
- `scripts/axcheck.sh ParkWager`: every alias and witness uses only `propext`, `Classical.choice` and
  `Quot.sound`; none is flagged vacuous; every sequence label has a witness.
- `uv run -q --with pytest --with pytest-xdist --with scipy --with numpy --with mpmath pytest
  tests/test_exact_park_wager.py -q -n 2`: 48 passed.
- An independent re-derivation (2026-12-22, from the v2 LaTeX) reproduced the load-bearing steps and
  found no new error in the paper. It checked Proposition 5 and Lemma 7 against Li and Wager's source.
  The citations to Borgs and coauthors in Lemmas 1 and 3 were not checked against those sources.
