# Proof check: Park & Wager, "Treatment effect estimation under convergent network interference" (arXiv:2603.25032)

Lean: `ExperimentLib/Papers/ParkWager/` (namespace `ExperimentLib.ParkWager`), with the general
anonymous-interference setting, the linearization and the HT central limit theorem in
`ExperimentLib/Statistics/DesignBased/AnonymousInterference/` (namespace
`ExperimentLib.Statistics.DesignBased.AnonymousInterference`), which Li & Wager's formalization
also uses (moved out of the paper folder in JRN-755; the old names remain as deprecated aliases in
`Papers/ParkWager/Deprecated.lean`). It has no `sorry`. `#print axioms` on every `Paper.lean` alias and the witness shows only `propext`,
`Classical.choice` and `Quot.sound`. The `ExperimentLib.Papers.ParkWager.+` glob in
`lakefile.toml` builds it. `Paper.lean` indexes the results by the paper's numbering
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

- Lemma 2's construction makes self-loops when `L(u, u) = 1`, and self-loops bias HT by `1/n`.
- Lemma 4 keeps cut-norm convergence but can break Condition 3(b).
- The half graph, and all three simulation settings, violate Condition 3(b). The paper says so.
- The Hájek estimator is undefined when every unit lands in one arm.
- `ℱ` asks for third derivatives that are never used.
- The simulation's HT variance is printed as 0.199, but `2395/12000 = 0.19958` rounds to 0.200.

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
- **Class `ℱ`.** `ClassF C h h' h''`: `h` and `h'` have derivatives `h'` and `h''` within
  `[0, 1]`, and `|h|, |h'|, |h''| ≤ C` there. The paper's order-3 bound is dropped (finding 5).
- **Asymptotics.** Units are `Fin n`. Convergence in distribution is Mathlib's
  `TendstoInDistribution`, under `(bern (Fin n) π).toMeasure` for each `n`, to `Z` with
  `HasLaw Z (gaussianReal 0 V)`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §2.1 | HT display; HT unbiased for the ADE | As stated (on a simple graph) | `htPW_eq`, `htPW_unbiased`, `adePW_eq_ade` |
| Def 1 | convergence of `(aₙ, bₙ)` under SUTVA | Not formalized | — |
| Def 2 | cut norm | As stated, for step functions on the `n × n` grid | `cutNorm`, `le_cutNorm`, `abs_bilinear_le_cutNorm` |
| Def 3 | graph convergence at scale `ρₙ` | Used as a hypothesis | `perturb_tendsto` (hypothesis `hA`) |
| Remark after Def 3 | `‖Aₙ‖₁/ρₙ → ‖L‖₁` | Partial: for step kernels `Lₙ` | `edgeDensity_tendsto` |
| Def 4 | convergence of `(Gₙ, vₙ)` | Not formalized | — |
| Lemma 1 (`random_order`) | `(Lₙ, ℓₙ)` converges a.s. | Not formalized | — |
| Remark after Lemma 1 | Erdős–Rényi special case | Not formalized | — |
| Lemma 2 (`det_point`) | `Gₙ(i, j) = L(i/n, j/n)` converges in `L¹` | Partial: the construction only; it can make self-loops (finding 2) | `graphonMatrix`, `graphonMatrix_diag`, `loop_ht_bias` |
| §3.1.2 | half graph is Lemma 2's construction and converges in `L¹` | Construction as stated; the `L¹` limit not formalized; it fails Condition 3(b) | `graphonMatrix_half`, `halfGraph_first`, `halfGraph_last` |
| Lemma 3 (`thinning`) | random thinning converges a.s. | Not formalized | — |
| Lemma 4 (`perturb`) | `o(n²ρₙ)` edits keep convergence | As stated, with a finite form | `perturb_finite`, `perturb_tendsto`; can break 3(b): `gap_witness`, `gap_sequence` |
| Remark after Cond 3 | dense case: Condition 3(a) automatic | As stated | `sum_deg_pow_four_le` |
| Remark after Cond 3 | dense case: Condition 2(a) automatic | Not formalized (graphon side) | — |
| Thm 1 (`Main`), HT | `√n(τ̂_HT − τ̄) ⇒ N(0, V^HT)` | Conditional: proved with `π(1−π)(1/n)∑ψᵢ² → V` as a hypothesis, under Conditions 1(a) and 3 only; `V = V^HT` not formalized | `tendstoInDistribution_htPW_of_var`; steps `tendstoInDistribution_of_linear`, `n_E_remHT_sq_le`, `sum_psi_four_le`; witness `Witness.tendstoInDistribution_htPW_complete` |
| Thm 1, Hájek | `√n(τ̂_Haj − τ̄) ⇒ N(0, V^Haj)` | Not formalized (finding 4 on the empty arm) | `permutation_law_hajek`, `d3_eq`, `d3_bound` (pieces only) |
| Thm 1, first moment | `τ̂_HT − τ̄ → 0` | As stated (consequence), under growing minimum degree | `ht_consistent`, `var_htPW_le_minDeg` |
| Prop 5 (`wager_main`) | Li & Wager's Theorem 4 | Cited, not formalized | — |
| Lemma 6 (`coupling_lemma`) | the two populations agree to `o_p(n^{-1/2})` | Not formalized | — |
| Lemma 7 (`move`), HT | `τ̂ − τ̄ = (1/n)∑ψᵢ(Wᵢ − π) + o_p(n^{-1/2})` | As stated, and stronger: for a deterministic population, under Conditions 1(a) and 3 only (not 1(b) or 2), with the quantitative bound `n E[rem²] = O(1/(nρₙ))`, which implies the paper's `o_p(n^{-1/2})` by Markov's inequality | `htPW_decomp`, `E_remHT_sq_le`, `n_E_remHT_sq_le` |
| Cor 8 (`clarify`) | conditional CLT for a.e. `(Lₙ, ℓₙ)` | Not formalized | — |
| §4.2 | `V^HT ≥ V^Haj` iff `(E[R+Q])² ≥ (E Q)²`; `Q = 0` favours Hájek; HT can win | As stated | `vHT_sub_vHaj`, `vHaj_le_vHT_iff`, `vHaj_le_vHT_of_Q_zero`, `vHT_lt_vHaj_witness` |
| §5 | limiting variances `/n` are 0.199 (HT), 0.021 (Hájek) | HT is `2395/12000 ≈ 0.19958`, which rounds to 0.200 (nit); Hájek `64/3000 ≈ 0.0213` as stated | Python: `test_simulation_variances` |
| Lemma 9 | SUTVA convergence gives `Fₙ ⇒ F` | Not formalized | — |
| Lemma 10 (`interpret`) (a) | `ρₙ ≥ n^α` eventually | As stated, from `log ρₙ/log n > α` eventually | `interpret_a` |
| Lemma 10 (b), (c) | restate Condition 3 | Definitions | hypotheses `h3b`, `h3a` of `tendstoInDistribution_htPW_of_var` |
| Lemma 10 (d), (e) | Cauchy–Schwarz chain | As stated | `sum_sq_le_of_sum_pow_four_le`, `sum_le_of_sum_pow_four_le`, `sum_degC_le_of_sum_pow_four_le` (formerly `interpret_d`, `interpret_e`, `interpret_de`) |
| Lemma 11 (`rare`), 12 (`exp`), 13 (`concentration_deg`) | degree facts for `Lₙ` | Not formalized (random-graph side); Lemma 12's `E[deg]^k` should read `E[deg^k]` (nit) | — |
| Eq. (`useful`) | `∑ᵢⱼ γᵢⱼ = ∑ₖ degₖ²` | As stated | `sum_gamma_eq`, `sum_gamma_le` |
| Lemma 14 (`move_Haj`) | Hájek linearization | Not formalized | — |
| Lemma 15 (`coupling_lemma_Haj`) | Hájek coupling | Partial: the `D₃` factorization and bound | `d3_eq`, `d3_bound` |
| Lemma 16 (`permutation`) | relabeling leaves the laws unchanged | As stated | `htPW_relabel`, `hajekPW_relabel`, `adePW_relabel`, `permutation_law_ht`, `permutation_law_hajek` |

Witness: `Witness.lean` instantiates `tendstoInDistribution_htPW_of_var` on the complete graph `Kₙ`, `π = 1/2`,
`fᵢ(1, x) = x`, `fᵢ(0, x) = 0` (in `ℱ` with `C = 1`), `ρₙ = 1`, `C′ = 1`, `c′ = 1/2`. For
`n ≥ 2`, `ψᵢ = 1 + (n − 1)/(n − 1) = 2`, so the variance hypothesis holds with `V = 1`, and
`√n(τ̂_HT − τ̄) ⇒ N(0, 1)` (`tendstoInDistribution_htPW_complete`). This matches the paper's `V^HT` for `L ≡ 1`:
`R = 1`, `Q = 1`, `π(1 − π)(R + Q)² = 1`.

## Findings

1. **Theorem 1 has a direct design-based proof; the graphon part only identifies the variance
   (remark, with a corrected statement).** Set `ψᵢ = fᵢ(1, π)/π + fᵢ(0, π)/(1 − π) +
   ∑_{j ∼ i} (fⱼ′(1, π) − fⱼ′(0, π))/dⱼ`, the paper's Lemma 7 coefficient. Lean proves the
   following for every deterministic population.
   - **Remainder.** By Efron–Stein over single flips, with the Taylor bounds from `ℱ`:
     `n E[(τ̂_HT − τ̄ − (1/n)∑ψᵢ(Wᵢ − π))²] ≤ 4[(A² + 4W²C²)/δ + A² ∑ₖ dₖ/(nδ²) +
     10 W²C² ∑ₖ dₖ²/(nδ³)]`, where `W = 1/π + 1/(1 − π)`, `A = CW` and `δ` is the minimum
     degree (`E_remHT_sq_le`). Under Condition 3, with Lemma 10(d), (e), this is
     `≤ 4M₁/(nρₙ)` (`n_E_remHT_sq_le`). It vanishes under Condition 1(a).
   - **Lyapunov.** `|ψᵢ| ≤ CW + 2C dᵢ/δ`, so `(1/n²)∑ψᵢ⁴ ≤ M₂/n` under Condition 3
     (`sum_psi_four_le`).
   - **CLT.** PaperLib's Lyapunov CLT for the triangular array `ψᵢ(Wᵢ − π)/√n` and its Slutsky
     lemma for varying measures give `√n(τ̂ − τ̄) ⇒ N(0, V)` whenever
     `π(1 − π)(1/n)∑ψᵢ² → V` (`tendstoInDistribution_of_linear`, `tendstoInDistribution_htPW_of_var`).

   Neither Condition 1(b) nor Condition 2 is used by the direct route. The paper uses them for
   the coupling (Lemmas 6 and 11–13) and for identifying `V`: Condition 2(b) bounds the
   denominator `∫ L(u, Uⱼ) du` in `𝒬ᵢ` below, and Condition 2(a) is the moment condition that
   makes `E[(ℛᵢ + 𝒬ᵢ)²]` finite. This is a stronger statement than the
   HT half of Theorem 1 in one direction: under Conditions 1(a) and 3, every subsequence along
   which `(1/n)∑ψᵢ²` converges has a Gaussian limit, with no convergence assumption on
   `(Gₙ, vₙ)`. It is weaker in the other, since it does not say what the limit is. The paper's
   contribution beyond this is the identification `V = V^HT_{L,ℓ,π}`.
2. **Lemma 2's construction can create self-loops (nit).** `Gₙ(i, j) = L(i/n, j/n)` puts
   `L(i/n, i/n)` on the diagonal (`graphonMatrix_diag`). Anonymous interference with a self-loop
   lets `Rᵢ` depend on `Wᵢ`, and then `τ̄` is no longer the estimand of HT. With `L ≡ 1` and
   `fᵢ(w, x) = x`, `τ̄ = 0` but `E[τ̂_HT] = 1/n` (`loop_ht_bias`). After scaling by `√n` this
   bias is `1/√n → 0`, so in this example the CLT survives. Theorem 1 assumes a simple graph, so
   it does not cover this case. The estimand is still not the one HT targets,
   and the construction should zero the diagonal, as the half-graph example does with
   `1{u ≠ v}`.
3. **Condition 3(b) is fragile, and the examples violate it (remark).** The paper lists 3(b)
   separately and never claims that cut-norm convergence implies it; this records how far apart
   the two are.
   - Lemma 4 allows `o(n²ρₙ)` arbitrary edits. Deleting the `n − 1` edges at one vertex of `Kₙ`
     keeps `‖Bₙ − 1‖_□ → 0` but leaves an isolated vertex, so `min deg = 0` (`gap_witness`,
     `gap_sequence`). Convergence in the paper's sense therefore does not carry Condition 3(b),
     which Theorem 1 needs separately.
   - The half graph has a vertex of degree 1 (`halfGraph_first`). The paper's §5 says all three
     settings violate Conditions 2(b) and 3(b).
4. **The Hájek estimator is undefined when one arm is empty (nit).** `∑Wᵢ ∈ {0, n}` has
   probability `πⁿ + (1 − π)ⁿ`, which is exponentially small, so the CLT is unaffected under any
   convention. The Lean `hajekPW` uses `0` for an empty arm.
5. **`ℱ` asks for more smoothness than is used (remark).** The class bounds `|f^{(k)}|` for
   `k ≤ 3`. The Lean proof uses `k ≤ 2` (`ClassF`, `taylorFlip_of_classF`), and so does the
   paper's own linearization (second-order Taylor). The third derivative is never used.
6. **Simulation variance rounding (nit).** With `R = 16U + 15`, `Q = −4 log(1 − U)` and
   `π = 1/2`, `E[(R + Q)²] = 2395/3` and `V^HT = 2395/12 ≈ 199.58`. Divided by `n = 1000` this
   is `0.19958`, printed as 0.199; it rounds to 0.200. `V^Haj = 64/3 ≈ 21.33` gives the printed
   0.021 (`test_simulation_variances`).
7. **Lemma 12's display (nit).** The proof writes `E[deg_{Lₙ}(i)]^k ≤ V_k(nρₙ)^k` and then uses
   it as a bound on `E[deg^k]`. The intended statement is `E[deg^k]`.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`.

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Thm 1 (HT) | conditional | remark | A direct design-based route proves the CLT under Conditions 1(a) and 3 with the variance limit as a hypothesis; the identification of `V` is not formalized (finding 1). |
| Lemma 7 (HT) | asStated | remark | Proved with fewer conditions and an explicit rate (finding 1). |
| Lemma 2 | partialProof | nit | The construction makes self-loops when `L(u, u) = 1`; the CLT is unaffected in the example (finding 2). |
| Lemma 4 | asStated | remark | Cut-norm convergence survives the perturbation, Condition 3(b) need not (finding 3). |
| §3.1.2 half graph | partialProof | remark | Fails Condition 3(b), as the paper says (finding 3). |
| Thm 1 (Hájek) | notFormalized | nit | Undefined when one arm is empty (finding 4). |
| §2.1 class `ℱ` | asStated | remark | Third derivatives are never used (finding 5). |
| §5 simulations | notFormalized | nit | HT's `0.19958` is printed as 0.199 (finding 6; Python). |
| Lemma 12 | notFormalized | nit | `E[deg]^k` for `E[deg^k]` (finding 7). |

## Hypotheses added

- **Variance convergence** (Theorem 1): `π(1 − π)(1/n)∑ᵢ ψᵢ(Gₙ, vₙ)² → V`. This replaces the
  convergence `(Gₙ, vₙ) →^{ρₙ} (L, ℓ)` and Condition 2. The paper derives it from them through
  Lemma 6 and Proposition 5 (finding 1).
- **`ρₙ > 0`** for every `n`. The paper takes `ρₙ ∈ (0, 1]`. The upper bound is not needed.
- **Conditions 3(a), 3(b) with explicit constants, eventually.** The paper's `O(·)` and `Ω(·)`
  are written as `∑dᵢ⁴ ≤ C′n⁵ρₙ⁴` and `minᵢ dᵢ ≥ c′nρₙ` for large `n`.
- **Lemma 10(a).** It is stated from `log ρₙ/log n > α` eventually. Condition 1(b) gives such an
  `α > −1` by the definition of `liminf`; that step is not formalized.

## Not formalized

- **The identification `V = V^HT_{L,ℓ,π}` in Theorem 1.** It needs graphons on `[0, 1]²`, cut
  distance with measure-preserving relabelings, Li & Wager's Theorem 4 (Proposition 5), the
  coupling of Lemma 6 and the a.s. results for `G(n, L, ρₙ)` (Lemmas 1, 3, 11–13). None of this
  exists in Mathlib or PaperLib. The witness and the §4.2 comparison check the variance formula
  in finite cases.
- **Theorem 1 for Hájek.** It is a ratio estimator, so it needs a delta-method linearization
  (Lemma 14) with the empty-arm event. Only the relabeling law and the `D₃` bound are formalized.
- **Definitions 1 and 4 and Lemma 9** (SUTVA convergence). These are measure-theoretic
  statements about `L¹` convergence of step functions and weak convergence of `Fₙ`.
- **Lemmas 1, 3 and Corollary 8** (random graphs, a.s. convergence), the Erdős–Rényi remark, and
  the `L¹` convergence in Lemma 2 and the half-graph example (Riemann integrability).
- **Condition 2 and its dense-case remark**, which are statements about the kernel `L`.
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
- `CutNorm.lean`: Definition 2, Lemma 4.
- `Gaps.lean`: the 3(b) gap and the half graph.
- `LimitVariance.lean`: §4.2.
- `Consistency.lean`: the first-moment form of Theorem 1 (HT consistency).
- `Remarks.lean`: edge densities, dense Condition 3(a), Lemma 10(a).
- `Witness.lean`: `Kₙ` witness for Theorem 1.
- `Paper.lean`: aliases by paper numbering.
- `Deprecated.lean`: the old `ExperimentLib.ParkWager` names of the moved declarations.

## Re-check of the triage

`formalization-triage-2026-12.md` judged Theorem 1 out of reach ("only small pieces"). That held
for the paper's transfer proof, which needs the graphon machinery. It does not hold for a
design-based core. PaperLib's Lyapunov CLT (`tendstoInDistribution_sum_of_lyapunov`) and Slutsky
for varying measures (`tendstoInDistribution_of_tendsto_measure_dist_ge`), Causalean's
`FiniteDesign.toMeasure` bridge and product-measure independence, and the Efron–Stein bound
`lw_var_le_sum_flip` from `LiWager/Tools.lean` together prove Theorem 1 up to the identification of the
variance. The Rinott dependency-graph bound and `GrowingDegreeCLT` were not needed: after
linearization the summands are independent.

## Verification

- `lake build` (full) succeeds; logs `~/data/experiment-lib/pw-*.log`.
- `#print axioms`: script and log in `~/data/experiment-lib/` (`pw-axioms.lean`,
  `pw-axioms.log`); every alias and the witness show only `propext`, `Classical.choice` and
  `Quot.sound`.
- `uv run --no-project --with pytest python -m pytest -q tests/test_exact_park_wager.py`: 35
  passed.
