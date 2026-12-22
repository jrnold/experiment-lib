# Kojevnikov, Marmer & Song (2021): proof check

Kojevnikov, Marmer & Song, "Limit theorems for network dependent random variables",
arXiv:1903.01059v6 (2021-02-26, the latest version), J. Econometrics 222(2), 882–908. Linear
JRN-602 (Lean M42). Source and PDF: `~/data/experiment-lib/papers/1903.01059/`.
Lean: `ExperimentLib/Papers/KojevnikovMarmerSong/` (namespace `ExperimentLib.KMS`).

Read from: LaTeX source. This is a backfill: on 2026-12-21 it read the LaTeX in
`~/data/experiment-lib/papers/1903.01059/src/` to write the paper outline, after the Lean was
written. How the original check read the paper is unrecorded.

## Summary

The law of large numbers (Theorem 3.1), Proposition 3.1, and a central limit theorem (Theorem 3.2
with one added rate condition) are proved for ψ-dependent triangular arrays on growing networks, in
the unconditional, scalar case, with every pair of nodes at a finite distance. Every verdict is
therefore partial or not formalized; none is `asStated`. What is wrong or incomplete in the paper,
most severe first:

1. **Theorem 3.2, the proof does not cover `4 < p < 6` (moderate).** The proof needs
   `n² θ_{n,mₙ}^{1−2/p} / σₙ² → 0`. Lemma A.3 contains this term, and the step from Lemma A.3 to
   Theorem 3.2 does not justify dropping it. For `p ≥ 6` it follows from Assumption 3.4. For
   `4 < p < 6` the rates in Assumption 3.4 do not supply it. No counterexample to the theorem is
   known. Condition ND says nothing about `σₙ`; Condition ND together with `σₙ ≥ c√n`, which the
   paper assumes separately in the text after Assumption 3.4, gives the missing condition for every
   `p > 4`. Checked by hand, with exponents checked in the Python test; `clt` takes the condition as
   a hypothesis.
2. **Theorem 3.1 and Proposition 3.1, disconnected networks (minor).** The paper sets
   `dₙ(i, j) = ∞` for disconnected nodes, and its sums over `s ≥ 1` then omit those pairs. On the
   empty graph with all `Yᵢ` equal to one Rademacher variable, the assumptions hold and both
   conclusions fail. Checked by hand and in the Python test, not in Lean.
3. **Lemma A.2, a missing factor 2 in the triple count (nit)**, absorbed by the constant. The need
   for the factor is checked in the Python test; the bound with the factor is proved in Lean.
4. **Slips in the proofs of Theorem 3.1, Lemma A.2, and Lemma A.3 (nit).** Checked by hand.

Corollary A.1 is true but says nothing under Assumption 2.1(a), because its constant is infinite
there (remark, finding 5). The Berry–Esseen lemma is proved with a weaker rate (every term under a
square root), which is enough for the CLT.

The Lean statements are in the form the downstream papers need: triangular arrays with a separate
probability space and node set for each `n`, a distance `dₙ` on the nodes, coefficients
`θ_{n,s}`, the moment condition `sup E|Y|^p ≤ M`, and the shell-growth quantities
`δ^∂_n(s; k)`, `Δ_n(s, m; k)` and `c_n(s, m; k)` of eqs. (3.1)–(3.3).

## Paper outline

```yaml
estimand: 'the limits of n^{-1} sum_{i in N_n} (Y_{n,i} - E[Y_{n,i} | C_n]) and of the law of S_n/sigma_n given C_n, and V_n = Var(S_n/sqrt(n) | C_n)'
settings:
  conditional-array:
    random: 'the array {Y_{n,i}}, and through C_n also the dependence coefficients theta_n and possibly the network'
    fixed: 'n, the node set N_n = {1,...,n}, and the nonrandom functions psi_{a,b}; conditionally on C_n, the network and theta_n'
    law: 'any law under which {Y_{n,i}} is conditionally psi-dependent given C_n; limits are almost sure in the conditional quantities as n tends to infinity'
    results: ["Definition 2.2", "Assumption 2.1", "Lemma 2.1", "Proposition 2.2", "Proposition 2.3", "Proposition 2.4", "Proposition 2.5", "Corollary 2.1", "Condition ND", "Assumption 3.1", "Assumption 3.2", "Theorem 3.1", "Proposition 3.1", "Assumption 3.3", "Assumption 3.4", "Theorem 3.2", "Definition A.1", "Lemma A.1", "Assumption A.1", "Theorem A.1", "Corollary A.1", "Theorem A.2", "Corollary A.2", "Lemma A.2", "Lemma A.3"]
  embedding:
    random: 'nothing'
    fixed: 'the network G_n and the metric space X'
    law: 'deterministic graph theory'
    results: ["Definition 2.1", "Proposition 2.1"]
  network-formation:
    random: 'the adjacency matrix, through phi_{n,ij} and epsilon_{ij}'
    fixed: 'n and the maps generating phi_{n,ij}'
    law: 'A_{n,ij} = 1{phi_{n,ij} >= epsilon_{ij}}, with epsilon_{ij} i.i.d. and independent of phi_n'
    results: ["Condition NF", "Lemma 3.1", "Lemma B.1", "Lemma B.2"]
  hac:
    random: 'the array {Y_{n,i}}, conditionally on C_n'
    fixed: 'the network (true and, in the partial case, observed), the kernel and the bandwidth (C_n-measurable or deterministic)'
    law: 'conditional psi-dependence with E[Y_{n,i} | C_n] zero or common to all i'
    results: ["Assumption 4.1", "Proposition 4.1", "Proposition 4.2", "Assumption 4.2", "Proposition 4.3"]
results:
  - label: "Network notation"
    kind: "definition"
    source: "own"
    statement: |
      Let $N_n=\{1,2,\ldots,n\}$ be the set of cross-sectional unit indices.
      Suppose that we observe an \textit{undirected} network $G_n$ on $N_n$, where $G_n=(N_n,E_n)$, and $E_n\subseteq \{\{i,j\}: i,j \in N_n, i \ne j\}$ denotes the set of links. For $i,j\in N_n $, we define $d_n(i,j)$ to be the distance between $i$ and $j$ in $G_n$, i.e., the length of the shortest path between nodes $i$ and $j$ given $G_n$. The distance $d_n$ defines a metric on the set $N_n$. We refer to \textit{network dependence} as a stochastic dependence pattern of random variables governed by the distance $d_n$ in $G_n$.

      Let $N_n(i;s)$ denote the set of the nodes that are within the distance $s$ from node $i$, and let $N_n^\partial(i;s)$ denote the set of the nodes that are exactly at the distance $s$ from
      node $i$. That is,
      \begin{align}
      \label{eq:nodes_sets}
      N_n(i;s)=\left\{ j\in N_n:d_n(i,j) \le s\right\} \qtextq{and} N_n^\partial (i;s)=\left\{ j\in N_n:d_n(i,j)=s\right\}.
      \end{align}
    inherits: []
    depends_on: []
    readings: []
  - label: "Dependence notation"
    kind: "definition"
    source: "own"
    statement: |
      We define $\N = \{1,2,3,\ldots\}$, and for any $v,a \in \N$, we endow $\R^{v \times a}$ with the distance
      \begin{equation}
      \label{eq:distance}
        \mathss{d}_a(\vec{x},\vec{y})\eqdef\sum_{l=1}^a\norm{x_l-y_l},
      \end{equation}
      where $\vec{x}=(x_1,\ldots,x_a)$ and $\vec{y}=(y_1,\ldots,y_a)$ are points in $\R^{v\times a}$, and $\| \cdot \|$ denotes the Euclidean norm, i.e., $\|w\| = \sqrt{w^{\top}w}$, for $w \in \R^a$. Let
      \begin{equation}
        \label{eq:Lv}
        \L_v \eqdef \left\{\L_{v,a}: a \in \N \right\},
      \end{equation}
      where $\L_{v,a}$ denotes the collection of bounded Lipschitz real functions on $\R^{v \times a}$, i.e.,
      \begin{equation}
        \label{eq:Lva}
        \L_{v,a}\eqdef \left\{f:\R^{v\times a}\to \R : \norm{f}_{\infty}<\infty,\Lip(f)<\infty \right\},
      \end{equation}
      with $\Lip(f)$ denoting the Lipschitz constant of $f$,\footnote{\label{footnote:Lipschitz_constant}
        The Lipschitz constant for a function $f:\R^{v \times a} \rightarrow \R$ is the smallest constant $C$ such that $|f(\vec{x}) - f(\vec{y})| \le C \mathss{d}_a(\vec{x},\vec{y})$, for all $\vec{x},\vec{y} \in \R^{v \times a}$.
      }
      and $\|\cdot\|_\infty$ the sup-norm of $f$, i.e., $\|f\|_\infty = \sup_x|f(x)|$. For any positive integers $a,b,s$, consider two sets of nodes (of size $a$ and $b$) with distance between each other of at least $s$. Let $\P_n(a,b;s)$ denote the collection of all such pairs:
      \begin{equation}
        \label{eq:P(a,b;s)}
        \P_n(a,b;s) = \{(A,B): A,B \subset N_n, |A| = a, |B| = b, \textnormal{ and } d_n(A,B) \ge s \},
      \end{equation}
      where
      \begin{equation}
        \label{eq:d_n}
        d_n(A,B) = \min_{i \in A} \min_{i' \in B} d_n(i,i'),
      \end{equation}
      and $d_n(i,i')$ denotes the distance between nodes $i$ and $i'$ in $G_n$, i.e., the length of the shortest path between $i$ and $i'$ in $G_n$. For each set $A$ of positive integers, we write
      \begin{equation}
        \label{eq:Y_A}
        Y_{n,A}=(Y_{n,i})_{i \in A}.
      \end{equation}
      We take $\{\C_n\}_{n \ge 1}$ to be a given sequence of $\sigma$-fields such that for each $n \ge 1$, the adjacency matrix $A_n$ of graph $G_n$ is $\C_n$-measurable.
    inherits: ["Network notation"]
    depends_on: []
    readings: []
  - label: "Definition 2.1"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}
      An isometric embedding of a network $G_n = (N_n, E_n)$ into a metric space $(\mathcal{X},d_{\mathcal{X}})$ is an injective map $b:N_n \to \mathcal{X}$ such that for all $i,j\in N_n$
      \begin{equation}
      \label{eq:equiv}
        d_{\mathcal{X}}(b(i),b(j))=d_n(i,j).
      \end{equation}
      \end{definition}
    inherits: ["Network notation"]
    depends_on: []
    readings: []
  - label: "Proposition 2.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}
      \label{prop:net_emb}
        A connected network $G_n$ is isometrically embeddable into a metric space $(\mathcal{X},d_{\mathcal{X}})$ only if $\omega(G_n)\le e(\mathcal{X})$.
      \end{prop}
    inherits: ["Network notation"]
    depends_on: ["Definition 2.1"]
    readings: []
  - label: "Definition 2.2"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}
      \label{def:psi_dep}
      A triangular array $\{Y_{n,i}\}, n \ge 1, Y_{n,i} \in \R^v$, is called \textit{conditionally} $\psi$-\textit{dependent} given $\{\C_n\}$, if for each $n \in \N$, there exist a $\C_n$-measurable sequence $\theta_n=\{\theta_{n,s}\}_{s\ge 0}$, $\theta_{n,0}=1$, and a collection of nonrandom functions $(\psi_{a,b})_{a,b \in \N}$, $\psi_{a,b}: \L_{v,a} \times \L_{v,b} \rightarrow [0,\infty)$, such that for all $(A,B) \in \P_n(a,b;s)$ with $s>0$ and all $f\in \L_{v,a}$ and $g\in \L_{v,b}$,
      \begin{equation}
      \label{eq:psi_dep}
        \abs{\Cov\left(f(Y_{n,A}),g(Y_{n,B})\mid \C_n\right)}\le \psi_{a,b} (f,g) \theta_{n,s} \qtext{a.s.}
      \end{equation}
      In this case, we call the sequence $\theta_n$ \textit{the dependence coefficients} of $\{Y_{n,i}\}$.
      \end{definition}
    inherits: ["Network notation", "Dependence notation"]
    depends_on: []
    readings: []
  - label: "Assumption 2.1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption} The triangular array $\{Y_{n,i}\}$ is conditionally $\psi$-dependent given $\{\C_n\}$ with the dependence coefficients $\{\theta_n\}$ satisfying the following conditions.
        \label{assu:psi_dep}
        \begin{enumerate}[leftmargin=*]
        \item[(a)] For some constant $C>0$,
        \begin{align*}
          \psi_{a,b}(f,g)\leq C \times a b \left(\norm{f}_{\infty}+\Lip(f)\right) \left(\norm{g}_{\infty}+\Lip(g)\right).
        \end{align*}
        \item[(b)] $\sup_{n \ge 1} \max_{s \ge 1} \theta_{n,s} < \infty$ a.s.
        \end{enumerate}
      \end{assumption}
    inherits: ["Definition 2.2"]
    depends_on: []
    readings: []
  - label: "Lemma 2.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
        \label{lemma:linear_comb}
         Suppose that a triangular array $\{Y_{n,i}\}$, $Y_{n,i}\in\R^v$, satisfies Assumption \ref{assu:psi_dep}(a) with the dependence coefficients $\{\theta_n\}$. For each $n\ge 1$, let $\{c_{n,i}\}_{i \in N_n}$ be a sequence of $\C_n$-measurable vectors in $\R^v$ such that $\max_{i \in N_n} \norm{c_{n,i}} \le 1$ a.s. Then the array $\{Z_{n,i}\}$ defined by $Z_{n,i}\eqdef c_{n,i}^{\top}Y_{n,i}$ is conditionally $\psi$-dependent given $\{\C_n\}$ with the dependence coefficients $\{\theta_n\}$.
      \end{lemma}
    inherits: ["Assumption 2.1"]
    depends_on: []
    readings: []
  - label: "Strong mixing coefficients"
    kind: "definition"
    source: "own"
    statement: |
      For a triangular array $\{Y_{n,i}\}$ and a sequence of $\sigma$-fields $\{\C_n\}$ we define the strong mixing coefficients by\footnote{
        These coefficients are different from those given in \cite{Jenish/Prucha:09:JOE} because our $\theta_n$ coefficients do not depend on $\abs{A}$ and $\abs{B}$.
      }
      \begin{align}
      \label{alpha_ns}
        \alpha_{n,s}\eqdef \sup\left\{\alpha\left(\sigma(Y_{n,A}),\sigma(Y_{n,B})\mid \C_n\right):A,B\subset N_n, d_n(A,B)\ge s\right\}.
      \end{align}
    inherits: ["Dependence notation"]
    depends_on: []
    readings: []
  - label: "Proposition 2.2"
    kind: "result"
    source: "cited: PrakasaRao:13, Theorem 9"
    statement: |
      \begin{prop}
      \label{prop:example_mixing}
      For $f\in \L_{v,a}$, $g\in \L_{v,b}$, and $(A,B)\in\P_n(a,b;s)$,
      \[
        \abs{\Cov(f(Y_{n,A}),g(Y_{n,B})\mid \C_n)}\le 4\norm{f}_{\infty}\norm{g}_{\infty}\alpha_{n,s} \qtext{a.s.}
      \]
      \end{prop}
    inherits: ["Network notation", "Dependence notation"]
    depends_on: ["Strong mixing coefficients"]
    readings: []
  - label: "Functional dependence model"
    kind: "definition"
    source: "own"
    statement: |
      Consider a triangular array of $\R^k$-valued random vectors $\{\varepsilon_{n,i}\}_{i \in N_n}$ which is row-wise independent given $\C_n$. For $\R^v$-valued measurable functions $\{\bm\phi_{n,i}\}_{i \in N_n}$, let
      \[
        Y_{n,i}\eqdef\bm\phi_{n,i}(\varepsilon_n), \quad i\in N_n,
      \]
      where $\varepsilon_n = (\varepsilon_{n,j} : j\in N_n)$. Further, define a modified version of $Y_{n,i}$, which replaces too distant shocks $\varepsilon_{n,j}$ with zeros:
      \[
        Y_{n,i}^{(s)}\eqdef\bm\phi_{n,i}\big(\varepsilon_n^{(s)}\big),
      \]
      where $\varepsilon_n^{(s,i)} = (\varepsilon_{n,j}\ind\{j\in N_n(i;s)\} : j\in N_n)$ and $N_n(i;s)$ is defined in \eqref{eq:nodes_sets}.\footnote{
        Zero can be replaced with another constant if the functions $\bm\phi_{n,i}$ are undefined at zero.
      } Now, for any $A,B\subset N_n$ with $d_n(A,B)>2s$, $Y_{n,A}^{(s)}$ and $Y_{n,B}^{(s)}$ are conditionally independent given $\C_n$.
    inherits: ["Network notation", "Dependence notation"]
    depends_on: []
    readings: []
  - label: "Proposition 2.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}
      \label{prop:example_eta}
      Let $\{Y_{n,i}\}$ be as described above. Then for any $(A,B)\in \P_n(a,b;2s+1)$ and $f\in\L_{v,a},g\in\L_{v,b}$,
      \[
        \absin{\Cov(f(Y_{n,A}),g(Y_{n,B})\mid \C_n)} \le \big(a\norm{g}_{\infty}\Lip(f)+b\norm{f}_{\infty}\Lip(g)\big)\theta_{n,s} \qtext{a.s.},
      \]
      where $\theta_{n,s}=2\max_{i\in N_n}\E[\normin{Y_{n,i}-Y_{n,i}^{(s)}}\mid \C_n]$.
      \end{prop}
    inherits: ["Functional dependence model"]
    depends_on: []
    readings: []
  - label: "Proposition 2.4"
    kind: "result"
    source: "own"
    statement: |
      Let $\phi_{n,ir}$ denote the $r$-th component of $\bm\phi_{n,i}$, and we endow the domain $\R^{k \times n}$ of $\phi_{n,ir}$ with the norm $\mathss{d}_n$ defined in \eqref{eq:distance} with $a = n$, so that $\Lip(\phi_{n,ir})$ represents the Lipschitz constant of $\phi_{n,ir}$ with respect to $\mathss{d}_n$.

      \begin{prop}
      \label{prop:example_eta2}
      Let $(A,B) \in \P_n(a,b;3s)$, and let $\{Y_{n,i}\}$, $f$, and $g$ be as in Proposition \ref{prop:example_eta}, except that $\varepsilon_n = (\varepsilon_{n,j}: j \in N_n)$ is $\psi$-dependent with coefficient $\theta_{n,s}^\varepsilon$ and $\psi$ equal to a functional $\psi_{a,b}^\varepsilon$ which satisfies Assumption \ref{assu:psi_dep}(a). Then
      \[
        \absin{\Cov(f(Y_{n,A}),g(Y_{n,B})\mid \C_n)}\le \psi_{a,b}(f,g) \theta_{n,s} \qtext{a.s.},
      \]
      where
      \begin{align}
      \label{eq:psi2}
        \begin{aligned}
          \theta_{n,s} &= 2\max_{i\in N_n}\E[\normin{Y_{n,i}-Y_{n,i}^{(s)}}\mid \C_n] + D^2_n(s) \theta_{n,s}^\varepsilon, \text{ and } \\
          \psi_{a,b}(f,g) &= a\norm{g}_{\infty}\Lip(f)+b\norm{f}_{\infty}\Lip(g) \\
          &\quad+ C \times ab\left( \|f\|_\infty +\sqrt{k} \Lip(f) \bar \phi \right)\left( \|g\|_\infty + \sqrt{k} \Lip(g) \bar \phi \right)
        \end{aligned}
      \end{align}
      with $D_n(s)=\max_{i\in N_n}\vert N_n(i;s)\vert$,
      \[
        \bar \phi = \sup_{n \ge 1} \max_{i \in N_n} \sum_{r=1}^k \Lip(\phi_{n,ir}),
      \]
      and $C>0$ is the constant in Assumption \ref{assu:psi_dep}.
      \end{prop}
    inherits: ["Functional dependence model", "Assumption 2.1"]
    depends_on: ["Proposition 2.3"]
    readings: []
  - label: "Associated process model"
    kind: "definition"
    source: "own"
    statement: |
      Let us consider the following process:
      \[
        Y_{n,i}= \varphi_{n,i}(\varepsilon_n),
      \]
      where $\varepsilon_n = (\varepsilon_{n,i} : i\in N_n)$ is a positively associated process, $\varepsilon_{n,i} \in \R$, conditional on certain $\sigma$-field $\C_n$, i.e., for all coordinatewise non-decreasing real-valued measurable functions $f$ and $g$ and all finite subsets $A$ and $B$ of $N_n$,
      \[
        \Cov(f(\varepsilon_{n,A}), g(\varepsilon_{n,B})\mid \C_n) \ge 0 \qtext{a.s.}
      \]
      When the above inequality is reversed for all finite subsets $A$ and $B$ of $N_n$, we say that $\{\varepsilon_{n,i}\}_{i \in N_n}$ is negatively associated.
    inherits: ["Dependence notation"]
    depends_on: []
    readings: []
  - label: "Proposition 2.5"
    kind: "result"
    source: "cited: Birkel:88:AP, Theorem 3.1; Doukhan/Louhichi:99, Lemma 19"
    statement: |
      \begin{prop}
        \label{prop: associated proc}
        Suppose that for each $i \in N_n$, $\varphi_{n,i}\in \mathscr{C}_b^1$ (i.e., $\varphi_{n,i}$ is continuously differentiable with bounded derivatives). Let $A,B\in\P_n(a,b;s)$ and let $f:\R^a \to \R$ and $g:\R^b \to \R$ be differentiable with bounded derivatives. Suppose further that either (i) $\{\varepsilon_{n,i}\}_{i \in N_n}$ is conditionally positively or negatively associated given $\C_n$ or (ii) $\{\varepsilon_{n,i}\}_{i \in N_n}$ is conditionally Gaussian given $\C_n$ and $f$ and $g$ are bounded.
        Then
        \[
          \abs{\Cov(f(Y_{n,A}),g(Y_{n,B})\mid \C_n)} \le ab \Lip(f)\Lip(g) \theta_{n,s} \qtext{a.s.},
        \]
        where
        \begin{equation}
        \label{eq:theta_assoc_proc}
          \theta_{n,s} = \max_{(A',B') \in \mathcal{P}_n(a,b;s)}\max_{k_1 \in A',k_2 \in B'} \sum_{i,j\in N_n} \left\|\frac{\partial \varphi_{n,k_1}}{\partial \varepsilon_{n,i}}\right\|_{\infty} \left\|\frac{\partial \varphi_{n,k_2}}{\partial \varepsilon_{n,j}}\right\|_{\infty} \abs{\Cov(\varepsilon_{n,i},\varepsilon_{n,j}\mid \C_n)}.
        \end{equation}
      \end{prop}
    inherits: ["Associated process model"]
    depends_on: []
    readings: []
  - label: "Corollary 2.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{corollary}
      Suppose that $\varphi_{n,i}\in \mathscr{C}_b^1$ for all $i\in N_n$ and $n\ge 1$. Then the triangular array $\{Y_{n,i}\}$ is conditionally $\psi$-dependent given $\{\C_n\}$ with the coefficients given by \eqref{eq:theta_assoc_proc} and
      \[
        \psi_{a,b}(f,g)=ab\Lip(f)\Lip(g).
      \]
      \end{corollary}
    inherits: ["Associated process model", "Definition 2.2"]
    depends_on: ["Proposition 2.5"]
    readings: []
  - label: "Network formation model"
    kind: "definition"
    source: "own"
    statement: |
      First, consider a generic network $G_n=(N_n,E_n)$ for which the link between each pair of nodes $\{i,j\}$, $i\ne j$, is realized randomly as follows: $i$ and $j$ are linked if and only if $A_{n,ij} = 1$, where
      \begin{equation}
      \label{eq:graph}
        A_{n,ij} = 1\{\varphi_{n,ij} \ge \varepsilon_{ij}\},
      \end{equation}

      Suppose that $\{Y_{n,i}\}$ is conditionally $\psi$-dependent given $\{\C_n\}$ with the dependence coefficients $\{\theta_{n}\}$, such that
      \begin{equation}
      \label{eq:moment_cond}
        \sup_{n \ge 1} \max_{i \in N_n}\E\left[|Y_{n,i}|^p\mid \C_n\right] < \infty \qtext{a.s.}
      \end{equation}
      for some $p > 4$, and the functional $\psi_{a,b}$ satisfies Assumption \ref{assu:psi_dep}(a). Our main interest is in the LLN and CLT of the following form:
      \begin{align}
      \label{eq:LLN_CLT}
        \begin{aligned}
          \frac{1}{n}\sum_{i \in N_n} (Y_{n,i} - \E[Y_{n,i}\mid \C_n]) &\rightarrow_p 0, \text{ and } \\
          \frac{1}{\sigma_n}\sum_{i \in N_n} (Y_{n,i} - \E[Y_{n,i}\mid \C_n]) &\rightarrow_d \mathcal{N}(0,1),
        \end{aligned}
      \end{align}
      where $\sigma_n^2 = \Var(\sum_{i \in N_n} Y_{n,i}\mid \C_n)$. The sparsity of the graph $G_n$ necessary for the limit theorems in this paper is summarized by the asymptotic behavior of the maximal expected degree $\pi_n$, where
      \begin{equation}
        \label{eq:pi_n}
        \pi_n = \max_{ i \in N_n} \sum_{j \in N_n\setminus \{i\}} \PM\{\varphi_{n,ij} \ge \varepsilon_{ij} \mid \varphi_n\}.
      \end{equation}
      In this paper we show that these limit theorems hold if the following condition holds.
    inherits: ["Network notation", "Assumption 2.1"]
    depends_on: []
    readings: []
  - label: "Condition NF"
    kind: "assumption"
    source: "own"
    statement: |
      \noindent \textbf{Condition NF.} There exist $\varepsilon>0$ and $q > \max\{p/(p-4),3p/(p-1)\}$ for $p >4$ in \eqref{eq:moment_cond} and a positive random variable $M$ such that for all $n \ge 1$,
      \[
        \theta_{n,s} \le M((\pi_n \vee 1) + \varepsilon)^{-qs}, \quad \quad 1 \le s \le n,
      \]
      holds eventually with probability one.
    inherits: ["Network formation model"]
    depends_on: []
    readings: []
  - label: "Network statistics"
    kind: "definition"
    source: "own"
    statement: |
      To introduce sufficient conditions, let
      \begin{equation}
      \label{eq:delta_n}
        \delta_n^{\partial}(s;k)= \frac{1}{n}\sum_{i\in N_n}\absin{N_n^{\partial}(i;s)}^k,
      \end{equation}
      where $N_n^\partial(i;s)$ is defined in \eqref{eq:nodes_sets}. When $k=1$, we simply write $\delta_n^\partial (s;1) = \delta_n^\partial(s)$. This quantity measures the denseness of a network. Let us introduce further notation. Define
      \begin{equation}
      \label{eq:Delta_n}
        \Delta_n(s,m;k) = \frac{1}{n}\sum_{i \in N_n} \max_{j \in N_n^\partial(i;s)}\abs{N_n(i;m)\setminus N_n(j;s-1)}^{k},
      \end{equation}
      where $N_n(i;s)$ is defined in \eqref{eq:nodes_sets}, and we take $N_n(j;s-1) = \varnothing$ if $s = 0$. We also define
      \begin{equation}
      \label{eq:c_n}
        c_n(s,m;k)= \inf_{\alpha>1}\left[\Delta_n(s,m;k\alpha)\right]^{\frac{1}{\alpha}} \left[\delta_n^\partial\left(s;\frac{ \alpha}{\alpha-1}\right)\right]^{1 - \frac{1}{\alpha}}.
      \end{equation}
    inherits: ["Network notation"]
    depends_on: []
    readings:
      - choice: 'the maximum in Delta_n when the shell N_n^partial(i;s) is empty'
        reading: 'an empty maximum is 0'
        evidence: 'the statistic is used to bound sums over k in the shell, which are empty there'
  - label: "Condition ND"
    kind: "assumption"
    source: "own"
    statement: |
      \noindent \textbf{Condition ND.} There exist $p>4$ and a sequence $m_n \to \infty$ such that
      \begin{enumerate}[leftmargin=*]
        \item[(a)] $\theta_{n,m_n}^{1-1/p} = o_{a.s}(n^{-3/2})$,
        \item[(b)] for each $k\in\{1,2\}$,
          \[
          \frac{1}{n^{k/2}}\sum_{s\ge 0} c_n(s,m_n;k) \theta_{n,s}^{1-\frac{k+2}{p}} =o_{a.s.}(1), \text{ and}
          \]
        \item[(c)] $\sup_{n \ge 1} \max_{i \in N_n} \E[ \vert Y_{n,i} \vert^p \mid \C_n] <\infty$ a.s.
      \end{enumerate}
    inherits: ["Assumption 2.1"]
    depends_on: ["Network statistics"]
    readings: []
  - label: "Lemma 3.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
      \label{lemma:network_form}
      Suppose that network $G_n$ is generated as in \eqref{eq:graph}, and let $\mathcal{C}_n$ be a $\sigma$-field such that the adjacency matrix of network $G_n$ is $\mathcal{C}_n$-measurable. Suppose further that $\{Y_{n,i}\}$ is conditionally $\psi$-dependent given $\{\C_n\}$, with dependence coefficients $\{\theta_n\}$ satisfying Condition NF. Then Conditions ND(a) and (b) hold.
      \end{lemma}
    inherits: ["Network formation model"]
    depends_on: ["Condition NF", "Condition ND"]
    readings: []
  - label: "Assumption 3.1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption} For some $\epsilon>0$,
        \label{assu:Uniform_L1_Integrability}
          $\sup_{n\geq1}\max_{i\in N_n} \norm{Y_{n,i}}_{\C_n,1+\epsilon}<\infty$ a.s.
      \end{assumption}
    inherits: ["Network notation"]
    depends_on: []
    readings: []
  - label: "Assumption 3.2"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}
        \label{assu:LLN_suff_delta}
        $n^{-1}\sum_{s\ge 1}\delta^\partial_n(s)\theta_{n,s}\to_{a.s.}0$.
      \end{assumption}
    inherits: ["Network notation", "Assumption 2.1"]
    depends_on: ["Network statistics"]
    readings: []
  - label: "Theorem 3.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
        \label{thm:pointwise_LLN}Suppose that $\{Y_{n,i}\}$ is conditionally $\psi$-dependent given $\{\C_n\}$ and Assumptions \ref{assu:psi_dep}(a), \ref{assu:Uniform_L1_Integrability}, and \ref{assu:LLN_suff_delta} hold. Then as $n\to\infty$,
        \[
          \norm{\frac{1}{n}\sum_{i \in N_n} \left(Y_{n,i}-\E[Y_{n,i} \mid \C_n ]\right)}_{\C_n,1}\to_{a.s.} 0.
        \]
      \end{theorem}
      An unconditional version of the result, which replaces the conditional norm in Theorem \ref{thm:pointwise_LLN} with the unconditional norm, can be established in a similar manner by replacing the conditional moment in Assumption \ref{assu:Uniform_L1_Integrability} with the unconditional moment.
    inherits: ["Assumption 2.1", "Assumption 3.1", "Assumption 3.2"]
    depends_on: []
    readings:
      - choice: 'the dimension of Y_{n,i}'
        reading: 'v = 1, without loss of generality'
        evidence: 'the section says a LLN applies element by element'
      - choice: 'the distance between nodes in different components, and whether the sums over s include such pairs'
        reading: 'every pair of nodes is at a finite distance and is counted in some shell'
        evidence: 'the proof of Theorem 3.1 puts every j other than i in a shell with s finite, and Section 2.1 calls d_n a metric; with d_n = infinity for disconnected nodes (Section 4) the printed result is false (finding 2)'
  - label: "Proposition 3.1"
    kind: "result"
    source: "own"
    statement: |
      When $f\in \L_{v,1}$, a LLN for a nonlinear transformation $f(Y_{n,i})$ follows immediately from the definition of the $\psi$-dependence in Definition \ref{def:psi_dep}.\footnote{
        Note that compositions of bounded Lipschitz functions are also bounded and Lipschitz; hence, $f(Y_{n,i})$ is also $\psi$-dependent when $f\in\L_v$.
      }
      In that case,
      \[
        \norm{\frac{1}{n}\sum_{i \in N_n} \left(f(Y_{n,i})-\E[f(Y_{n,i}) \mid \C_n ]\right)}_{\C_n,2}^2 \leq \frac{2}{n}  \norm{ f}_{\infty}^2 +\psi_{1,1}(f,f) \frac{1}{n} \sum_{s\ge 1}\delta^\partial_n(s)\theta_{n,s}.
      \]
      We have the following result.
      \begin{prop}
      Suppose that $\{Y_{n,i}\}$ is conditionally $\psi$-dependent given $\{\C_n\}$, Assumption \ref{assu:LLN_suff_delta} holds, and $f\in \L_{v,1}$. Then as $n\to\infty$,
      \[
        \norm{\frac{1}{n}\sum_{i \in N_n}(f(Y_{n,i})-\E[f(Y_{n,i}) \mid \C_n])}_{\C_n,2} \to_{a.s.} 0.
      \]
      \end{prop}
    inherits: ["Assumption 2.1", "Assumption 3.2"]
    depends_on: []
    readings:
      - choice: 'whether the display before the proposition needs a moment condition'
        reading: 'none beyond f bounded'
        evidence: 'f in L_{v,1} is bounded and Lipschitz'
      - choice: 'the distance between nodes in different components, and whether the sums over s include such pairs'
        reading: 'every pair of nodes is at a finite distance and is counted in some shell'
        evidence: 'the proof of Theorem 3.1 puts every j other than i in a shell with s finite, and Section 2.1 calls d_n a metric; with d_n = infinity for disconnected nodes (Section 4) the printed proposition is false (finding 2)'
  - label: "Assumption 3.3"
    kind: "assumption"
    source: "own"
    statement: |
      Define
      \begin{equation}
      \label{eq:sigma_n2}
        \sigma_n^2 = \Var(S_n\mid \C_n),
      \end{equation}
      where $S_n = \sum_{i \in N_n} Y_{n,i}$. The assumption below presents a moment condition.
      \begin{assumption}
        \label{assu:moment}
        For some $p>4$, $\sup_{n\ge 1}\max_{i \in N_n} \|Y_{n,i}\|_{\C_n,p} < \infty$ a.s.
      \end{assumption}
    inherits: ["Network notation"]
    depends_on: []
    readings: []
  - label: "Assumption 3.4"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}
        \label{assu:theta_bound}
        There exists a positive sequence $m_n \to \infty$ such that for $k=1,2$,
        \begin{align*}
          &\frac{n}{\sigma_n^{2+k}}\sum_{s\ge 0} c_n(s,m_n;k) \theta_{n,s}^{1-\frac{2+k}{p}} \rightarrow_{a.s.} 0, \text{ and } \\
          &\frac{n^2 \theta_{n,m_n}^{1-(1/p)}}{\sigma_n} \to_{a.s.} 0,
        \end{align*}
        as $n \rightarrow \infty$, where $p>4$ is that appears in Assumption \ref{assu:moment}.
      \end{assumption}
    inherits: ["Assumption 3.3"]
    depends_on: ["Network statistics"]
    readings: []
  - label: "Theorem 3.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
      \label{thm:CLT}
      Suppose that Assumptions \ref{assu:psi_dep}, \ref{assu:moment}-\ref{assu:theta_bound} hold, and that $\E[Y_{n,i}\mid \C_n]=0$ a.s. Then
      \[
        \sup_{t \in \R}\abs{\PM\left\{\frac{S_n}{\sigma_n} \le t\mid \C_n\right\} - \Phi(t)} \to_{a.s.} 0, \text{ as } n \to \infty,
      \]
      where $\Phi$ denotes the distribution function of $\mathcal{N}(0,1)$.
      \end{theorem}
    inherits: ["Assumption 2.1", "Assumption 3.3", "Assumption 3.4"]
    depends_on: []
    readings:
      - choice: 'the dimension of Y_{n,i}'
        reading: 'v = 1'
        evidence: 'S_n/sigma_n and the normal limit are scalar'
      - choice: 'the sign of sigma_n'
        reading: 'sigma_n > 0 a.s.'
        evidence: 'the appendix assumes it, and S_n/sigma_n needs it'
  - label: "HAC estimators"
    kind: "definition"
    source: "own"
    statement: |
      In this section, we develop network HAC estimation of the conditional variance of $S_n/\sqrt{n}$ given $\C_n$, where $S_n\eqdef\sum_{i\in N_n}Y_{n,i}$. First, we assume that $\E[Y_{n,i}\mid \C_n]=0$ a.s.\ for all $i\in N_n$. Let
      \begin{equation}
      \label{eq:Omega_ns}
        \Omega_n(s)\eqdef n^{-1}\sum_{i\in N_n}\sum_{j\in N_n^{\partial}(i;s)}\E[Y_{n,i}Y_{n,j}^{\top}\mid \C_n].
      \end{equation}
      Then the conditional variance of $S_n/\sqrt{n}$ given $\C_n$ is given by
      \begin{equation}\label{eq:trueV}
        V_n\eqdef\Var(S_n/\sqrt{n}\mid \C_n)=\sum_{s\ge 0}\Omega_n(s) \qtext{a.s.}
      \end{equation}

      Similarly to the time-series case, the asymptotic consistency of an estimator of $V_n$ requires a restriction on weights given to the estimated ``autocovariance" terms $\Omega_n(\csdot)$. Consider a kernel function $\omega:\bar{\R}\to [-1,1]$ such that $\omega(0)=1$, $\omega(z)=0$ for $\abs{z}>1$, and $\omega(z)=\omega(-z)$ for all $z \in \bar{\R}$.

      Let $b_n$ denote the bandwidth or the lag truncation parameter. Then the kernel HAC estimator of $V_n$ is given by
      \begin{equation}
      \label{eq:HAC1}
        \tilde{V}_n=\sum_{s\ge 0}\omega_n(s)\tilde\Omega_n(s),
      \end{equation}
      where $\omega_n(s)\eqdef\omega(s/b_n)$, and
      \begin{equation}
      \label{eq:Omega_tilde}
        \tilde \Omega_n(s)\eqdef n^{-1}\sum_{i\in N_n}\sum_{j\in N_n^{\partial}(i;s)}Y_{n,i}Y_{n,j}^{\top}.
      \end{equation}
      The weight given for each sample covariance term $\tilde\Omega_n(s)$ is a function of distance $s$ implied by the structure of a network. Also notice that if nodes $i$ and $j$ are disconnected then $d_n(i,j)=\infty$ so that $\omega_n(d_n(i,j))=0$.

      Unlike the time series case, the number of terms included in the double sum in \eqref{eq:Omega_tilde} depends on the shape of the network. Hence, if there are many empty neighborhood shells, a large value of the bandwidth can still produce a HAC estimator that performs well in finite samples.

      Next, assume that $\E[Y_{n,i}\mid \C_n]=\Lambda_n$ a.s.\ for all $i\in N_n$ and the sequence of common conditional expectations $\{\Lambda_n\}$ is unknown.\footnote{If random vectors $\{Y_{n,i}\}_{i\in N_n}$ do not share a common expectation, it is hard to justify plugging the sample mean into $\hat{\Omega}_n(\csdot)$ because $\bar{Y}_n$ is not a consistent estimator of $\E[Y_{n,i}\mid \C_n]$.} By Theorem \ref{thm:pointwise_LLN}, $\bar Y_n\eqdef S_n/n$ is a consistent estimator of $\Lambda_n$ in the sense that $\E[\normin{\bar{Y}_n-\Lambda_n}\mid \C_n]\to_{a.s.}0$. We redefine the kernel HAC estimator given in \eqref{eq:HAC1} as follows:
      \begin{equation}
      \label{eq:HAC2}
        \hat{V}_n=\sum_{s\ge 0}\omega_n(s)\hat\Omega_n(s),
      \end{equation}
      where
      \begin{equation}
      \label{eq:Omega_hat}
        \hat\Omega_n(s)\eqdef n^{-1}\sum_{i\in N_n}\sum_{j\in N_n^{\partial}(i;s)}\left(Y_{n,i}-\bar Y_n\right)\left(Y_{n,j}-\bar Y_n\right)^{\top}.
      \end{equation}

      We define
      \begin{equation}
      \label{eq:delta2_n}
        \delta_n(b_n)= n^{-1} \sum_{i=1}^n \vert N_n(i;b_n) \vert.
      \end{equation}
      Note that $\delta_n(b_n)$ measures the denseness of a network in terms of the average size of $b_n$-neighborhoods. Let $\norm{\csdot}_F$ denote the Frobenius norm.
    inherits: ["Network notation", "Network statistics"]
    depends_on: []
    readings: []
  - label: "Assumption 4.1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}
      \label{assu:HAC1}
      There exists $p>4$ such that
      \begin{enumerate}[label=(\roman*),leftmargin=*,align=left]
        \item $\sup_{n \ge 1}\max_{i\in N_n}\norm{Y_{n,i}}_{\C_n,p}<\infty$ a.s.,
        \item $\lim_{n\to\infty}\sum_{s\ge 1}\abs{\omega_n(s)-1}\delta_n^{\partial}(s) \theta_{n,s}^{1-(2/p)}=0$ a.s., and
        \item $\lim_{n\to\infty}n^{-1}\sum_{s\ge 0}c_n(s,b_n;2) \theta_{n,s}^{1-(4/p)}=0$ a.s.\label{it:weights}
      \end{enumerate}
      \end{assumption}
    inherits: ["HAC estimators"]
    depends_on: []
    readings: []
  - label: "Proposition 4.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}
      \label{prop:HAC}
      Suppose that Assumptions \ref{assu:psi_dep} and \ref{assu:HAC1} hold. Then as $n\to\infty$,
      \[
        \E[\normin{\tilde{V}_n-V_n}_F\mid \C_n]\to_{a.s.} 0.
      \]
      If, in addition, $\delta_n(b_n)=o_{a.s.}(n)$, and $\{\theta_{n,s}/s^{p/(p-4)}\}$ are non-increasing in $s\geq 1$ a.s., then as $n\to\infty$,
      \[
        \E[\normin{\hat{V}_n-V_n}_F\mid \C_n]\to_{a.s.} 0.
      \]
      \end{prop}
    inherits: ["Assumption 2.1", "Assumption 4.1"]
    depends_on: ["HAC estimators"]
    readings: []
  - label: "Proposition 4.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}\label{prop:kernel}
      Suppose that Condition NF holds, and for some constants $C,\eta>0$,
      \begin{equation}\label{eq:kernel}
        \vert \omega(x)-1 \vert \leq C\vert x\vert^{1+\eta}.
      \end{equation}
      Suppose further that $b_n\to\infty$ a.s.\ and $(\log{n})/b_n=O_{a.s.}(\pi_n\vee 1)$. Then Assumption \ref{assu:HAC1}(ii) is satisfied.
      \end{prop}
    inherits: ["Condition NF"]
    depends_on: ["HAC estimators", "Assumption 4.1"]
    readings: []
  - label: "Partially observed network"
    kind: "definition"
    source: "own"
    statement: |
      Suppose that the true network is given by $G_n=(N_n,E_n)$. However, the econometrician observes $G^*_n=(N_n,E^*_n)$, where the observed set of links $E^*_n$ is a subset of the true set of links $E_n$. Thus, the links are only partially observed by the econometrician. We continue to use $d_n(i,j)$ to denote the distance between $i$ and $j$ in $G_n$. Let $d^*_n(i,j)$ denote the distance between $i$ and $j$ in $G^*_n$. The immediate consequence of $E^*_n\subset E_n$ is that $d^*_n(i,j)\geq d_n(i,j)$. Hence, because some of the links are unobserved, the true network can be denser than the observed one. The HAC estimator is now defined similarly to \eqref{eq:HAC1}, however, with $\tilde \Omega_n(s)$ replaced by $\tilde \Omega^*_n(s)$, where
      \[
        \tilde \Omega^*_n(s) =n^{-1} \sum_{i\in N_n} \sum_{j\in N^{*\partial}_n(i,s)} Y_{n,i}Y_{n,j}^\top,
      \]
      and $N_n^{*\partial}(i;s)=\{j\in N_n: d^*_n(i,j)=s\}$ is the set of nodes of distance $s$ from $i$ according to the observed network $G^*_n$. We denote the resulting HAC estimator as
      \[
        \tilde V^*_n=\sum_{s\ge 0}\omega_n(s)\tilde \Omega^*_n(s).
      \]

      The implications for the HAC estimator are two-fold: (a) some terms $Y_{n,i}Y_{n,j}^{\top}$ would appear in the covariance term $\tilde{\Omega}^*_n(s)$ with a larger distance $s$ than the true distance; (b) some terms $Y_{n,i}Y_{n,j}^{\top}$ would be missing from the estimator because there is no observed path between $i$ and $j$ in $G^*_n$. The direct consequence of (a) is that such terms would be assigned smaller weights $\omega_n(s)$ compared to those one would assign if the true network was observed. However, since the weights must converge to one according to Assumption \ref{assu:HAC1}(ii), the effect of (a) would be asymptotically negligible provided that the true unobserved network satisfies the rest of the conditions in Assumption \ref{assu:HAC1}. From the expression for $V_n$ in \eqref{eq:trueV}, one can also see that the effect of (b) is asymptotically negligible if the number of missing $Y_{n,i}Y_{n,j}^{\top}$ terms in the HAC estimator is of a smaller order than $n$.

      We define $\delta_n^\partial(s\mid d^*_n=\infty)$ as the \emph{average} number of $s$-neighbors that are isolated in the partially observed network:
      \[
        \delta_n^\partial(s\mid d^*_n=\infty) = \frac{1}{n} \sum_{i\in N_n} | \{j\in N_n^\partial(i;s): d^*_n(i,j)=\infty\}|.
      \]
    inherits: ["HAC estimators"]
    depends_on: []
    readings: []
  - label: "Assumption 4.2"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}
      \label{assu:partial}
        $\lim\sup_{n\to\infty} \sum_{s\ge 1}\delta_n^\partial(s\mid d^*_n=\infty) \theta_{n,s}^{1-(2/p)} =0$ a.s.\ for the same $p>4$ as in Assumption \ref{assu:HAC1}.
      \end{assumption}
    inherits: ["Partially observed network", "Assumption 4.1"]
    depends_on: []
    readings: []
  - label: "Proposition 4.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}\label{cor:HAC_partially_observed}
      Suppose that the true network satisfies Assumptions \ref{assu:psi_dep} and  \ref{assu:HAC1}, and Assumption \ref{assu:partial} holds for the partially observed network. Suppose further that $\vert \omega(s)-1\vert \leq \vert \omega(s')-1\vert$ for $s\geq s'$. Then as $n\to\infty$,
      \[
        \E[\normin{\tilde{V}^*_n-V_n}_F\mid \C_n]\to_{a.s.} 0.
      \]
      If, in addition, $\delta_n^*(b_n)=o_{a.s.}(n)$, and $\{\theta_{n,s}/s^{p/(p-4)}\}$ are non-increasing in $s\geq 1$ a.s., then as $n\to\infty$,
      \[
        \E[\normin{\hat{V}^*_n-V_n}_F\mid \C_n]\to_{a.s.} 0.
      \]
      \end{prop}
    inherits: ["Assumption 2.1", "Assumption 4.1", "Assumption 4.2"]
    depends_on: ["Partially observed network"]
    readings: []
  - label: "Definition A.1"
    kind: "definition"
    source: "own"
    statement: |
      In this section, we present covariance inequalities for functions of general $\psi$-dependent processes. The proofs of the results in this section are found in the Supplemental Note. Let $\F_a$ and $\G_a$ be some classes of functions on $\R^{v\times a}$ with $v,a\ge 1$, and let $\F\eqdef \bigcup_{a\ge 1}\F_a$ and $\G\eqdef \bigcup_{a\ge 1}\G_a$.
      \begin{definition}
      \label{def:psi_dep_gen}
      A triangular array $\{Y_{n,i}\}$, $Y_{n,i} \in \R^v$, is \textit{conditionally $(\F,\G,\psi)$-dependent} given $\{\C_n\}$, if for each $n \in \N$, there exist a $\C_n$-measurable sequence $\theta_n\eqdef\{\theta_{n,s}\}_{s\ge 0}$, $\theta_{n,0}=1$, and a collection of nonrandom functions $(\psi_{a,b})_{a,b \in \N}$, $\psi_{a,b}: \F_a \times \G_b \rightarrow [0,\infty)$, such that for all $(A,B) \in \P_n(a,b;s)$ with $s>0$ and all $f\in \F_a$ and $g\in \G_b$,
      \begin{equation}
      \label{eq:psi_dep_gen}
        \abs{\Cov\left(f(Y_{n,A}),g(Y_{n,B})\mid \C_n\right)}\le \psi_{a,b} (f,g) \theta_{n,s} \quad \text{a.s.}
      \end{equation}
      \end{definition}
    inherits: ["Dependence notation"]
    depends_on: []
    readings: []
  - label: "Lemma A.1"
    kind: "result"
    source: "own"
    statement: |
      Let $\{Y_{n,i}\}$ be a triangular array of random vectors in $\R^v$, and let $(A,B)\in \P_n(a,b;s)$ with $s>0$. We first provide a result of a covariance inequality that permits the nonlinear transforms to be random functions. Suppose that $Z_j$, $j=1,2$ is a random element taking values in a separable metric space $(\Z_j,\rho_j)$ equipped with the Borel $\sigma$-algebra $\B(\Z_j)$ and $f$ and $g$ are real-valued, measurable functions defined on $\R^{v\times a}\times \Z_1$ and $\R^{v\times b}\times \Z_2$, respectively. Let $f^z$ be the $z$-section of $f$, i.e., $f^z(y)\eqdef f(y,z)$ (the $z$-section $g^z$ of $g$ is defined similarly) and note that if $f^{z_1}\in \F_a$ and $g^{z_2}\in \G_b$, then $\psi_{a,b}(f^{z_1},g^{z_2})$ is well defined. In addition, let $\bar{f}(y)\eqdef\sup_{z\in \Z_1}\abs{f(y,z)}$ and $\bar{g}(y)\eqdef\sup_{z\in \Z_2}\abs{g(y,z)}$.

      \begin{lemma}
      \label{lemma:psi_dep}
      Suppose that $\{Y_{n,i}\}$ is conditionally $(\F,\G,\psi)$-dependent given $\{\C_n\}$ with the dependence coefficients $\{\theta_n\}$. Suppose further that $f^{z_1}\in \F_a$ and $g^{z_2}\in\G_b$ for all $z_j\in \Z_j$, $f$ and $g$ are continuous in the second arguments, and the function $F(z_1,z_2)\eqdef\psi_{a,b}(f^{z_1},g^{z_2})$ is continuous on $\Z_1\times \Z_2$.\footnote{
        Note that the continuity of $F$ implies that it is Borel measurable. Moreover, if $\Z_j=\Z_{j,1}\times \Z_{j,2}$, $j=1,2$, where each $\Z_{j,k}$ is a separable metric space, the supremum of $F$ taken over $\Z_{1,1}$ and $\Z_{2,1}$ is also Borel measurable. The last observation is essential for other result presented in this section.
      } If $Z_1$ and $Z_2$ are $\C_n$-measurable, and $\E[\bar{f}^2(Y_{n,A})+\bar{g}^2(Y_{n,B})]<\infty$ for $(A,B)\in \P_n(a,b;s)$ with
      $s>0$, then
      \[
        \abs{\Cov\left(f(Y_{n,A},Z_1),g(Y_{n,B},Z_2)\mid \C_n\right)}\le F(Z_1,Z_2)\theta_{n,s} \qtext{a.s.}
      \]
      \end{lemma}
    inherits: ["Definition A.1"]
    depends_on: []
    readings: []
  - label: "Assumption A.1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption} The triangular array  $\{Y_{n,i}\}$ is conditionally $(\F,\G,\psi)$-dependent given $\{\C_n\}$ with the dependence coefficients $\{\theta_n\}$ satisfying the following conditions.
      \label{assu:psi_dep_gen}
      \begin{enumerate}[leftmargin=*]
        \item[(a)] $\F$ and $\G$ are stable under multiplication by constants, that is, if $f\in \F$, $g\in \G$ and $c\in \R$, then $cf\in \F$ and $cg\in \G$.
        \item[(b)] If $f\in \F_a, g\in \G_b$ and $c_1,c_2\in \R$, then $\psi_{a,b}(c_1f,c_2g)=\abs{c_1c_2}\cdot \psi_{a,b}(f,g)$.
      \end{enumerate}
      \end{assumption}
    inherits: ["Definition A.1"]
    depends_on: []
    readings: []
  - label: "Transform notation"
    kind: "definition"
    source: "own"
    statement: |
      Consider measurable functions $f:\R^{v\times a}\to \R$ and $g:\R^{v\times b}\to \R$ such that $f\notin \F_a$ and $g\notin \G_b$, and define
      \begin{equation}
      \label{eq:xi_zeta}
        \xi\eqdef f(Y_{n,A}) \qtext{and}\quad \zeta\eqdef g(Y_{n,B}).
      \end{equation}
      Let $\mu_{\xi,p}\eqdef\norm{\xi}_{\C_n,p}$ and $\mu_{\zeta,p}\eqdef\norm{\zeta}_{\C_n,p}$, $p>0$, and let $\varphi_K$ with $K\in [0,\infty)$ denote the element-wise censoring function, i.e., for an indexed family of real numbers $\mathbf{x}=(x_i)_{i\in I}$,
      \begin{equation}
      \label{eq:censoring_fn}
        [\varphi_K(\mathbf{x})]_i=(-K)\vee(K\wedge x_i), \quad i\in I,
      \end{equation}
      where $[A]_i$ denotes the $i$-th element of an indexed family $A$. Finally, we define
      \[
        \underline{\theta}_{n,s}=\theta_{n,s}\wedge 1 \qtextq{and} \overline{\theta}_{n,s}=\theta_{n,s}\vee 1.
      \]
    inherits: ["Definition A.1"]
    depends_on: []
    readings: []
  - label: "Theorem A.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
      \label{thm:cov_ineq1}
      Suppose that Assumption \ref{assu:psi_dep_gen} holds, and let $f$, $g$, $\xi$, and $\zeta$ be as in \eqref{eq:xi_zeta}. Suppose further that
      \begin{enumerate}[label=\textnormal{(\roman*)},leftmargin=*,align=left]
        \item $\mu_{\xi,p}< \infty$ and $\mu_{\zeta,q}< \infty$ a.s.\ for some
      $p,q>1$ with $p^{-1}+q^{-1}<1$;
        \item $\varphi_K\circ f\in \F_a$ and $\varphi_K\circ g \in \G_b$ for all $K\in (0,\infty)$;
        \item $(K,L)\mapsto \psi_{a,b}(\varphi_K\circ f, \varphi_L\circ g)$ is continuous on $(0,\infty)^2$.
      \end{enumerate}
      Then
      \begin{equation}
      \label{eq:cov_ineq1}
        \absin{\Cov(\xi,\zeta\mid \C_n)}\le \left(\overline{\theta}_{n,s} \overline{\psi}_{a,b}(\mu_{\xi,p},\mu_{\zeta,q})+16\mu_{\xi,p}\mu_{\zeta,q}\right)\underline{\theta}_{n,s}^{1-\frac{1}{p}-\frac{1}{q}} \qtext{a.s.},\footnote{
          Following convention, we take $0 \cdot \infty$ to be $0$ throughout this paper.
        }
      \end{equation}
      where for $z_1,z_2\in (0,\infty)$,
      \[
        \overline{\psi}_{a,b}(z_1,z_2)\eqdef \sup_{K,L\ge 1}(KL)^{-1}\psi_{a,b}(\varphi_{Kz_1}\circ f,\varphi_{Lz_2}\circ g).
      \]
      \end{theorem}
    inherits: ["Assumption A.1"]
    depends_on: ["Transform notation"]
    readings: []
  - label: "Corollary A.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{corollary}\label{cor:cov_ineq_simple}
      Suppose that the assumptions of Theorem \ref{thm:cov_ineq1} hold. Then
      \[
        \absin{\Cov(\xi,\zeta\mid \C_n)}\le (\overline{\theta}_{n,s} \check{\psi}_{a,b} + 16) \mu_{\xi,p}\mu_{\zeta,q}\underline{\theta}_{n,s}^{1-\frac{1}{p}-\frac{1}{q}} \qtext{a.s.},
      \]
      where
      \[
        \check{\psi}_{a,b} \eqdef \sup_{K,L\in (0,\infty)}(KL)^{-1}\psi_{a,b}(\varphi_K\circ f,\varphi_L\circ g).
      \]
      \end{corollary}
    inherits: ["Assumption A.1"]
    depends_on: ["Theorem A.1"]
    readings: []
  - label: "Theorem A.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
      \label{thm:cov_ineq2}
      Suppose that Assumption \ref{assu:psi_dep_gen} holds, and let $f$, $g$, $\xi$, and $\zeta$ be as in \eqref{eq:xi_zeta}. Suppose further that
      \begin{enumerate}[label=\textnormal{(\roman*)},leftmargin=*,align=left]
        \item the functions $f$ and $g$ are continuous, and
        \item $\mu_{\xi,p}< \infty$ and $\mu_{\zeta,q}< \infty$ a.s.\ for some
      $p,q>1$ s.t.\ $p^{-1}+q^{-1}<1$.
      \end{enumerate}
      Furthermore, there exist increasing continuous functions $h_1,h_2:[0,\infty] \to [0,\infty]$ such that
      \begin{enumerate}[resume,label=\textnormal{(\roman*)},leftmargin=*,align=left]
        \item $\gamma_1\eqdef\max_{i\in A}\max_{1\le k\le v}\normin{h_1^{-1}(\absin{[Y_{n,i}]_k})}_{\C_n,p}< \infty$ a.s.\ and \\
        $\gamma_2\eqdef\max_{i\in B}\max_{1\le k\le v}\normin{h_2^{-1}(\absin{[Y_{n,i}]_k})}_{\C_n,q}< \infty$ a.s.;
        \item $f_K\eqdef \varphi_{K_1}\circ f\circ\varphi_{h_1(K_2)}\in \F_a$ and $g_K\eqdef \varphi_{K_1}\circ g\circ\varphi_{h_2(K_2)}\in \G_b$, for all $K\in (0,\infty)^2$;
        \item $(K,L)\mapsto\psi_{a,b}(f_K,g_L)$ is continuous on $(0,\infty)^4$.
      \end{enumerate}
      Then
      \begin{equation}
      \label{eq:cov_ineq2}
        \absin{\Cov(\xi,\zeta\mid \C_n)}\le \left(\overline{\theta}_{n,s}\widetilde{\psi}_{a,b}(\mu_{\xi,p},\mu_{\zeta,q},\gamma_1,\gamma_2)+16(abv^2+1)\mu_{\xi,p}\mu_{\zeta,q}\right)\underline{\theta}_{n,s}^{1-\frac{1}{p}-\frac{1}{q}} \qtext{a.s.},
      \end{equation}
      where for $(z_j,w_j)\in (0,\infty)^2$, $j=1,2$,
      \[
        \widetilde{\psi}_{a,b}(z_1,z_2,w_1,w_2)\eqdef \sup_{K,L\ge 1}(KL)^{-1}\psi_{a,b}(f_{(Kz_1,Kw_1)},g_{(Lz_2,Lw_2)}).
      \]
      \end{theorem}
    inherits: ["Assumption A.1"]
    depends_on: ["Transform notation"]
    readings: []
  - label: "Corollary A.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{corollary}
      \label{corr:cov_ineq_prod}
      Let $\{Y_{n,i}\}$ be an array of random variables satisfying Assumption \ref{assu:psi_dep}, $\xi=\prod_{i\in A} Y_{n,i}$, and $\zeta=\prod_{i\in B} Y_{n,i}$. Let $\{p_i:i\in A\}$ and $\{q_i:i\in B\}$ be collections of positive numbers such that $p^{-1}+q^{-1}<1$, where $p\eqdef\left(\sum_{i\in A}1/p_i\right)^{-1}$ and $q\eqdef\left(\sum_{i\in B}1/q_i\right)^{-1}$. Suppose that
      $\norm{Y_{n,i}}_{\C_n,p^*}+\norm{Y_{n,j}}_{\C_n,q^*}<\infty$ a.s.\ for $p^*=\max_{i\in A} p_i$, $q^*=\max_{i\in B}q_i$ and all $i\in A$, $j\in B$. Then
      \[
        \absin{\Cov(\xi,\zeta\mid \C_n)}\le 2\overline{\theta}_{n,s}(C+16)\times ab\left(\pi_1+\tilde{\gamma}_1\right)\left(\pi_2+\tilde{\gamma}_2\right)\underline{\theta}_{n,s}^{1-\frac{1}{p}-\frac{1}{q}} \qtext{a.s.},
      \]
      where
      \begin{align*}
        &\pi_1=\prod_{i\in A}\norm{Y_{n,i}}_{\C_n,p_i}, \quad \tilde{\gamma}_1=\max_{i\in A}\norm{Y_{n,i}^{a-1}}_{\C_n,p}, \\
        &\pi_2=\prod_{i\in B}\norm{Y_{n,i}}_{\C_n,q_i}, \quad \tilde{\gamma}_2=\max_{i\in B}\norm{Y_{n,i}^{b-1}}_{\C_n,q},
      \end{align*}
      and $C>0$ is the constant in Assumption \ref{assu:psi_dep}.
      \end{corollary}
    inherits: ["Assumption 2.1"]
    depends_on: ["Theorem A.2"]
    readings: []
  - label: "CLT proof notation"
    kind: "definition"
    source: "own"
    statement: |
      For each $p \ge 1$,
      \[
        \mu_{n,p} \eqdef 1\vee \max_{i \in N_n} \left(\E[|Y_{n,i}|^p \mid \C_n]\right)^{1/p}, \quad \overline{\theta}_n\eqdef\max_{s\ge 1}\overline{\theta}_{n,s}, \qtextq{and} \tilde S_n \eqdef \sum_{j \in N_n} \tilde Y_{n,j},
      \]
      where $\tilde Y_{n,j} = Y_{n,j}/\sigma_n$, assuming that $\sigma_n>0$ a.s. Define
      \begin{equation}
      \label{eq:H}
        \quad H_n(s,m) = \left\{(i,j,k,l) \in N_n^4: j \in N_n(i;m),l \in N_n(k;m), d_n(\{i,j\},\{k,l\}) = s \right\}.
      \end{equation}
    inherits: ["Assumption 3.3"]
    depends_on: []
    readings: []
  - label: "Lemma A.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
        \label{lemma:CLT}
        Suppose that Assumption \ref{assu:psi_dep} holds, and that $\E[Y_{n,i}\mid \C_n]=0$ a.s. Let $g: \R \rightarrow \R$ be a twice continuously differentiable bounded function with bounded derivatives. Then there exists a constant $C>0$ such that for any positive integer $m_n$ and any $n \ge 1$,
        \begin{equation}
          |\E[g'(\tilde S_n)-\tilde S_n g(\tilde S_n)\mid \C_n]| \le \bar \Delta_n(g) + \frac{C n \overline{\theta}_n \| g''\|_\infty\mu_{n,p}^3}{\sigma_n^3} \sum_{s\ge 0} c_n(s,m_n;1) \theta_{n,s}^{1-(3/p)} \qtext{a.s.},
        \end{equation}
        where
        \begin{align*}
          \bar \Delta_n(g)&= \frac{C\sqrt{n\overline{\theta}_n}\|g'\|_\infty \mu_{n,p}^2}{\sigma_n^2}\sqrt{\sum_{s\ge 0}c_n(s,m_n;2) \theta_{n,s}^{1-(4/p)}}\\
          &\quad + C n^2\overline{\theta}_n\left( \frac{\|g'\|_\infty \mu_{n,p}^2}{\sigma_n^2} \theta_{n,m_n}^{1-(2/p)} + \frac{\left( \|g\|_\infty + \sigma_n^{-1}\|g'\|_\infty\right)\mu_{n,p}}{\sigma_n} \theta_{n,m_n}^{1-(1/p)}\right).
        \end{align*}
      \end{lemma}
    inherits: ["Assumption 2.1"]
    depends_on: ["Network statistics", "CLT proof notation"]
    readings:
      - choice: 'the moment order p in the bound'
        reading: 'p > 4, as in Assumption 3.3'
        evidence: 'the exponents 1-(4/p) and the definition of mu_{n,p} presuppose it'
      - choice: 'which moments are finite and whether sigma_n is positive'
        reading: 'mu_{n,p} finite and sigma_n > 0 a.s.'
        evidence: 'the definitions before the lemma assume sigma_n > 0'
  - label: "Lemma A.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
        \label{lemma:Berry-Esseen}
        Suppose that Assumption \ref{assu:psi_dep} holds, and that $\E[Y_{n,i}\mid \C_n]=0$ a.s. Then there exists $C>0$ such that for all $n \ge 1$,
        \begin{align*}
           \sup_{t \in \R}\,\left|\PM\left\{\tilde S_n \le t\mid \C_n\right\} - \Phi(t)\right|&\le C \sqrt{n\overline{\theta}_n} \left(\frac{\mu_{n,p}}{\sigma_n}\right)^{3/2} \sqrt{\sum_{s\ge 0} c_n(s,m_n;1) \theta_{n,s}^{1-(3/p)}} \\
          &\quad+ C \sqrt{n\overline{\theta}_n} \left(\frac{\mu_{n,p}}{\sigma_n}\right)^2\sqrt{\sum_{s\ge 0} c_n(s,m_n;2) \theta_{n,s}^{1-(4/p)}}\\
          &\quad + C n^2 \overline{\theta}_n\left(\frac{ \mu_{n,p}^2}{\sigma_n^2} \theta_{n,m_n}^{1-(2/p)} + \frac{\mu_{n,p}}{\sigma_n}\left(1+\frac{1}{\sigma_n}\right) \theta_{n,m_n}^{1-(1/p)}\right) \qtext{a.s.},
        \end{align*}
        where $\Phi$ denotes the distribution function of $\mathcal{N}(0,1)$.
      \end{lemma}
    inherits: ["Assumption 2.1"]
    depends_on: ["Network statistics", "CLT proof notation", "Lemma A.2"]
    readings:
      - choice: 'the sequence m_n, not named in the statement'
        reading: 'any positive integers m_n, with C not depending on them'
        evidence: 'Lemma A.2, which it applies, is stated for any positive integer m_n'
  - label: "Lemma B.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
      \label{lemma:prob_bound}
      For each $n \ge 2$, $s=0,\ldots,n$, $i = 1,\ldots,n$, and $\lambda>0$,
      \begin{equation}
      \label{eq:prob_bd}
        \PM\left\{|N_n^\partial(i;s)| \le a_s (\log n) (\pi_n \vee 1)^s \mid \varphi_n\right\} \ge 1 - s \exp \left(- \frac{1}{2}\frac{\lambda^2}{1 + \lambda/(3 \sqrt{\log n})} \right),
      \end{equation}
      where $a_s$ satisfies the recurrence formula as follows: for $s=1,\ldots,n$,
      \begin{equation}
      \label{eq:recur}
        a_s = a_{s-1} + \frac{\lambda \sqrt{a_{s-1}}}{\sqrt{(\pi_n \vee 1)^s \log n}},
      \end{equation}
      starting with $a_0 = 1$.
      \end{lemma}
    inherits: ["Network formation model"]
    depends_on: []
    readings: []
  - label: "Lemma B.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
      \label{lemma:aux34}
      For each $k >0$,
      \begin{align*}
        &\PM\left\{\delta_n^\partial(s;k) > \left(5.7 s^2 (\pi_n \vee 1)^s \log n \right)^k, \text{ for some } 1 \le s \le n\right\} \le n^{-1.3}, \text{ and } \\
        &\PM\left\{\delta_n(s;k) > \left(3 s(s+1)^2 (\pi_n \vee 1)^s \log n \right)^k, \text{ for some } 1 \le s \le n\right\} \le n^{-1.3},
      \end{align*}
      where
      \[
        \delta_n(s;k) = \frac{1}{n}\sum_{i \in N_n} |N_n(i;s)|^k.
      \]
      \end{lemma}
    inherits: ["Network formation model"]
    depends_on: ["Lemma B.1"]
    readings: []
symbols:
  - name: 'theta_{n,s}'
    meaning: 'dependence coefficients, C_n-measurable, theta_{n,0} = 1 (Definition 2.2)'
  - name: 'overline theta_{n,s}, underline theta_{n,s}'
    meaning: 'theta_{n,s} max 1 and min 1 (Appendix A); overline theta_n is the maximum over s >= 1 of the former (CLT proof)'
  - name: 'delta_n(s;k), delta_n(b_n)'
    meaning: 'averages over balls N_n(i;s), not over shells; delta_n^partial is the shell average'
  - name: 'sigma_n^2'
    meaning: 'Var(S_n | C_n), not divided by n'
  - name: 'psi_{a,b}'
    meaning: 'nonrandom functional of the two test functions; a and b are the set sizes'
```

## Findings

### 1. The proof of Theorem 3.2 needs `n² θ_{n,m}^{1−2/p} / σ² → 0` (moderate)

Lemma A.3 bounds the Kolmogorov distance by three groups of terms. The third group is
`C n² θ̄ (μ²/σ²) θ_{m}^{1−2/p} + C n² θ̄ (μ/σ)(1 + 1/σ) θ_{m}^{1−1/p}`. The first of these comes from
`R_{n,2}` (the pairs at distance more than `m` in `1 − ∑ E ξ η`). The last condition of
Assumption 3.4 controls only `n² θ_m^{1−1/p}/σ → 0`, and the paper gives no argument for the other
term.

**For `p ≥ 6` it follows from Assumption 3.4** (checked by hand, not in Lean). At `s = 0` the shell
`N^∂(i; 0)` is `{i}`, so `c_n(0, m; 1) ≥ 1`, and `θ_{n,0} = 1`. The `k = 1` condition then gives
`n/σ³ → 0`, and in particular `σ → ∞`. Put `B = n² θ_m^{1−1/p}/σ`, which tends to 0. Then

`n² θ_m^{1−2/p}/σ² = B^{(p−2)/(p−1)} (n²/σ^p)^{1/(p−1)}`, and `n²/σ^p = (n/σ³)² σ^{6−p}`,

which tends to 0 when `p ≥ 6`. The same identity shows that the condition follows whenever `n²/σ^p`
is bounded.

**For `4 < p < 6` the rates do not supply it.** Write `θ_m = n^{−a}` and `σ = n^{b}`. For any `b`
with `1/3 < b < 2/p`, an interval of `a` makes the controlled term vanish and the `R_{n,2}` term
diverge. For `p = 5`, `a = 43/20`, `b = 17/50` gives exponents −0.06 and +0.03. This is a gap in the
proof: these are rates, not an array for which the theorem fails, and no counterexample is known.
`clt` adds the condition as the hypothesis `h2`.

**Condition ND.** Condition ND(a) is `θ_{n,mₙ}^{1−1/p} = o(n^{−3/2})`, and no part of Condition ND
bounds `σₙ`. The bound `σₙ ≥ c√n` is a separate assumption in the text after Assumption 3.4. With
it, `n²/σ^p ≤ c^{−p} n^{2−p/2} → 0` for every `p > 4`, so Condition ND together with `σₙ ≥ c√n`
gives the missing condition. (An earlier version of this note attributed `σₙ ≥ c√n` to
Condition ND(a).)

The tests `test_added_clt_hypothesis_exponents`,
`test_added_clt_hypothesis_only_needed_below_six`, and `test_missing_rate_identity` check the
exponents exactly, for power rates.

### 2. Theorem 3.1 and Proposition 3.1 omit pairs of disconnected nodes (minor)

Section 4 says that `dₙ(i, j) = ∞` when `i` and `j` are disconnected. Such a pair is in no shell
`N^∂(i; s)` with `s` finite, so the sum in Assumption 3.2 does not count it. The proof of
Theorem 3.1 writes the variance as a diagonal part plus a sum over finite shells, and so drops these
pairs.

Witness: the empty graph on `n` nodes, `Yᵢ = V` for all `i` with `V = ±1` with probability 1/2
each, `θ_{n,s} = 1`, and `C = 1`. Any two bounded functions satisfy `|Cov(f(Y_A), g(Y_B))| ≤ ‖f‖ ‖g‖`,
so Assumption 2.1 holds. Assumption 3.1 holds, and `δ^∂(s) = 0` for `s ≥ 1`, so Assumption 3.2 holds.
But `E|n⁻¹ ∑ Yᵢ| = 1`, and `Var(n⁻¹ ∑ g(Yᵢ)) = 1` for `g` the clip to `[−1, 1]`. The witness is
checked by hand and in `test_disconnected_network_counterexample`, not in Lean.

Reading taken: every pair of nodes is at a finite distance and is counted in some shell. The paper
supports it by calling `dₙ` a metric (Section 2.1) and by the proof just described. The printed
results are repaired by including `s = ∞` in the sums, or by requiring zero covariance between
components. In Lean `d` is `ℕ`-valued, so an unreachable pair must be given a finite distance and
enters the sums; for disconnected networks this is a stronger hypothesis than the printed one.
The verdicts stay `partialProof`, since no Lean counterexample is given.

The bound of `R_{n,1}` in Lemma A.2 has the same omission: quadruples at infinite set distance are in
no `H_n(s, m)`. We have no counterexample to Theorem 3.2 from it.

### 3. The triple count in Lemma A.2 misses a factor 2 (nit)

In the `A_{n,2}` bound the triples `(i, j, k)` with `j, k ∈ N(i; m)` and `d(k, {i, j}) = s` are
counted by `∑ᵢ ∑_{k∈N^∂(i;s)} |N(i;m) ∖ N(k;s−1)|`. That counts only triples where the distance is
attained at `i`; those attained at `j` need a second, symmetric term. The 3-node path with
`m = 2, s = 1` has 10 triples against a printed count of 8 (`test_triple_count_needs_factor_two`).
`sumTriple_le` proves an upper bound with the factor 2; it does not show that the factor is needed.
The factor is absorbed by the constant `C`.

### 4. Slips in the proofs (nit)

Proof of Lemma A.2:

* The `R_{n,1}` bound uses `θ_{n,m}` where `θ_{n,s}` is meant.
* The `A_{n,2}` bound carries `|N^∂(i;s)|^{1−3/p}`; the exponent belongs on `θ`.
* The `|H_n(s,m)|` display has `δ^∂(s; α/(1−α))` for `α/(α−1)`.
* The `|H_n(s,m)|` count really gives `aᵢₖ aₖᵢ` (with `aᵢₖ = |N(i;m) ∖ N(k;s−1)|`) rather than
  `aᵢₖ²`; the printed bound still holds by `ab ≤ (a² + b²)/2` and symmetry (as in `sumQuad_le`).
* It applies Corollary A.2, which covers products over node sets, to `|Yᵢ|Yⱼ` and to squares `Yᵢ²`.
  These need Theorem A.2.

Proof of Lemma A.3:

* It applies Lemma A.2, stated for twice continuously differentiable `g`, to the Stein solution of a
  piecewise linear `h`, whose second derivative jumps. The Taylor step needs only a Lipschitz `g'`.
* The bound on `Δ_n(h)` carries both `‖g''‖` and `1/ε`, although `‖g''‖ ≤ 2/ε` already supplies the
  `1/ε`. The final bound is right.
* The ramps are said to be linear on `[x, x + ε]` and `[x − ε, x]`, for `[t, t + ε]` and `[t − ε, t]`.

Proof of Theorem 3.1: `Lip(ψ_k) = 1` should read `Lip(φ_k) = 1`.

### 5. Corollary A.1 says nothing under Assumption 2.1(a) (remark)

The corollary's constant is `ψ̌ = sup_{K,L>0} (KL)⁻¹ ψ(φ_K ∘ f, φ_L ∘ g)`. For identity transforms
and `ψ` equal to the bound in Assumption 2.1(a), this is `sup C(K+1)(L+1)/(KL) = ∞`. The corollary is
true but empty in that case. No universal constant repairs the form `c μ_ξ μ_ζ θ^{1−2/p}`: with
`Y₁ = Y₂ = εV`, `V` Rademacher, `θ = ε²`, and `C = 1`, the covariance is `ε²` while
`μ_ξ μ_ζ θ^{1−2/p} = ε^{4−4/p}`. Theorem A.1, whose constant depends on the moments, is not affected,
and it is what the CLT proof cites. Checked by hand. This is a remark, since the corollary is not
false.

### 6. Other remarks

* `θ̄_n` is bounded by Assumption 2.1(b), so it is a constant in the rates (`hΘ`).
* `σₙ → ∞` is not a hypothesis of `clt`, and `clt` asks only for `mₙ ≥ 1`, not `mₙ → ∞`.
* The Lean Kolmogorov bound is `2√W₁` (PaperLib's smoothing inequality), so each term of
  Lemma A.3 appears under a square root. The rate is worse than the paper's; the CLT is not
  affected.
* Stein's method is applied through the Stein solutions of 1-Lipschitz test functions
  (`wasserstein_le_of_approxLocalDep`), not the paper's `C²` functions `g` and ramp functions
  `h_±`.
* The LLN proof bounds the diagonal by `4nk²`; Lean keeps the pairs at distance 0 explicit as
  `δ^∂(0)`, which is at most 1 when distance 0 forces equality (`deltaShell_zero_le_one`).

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 3.2 (`clt`, `clt_of_raw`) | `h2`: `n² θ_{n,mₙ}^{1−2/p}/σₙ² → 0` | the `R_{n,2}` term | omitted by the paper (finding 1); implied by Assumption 3.4 for `p ≥ 6` |
| Theorem 3.1, Proposition 3.1, Theorem 3.2 (`clt`) | `dₙ ≤ Dₙ`, with `dₙ` valued in `ℕ` | the sums over `s` become finite sums, and every pair is in a shell | no restriction for a connected network; for a disconnected one, it adds the unreachable pairs to the rate sums, which the paper omits (finding 2) |
| Theorem 3.2 (`clt`), `sumTriple_le`, `sumQuad_le` | `dₙ` symmetric | the counts recentre at another node | implied by the setting |
| Theorem 3.1, Proposition 3.1 | `dₙ i j = 0 → i = j` | the diagonal is of order `n` | implied by the setting |
| Theorem 3.1, Proposition 3.1 | `Nₙ → ∞` for the number of nodes | the paper indexes by `n` itself | implied by the setting |
| Theorem 3.2, Lemmas A.2 and A.3 | `σₙ > 0` for every `n` | `Sₙ/σₙ` | stated elsewhere in the paper (Appendix A, a.s.) |
| Theorems 3.1 and 3.2, Lemmas A.2 and A.3, Corollary A.2 | `E\|Y\|^p ≤ M` with one constant `M` (`MomentBound`) | Assumptions 3.1 and 3.3 give a bound that is random through `𝒞ₙ` | unconditional reading |
| Theorem 3.2 | `θ_{n,s} ≤ Θ` with one constant `Θ` | Assumption 2.1(b) gives an a.s. bound | unconditional reading |
| All results on arrays except Definition 2.2, Assumption 2.1, and Lemma 2.1 | each `Yᵢ` measurable | integrals | regularity |
| Theorem 3.2, covariance bounds | `C ≥ 0`, `θ ≥ 0`, and `M ≥ 0` | signs | implied by the setting |

`θ'_{n,0} = 1` (`thetaPrime`) is the paper's convention for the `s = 0` terms.

## What is formalized

| Paper label | What Lean proves | Verdict | Declaration |
|---|---|---|---|
| Definition 2.2, Assumption 2.1 | ψ-dependence with `ψ_{a,b}(f,g) ≤ C ab (‖f‖∞ + Lip f)(‖g‖∞ + Lip g)`, unconditional, scalar, Lipschitz in ℓ¹ | partialProof (remark) | `IsPsiDependent` |
| Lemma 2.1 | `cᵢ Yᵢ` with deterministic `\|cᵢ\| ≤ 1` is ψ-dependent with the same `θ` | partialProof (remark) | `Witness.isPsiDependent_smul` |
| Theorem 3.1 | `E\|n⁻¹ ∑ (Yᵢ − E Yᵢ)\| → 0`; a finite bound for every censoring level `K ≥ 1` | partialProof (minor) | `lln`, `lln_bound` |
| Proposition 3.1 | `Var(n⁻¹ ∑ g(Yᵢ)) → 0` for bounded Lipschitz `g`; the variance display | partialProof (minor) | `lln_lipschitz`, `variance_sum_comp_le` |
| Theorem 3.2 | uniform Kolmogorov convergence, unconditional and scalar, with the added hypothesis `h2` | partialProof (moderate) | `clt`, `clt_of_raw` |
| Corollary A.2 | the case `a = b = 2` with an unspecified constant depending only on `(C, M, p)`; a bound of the same shape for `\|Yᵢ\|Yⱼ` against `Y_k` | partialProof (remark) | `exists_abs_pcov_quad_le`, `abs_pcov_triple_le` |
| Lemma A.2 | a four-term `W₁` bound; the triple sum with factor 2; the weighted quadruple sum behind eq. (A.13) | partialProof (nit) | `wasserstein_le`, `wasserstein_le_of_approxLocalDep`, `sumTriple_le`, `sumQuad_le` |
| Lemma A.3 | `sup_t \|P(S/σ ≤ t) − Φ(t)\| ≤ 2√B` with `B` the bound of `wasserstein_le` | partialProof (remark) | `kolmogorov_le` |

Substitutes tagged on results that are not formalized:

| Paper label | What the tagged declaration is | Verdict | Declaration |
|---|---|---|---|
| Condition ND | the statistic `c_n(s, m; k)` and the Hölder step `∑ᵢ ∑_{k∈N^∂(i;s)} \|N(i;m)∖N(k;s−1)\|^q ≤ n c_n(s,m;q)` | notFormalized (remark) | `cn`, `shellCount_le_cn` |
| Corollary A.1 | bounds of the type of Theorem A.1 for `\|Cov(Yᵢ, Yⱼ)\|` and `\|Cov(Yᵢ, g(Y_B))\|`, with their own constants | notFormalized (remark) | `abs_pcov_pair_le`, `abs_pcov_far_le` |

Lemmas A.2 and A.3 are stated in Lean with the raw triple and quadruple sums, not with `c_n`;
`clt` passes from one to the other. The raw sums can be smaller than the `c_n` terms. The grade
"weaker" below refers to the rate and to the class of functions `g`, with the paper's `C` read as
an unspecified constant.

The explicit constant in `abs_pcov_quad_le`, which the proof of Lemma A.2 uses, neither implies nor
follows from the one printed in Corollary A.2. For equal moment orders the printed bound is at most
`8 (C + 16) (M^{2/p} + M^{1/p})² θ̄ θ̲^{1−4/p}`, so for `i ≠ j` and `k ≠ l` the tagged
`exists_abs_pcov_quad_le` is a weaker form of the corollary. It also covers `i = j` and `k = l`,
which the corollary does not.

Witnesses: `Witness.isPsiDependent_of_iIndepFun` (independent variables are ψ-dependent with
`θ ≡ 0`), `Witness.rademacher_clt` (an i.i.d. Rademacher array on nodes pairwise at distance 2
satisfies all the hypotheses of `clt_of_raw` jointly), `WitnessApplied.clt_model` (the same array
satisfies all the hypotheses of `clt`: `c_n(0, 1; k) = 1`, the rate sums are `1/√(n+1)` and
`1/(n+1)`, and the far terms are 0), and the other theorems of `WitnessApplied`. Every witness has
`θ ≡ 0`, so none exercises a positive coefficient, and `clt_model` has `mₙ = 1`.

### Verdict and severity changes, 2026-12-21

| Label | Old | New | Reason |
|---|---|---|---|
| Theorem 3.2 | conditional (moderate) | partialProof (moderate) | `clt` is unconditional and scalar, with deterministic `M`, `θ`, and `mₙ`; that is weaker than the paper's a.s. conditional statement, beside the added `h2` |
| Condition ND | partialProof (remark) | notFormalized (remark) | none of ND(a), (b), or (c) is stated in Lean; the aliases are the statistic `c_n` and a fact about it |
| Corollary A.1 | partialProof (remark) | notFormalized (remark) | the aliases are bounds of the type of Theorem A.1 with their own constants, not cases of the corollary |
| Theorem 3.1 | partialProof (remark) | partialProof (minor) | the printed statement fails on disconnected networks (finding 2) |
| Proposition 3.1 | partialProof (remark) | partialProof (minor) | the same gap (finding 2) |

Also on 2026-12-21, the alias `cor_A_2_quad` moved from `abs_pcov_quad_le` to the new
`exists_abs_pcov_quad_le`; the verdict of Corollary A.2 did not change.

## What is not formalized, and why

* Conditioning on `𝒞ₙ` and vector-valued `Y` (`v > 1`). Everything is unconditional and scalar.
  A conditional version would rerun the same arguments under a regular conditional distribution.
* The general covariance inequalities (Theorems A.1 and A.2, Corollary A.1, Definition A.1,
  Lemma A.1, Assumption A.1). Only the instances used by the CLT are proved: single coordinates, and
  the products `|Yᵢ|Yⱼ` and `YᵢYⱼ`.
* Condition ND as a set of rate conditions, and Condition NF with Lemma 3.1 and Lemmas B.1 and B.2
  (random graphs). `clt` is stated with Assumption 3.4 in its `c_n` form.
* Assumptions 3.1 to 3.4 have no declaration of their own; they are hypotheses of `lln` and `clt`.
* Section 4 (HAC: Assumptions 4.1 and 4.2, Propositions 4.1 to 4.3). Not attempted.
* The Section 2 examples (Definition 2.1, Propositions 2.1 to 2.5, Corollary 2.1: embeddings, mixing,
  functional-causal models, association). Not attempted.
* The claim that Assumption 3.4 gives `h2` for `p ≥ 6` (finding 1) and the counterexample for
  disconnected networks (finding 2). Both are checked by hand and, in part, in Python.

## Upstream search

Searched by the re-derivation reviewer with `scripts/find-upstream.py` on 2026-12-21; logs
`~/data/experiment-lib/logs/upstream-search/2026-12-21-kms-rederive-dep.txt`, `-other.txt`,
`-more.txt`, and `-assoc.txt` (same prefix). PaperLib paths are under
`.lake/packages/PaperLib/PaperLib/`.

* **ψ-dependence, network dependence, or a CLT of this paper's type:** absent outside this folder.
  Terms `Kojevnikov`, `network.?dependen(t|ce)`, `psi.?(weak.?)?dependen(t|ce)` (log `-dep`).
* **Doukhan–Louhichi weak dependence:** partial. `Probability/Ergodic/WeakDependence.lean` has
  coefficients indexed by a sequence, not by a network.
* **Covariance inequality under mixing (Proposition 2.2):** partial.
  `ProbabilityTheory.abs_covariance_le_four_mul_alphaMixing` in
  `Statistics/TimeSeries/MixingCovariance.lean` is unconditional and for bounded variables.
* **Associated variables (Proposition 2.5, Corollary 2.1):** partial.
  `Probability/Independence/NewmanInequality.lean` and `PositiveAssociation.lean`, found by title and
  not read in detail; no conditional form was found.
* **Embeddings (Proposition 2.1):** ingredients present. Mathlib's `cliqueNum`, and
  `Geometry/Euclidean/EquilateralSet/` for the equilateral dimension.
* **Random graphs (Lemma 3.1):** partial. `Probability/Combinatorics/ChungLu.lean` has degree
  concentration in the Chung–Lu model, not shell sizes in the paper's formation model.
* **Stable convergence (the remark after Theorem 3.2):** present, in
  `Probability/CentralLimitTheorem/StableConvergence.lean`. Not used.
* **Stein's method under local dependence:** present, and partial for our use.
  `Probability/SteinMethod/LocalDependence.lean` has
  `wassersteinEDist_one_localDependence_variance_le`, which needs exact local dependence and
  `E(∑ξ)² = 1`; ψ-dependence gives neither for the truncated neighbourhoods, so
  `wasserstein_le_of_approxLocalDep` is proved here (next section).
* **Smoothing from `W₁` to the Kolmogorov distance:** present and used,
  `abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein`.

### PaperLib and Ross's bound

PaperLib's `PaperLib/Probability/SteinMethod/LocalDependence.lean` has the local-dependence
Wasserstein bound:

* `ProbabilityTheory.IsLocalDependencyNeighborhood`, `localDepNeighborhoodSum`;
* `wassersteinEDist_one_localDependence_variance_le`: for centered `L⁴` summands with
  `E(∑ξ)² = 1`, `W₁ ≤ √(2/π) √Var(∑ ξᵢηᵢ) + ∑ E|ξᵢηᵢ²|` (Ross 2011, Theorem 3.5, in the
  Chen–Goldstein–Shao form, with constant `√(2/π)` in place of Ross's `√28/√π`);
* `wassersteinEDist_one_localDependence_l1_le` and the `_of_bdd` variants;
* the smoothing inequalities `kolmogorovSmirnovDist_gaussianReal_zero_one_le`, `_le_of_le`,
  `abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein`.

This formalization uses a variant, `wasserstein_le_of_approxLocalDep`
(`SteinBound.lean`), which drops exact local dependence and the normalization: it adds a term
`∑ᵢ Rᵢ` bounding `E[ξᵢ g(W − ηᵢ)]` over bounded 1-Lipschitz `g`, and a term `|1 − ∑ E ξᵢηᵢ|`.
That is the form ψ-dependence needs.

### Modules

| Module | Contents |
|---|---|
| `Truncation` | censoring `φ_K`, tail bounds, weighted AM–GM, the optimization over `K` (`le_of_forall_trunc`) |
| `Setting` | `pcov`, `LipOn`, `IsPsiDependent`, `MomentBound` |
| `Moments` | moment and tail-moment bounds for products of up to four coordinates |
| `Covariance` | covariance bounds in the cases used (`abs_pcov_pair_le`, `_triple_le`, `_quad_le`, `_far_le`) and `exists_abs_pcov_quad_le` (Corollary A.2, `a = b = 2`) |
| `SteinBound` | `wasserstein_le_of_approxLocalDep` |
| `BerryEsseen` | after Lemmas A.2 and A.3: `wasserstein_le`, `kolmogorov_le` |
| `Network` | `shell`, `outer`, `deltaShell`, `bigDelta`, `cn`; `shellCount_le_cn`, `sumTriple_le`, `sumQuad_le` |
| `CLT` | Theorem 3.2: `clt_of_keyBound_le`, `clt_of_raw`, `clt`; the constants `K3`, `K4` of `rho3_le_thetaPrime`, `rho4_le_thetaPrime` |
| `LLN` | Theorem 3.1 and Proposition 3.1: `variance_sum_comp_le`, `lln_bound`, `lln`, `lln_lipschitz` |
| `Witness` | `isPsiDependent_of_iIndepFun`, `isPsiDependent_smul` (Lemma 2.1), `rademacher_clt` |
| `WitnessApplied` | each main theorem applied to the Rademacher array, including `clt_model` |
| `Paper` | results index |

## Statement grades

From the back-translation review of 2026-12-21, by a reviewer who read only the Lean before
comparing with the outline. The entry for `cor_A_2_quad` was graded `drift` against the explicit
bound; it was restated afterwards, and its back-translation and grade below were written from the
new Lean statement by the agent that applied the fixes. A second reviewer then read it from the
Lean and agreed (`~/data/experiment-lib/logs/jrn-714/batch-1/new-statement-grades.md`).

```yaml
- alias: def_2_2
  label: Definition 2.2
  grade: weaker
  back_translation: |
    Definition (IsPsiDependent P Y d theta C). Data: a measure P on Omega (not required to be a
    probability measure), a family Y_i : Omega → R indexed by any set iota (no measurability
    required), any function d : iota x iota → N (no metric axioms), a sequence theta : N → R and
    a real C. The property: for all finite A, B of iota and every integer s ≥ 1 with d(i,j) ≥ s
    for all i in A, j in B; all f, g : R^iota → R and reals Mf, Lf, Mg, Lg with |f| ≤ Mf,
    |f(x)-f(y)| ≤ Lf * sum_{a in A} |x_a-y_a| (so f depends only on coordinates in A), and the
    same for g with B:
      |Cov(f(Y), g(Y))| ≤ C |A| |B| (Mf+Lf)(Mg+Lg) theta_s,
    where Cov(F,G) = int FG dP - (int F dP)(int G dP).
    Real-valued variables, no conditioning.
- alias: assumption_2_1
  label: Assumption 2.1
  grade: weaker
  back_translation: |
    The same definition as def_2_2 (IsPsiDependent). The only functional form present is
    psi_{a,b}(f,g) = C * a * b * (||f||_inf + Lip f)(||g||_inf + Lip g), with a = |A|, b = |B|,
    Lipschitz in the l1 distance on the coordinates, and ||.||_inf and Lip replaced by any upper
    bounds. C is a single real; no sign condition and no bound on theta are part of it.
    Only part (a) of the form of psi is encoded; no bound sup theta < infinity is part of the definition.
- alias: lemma_2_1
  label: Lemma 2.1
  grade: weaker
  back_translation: |
    Let P be any measure, Y_i real functions on Omega, and suppose (Y, d, theta, C) is
    psi-dependent (the property: for A, B at d-distance ≥ s ≥ 1 and bounded l1-Lipschitz f, g of
    the coordinates in A, B, |Cov(f(Y),g(Y))| ≤ C|A||B|(Mf+Lf)(Mg+Lg) theta_s). Let c_i be
    deterministic reals with |c_i| ≤ 1. Then (c_i Y_i) is psi-dependent with the same d, theta, C.
- alias: thm_3_1
  label: Theorem 3.1
  grade: weaker
  back_translation: |
    For each n let P_n be a probability measure, iota_n a finite node set of size N_n,
    d_n : iota_n^2 → N, Y_{n,i} real variables. Assume:
    (a) each Y_{n,i} is measurable with E|Y_{n,i}|^p ≤ M, for one p > 1 and one M over all n, i;
    (b) each array is psi-dependent with coefficients theta_{n,s} and one constant C for all n;
    (c) d_n(i,j) = 0 implies i = j;
    (d) d_n(i,j) ≤ D_n for some sequence D;
    (e) N_n → infinity;
    (f) N_n^{-1} sum_{s=1}^{D_n} delta_n(s) theta_{n,s} → 0, where
        delta_n(s) = N_n^{-1} sum_i #{k : d_n(i,k) = s}.
    Then E | N_n^{-1} sum_i (Y_{n,i} - E Y_{n,i}) | → 0.
- alias: thm_3_1_bound
  label: Theorem 3.1
  grade: side result
  back_translation: |
    One finite array: P a probability measure, N = |iota| ≥ 1, Y_i measurable with
    E|Y_i|^p ≤ M, p > 1, psi-dependent with (d, theta, C), d(i,j) ≤ D. For every K ≥ 1,
      E| N^{-1} sum_i (Y_i - E Y_i) |
        ≤ sqrt( (2 K^2 delta(0) + C (K+1)^2 sum_{s=1}^{D} delta(s) theta_s) / N ) + 2 K^{1-p} M,
    where delta(s) = N^{-1} sum_i #{k : d(i,k) = s}.
- alias: prop_3_1
  label: Proposition 3.1
  grade: weaker
  back_translation: |
    For each n: P_n a probability measure, iota_n finite of size N_n, Y_{n,i} measurable,
    psi-dependent with (d_n, theta_n, C), C common to all n; d_n(i,j) = 0 implies i = j;
    d_n ≤ D_n. Let g : R → R be measurable, |g| ≤ B, |g(x)-g(y)| ≤ L|x-y|. If N_n → infinity
    and N_n^{-1} sum_{s=1}^{D_n} delta_n(s) theta_{n,s} → 0, with
    delta_n(s) = N_n^{-1} sum_i #{k : d_n(i,k) = s}, then
      Var( N_n^{-1} sum_i g(Y_{n,i}) ) → 0.
- alias: prop_3_1_display
  label: Proposition 3.1
  grade: side result
  back_translation: |
    One finite array of size N (possibly 0): P probability, Y_i measurable, psi-dependent with
    (d, theta, C), d ≤ D. For g measurable with |g| ≤ B and L-Lipschitz,
      Var( sum_i g(Y_i) )
        ≤ N ( 2 B^2 delta(0) + C (B+L)^2 sum_{s=1}^{D} delta(s) theta_s ),
    where delta(s) = N^{-1} sum_i #{k : d(i,k) = s}.
- alias: thm_3_2
  label: Theorem 3.2
  grade: weaker
  back_translation: |
    For each n: P_n probability, iota_n finite with N_n nodes, d_n : iota_n^2 → N symmetric and
    bounded by D_n, Y_{n,i} measurable, E Y_{n,i} = 0, E|Y_{n,i}|^p ≤ M (one p > 4, M ≥ 0),
    psi-dependent with coefficients theta_{n,s} and one C ≥ 0; 0 ≤ theta_{n,s} ≤ Theta for all
    n, s. sigma_n > 0 with sigma_n^2 = E(sum_i Y_{n,i})^2, for every n. m_n ≥ 1 a sequence.
    Set theta'_{n,0} = 1 and theta'_{n,s} = theta_{n,s} for s ≥ 1, and define
      Delta_n(s,m;q) = N_n^{-1} sum_i ( max_{k : d(i,k)=s} #{j : d(i,j) ≤ m, d(k,j) ≥ s} )^q
                       (max over the empty set = 0),
      delta_n(s;q) = N_n^{-1} sum_i #{k : d(i,k)=s}^q,
      c_n(s,m;k) = inf_{a>1} Delta_n(s,m;ka)^{1/a} delta_n(s;a/(a-1))^{1-1/a}.
    Assume, as n → infinity:
      (1) (N_n / sigma_n^3) sum_{s=0}^{D_n} c_n(s,m_n;1) theta'_{n,s}^{1-3/p} → 0;
      (2) (N_n / sigma_n^4) sum_{s=0}^{D_n} c_n(s,m_n;2) theta'_{n,s}^{1-4/p} → 0;
      (3) N_n^2 theta_{n,m_n}^{1-1/p} / sigma_n → 0;
      (4) N_n^2 theta_{n,m_n}^{1-2/p} / sigma_n^2 → 0.
    Then sup_t | P_n( sum_i Y_{n,i} / sigma_n ≤ t ) - Phi(t) | → 0, Phi the N(0,1) cdf
    (stated as: for every eps > 0, eventually in n, for all t, the difference is ≤ eps).
    Unconditional: the moment bound M, the coefficients theta, their bound Theta and m_n are deterministic.
- alias: thm_3_2_raw
  label: Theorem 3.2
  grade: side result
  back_translation: |
    Same array as thm_3_2 (p > 4, E|Y|^p ≤ M, mean zero, psi-dependent, C ≥ 0, M ≥ 0,
    0 ≤ theta_{n,s} ≤ Theta, sigma_n^2 = E(sum Y)^2 > 0, m_n ≥ 1), but d_n need not be
    symmetric or bounded by a given sequence. Let ball(i) = {j : d(i,j) ≤ m_n}, and
      r3(0) = 1+3M,  r3(s) = (12C max(1,theta_s) + 4M + 2M(1+M)) min(theta_s,1)^{1-3/p},
      r4(0) = (1+4M) + (1+2M)^2,
      r4(s) = (36C max(1,theta_s) + 6M + 2M(1+2M)) min(theta_s,1)^{1-4/p}  (s ≥ 1),
      S3 = sum_i sum_{j,k in ball(i)} min( r3(min(d(i,k),d(j,k))), r3(min(d(i,j),d(k,j))) ),
      S4 = sum_i sum_{j in ball(i)} sum_k sum_{l in ball(k)}
             r4( min(d(i,k), d(i,l), d(j,k), d(j,l)) ).
    If S3/sigma_n^3 ≤ T_n → 0, S4/sigma_n^4 ≤ Q_n → 0,
    N_n^2 theta_{n,m_n}^{1-1/p}/sigma_n → 0 and N_n^2 theta_{n,m_n}^{1-2/p}/sigma_n^2 → 0,
    then sup_t |P_n(sum Y/sigma_n ≤ t) - Phi(t)| → 0.
- alias: condition_ND_cn
  label: Condition ND
  grade: substitute
  back_translation: |
    Definition. For a finite node set of size N, d : iota^2 → N, naturals s, m and real k:
      c(s,m;k) = inf_{a>1} Delta(s,m;ka)^{1/a} delta(s;a/(a-1))^{1-1/a},
    with Delta(s,m;q) = N^{-1} sum_i ( max_{k' : d(i,k')=s} #{j : d(i,j) ≤ m, d(k',j) ≥ s} )^q
    and delta(s;q) = N^{-1} sum_i #{k' : d(i,k')=s}^q. The max over an empty shell is 0.
- alias: condition_ND_holder
  label: Condition ND
  grade: substitute
  back_translation: |
    For every finite node set of size N, every d : iota^2 → N and all naturals m, s, q:
      sum_i sum_{k : d(i,k)=s} #{j : d(i,j) ≤ m, d(k,j) ≥ s}^q  ≤  N * c(s,m;q),
    where c(s,m;q) = inf_{a>1} Delta(s,m;qa)^{1/a} delta(s;a/(a-1))^{1-1/a},
    Delta(s,m;r) = N^{-1} sum_i ( max_{k:d(i,k)=s} #{j : d(i,j)≤m, d(k,j)≥s} )^r,
    delta(s;r) = N^{-1} sum_i #{k : d(i,k)=s}^r.
- alias: cor_A_1
  label: Corollary A.1
  grade: substitute
  back_translation: |
    P probability, iota any index set, Y_i measurable with E|Y_i|^p ≤ M, p > 2, psi-dependent
    with (d, theta, C), C ≥ 0. For s ≥ 1 with theta_s ≥ 0 and i, j with d(i,j) ≥ s:
      |Cov(Y_i, Y_j)| ≤ (4C max(1,theta_s) + 3M + M(1+M)) * min(theta_s,1)^{1-2/p}.
- alias: cor_A_1_far
  label: Corollary A.1
  grade: substitute
  back_translation: |
    P probability, iota finite, Y_i measurable with E|Y_i|^p ≤ M, p > 1, psi-dependent with
    (d, theta, C), C ≥ 0. Let s ≥ 1 with theta_s ≥ 0, i a node, B a set of nodes with
    d(i,j) ≥ s for all j in B, and g : R^iota → R with |g| ≤ 1 and l1-Lipschitz constant
    Lg ≥ 0 in the coordinates of B. Then
      |Cov(Y_i, g(Y))| ≤ (2C |B| (1+Lg) max(1,theta_s) + 2M) * min(theta_s,1)^{1-1/p}.
- alias: cor_A_2_triple
  label: Corollary A.2
  grade: side result
  back_translation: |
    P probability, Y_i measurable with E|Y_i|^p ≤ M, p > 3, psi-dependent with (d, theta, C),
    C ≥ 0. For s ≥ 1 with theta_s ≥ 0 and nodes i, j, k (not necessarily distinct) with
    d(i,k) ≥ s and d(j,k) ≥ s:
      |Cov(|Y_i| Y_j, Y_k)|
        ≤ (12C max(1,theta_s) + 4M + 2M(1+M)) * min(theta_s,1)^{1-3/p}.
- alias: cor_A_2_quad
  label: Corollary A.2
  grade: weaker
  back_translation: |
    Let M be real, p > 4, and C ≥ 0. There is a real K, depending only on (C, M, p), such that the
    following holds for every probability measure P, every index set iota, all measurable Y_i with
    E|Y_i|^p ≤ M, every d : iota x iota → N, and every sequence theta for which (Y, d, theta, C)
    is psi-dependent. For s ≥ 1 with theta_s ≥ 0 and nodes i, j, k, l (repetitions allowed) with
    each of d(i,k), d(j,k), d(i,l), d(j,l) ≥ s:
      |Cov(Y_i Y_j, Y_k Y_l)| ≤ K * max(1,theta_s) * min(theta_s,1)^{1-4/p}.
    The constant K is not given in the statement.
- alias: lemma_A_2_stein
  label: Lemma A.2
  grade: side result
  back_translation: |
    P probability, iota finite, xi_i measurable and in L^4, A_i any sets of nodes,
    eta_i = sum_{j in A_i} xi_j, W = sum_i xi_i. Suppose R_i are reals such that for every
    g : R → R with |g| ≤ 1 and 1-Lipschitz, |E[xi_i g(W - eta_i)]| ≤ R_i. Then the
    1-Wasserstein distance (infimum over couplings of E|X-Z|) satisfies
      W1(Law W, N(0,1)) ≤ sqrt(2/pi) ( sqrt(Var(sum_i xi_i eta_i)) + |1 - sum_i E[xi_i eta_i]| )
                           + sum_i E|xi_i eta_i^2| + sum_i R_i.
    No mean-zero, dependence, or variance-normalization assumption is made.
- alias: lemma_A_2
  label: Lemma A.2
  grade: weaker
  back_translation: |
    P probability, iota finite of size N, Y_i measurable, mean zero, E|Y_i|^p ≤ M, p > 4,
    psi-dependent with (d, theta, C), C ≥ 0, theta_s ≥ 0 for all s; sigma > 0 with
    sigma^2 = E(sum Y_i)^2; m ≥ 1. With ball(i) = {j : d(i,j) ≤ m} and
      r1 = (2CN(1+1/sigma) max(1,theta_m) + 2M) min(theta_m,1)^{1-1/p},
      r2 = (4C max(1,theta_m) + 3M + M(1+M)) min(theta_m,1)^{1-2/p},
      r3(0) = 1+3M, r3(s) = (12C max(1,theta_s) + 4M + 2M(1+M)) min(theta_s,1)^{1-3/p},
      r4(0) = (1+4M) + (1+2M)^2,
      r4(s) = (36C max(1,theta_s) + 6M + 2M(1+2M)) min(theta_s,1)^{1-4/p},
      S3 = sum_i sum_{j,k in ball(i)} min( r3(min(d(i,k),d(j,k))), r3(min(d(i,j),d(k,j))) ),
      S4 = sum_i sum_{j in ball(i)} sum_k sum_{l in ball(k)} r4(min(d(i,k),d(i,l),d(j,k),d(j,l))),
    one has
      W1(Law(sum Y/sigma), N(0,1)) ≤ B,
      B = sqrt(2/pi) (sqrt(S4) + N^2 r2)/sigma^2 + S3/sigma^3 + N r1/sigma.
- alias: lemma_A_2_triple_count
  label: Lemma A.2
  grade: side result
  back_translation: |
    iota finite, d symmetric with d ≤ D, m a natural, C ≥ 0, M ≥ 0, theta_s ≥ 0, p any real.
    With r3(0) = 1+3M, r3(s) = (12C max(1,theta_s)+4M+2M(1+M)) min(theta_s,1)^{1-3/p}, and
      S3 = sum_i sum_{j,k : d(i,j)≤m, d(i,k)≤m}
             min( r3(min(d(i,k),d(j,k))), r3(min(d(i,j),d(k,j))) ),
    one has
      S3 ≤ 2 sum_{s=0}^{D} r3(s) sum_i sum_{k : d(i,k)=s} #{j : d(i,j)≤m, d(k,j)≥s}.
- alias: lemma_A_2_quad_count
  label: Lemma A.2
  grade: side result
  back_translation: |
    iota finite, d symmetric with d ≤ D, m a natural, C ≥ 0, M ≥ 0, theta_s ≥ 0, p any real.
    With r4(0) = (1+4M)+(1+2M)^2,
    r4(s) = (36C max(1,theta_s)+6M+2M(1+2M)) min(theta_s,1)^{1-4/p}, and
      S4 = sum_i sum_{j : d(i,j)≤m} sum_k sum_{l : d(k,l)≤m}
             r4(min(d(i,k),d(i,l),d(j,k),d(j,l))),
    one has
      S4 ≤ 4 sum_{s=0}^{D} r4(s) sum_i sum_{k : d(i,k)=s} #{j : d(i,j)≤m, d(k,j)≥s}^2.
- alias: lemma_A_3
  label: Lemma A.3
  grade: weaker
  back_translation: |
    Under the hypotheses of lemma_A_2 (finite array, p > 4, E|Y|^p ≤ M, mean zero,
    psi-dependent, C ≥ 0, theta ≥ 0, sigma^2 = E(sum Y)^2 > 0, m ≥ 1), for every real t,
      | P(sum_i Y_i / sigma ≤ t) - Phi(t) | ≤ 2 sqrt(B),
    where B = sqrt(2/pi) (sqrt(S4) + N^2 r2)/sigma^2 + S3/sigma^3 + N r1/sigma, with
    r1 = (2CN(1+1/sigma) max(1,theta_m)+2M) min(theta_m,1)^{1-1/p},
    r2 = (4C max(1,theta_m)+3M+M(1+M)) min(theta_m,1)^{1-2/p}, and S3, S4 the sums over
    ball(i) = {j : d(i,j) ≤ m} of the triple and quadruple covariance bounds r3, r4
    (defined as in lemma_A_2).
```

## Proof sketches

```yaml
- label: "Definition 2.2"
  sketch: |
    This is a definition, `IsPsiDependent`, so there is nothing to prove. It takes real-valued
    variables without conditioning and asks for the covariance bound only with the product form
    of the functional from Assumption 2.1(a). A function of the coordinates in a set is encoded
    by `LipOn`, an l1 Lipschitz bound on those coordinates. `isPsiDependent_of_iIndepFun` shows
    that independent variables satisfy it with all coefficients zero.
- label: "Assumption 2.1"
  sketch: |
    Part (a) is built into the definition `IsPsiDependent`, so there is no separate proof. The
    bounded coefficients of part (b) appear as an explicit hypothesis of the theorems that need
    them, `clt_of_raw` and `clt`.
- label: "Lemma 2.1"
  sketch: |
    For deterministic weights of absolute value at most one, compose each test function with
    coordinatewise multiplication by the weights. The composed function has the same sup bound
    and, because each coordinate is shrunk, the same l1 Lipschitz constant. The ψ-dependence
    bound for the original array applied to the composed functions is the claim
    (`isPsiDependent_smul`).
- label: "Theorem 3.1"
  sketch: |
    Split each variable into its censoring at level K and the tail (`lln_bound`). The variance of
    the sum of censored variables is written as a double sum of covariances, grouped by the
    distance between the two nodes (`variance_sum_comp_le`, `sum_sum_eq_sum_shell`), with a
    moment bound at distance zero and ψ-dependence elsewhere. The tails contribute at most
    2 K^(1-p) M in mean absolute value. For `lln`, choose K large first and then let n grow. Every
    pair of nodes has a finite distance here, so pairs in different components must be given one
    and are counted in the shell sums.
- label: "Proposition 3.1"
  sketch: |
    `variance_sum_comp_le` applies the same grouping of covariances by distance to a bounded
    Lipschitz function of the variables. It bounds the variance of the sum by n times a diagonal
    term plus the weighted shell sum. Dividing by n squared, `lln_lipschitz` sends both terms to
    zero.
- label: "Theorem 3.2"
  sketch: |
    `clt_of_raw` feeds the finite bound of `kolmogorov_le` into the limit: the quadruple and
    triple sums vanish by hypothesis, and `far_terms_le` controls the two terms for pairs farther
    than m apart by the two decay conditions. `clt` derives the hypotheses on the sums from the
    rate conditions in c_n, using the counting bounds `sumTriple_le` and `sumQuad_le`, the Hölder
    step `shellCount_le_cn`, and the bounds `rho3_le_thetaPrime` and `rho4_le_thetaPrime`. It takes
    the condition with exponent 1 - 2/p on the far coefficient as a separate hypothesis, which the
    printed proof uses. For p at least 6 it already follows from Assumption 3.4, by a derivation
    done by hand and not in Lean.
- label: "Condition ND"
  sketch: |
    Only the statistic c_n (`cn`) and one inequality about it are formalized, not the condition
    itself. For each exponent alpha above one, bound every summand over a shell by the largest one,
    then apply Hölder's inequality across nodes with exponents alpha and its conjugate. Taking the
    infimum over alpha gives `shellCount_le_cn`.
- label: "Corollary A.1"
  sketch: |
    The corollary itself is not formalized; the tagged lemmas are bounds of the type of Theorem A.1.
    Censor the variables at level K, apply ψ-dependence to the censored functions, and bound the
    error by moment tail bounds (`abs_pcov_le_of_trunc`, `MomentBound.tail1`,
    `MomentBound.tail2`). `le_of_forall_trunc` then picks K equal to the coefficient to the power
    -1/p, or K = 1 when the coefficient is at least one, and lets K grow when it is zero.
    `abs_pcov_pair_le` covers two single variables and `abs_pcov_far_le` covers one variable
    against a bounded Lipschitz function of far variables, whose bound grows with the size of the
    far set.
- label: "Corollary A.2"
  sketch: |
    The same censoring argument as for Corollary A.1, applied to the pairs (|Y_i| Y_j, Y_k) in
    `abs_pcov_triple_le` and (Y_i Y_j, Y_k Y_l) in `abs_pcov_quad_le`. The censored products are
    bounded and l1 Lipschitz with constant 2K, and the differences from the uncensored products are
    controlled by higher-order tail bounds (`MomentBound.tail3`, `MomentBound.tail4`).
    `le_of_forall_trunc` optimizes the level. `exists_abs_pcov_quad_le` then takes K to be the sum of
    the constants in `abs_pcov_quad_le` and uses that the maximum of 1 and the coefficient is at
    least 1.
- label: "Lemma A.2"
  sketch: |
    `wasserstein_le_of_approxLocalDep` splits the Stein expression for the solution of a
    1-Lipschitz test function into the variance of the sum of local products, the gap between one
    and its mean, a Taylor remainder, and the covariance with the far sum, using PaperLib's bounds
    on `normalSteinSol`. `wasserstein_le` bounds the four pieces with the covariance inequalities.
    This gives a Wasserstein bound, not the paper's bound for twice differentiable g.
    `sumTriple_le` counts each triple (i, j, k) from whichever of i and j is nearer to k, which
    gives a factor 2, and `sumQuad_le` splits quadruples into four cases by which
    pair attains the set distance and then uses ab at most half of a squared plus b squared.
- label: "Lemma A.3"
  sketch: |
    Apply `wasserstein_le` and then PaperLib's smoothing inequality
    `abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein`, which bounds the Kolmogorov
    distance by twice the square root of the Wasserstein distance. The paper instead applies its
    Stein bound to piecewise linear approximations of indicators and optimizes the ramp width. The
    Lean rate is weaker because every term sits under a square root.
```

## Verification

Exact checks in `tests/test_exact_kojevnikov_marmer_song.py`: network counts on small graphs, the
star and ring shell sizes of Section 3.1, the exponents of finding 1 (power rates), the identity
between the two rate terms, and the disconnected-network witness of finding 2. 59 tests pass.

2026-12-21: `scripts/lake-locked.sh build ExperimentLib.Papers.KojevnikovMarmerSong.Paper` succeeds
with no warnings from this folder and no `sorry`. `scripts/axcheck.sh KojevnikovMarmerSong` passes:
every alias uses only `propext`, `Classical.choice`, and `Quot.sound`, none is flagged vacuous, and
every label about a sequence has a witness.

Reviews (2026-12-21, JRN-714): an independent re-derivation of the findings from the LaTeX, and a
back-translation of every tagged statement. Their corrections are applied above. Reports in
`~/data/experiment-lib/logs/jrn-714/batch-1/` (`KojevnikovMarmerSong-stage2.md`,
`kojevnikov-marmer-song-rederivation.md`).

Not re-derived: Theorem A.2, Lemma A.1, the Section 2 examples, Section 4, Lemma 3.1, and Lemmas B.1
and B.2, none of which is formalized. Whether Theorem 3.2 holds for `4 < p < 6` without the added
condition is open here.
