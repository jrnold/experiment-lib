# Proof check: Gao and Kroer, "Infinite-Dimensional Fisher Markets and Tractable Fair Division" (arXiv:2010.03025v5)

Source: arXiv 2010.03025v5 (5 April 2021). LaTeX source at
`~/data/experiment-lib/papers/2010.03025/src/` (`main.tex` inputs `text/*.tex`). Cited sources read:
Xiao (2010) and Dvoretzky, Wald, and Wolfowitz (1951), in `cited/` beside it. Licence: arXiv
non-exclusive distribution license 1.0.

Read from: LaTeX source

Status: formalized in `ExperimentLib/Papers/GaoKroer/`, with general results in
`ExperimentLib/Economics/Market/Continuum/` and `ExperimentLib/Optimization/`. Two independent agent
reviews are done, a re-derivation and a back-translation of every statement. The paper appeared in
Operations Research 71(2), 2023; the published version was not compared.

Each environment has its own counter (class option `\TheoremsNumberedThrough`). Assumption 1.
Theorems 1 (equilibrium and optimality), 2 (programs give the equilibrium), 3 (fairness), 4 and 5
(conic representation), 6 (reformulation), 7 (cited ellipsoid bound), 8 (polynomial time), 9
(stochastic dual averaging), 10 (quasilinear). Lemmas 1 to 8, corollaries 1 to 3, examples 1 to 5,
algorithms 1 and 2. The e-companion's cited lemma is called Lemma EC.1 here. Outline
statements are the LaTeX with comments and `\label` commands removed. The paper is about
markets, not experiments; it supplies the continuum market behind the interference papers of Liao
and Kroer.

## Summary

The central theory holds: the Eisenberg–Gale program and its proposed dual are attained, their
optima are exactly the market equilibria, equilibria are Pareto optimal, envy-free, and
proportional, and the interval structure and conic representation for linear valuations are right
(Theorems 1, 2, 3, 5, and 6, Lemmas 1 to 5, 7, and 8, Corollaries 1 to 3, the "if and only if" of
Theorem 4, and the mean square bounds of Theorem 9). "By hand" means derived independently of the
printed proof; "script" means
`~/data/experiment-lib/papers/2010.03025/checks/referee_checks.py`. Findings, most severe first:

1. **Moderate (Lemma 6, second welfare theorem). False as stated.** With `v₁ = 4(1 − 2θ)₊` and
   `v₂ = 1` on `[0, 1]`, giving each buyer one half is Pareto optimal, but no budgets support it.
   The proof divides by a supporting weight that can be zero. True if every `v_i > 0` almost
   everywhere. Lemma 7, its only use, survives. By hand.
2. **Moderate (Lemma 3(b), and through it Theorem 1(c), Theorem 2, and Corollary 2).** Strong
   duality `C + z* = w*` is used but never proved in v5. It is true; a short proof is below. By
   hand.
3. **Moderate (Theorem 8).** The stated time `n⁴K(…)` is not what the proof derives, `(nK)⁴(…)`,
   and the proof has further gaps (no interior, a missing square root). The `(nK)⁴` form can be
   repaired. By hand; whether `n⁴K` is true some other way is open.
4. **Minor (Theorem 4, last sentence).** With tied intercepts, which the theorem allows, the
   constraints do not bound `s_i` and `t_i`: for `d_i = d_{i+1} = 1`, the point `(0, 100)` is
   feasible. By hand and script.
5. **Minor (Theorem 10(c)).** The printed conditions omit `⟨v_i, x_i⟩ + δ_i = B_i/β_i`; without it
   the "if" fails with one buyer. By hand and script.
6. **Minor (Theorem 9).** `G` has two meanings; under the printed one the second half applies only
   when `max_i v_i` is constant. The mean square bounds are true, even for the arbitrary starting
   point that the cited theorem does not cover.
7. **Nits and remarks:** the QLME definition omits supply feasibility, the "cut" formula has the
   wrong sign, the printed convex hull in Example 2 is too large, and numerical and index slips,
   listed at the end of the findings.

Findings 1, 2, 4, and 5, and in finding 7 the QLME definition, the cut formula, Example 1, the hull
in Example 2, and the bound in Section 6, are checked in Lean (a counterexample, or for finding 2 the
missing proof). The mean square bounds of Theorem 9 are proved in Lean. Finding 3, the second half of
finding 6, and the other slips rest on the hand and script checks.

**Suspected or unsettled:** the high-probability half of Theorem 9 matches Xiao's quotation of
Kakade and Tewari, whose paper was not obtained, and was not rederived. Theorem 7's constant was
not checked against the lecture notes.

## Paper outline

```yaml
estimand: "market equilibria (x^*, p^*) of an infinite-dimensional linear (or quasilinear) Fisher market, with utilities u^*_i = B_i/\\beta^*_i"
settings:
  linear-market:
    random: "nothing"
    fixed: "a compact Theta in R^d with Lebesgue measure mu, n buyers with budgets B_i > 0 and values v_i in L^1_+ with v_i(Theta) > 0"
    law: "none"
    results: ["Section 2 (setup)", "Section 2 (market equilibrium)", "Section 2 (normalizations)", "Example 1", "Program (P_EG)", "Program (D_EG)", "Theorem 1", "Remark 1", "Lemma 1", "Lemma 2", "Lemma 3", "Theorem 2", "Corollary 1", "Corollary 2", "Corollary 3", "Section 3 (fairness definitions)", "Theorem 3", "Section 3 (Weller's fair division)", "Lemma 4", "Section 3 (discrete item spaces)", "Lemma 6", "Lemma EC.1"]
  piecewise-linear-market:
    random: "nothing"
    fixed: "Theta = [0,1] or a subinterval, values linear on each of K pieces"
    law: "none"
    results: ["Section 4.1 (eval and cut)", "Assumption 1", "Lemma 5", "Lemma 7", "Theorem 4", "Example 2", "Theorem 5", "Algorithm 1", "Example 3", "Section 4.3 (program in u_ik)", "Theorem 6", "Theorem 7", "Theorem 8", "Example 4", "Example 5"]
  stochastic-dual-averaging:
    random: "the sampled items theta_1, theta_2, ..."
    fixed: "the market, the starting point beta^1, and the tie rule"
    law: "theta_t i.i.d. uniform on Theta, mu(Theta) = 1"
    results: ["Lemma 8", "Algorithm 2", "Theorem 9"]
  quasilinear-market:
    random: "nothing"
    fixed: "the linear market with utility the integral of (v_i - p) x_i; only ||B||_1 = 1 is normalized"
    law: "none"
    results: ["Section 6 (QLME)", "Programs (P_QLEG) and (D_QLEG)", "Theorem 10", "Section 6 (bounds)"]
results:
  - label: "Section 2 (setup)"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{enumerate}
        \item There are $n$ buyers and an item space $\Theta$, which is a compact subset of $\RR^d$.
        \item Each buyer has a valuation over the item space $v_i\in L^1(\Theta)_+$ (nonnegative $L^1$ functions on $\Theta$).
        \item The items' prices $p\in L^1(\Theta)_+$ live in the same space as valuations.
        \item An allocation of items to a buyer $i$ is denoted by $x_i \in L^\infty(\Theta)_+$.
        We use $x = (x_1, \dots, x_n) \in (L^\infty(\Theta)_+)^n$ to denote the aggregate allocation.
        An allocation $x$ is said to be a \textit{pure} allocation (or a pure solution, when viewed as variables of a convex program) if for all $i$, $x_i = \ones_{\Theta_i}$ for \textit{a.e.-disjoint} measurable sets $\Theta_i\subseteq \Theta$ (where leftover is allowed, i.e., $\Theta \setminus (\cup_i \Theta_i) \neq \emptyset$).
        When $x$ is a pure allocation (solution), we also denote $x$ as $\{\Theta_i\}$.
        An allocation is \textit{mixed} if it is not pure, or equivalently, the set $\{0< x_i < 1\} \subseteq \Theta$ has positive measure for some $i$.
        \item Each buyer has a budget $B_i > 0$ and all items have unit supply, i.e., $x$ is supply-feasible if $\sum_i x_i \leq \ones$. Without loss of generality, we also assume that $v_i(\Theta) = \|v_i \| > 0$ for all $i$ (otherwise buyer $i$ can be removed).
      \end{enumerate}
    inherits: []
    depends_on: []
    readings:
      - choice: "whether the measure may have atoms"
        reading: "mu is Lebesgue measure restricted to Theta, so atomless; atomlessness is used only for pure allocations"
        evidence: "the discrete paragraph of Section 3 says every other result holds for discrete Theta"
      - choice: "'leftover is allowed, i.e., Theta minus the union is nonempty'"
        reading: "leftover may be empty or not"
        evidence: "the proof of Theorem 1(a) assigns all leftover to buyer 1"
      - choice: "'mixed ... equivalently'"
        reading: "mixed means not almost everywhere an indicator"
        evidence: "an x_i equal to 2 on a set is neither pure nor in {0<x_i<1}, but it is not supply-feasible"
  - label: "Section 2 (market equilibrium)"
    kind: "definition"
    source: "own"
    statement: |
      Given prices $p\in L^1(\Theta)_+$, the \emph{demand set} of buyer $i$ is the set of utility-maximizing allocations subject to its budget constraint:
      \[ D_i(p) = \argmax \left\{ \langle v_i, x_i\rangle: x\in L^\infty(\Theta)_+,\, \langle p, x_i\rangle \leq B_i \right\}. \]
      Generalizing its finite-dimensional counterpart \citep{nisan2007algorithmic},
      a \textit{market equilibrium} is defined as a pair $(x^*, p^*) \in (L^\infty(\Theta)_+)^n \times L^1(\Theta)_+ $ satisfying the following.
      \begin{itemize}
        \item Buyer optimality: for every $i\in [n]$, $x^*_i \in D_i(p^*)$.
        \item Market clearance (up to zero-price items): $\sum_i x^*_i \leq \ones$ and $\langle p^*, \ones - \sum_i x^*_i\rangle = 0$.
      \end{itemize}
      We say that $x^*\in (L^\infty(\Theta)_+)^n$ is an equilibrium allocation if $(x^*, p^*)$ is a ME for some $p^*\in L^1(\Theta)_+$. A pair $(x^*, p^*)$ is called a pure ME if it is a ME and $x^*$ is a pure allocation.
    inherits: ["Section 2 (setup)"]
    depends_on: []
    readings:
      - choice: "the budget set's bound variable"
        reading: "D_i(p) ranges over x_i, not 'x'"
        evidence: "the objective and the budget use x_i"
      - choice: "whether demand is capped by supply"
        reading: "not capped"
        evidence: "the display has no cap; the converse proof of Theorem 2 uses bundles above supply"
  - label: "Section 2 (normalizations)"
    kind: "assumption"
    source: "own"
    statement: |
      From the definition of market equilibrium, we can assume
      the following normalizations w.l.o.g.
      \begin{itemize}
        \item $v_i(\Theta) = \|v_i\| = 1$ for all $i$, since $D_i(p)$ is invariant under scaling of $v_i$.
        \item $\|B\|_1 = 1$ since if $(x^*, p^*)$ is a ME under $B = (B_i)$, then $(x^*, p^*/\|B\|_1)$ is a ME under normalized budgets $(B_i/\|B\|_1)$.
        \item The total supply of all items is $\mu(\Theta) = \|\ones\| = 1$. Otherwise, we can scale the item space $\Theta$ via $\theta \mapsto \alpha \theta$ for some constant $\alpha$ or scale the measure $\mu$.
      \end{itemize}
    inherits: ["Section 2 (setup)"]
    depends_on: []
    readings:
      - choice: "where they are in force"
        reading: "only in Lemma 4, Section 4 (piecewise linear), and Section 5"
        evidence: "Lemma 3 keeps the constant ||B||_1, Lemma 6 assumes only v_i(Theta)>0, and Section 3 restates them before Lemma 4"
  - label: "Example 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{example}[Valuations and allocations]
        Let there be $n=2$ buyers and $\Theta = [0,1]$. Then, their allocations $x_1, x_2\in L^\infty([0,1])_+$ are nonnegative measurable functions on $[0,1]$.
        An example of a pure allocation is $x_1 = \ones_{[0,1/2]}$, $x_2 = \ones_{[1/2,1]}$. We can also denote the pure allocation as $\{\Theta_i\}$, where $\Theta_1 = [0,1/2]$, $\Theta_2 = [1/2,1]$.
        Here, $\Theta_i$ are measurable and a.e.-disjoint.
        An example of a mixed allocation is $x_1(\theta) = 0.5 + 0.1 \theta^2$ and $x_2(\theta) = 0.5 - 0.1 \theta^2$, $\theta\in [0,1]$. In both cases, we have $x_1 + x_2 = \ones$ a.e. (with both sides viewed as nonnegative measurable functions on $[0,1]$). Let buyer $1$'s valuation be $v_1(\theta) = \theta^2$. For the allocation $x_1 = \ones_{[0,1/2]}$, the utility buyer $1$ receives is $\langle v_1, x_1 \rangle = v_1([0,1/2]) = \int_0^1 v_1(\theta)\ones_{[0,1/2]}(\theta)d\theta = \int_0^{1/2} \theta^2 d\theta = \frac{1}{24} $; for the allocation $x_1(\theta) = 0.5 + 0.1\theta^2$, the utility is $\langle v_1, x_1 \rangle = \int_0^1 v_1(\theta)x_1(\theta) d\theta = \int_0^1 \theta^2 (0.5+0.1\theta) d\theta = \frac{23}{120}$. Note that $v_1$ denotes both the $L^1$ function $\theta\mapsto\theta^2$ and the induced measure $A\mapsto \int_A \theta^2 d\theta$.
      \end{example}
    inherits: ["Section 2 (setup)"]
    depends_on: []
    readings: []
  - label: "Program (P_EG)"
    kind: "definition"
    source: "own"
    statement: |
      First, we give a direct generalization of the (finite-dimensional) Eisenberg-Gale convex program \citep{eisenberg1961aggregation,nisan2007algorithmic}:
      \begin{align}
      z^* = \sup_{x\in (L^\infty(\Theta)_+)^n} \sum_i B_i \log \langle v_i, x_i \rangle\ \ {\rm s.t.}\ \sum_i x_i \leq \ones. \tag{$\mathcal P_{\rm EG}$}
      \end{align}
    inherits: ["Section 2 (setup)"]
    depends_on: []
    readings:
      - choice: "log 0"
        reading: "minus infinity, so a feasible x with some zero utility is never optimal"
        evidence: "the proof of Theorem 1(a) takes rho(u) to infinity as u_i goes to 0"
  - label: "Program (D_EG)"
    kind: "definition"
    source: "own"
    statement: |
      Motivated by the dual of the finite-dimensional EG convex program \cite[Lemma 3]{cole2017convex}, we also consider the following convex program:
      \begin{align}
      \begin{split}
      w^* = & \inf_{p\in L^1(\Theta)_+,\, \beta\in \RR^n_+} \left[ \langle p, \ones \rangle - \sum_i B_i \log \beta_i\right] \\ & \quad {\rm s.t.} \ p \geq \beta_i v_i\ \almeve, \forall\,i.
      \end{split} \tag{$\mathcal D_{\rm EG}$}
      \end{align}
    inherits: ["Section 2 (setup)"]
    depends_on: []
    readings:
      - choice: "beta_i = 0"
        reading: "objective plus infinity, so optimal beta is positive"
        evidence: "Lemma 2"
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
        The following results hold regarding problems \eqref{eq:eg-primal} and \eqref{eq:eg-dual-beta-p}.
        \begin{enumerate}[label=(\alph*)]
          \item The supremum $z^*$ of \eqref{eq:eg-primal} is attained via a \emph{pure} optimal solution $x^*$, that is, $x^* = (x^*_i)$ and $x^*_i = \ones_{\Theta_i}$ for a.e.-disjoint measurable subsets $\Theta_i\subseteq \Theta$.
          \item The infimum $w^*$ of \eqref{eq:eg-dual-beta-p} is attained via an optimal solution $(p^*, \beta^*)$, in which $\beta^*\in \RR^n_+$ is unique and $p^* = \max_i \beta^*_i v_i$ a.e.
          \item A pair of allocations and prices $(x^*, p^*) \in (L^\infty(\Theta)_+)^n \times L^1(\Theta)_+$ is a ME if and only if $x^*$ is an optimal solution of \eqref{eq:eg-primal} and $(p^*, \beta^*)$ is the (a.e.-unique) optimal solution of \eqref{eq:eg-dual-beta-p}.
        \end{enumerate}
      \end{theorem}
    inherits: ["Section 2 (setup)"]
    depends_on: ["Program (P_EG)", "Program (D_EG)", "Section 2 (market equilibrium)", "Lemma 1", "Lemma 2", "Lemma 3", "Theorem 2"]
    readings:
      - choice: "part (c), 'if': is beta* given or existentially quantified"
        reading: "there is a beta* with (p*, beta*) dual optimal"
        evidence: "beta* is not in the pair (x*, p*)"
  - label: "Remark 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{remark}
      If we view \eqref{eq:eg-dual-beta-p} as the primal, then it can be shown that its Lagrange dual is \eqref{eq:eg-primal}, and weak duality follows (see, e.g., \cite[\S 3]{ponstein2004approaches}).
      However, we cannot conclude strong duality, or even primal or dual optimum attainment, since $L^1(\Theta)_+$ has an empty interior \cite[\S 8.8 Problem 1]{luenberger1997optimization} and hence Slater's condition does not hold.
      If we choose the space for valuations and prices to be $L^\infty(\Theta)$ instead of $L^1(\Theta)$ for the space of allocations $x_i$ (i.e., the underlying Banach space of \eqref{eq:eg-primal}), then \eqref{eq:eg-dual-beta-p}, with $p \in L^\infty(\Theta)_+$, does satisfy Slater's condition \cite[\S 8.8 Problem 2]{luenberger1997optimization}.
      However, its dual is \eqref{eq:eg-primal} but with the nonnegative cone $L^\infty(\Theta)_+$ (in which each $x_i$ lies) replaced by the (much larger) cone $\{ g \in L^\infty(\Theta)^*: \langle f, g \rangle \geq 0,\, \forall\, f\in L^\infty(\Theta)_+ \}\subseteq L^\infty(\Theta)^*$. In this case, not every bounded linear functional $g\in L^\infty(\Theta)$ can be represented by a measurable function $\tilde{g}$ such that $\langle f, g \rangle = \int_\Theta \tilde{g}f d\mu$ (see, e.g., \citep{day1973normed}).
      Therefore, we still cannot conclude that \eqref{eq:eg-primal} has an optimal solution in $(L^1(\Theta)_+)^n$ satisfying strong duality.
      Similar issues occur when \eqref{eq:eg-primal} is viewed as the primal instead.
      \end{remark}
    inherits: []
    depends_on: ["Program (P_EG)", "Program (D_EG)"]
    readings: []
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
        Define the set of feasible utilities as
        \begin{align}
          U = U(v, \Theta) = \left\{ (u_1, \dots, u_n): u_i = \langle v_i, x_i\rangle,\, x\in (L^\infty(\Theta)_+)^n,\, \sum_i x_i \leq \ones \right\} \subseteq \RR_+^n
        \end{align}
        and the set of utilities attainable via pure allocations as
        \[ U' = U'(v, \Theta) = \left\{ (v_1(\Theta_1), \dots, v_n(\Theta_n)): \Theta_i \subseteq \Theta\, \text{measurable and a.e.-disjoint} \right\} \subseteq \RR_+^n. \]
        Then, $U = U'$ and this set is convex and compact.
      \end{lemma}
    inherits: ["Section 2 (setup)"]
    depends_on: ["Lemma EC.1"]
    readings: []
  - label: "Lemma 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
        The infimum of \eqref{eq:eg-dual-beta-1} is attained via a unique minimizer $\beta^* > 0$. The optimal solution $(p^*, \beta^*)$ of \eqref{eq:eg-dual-beta-p} has a unique $\beta^*$ and satisfies $p^* = \max_i \beta^*_i v_i$ a.e.
      \end{lemma}
    inherits: ["Section 2 (setup)"]
    depends_on: ["Program (D_EG)"]
    readings: []
  - label: "Lemma 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
        Let $C = \|B\|_1 - \sum_i B_i \log B_i$. We have
        \begin{enumerate}[label=(\alph*)]
          \item Weak duality: $C + z^* \leq w^*$.
          \item KKT conditions: For $x^*$ feasible to \eqref{eq:eg-primal} and $(p^*, \beta^*)$ feasible to \eqref{eq:eg-dual-beta-p}, they are both optimal (i.e., attaining the optima $z^*$ and $w^*$ respectively) if and only if
          \begin{align}
            & \left \langle p^*, \ones - \sum_i x^*_i\right \rangle = 0, \\
            & \langle v_i, x_i^*\rangle = u^*_i :=  \frac{B_i}{\beta^*_i}, \ \forall\, i, \\
            & \langle p^* - \beta^*_i v_i, x^*_i \rangle = 0,\ \forall\, i.
          \end{align}
        \end{enumerate}
      \end{lemma}
    inherits: ["Section 2 (setup)"]
    depends_on: ["Program (P_EG)", "Program (D_EG)", "Lemma 1", "Lemma 2"]
    readings:
      - choice: "whether B_i/beta_i is defined"
        reading: "beta*_i > 0"
        evidence: "a dual feasible beta with a zero entry has infinite objective"
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
        Assume $x^*$ and $(p^*, \beta^*)$ are optimal solutions of \eqref{eq:eg-primal} and \eqref{eq:eg-dual-beta-p}, respectively.
        Then $(x^*, p^*)$ is a ME, $\langle p^*, x^*_i \rangle = B_i$ for all $i$, and the equilibrium utility of buyer $i$ is $u^*_i = \langle v_i, x^*_i \rangle = \frac{B_i}{\beta^*_i}$.
        Conversely, if $(x^*, p^*)$ is a ME, then $x^*$ is an optimal solution of \eqref{eq:eg-primal} and $(p^*, \beta^*)$, where $\beta^*_i := \frac{B_i}{\langle v_i, x^*_i\rangle}$, is an optimal solution of \eqref{eq:eg-dual-beta-p}.
      \end{theorem}
    inherits: ["Section 2 (setup)"]
    depends_on: ["Section 2 (market equilibrium)", "Program (P_EG)", "Program (D_EG)", "Lemma 3"]
    readings: []
  - label: "Corollary 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{corollary}
        Let $(x^*, p^*)$ be a ME.
        Then, $x^*$ and $(p^*, \beta^*)$, where $\beta^*_i := \frac{B_i}{\langle v_i, x^*_i\rangle}$, satisfy \eqref{eq:mkt-clear}-\eqref{eq:comp-slack-dual}. In particular, \eqref{eq:comp-slack-dual} shows that a buyer's equilibrium allocation $x^*_i$ must be zero a.e. outside its ``winning'' set of items $\{p^* = \beta^*_i v_i \}$.
      \end{corollary}
    inherits: ["Section 2 (setup)"]
    depends_on: ["Section 2 (market equilibrium)", "Theorem 2", "Lemma 3"]
    readings: []
  - label: "Corollary 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{corollary}
        Let $\{\Theta_i\}$ be a pure optimal solution of \eqref{eq:eg-primal}, $u^*_i = v_i(\Theta_i)$ and $\beta^*_i = \frac{B_i}{u^*_i}$.
        \begin{enumerate}[label=(\alph*)]
          \item For each $i$, we have $\beta^*_i v_i \geq \beta^*_j v_j$ a.e. for all $j\neq i$ on $\Theta_i$.
          \item Let $p^* := \max_i \beta^*_i v_i$. Then, $p^*(A) = \sum_i \beta^*_i v_i(A\cap \Theta_i)$ for any measurable set $A\subseteq \Theta$.
          \item The constructed $(p^*, \beta^*)$ is an optimal solution of \eqref{eq:eg-dual-beta-p} and satisfies \eqref{eq:mkt-clear}-\eqref{eq:comp-slack-dual}.
        \end{enumerate}
      \end{corollary}
    inherits: ["Section 2 (setup)"]
    depends_on: ["Lemma 3", "Theorem 1"]
    readings: []
  - label: "Corollary 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{corollary}
        A pure allocation $\{\Theta_i\}$ is an equilibrium allocation (with equilibrium prices $p^*$) if and only if the following conditions hold with $\beta^*_i := \frac{B_i}{v_i(\Theta_i)}$ and $p^* := \max_i \beta^*_i v_i$.
        \begin{enumerate}
          \item Prices of items in $\Theta_i$ are given by $\beta^*_i v_i$: $p^* = \beta^*_i v_i$ on each $\Theta_i$, $i\in [n]$.
          \item Prices of leftover are zero: $p^*(\Theta\setminus (\cup_i \Theta_i)) = 0$.
        \end{enumerate}
      \end{corollary}
    inherits: ["Section 2 (setup)"]
    depends_on: ["Section 2 (market equilibrium)", "Lemma 3", "Theorem 2"]
    readings:
      - choice: "B_i / v_i(Theta_i) when v_i(Theta_i)=0"
        reading: "v_i(Theta_i) > 0 for every i is part of the conditions"
        evidence: "the quotient is undefined otherwise"
  - label: "Section 3 (fairness definitions)"
    kind: "definition"
    source: "own"
    statement: |
      \paragraph{Fairness and efficiency properties of ME.}
      Let $x\in (L^\infty(\Theta)_+)^n$, $\sum_i x_i \leq \ones$ be an allocation. It is (strongly) \emph{Pareto optimal} if there does \emph{not} exist $\tilde{x}\in (L^\infty(\Theta)_+)^n$, $\sum_i \tilde{x}_i \leq \ones$ such that $\langle v_i, \tilde{x}_i \rangle \geq \langle v_i, x_i \rangle$ for all $i$ and the inequality is strict for at least one $i$ \citep{cohler2011optimal}.
      It is \emph{envy-free} (in a budget-weighted sense) if
      \[\frac{1}{B_i}\langle v_i, x_i \rangle \geq \frac{1}{B_j}\langle v_i, x_j\rangle\]
      for any $j\neq i$ \citep{nisan2007algorithmic,kroer2019computing}.
      When all $B_i = 1$, this is sometimes referred to as being ``equitable'' \citep{weller1985fair}.
      It is \emph{proportional} if $\langle v_i, x_i \rangle \geq \frac{B_i}{\|B\|_1} v_i(\Theta)$ for all $i$, that is, each buyer gets at least the utility of its \emph{proportional share} allocation,
      $x^{\rm PS} := \frac{B_i}{\|B\|_1} \ones$.
    inherits: ["Section 2 (setup)"]
    depends_on: []
    readings:
      - choice: "envy-free"
        reading: "budget-weighted, as displayed"
        evidence: "the display"
      - choice: "the proportional share"
        reading: "x^PS_i := B_i/||B||_1 times the constant one"
        evidence: "the subscript i is missing in print"
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
        Let $(x^*, p^*)$ be a ME. Then, $x^*$ is Pareto optimal, envy-free and proportional.
      \end{theorem}
    inherits: ["Section 2 (setup)"]
    depends_on: ["Section 2 (market equilibrium)", "Section 3 (fairness definitions)", "Theorem 2"]
    readings: []
  - label: "Section 3 (Weller's fair division)"
    kind: "result"
    source: "own"
    statement: |
      \paragraph{ME as generalized fair division.}
      By Theorem \ref{thm:me-is-pareto-ef-prop}, a pure ME $\{\Theta_i\}$ under uniform budgets ($B_i = 1/n$) is a fair division in the sense of \citet{weller1985fair}, that is, a Pareto optimal and envy-free division (into a.e.-disjoint measurable subsets) of $\Theta$.
      Furthermore, \citep[\S 3]{weller1985fair} shows that, there exist equilibrium prices $p^*$ such that
      \begin{itemize}
        \item $p^*(\Theta_i) = 1/n$ for all $i$.
        \item $v_i(\Theta_i) \geq v_i(A)$ for any measurable set $A \subseteq \Theta$ such that $p^*(A) \leq 1/n$.
        \item For any measurable set $A\subseteq \Theta$, $p^*(A) = \frac{1}{n}\sum_i \frac{v_i(A\cap \Theta_i)}{v_i(\Theta_i)}$.
      \end{itemize}
      Utilizing our results, when $B_i = 1/n$, and $\{\Theta_i\}$ is a pure ME, the first property above is a special case of $\langle p^*, x^*_i \rangle = B_i$ in Theorem~\ref{thm:eg-gives-me} (with $x^*_i = \ones_{\Theta_i}$); the second property above follows from the ME property $x^*_i \in D_i(p^*)$; the third property is a special case of Part \ref{item:thm-eg-pure-solution-gives-p*} in Corollary \ref{cor:eg-pure-solution-gives-strong-duality}, since $\beta^*_i = \frac{B_i}{u^*_i} = \frac{1}{n} \cdot \frac{1}{v_i(\Theta)}$. Hence, ME under a continuum of items can be viewed as generalized fair division.
    inherits: ["Section 2 (setup)"]
    depends_on: ["Theorem 2", "Theorem 3", "Corollary 2"]
    readings:
      - choice: "beta*_i = 1/n times 1/v_i(Theta)"
        reading: "1/n times 1/v_i(Theta_i)"
        evidence: "B_i/u*_i with u*_i = v_i(Theta_i); the third property is printed with Theta_i"
  - label: "Lemma 4"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
        For any ME $(x^*, p^*)$, we have $p^*(\Theta) = 1$.
        Furthermore, $B_i \leq u^*_i = \langle v_i, x^*_i\rangle \leq 1$ and hence $ B_i \leq \beta^*_i := \frac{B_i}{u^*_i} \leq 1$ for all $i$.
      \end{lemma}
    inherits: ["Section 2 (setup)", "Section 2 (normalizations)"]
    depends_on: ["Section 2 (market equilibrium)", "Theorem 3", "Lemma 3"]
    readings: []
  - label: "Section 3 (discrete item spaces)"
    kind: "result"
    source: "own"
    statement: |
      \paragraph{Special cases of discrete item spaces $\Theta$.}
      All of the theory developed so far, except the existence of a \emph{pure} equilibrium allocation, holds when $\Theta$ is discrete (finite or \emph{countably} infinite).
      This is because, given a discrete $\Theta$, the set of feasible utilities $U = U(v, \Theta)$ defined in \eqref{eq:def-U-U(v,Theta)} is still closed and convex; however, a pure optimal solution of \eqref{eq:eg-primal} may not exist, as it requires $v_i$ to be atomless.
      We give more details for the cases of finite and countably infinite item spaces below.
      \begin{itemize}
        \item For a countably infinite $\Theta$, we can w.l.o.g. assume $\Theta = \mathbb{N}$ and $\mu(\Theta) = \sum_{\theta\in \Theta} \mu(\theta) = 1$. All subsets $A\subseteq \Theta$ are measurable with measure $\mu(A) = \sum_{\theta\in A} \mu(\theta)$.
        In this case, a buyer's valuation is a nonnegative summable sequence $v_i \in \ell^1(\Theta)_+$, i.e., $\|v_i\| = \sum_{\theta\in \Theta} v_i(\theta) <\infty$ (we can assume $\|v_i\| = 1$ w.l.o.g., as discussed in \S \ref{sec:inf-dim-fim-setup}). A buyer's allocation is $x_i \in \ell^\infty(\Theta)_+$, i.e., $\sup_{\theta\in \Theta} x_i(\theta) < \infty$.
        \item For a finite item space $\Theta = [m]$, we can take $\mu(A) := |A|/m$ for all $A\subseteq \Theta$. Buyers' valuations $v_i$ and allocations $x_i$ are nonnegative $m$-dimensional vectors, with $\langle v_i, x_i\rangle = \sum_{j\in [m]} v_{ij} x_{ij}$.
        Here, to align with the normalization in \S \ref{sec:inf-dim-fim-setup}, we can set the supply of each item $j\in [m]$ to be $s_j = 1/m$ so that the total supply of all items is $\mu(\Theta) = \sum_{j\in [m]} s_j = 1$. To ensure $\|v_i\| = v_i(\Theta) = \sum_{j\in [m]} s_j v_{ij} = 1$ (where the norm is w.r.t. the Banach space with measure $\mu$), which means $v_i(\Theta) = \sum_{j\in [m]} v_{ij} s_j = \frac{1}{m}\|v_i\|_1 = 1$, i.e., $\|v_i\|_1 = m$ (where the norm is the usual Euclidean $1$-norm).
      \end{itemize}
    inherits: []
    depends_on: ["Theorem 1", "Lemma 1"]
    readings:
      - choice: "'given a discrete Theta'"
        reading: "a countable set with every subset measurable and a finite measure"
        evidence: "the bullets"
  - label: "Section 4.1 (eval and cut)"
    kind: "result"
    source: "own"
    statement: |
      We first characterize the set of feasible utilities when each valuation $v_i$ is \emph{linear} over the unit interval $[0,1]$.
      We will show that it can be represented by $O(n)$ linear and quadratic constraints using $O(n)$ auxiliary variables. Before proceeding, we note that, for a nonnegative linear function $v_i: \theta \mapsto c_i \theta + d_i$ on $[0,1]$, the following operations take constant time:
      \begin{itemize}
        \item Eval: given $[a,b] \subseteq [0,1]$ the utility of the interval is
        \[ v_i([a,b]) = \int_a^b v_i(\theta)d\theta = \frac{c_i}{2} (b^2 - a^2) + d_i (b-a). \]
        \item Cut: given $a \in [0,1]$ and $0\leq u_0 \leq v_i([a, 1])$, finding $b\in [a,1]$ such that $v_i([a,b]) = u_0$ amounts to solving a simple quadratic equation:
        \[ v_i([a,b]) = \frac{c_i}{2}(b^2 - a^2) + d_i(b-a) = u_0 \ \Rightarrow\ b = \frac{-d_i + \sqrt{d_i^2 - c_i(c_i a^2 + 2d_ia+2u_0)}}{c_i}.  \]
      \end{itemize}
    inherits: ["Section 2 (setup)"]
    depends_on: []
    readings:
      - choice: "which root"
        reading: "the root in [a,1]"
        evidence: "the cut is defined as a point of [a,1]"
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}
        The item space is $\Theta = [0,1]$.
        The valuation of each buyer $i$ is linear and nonnegative:
        \[ v_i(\theta) = c_i \theta + d_i \geq 0, \, \theta\in [0,1]. \]
        The valuations are normalized so that
        \[ v_i(\Theta) = \|v_i\| = \int_0^1 v_i(\theta) d\theta = \frac{c_i}{2} + d_i = 1. \]
        The intercepts of $v_i$ are
        \[ 2 \geq d_1 > \dots > d_n \geq 0. \]
      \end{assumption}
    inherits: ["Section 2 (setup)"]
    depends_on: []
    readings: []
  - label: "Lemma 5"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
        Under Assumption~\ref{assump:linear-distinct-decreasing-[0,1]} and budgets $B_i > 0$, the equilibrium prices $p^* = \max_i \beta^*_i v_i$ are piecewise linear with exactly $n$ linear pieces.
        The (unique) breakpoints of the linear pieces $0 = a^*_0 < a^*_1 < \dots < a^*_n = 1$ induce a pure allocation: buyer $i$ receives $\Theta_i = [a^*_{i-1}, a^*_i]$, $i\in [n]$. This allocation is the unique equilibrium allocation.
      \end{lemma}
    inherits: ["Assumption 1"]
    depends_on: ["Corollary 1", "Theorem 2"]
    readings:
      - choice: "unique equilibrium allocation"
        reading: "unique almost everywhere, among mixed allocations too"
        evidence: "allocations are elements of L^infinity; ties and zero prices lie in finite sets"
  - label: "Lemma 6"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
        Let each buyer $i$ have valuation $v_i \in L^1(\Theta)_+$ where $\Theta\subseteq \RR^d$ is a compact set.
        Assume $v_i(\Theta)>0$ for all $i$.
        Let $u^\circ\in U$ be a Pareto optimal utility vector, that is, there is a Pareto optimal allocation $\{x^\circ_i\}$ such that $u^\circ_i = \langle v_i, x^\circ_i\rangle$.
        Then, there exists $B \in \RR^n_+$ such that $\{x^\circ_i\}$ is an equilibrium allocation and $u^\circ_i$ are the corresponding equilibrium utilities of a Fisher market with $n$ buyers, each having valuation $v_i$ and budget $B_i$.
      \end{lemma}
    inherits: ["Section 2 (setup)"]
    depends_on: ["Section 2 (market equilibrium)", "Lemma 1"]
    readings:
      - choice: "zero budgets"
        reading: "B_i = 0 is allowed"
        evidence: "the statement says B in R^n_+, and the proof uses it for zero-utility buyers"
      - choice: "which allocation is the equilibrium one"
        reading: "the given x°, not only its utilities"
        evidence: "the statement; the proof treats a pure allocation with the same utilities"
  - label: "Lemma 7"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
        Let $v_i(\theta) = c_i \theta+d_i$ be normalized linear valuations on $[0,1]$ (i.e. $ v_i([0,1]) = \frac{c_i}{2}+d_i = 1$) such that $2\geq d_1 \geq \dots \geq d_n \geq 0$. For any $u\in  U(v, [0,1])$, there exists $a_0 = 0 \leq a_1 \leq \dots \leq a_n = 1$ such that $v_i([a_{i-1}, a_i]) \geq u_i$ for all $i$.
      \end{lemma}
    inherits: []
    depends_on: ["Lemma 5", "Lemma 6"]
    readings: []
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
        Let $v_i(\theta) = c_i \theta + d_i$, $\theta\in [0,1]$ and $v_i([0,1]) = \frac{c_i}{2}+d_i = 1$ for all $i$.
        Let $2\geq d_1 \geq \dots \geq d_n \geq 0$.
        Denote by $\mathcal{C} = \{ (t_1,t_2)\in \RR^2: t_1^2 \leq t_2 \}$, and let
        \[G_i = \begin{bmatrix}
          d_i & \frac{c_i}{2}\\[1ex]
          -d_{i+1} & -\frac{c_{i+1}}{2}
        \end{bmatrix}\in \RR^{2\times 2},\ \forall\, i\in [n-1].\]
        Then, a vector of utilities $u$ is in $U(v, [0,1])$ if and only if it is part of a feasible solution to the following constraints together with auxiliary (real) variables $z_i, w_i, s_i, t_i$:
        \begin{align*}
          & u = (u_1, \dots, u_n) \geq 0,\\
          & u_1 \leq z_1, \\
          & u_i \leq z_i + w_{i-1},\ \forall\, i=2, \dots, n-1,\\
          & u_n \leq 1 + w_{n-1},\\
          & G_i \begin{bmatrix}
            s_i \\ t_i
          \end{bmatrix} = \begin{bmatrix}
            z_i \\ w_i
          \end{bmatrix}, \, \begin{bmatrix}
            s_i \\ t_i
          \end{bmatrix} \in \mathcal{C},\ \forall\, i \in [n-1],\\[1ex]
          & z_i \in [0,1],\, w_i \in [-1,0],\, z_i + w_i \geq 0,\ \forall\, i\in [n-1].
        \end{align*}
        Furthermore, the above constraints imply $0\leq s_i \leq 1$, $0\leq t_i \leq 1$.
      \end{theorem}
    inherits: []
    depends_on: ["Lemma 7"]
    readings:
      - choice: "n = 1"
        reading: "n at least 2"
        evidence: "G_i, z_1, and w_{n-1} do not exist for n = 1"
      - choice: "n = 2"
        reading: "the middle line of constraints is empty"
        evidence: "the index range"
  - label: "Example 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{example}[Representation of \text{$U(v, [0,1])$} with $n=2$ buyers]
        Under the assumptions of Theorem~\ref{thm:U-conic-rep} (linear, normalized $v_i$ sorted by $d_i$ in descending order), let $2\geq d_1 > d_2 \geq 0$.
        By Lemma~\ref{lemma:all-linear-represent-any-u}, for any feasible utilities $u \in U(v, [0,1])$, we can find $a\in [0,1]$ such that $u_i \leq v_i([0, a])$, $u_2 \leq v_2([a,1])$.
        Therefore,
          \[ U = U(v, [0,1]) = \left\{ (u_1, u_2)\geq 0: \exists\, a \in [0,1]\ \st u_1 \leq \frac{c_1}{2}a^2 + d_1 a,\, u_2 \leq \frac{c_2}{2}(1-a^2) + d_2(1-a)  \right\}. \]
        Clearly, $u\in U$ if and only if $u\geq 0$ and there exist $z_1$, $w_1$, $a$ such that
        \begin{align*}
          & u_1 \leq z_1, \ u_2 \leq 1 + w_1, \\
          & z_1 \leq \frac{c_1}{2} a^2 + d_1 a, \ w_1 \leq -\frac{c_2}{2} a^2 - d_2 a, \\
          & a\in[0,1].
        \end{align*}
        Since $a\in [0,1]$ and $\frac{c_i}{2} + d_i = 1$, $i=1,2$, the above inequalities imply the bounds on $(z_1, w_1)$:
        \begin{align*}
          & 0 \leq u_1 \leq z_1 \leq \frac{c_1}{2} + d_1 \leq 1, \\
          & -1 \leq -\frac{c_2}{2} - d_2 \leq w_1 \leq u_2 - 1 \leq \frac{c_2}{2} + d_2 - 1 = 0, \\
          & z_1 + w_1 = (d_1 - d_2) a + \left( (1-d_1) - (1-d_2) \right)a^2 = (d_1 - d_2) (a - a^2) \geq 0,
        \end{align*}
        where the last inequality uses $d_1 \geq d_2$ and $1 \geq a \geq a^2 \geq 0$.
        Therefore, $u\in U$ if and only if there exists $(z_1, w_1)$ and $a$ such that
        \begin{align}
          \begin{split}
            & u_1 \leq z_1, \ u_2 \leq 1 + w_1, \\
            & z_1 \leq \frac{c_1}{2} a^2 + d_1 a, \ w_1 \leq -\frac{c_2}{2} a^2 - d_2 a, \ a\in[0,1], \\
            & 0\leq z_1 \leq 1, \ -1\leq w_1 \leq 0,\ z_1 + w_1 \geq 0.
          \end{split}
        \end{align}
        Let the Pareto frontier be
        \[ U^\circ = \left\{ \left( \frac{c_1}{2}a^2 + \frac{d_1}{2}, \frac{c_2}{2}(1-a^2) + \frac{d_2}{2}(1-a) \right): a\in [0,1] \right\}. \]
        For specific values of $d_1, d_2$, the Pareto frontier $U^\circ$ and the set $U$ are illustrated in Figure~\ref{fig:U-set-2}, where $U$ is the region bounded by the axes and $U^\circ$.
        The Pareto frontier is in fact the image under an affine transformation of a parabola:
        \[ U^\circ = (0,1) + \Gamma, \]
        where $\Gamma$ is a (linearly transformed) parabola segment:
        \begin{align*}
          & \Gamma = \left\{ \left( \frac{c_1}{2}a^2 + d_1 a, -\frac{c_2}{2} a^2 - d_2 a \right): a\in [0,1] \right \} = G_1 \{ (s_1, s_1^2): s_1\in [0,1] \}.
        \end{align*}
        The feasible region for $(z_1, w_1)$ given by \eqref{eq:u1-u2-z1-w1-a-in-example} can be described as follows:
        \[ S_1 = \conv(\Gamma) = \conv(\bar{\Gamma}) \cap T_1,\]
        where $\bar{\Gamma}$ is the \emph{entire} curve of $\Gamma$ ($a\in [0,1]$ in the parametric description replaced by $a\in \RR$) and
        \[ T_1 = \{ (z_1, w_1)\in [0,1]\times [-1,0]: z_1 + w_1 \geq 0 \} \]
        is the triangular region given by the implied linear inequalities in \eqref{eq:u1-u2-z1-w1-a-in-example}.
        Since
        \[ \bar{\Gamma} = G_1 \{(s_1, s_1^2): s_1 \in \RR \}, \]
        we have
        \[ \conv(\bar{\Gamma}) = G_1 \conv( \{(s_1, s_1^2): s_1 \in \RR \} ) = G_1 \mathcal{C}. \]
        Hence, the feasible region for $(z_1, w_1)$ can be described by the linear inequalities in $T_1$ and $ (z_1, w_1) = G_1 (s_1, t_1)$, $(s_1, t_1) \in \mathcal{C}$.
        We have arrived at all linear and quadratic constraints given in Theorem~\ref{thm:U-conic-rep} for the case of $n=2$. Furthermore, we can also verify that $S_1 = G_1 \conv( \{(s_1, s_1^2): s_1 \in [0,1] \} )$, where
        \[ \conv( \{(s_1, s_1^2): s_1 \in [0,1] \} ) = \{ (s_1, t_1): 0\leq s_1 \leq 1,\, 0 \leq t_1 \leq 1,\, s_1^2 \leq t_1 \}. \]
        Therefore, we also know that $0\leq s_1, t_1 \leq 1$.
      \end{example}
    inherits: []
    depends_on: ["Theorem 4"]
    readings: []
  - label: "Theorem 5"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
        Let $v_i(\theta) = \frac{c_i}{2}\theta+d_i \geq 0$, $\theta\in [l,h]\subseteq [0,1]$.
        Assume
        \[ \Lambda_i = v_i([l,h]) = \frac{c_i}{2}(h^2 - l^2) + d_i(h-l) > 0. \]
        Denote $\hat{c}_i = (h-l)^2 c_i/ \Lambda_i$, $\hat{d}_i = (h-l) (c_i l + d_i) /\Lambda_i$. Then, for each $i$, the normalized valuation
        \[ \hat{v}_i(\theta) = \hat{c}_i(\theta)+\hat{d}_i\]
        satisfies $\hat{v}_i([0,1]) = 1$.
        Let $\sigma$ be a permutation of $[n]$ that sorts $\hat{d}_i$ in descending order, i.e., $\hat{d}_{\sigma(1)} \geq \dots \geq \hat{d}_{\sigma(n)}$.
        Let $P\in \{0,1\}^{n\times n}$ be the (inverse) permutation matrix of $\sigma$ with entries $P_{ij} = \mathbb{I}\{i = \sigma(j)\}$.
        Let $D\in \RR^{n\times n}$ be a diagonal matrix with $D_{ii} = \Lambda_i := \frac{c_i}{2}(h^2-l^2) + d_i(h-l)$. Then,
        \begin{align*}
          U(v, [l,h]) = D P \hat{U}^\sigma = \{ DP u: u\in \hat{U}^\sigma \},
        \end{align*}
        where $\hat{U}^\sigma = U(\hat{v}_{\sigma}, [0,1])$ is the set of feasible utilities given (sorted and normalized) valuations $\hat{v}_{\sigma(j)}$, $j \in [n]$ on $[0,1]$ with coefficients $\hat{c}_{\sigma(j)}, \hat{d}_{\sigma(j)}$.
        In other words, for any feasible utility vector $u\in U(v, [l,h])$, there exists $u' \in \hat{U}^\sigma$ such that
        \[ u_{\sigma(j)} = \Lambda_{\sigma(j)} u'_j,\ \forall\,j\in [n], \]
        and vice versa.
      \end{theorem}
    inherits: []
    depends_on: ["Theorem 4"]
    readings:
      - choice: "v_i(theta) = c_i/2 theta + d_i"
        reading: "v_i(theta) = c_i theta + d_i"
        evidence: "Lambda_i, hat c_i, hat d_i, and the proof use the coefficient c_i"
      - choice: "l at most h"
        reading: "l strictly below h"
        evidence: "Lambda_i > 0"
      - choice: "hat c_i(theta)"
        reading: "hat c_i times theta"
        evidence: "hat v_i is linear"
  - label: "Algorithm 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{algorithm}
        \caption{Partition $[l,h]$ according to $u\in U(v, [l,h])$}
        \textbf{Input:} coefficients $c_i, d_i$ s.t. $v_i(\theta) = c_i\theta + d_i \geq 0$, $\theta\in [l,h]$, vector of feasible utilities $u\in U(v, [l, h])$. \\
        Compute $\Lambda_i$, $\hat{c}_i$, $\hat{d}_i$, $i\in [n]$ as in Theorem~\ref{thm:U-conic-rep-general-vi}. \\
        Sort $\hat{d}_i$ in descending order and let $\sigma$ be a  permutation of $[n]$ such that $\hat{d}_{\sigma(1)} \geq \dots \geq \hat{d}_{\sigma(n)}$. \\
        Set $l_{\sigma(1)} = h_{\sigma(0)} = l$ (define $\sigma(0)  = 0$) and $h_{\sigma(n)} = h$.\\
        \textbf{For} $j = 1, \dots, n-1$:
        \begin{itemize}
          \item Set $i = \sigma(j)$ (buyer $i$ gets the $j$th interval, with left endpoint $l_i = l_{\sigma(j)} = h_{\sigma(j-1)}$).
          \item Find the right endpoint $h_i\in [l_i, h]$ such that $v_i([l_i, h_i]) = u_i$ by solving the following quadratic equation (the ``cut'' operation)
          \[ \frac{c_i}{2}(h_i^2 - l_i^2) + d_i(h_i - l_i) = u_i. \]
          \item Set $l_{\sigma(j+1)} = h_i$.
        \end{itemize}
         \textbf{Return:} $[l_i, h_i]$, $i\in [n]$ s.t. $v_i([l_i, h_i])\geq u_i$, where equality holds for $i=\sigma(1), \dots, \sigma(n-1)$.
      \end{algorithm}
    inherits: []
    depends_on: ["Theorem 5", "Lemma 7"]
    readings: []
  - label: "Example 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{example}
        [Representation of $U(v,{[l,h]})$ and Algorithm~\ref{alg:interval-partition-given-feasible-u}]
        Consider $n=4$ buyers with valuations $v_i(\theta) = c_i \theta + d_i\geq 0$, $\theta\in [l, h] = [0.3741, 0.8147]$. Here, the coefficients $c_i$ and $d_i$ of the valuations are
        \begin{align*}
          c &= (1.6253, -0.2604, -1.7084, 2.5419),\\
          d & = (-0.2972, 0.4864, 1.3919, 0.6464).
        \end{align*}
        The normalized coefficients $\hat{c}_i$, $\hat{d}_i$ and normalizing constants $\Lambda_i = v_i([l,h])$, as in Theorem~\ref{thm:U-conic-rep-general-vi}, are
        \begin{align*}
          \hat{c} &= (1.0708, -0.3460, -2.0, 0.5192),\\
          \hat{d} &= (0.4646, 1.1730, 2.0, 0.7404),\\
          \Lambda &= (0.2947, 0.1461, 0.1659, 0.9506).
        \end{align*}
        The order of descending $\hat{d}_i$ is $\sigma = (3, 2, 4, 1)$, i.e., $\hat{d}_3 \geq \hat{d}_2 \geq \hat{d}_4 \geq \hat{d}_1$.
        Therefore, the sorted arrays of $\hat{c}_i, \hat{d}_i$ are (e.g., $\hat{c}_{\sigma(1)} = \hat{c}_3 = -2.0$):
        \begin{align*}
          \hat{c}_\sigma &= (-2.0, -0.3460, 0.5192, 1.0708),\\
          \hat{d}_\sigma &= (2.0, 1.1730, 0.7404, 0.4646).
        \end{align*}
        Using $\hat c,\hat d$, we get the transformed valuation $\hat{v}_{\sigma(j)}(\theta) = \hat{c}_{\sigma(j)} \theta + \hat{d}_{\sigma(j)} \geq 0$ for each $j=1,\ldots,4$, with a normalized value such that $\hat{v}_{\sigma(j)}([0,1]) = 1$. The elements of the diagonal matrix $D$ are $ D_{jj} = \Lambda_{\sigma(j)}  = v_{\sigma(j)}([l,h])$, i.e.,
        \begin{align*}
          (D_{11}, D_{22}, D_{33}, D_{44}) = (\Lambda_3, \Lambda_2, \Lambda_4, \Lambda_1) = (0.1659, 0.1461, 0.9506, 0.2947).
        \end{align*}
        The statement $U(v, [l,h]) = DP \hat{U}^\sigma$ in Theorem
        \ref{thm:U-conic-rep-general-vi} is as follows:
        \begin{align*}
          u\in U(v ,[l,h]) \ \Leftrightarrow \ \exists\, u' \in \hat{U}^\sigma\ \st
          u_3 = \Lambda_3 u'_1, \ u_2 = \Lambda_2 u'_2, \ u_4 = \Lambda_4 u'_3,\ u_1 = \Lambda_1 u'_4.
        \end{align*}
        Here, the set $\hat{U}^\sigma$ can be represented by $O(n)$ linear and quadratic constraints with $O(n)$ auxiliary variables as in Theorem~\ref{thm:U-conic-rep}, since $\hat{v}_{\sigma(j)}$ are normalized on $[0,1]$ and $\hat{d}_{\sigma(1)} \geq \dots \hat{d}_{\sigma(4)}$. Next, suppose we are given $u\in U(v, [l,h])$ and need to find a partition of $[l,h]$ into $4$ intervals that achieve $u_i$. Here, we use $u = (0.0000, 0.0732, 0.0036, 0.5646) \in U(v, [l,h])$ (which is the equilibrium utility achieved on this interval in Example~\ref{ex:pwl-numerical}). The steps of Algorithm~\ref{alg:interval-partition-given-feasible-u} are as follows.
        \begin{itemize}
          \item The allocation order is $\sigma = (3, 2, 4, 1)$, i.e. decreasing in $\hat{d}_i$.
          \item Since $\sigma(1) = 3$, set $l_3 = l$ and find $h_3 \in [l,h]$ such that $v_3([l,h_3]) = u_3 = 0.0036$. This gives $[l_3, h_3] = [0.3741, 0.3789]$. Set $l_{\sigma(2)} = l_2 = h_3 = 0.3789$.
          \item For $\sigma(2) = 2$ we find $h_2 \in [l_2, h]$ such that $v_2([l_2, h_2]) = u_2$, which gives $[l_2, h_2] = [0.3789, 0.5815]$.
          \item Similarly, the next buyer is $\sigma(3) = 4$ and $[l_4, h_4] = [0.5815, 0.8147]$.
          \item The last buyer is $\sigma(4) = 1$, which gets an empty interval ($l_1 = h_1 =  h = 0.8147$), resulting in zero utility $u_1 = 0$.
        \end{itemize}
      \end{example}
    inherits: []
    depends_on: ["Algorithm 1"]
    readings: []
  - label: "Section 4.3 (program in u_ik)"
    kind: "definition"
    source: "own"
    statement: |
      Formally, the item space is $\Theta = [0,1]$ and each $v_i$ is a piecewise linear valuation on $[0,1]$. Let the union of their breakpoints be $a_0 = 0 \leq a_1 \leq \dots \leq a_{K-1} \leq a_K = 1$.
      For each buyer $i\in [n]$ and each subinterval $k\in [K]$, $v_i$ is linear on $[a_{k-1}, a_k]$:
      \[ v_i(\theta) = c_{ik} \theta + d_{ik},\ \ \theta \in [a_{k-1}, a_k]. \]
      For each $k$, let the set of feasible utilities with item space $[a_{k-1},a_k]$ and valuations $v_i$ be \[ U_k := U(v, [a_{k-1}, a_k]),\]
      as defined in \eqref{eq:def-U-U(v,Theta)}.
      Consider the following convex program, whose variables denote how much utility each buyer $i$ receives from each linear segment $k$:
      \begin{align}
        \begin{split}
            \sup_{(u_{ik}) \in \RR_+^{n\times K} } & \sum_{i=1}^n B_i \log \left(\sum_{k=1}^K u_{ik}\right) \\
          \st & (u_{1k}, \dots, u_{nk}) \in U_{k},\ \forall\,k \in [K].
        \end{split}
      \end{align}
    inherits: []
    depends_on: ["Theorem 5"]
    readings: []
  - label: "Theorem 6"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
        The supremum of \eqref{eq:convex-prog-u(ik)} is attained and is equal to $z^*$, the supremum of \eqref{eq:eg-primal}.
        For any optimal solution $(u^*_{ik})$ of \eqref{eq:convex-prog-u(ik)}, $u^*_i := \sum_{k=1}^K u^*_{ik}$ is the equilibrium utility of buyer $i$.
        Each interval $[a_{k-1}, a_k]$ can be divided into $n$ a.e.-disjoint subintervals $[l_{ik}, h_{ik}]$ such that $u^*_{ik} = v_i([l_{ik}, h_{ik}])$. Hence, $\Theta_i := \cup_{k=1}^K [l_{ik}, h_{ik}]$, $i\in[n]$ is an equilibrium allocation.
        Problem \eqref{eq:convex-prog-u(ik)} can be reformulated into the standard form \eqref{eq:conic-std-form} with dimensions $n_1 = O(nK)$, $n_2 = O(nK)$, $n_3 = O(n)$, $m = O(nK)$ and ${\rm nnz}(A) = O(nK)$. The minimum of the reformulation is $f^* = -z^*$.
        An optimal solution of the reformulation contains an optimal solution of \eqref{eq:convex-prog-u(ik)}, that is, $(u_{ik})\in \RR_+^{n\times K}$ such that $(u_{1k}, \dots, u_{nK})\in U_k$ for all $k$ and $\sum_k u_{ik} = u^*_i$ for all $i$.
      \end{theorem}
    inherits: ["Section 2 (normalizations)"]
    depends_on: ["Section 4.3 (program in u_ik)", "Lemma 7", "Theorem 5", "Program (P_EG)"]
    readings:
      - choice: "(u_1k, ..., u_nK) in U_k"
        reading: "(u_1k, ..., u_nk)"
        evidence: "the program"
      - choice: "big-O"
        reading: "absolute constants, for all n and K"
        evidence: "the proof counts variables and constraints"
      - choice: "a buyer with v_i = 0 on a whole piece"
        reading: "drop the buyer from that piece"
        evidence: "Theorem 5 assumes Lambda_i > 0"
  - label: "Theorem 7"
    kind: "result"
    source: "cited: Ben-Tal and Nemirovski, lecture notes (2019), Theorem 4.1.2"
    statement: |
      \begin{theorem} \cite[Theorem 4.1.2]{ben2019lectures}
        Let
        \[V = \max_{x\in X} f(x) - f^*,\ \ R = \sup_{x\in X} \|x\|,\] and $r>0$ be the radius of a Euclidean ball contained in $X$.
        For any $\epsilon>0$, a solution $x_\epsilon\in X$ such that $f(x_\epsilon) \leq f^* + \epsilon$ can be computed using no more than $N(\epsilon)$ calls to $\mathcal{S}$ and $\mathcal{G}$, followed by no more than $O(1)n^2 N(\epsilon)$ arithmetic operations to process the outputs of the oracles, where
        $N(\epsilon) = O(1) n^2 \log \left( 2+ \frac{V R}{\epsilon r} \right)$.
      \end{theorem}
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem 8"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
        For any $0 < \epsilon < 1$, we can compute $(u_{ik})\in \RR_+^{n\times K}$ such that
        \begin{align*}
          & (u_{1k}, \dots, u_{nk})\in U(v, [a_{k-1}, a_k]),\ \forall\, k\in [K],\\
          & u_i := \sum_i u_{ik} \geq u^*_i - \epsilon, \ \forall\, i \in [n]
        \end{align*}
        in $O\left( n^4 K \left( \log(nK) + \log \frac{\kappa}{\epsilon} \right) \right)$ time, where $\kappa = \frac{1}{\min_i B_i}$.
        Furthermore, a pure equilibrium allocation $\{\Theta_i\}$, where buyer $i$ receives an allocation $\Theta_i = \cup_k [l_{ik}, u_{ik}]$ of at most $K$ intervals,
        with value $v_i(\Theta_i) \geq u^*_i - \epsilon$,
        can be constructed in $O(nK)$ additional time.
      \end{theorem}
    inherits: ["Section 2 (normalizations)"]
    depends_on: ["Theorem 6", "Theorem 7", "Theorem 4", "Lemma 4"]
    readings:
      - choice: "sum over i of u_ik"
        reading: "sum over k"
        evidence: "u_i is a utility over pieces"
      - choice: "'time'"
        reading: "exact real arithmetic operations, square roots included"
        evidence: "Theorem 7 counts arithmetic operations and Algorithm 1 takes roots"
      - choice: "'pure equilibrium allocation'"
        reading: "a pure allocation with utilities within epsilon of equilibrium"
        evidence: "the displayed guarantee"
  - label: "Example 4"
    kind: "result"
    source: "own"
    statement: |
      \begin{example}
        [Linear $v_i$]
        Let there be four buyers with budgets $B = (0.1, 0.3, 0.2, 0.4)$ and normalized linear $v_i$ with intercepts $d = (1.2, 0.6, 0.3, 1.9)$, which implies $c = (-0.4,  0.8,  1.4, -1.8)$. Ordering the buyers by decreasing intercept gives $\sigma = (4, 1, 2, 3)$.
        Figure~\ref{fig:n-linear} illustrates the equilibrium prices $p^*$ and the scaled valuation $\beta^*_i v_i$ for each buyer. Buyer $4$ receives the leftmost interval $[0, 0.3713]$, buyer $1$ receives $[0.3713, 0.4921]$, and so on.
        For each buyer, its allocated interval $[l_i,h_i]$ is precisely the segment where it ``wins'', i.e., $[l_i, h_i] = \{p^* = \beta^*_i v_i\}$.
        Since all buyers have distinct $d_i$ and positive budgets, this is the unique pure allocation. The fact that this pure allocation is indeed an equilibrium allocation (with the corresponding $\beta^*$) can also be verified using Corollary~\ref{cor:check-pure-alloc-ME}.
      \end{example}
    inherits: ["Assumption 1"]
    depends_on: ["Lemma 5"]
    readings: []
  - label: "Example 5"
    kind: "result"
    source: "own"
    statement: |
      \begin{example}
        [Piecewise linear $v_i$]
        Let there be $n=4$ buyers, each with piecewise linear valuations $v_i$ with $K = 3$ pieces. Each buyers' linear pieces share endpoints $0 = a_0 < a_1 < a_2 < a_3 = 1$, with $a_1 = 0.3741$, $a_2 = 0.8147$.
        Solving the convex program \eqref{eq:convex-prog-u(ik)} gives equilibrium utilities $u^*_{ik}$ for all $i,k$, where $u^*_{ik}$ is the amount of utility buyer $i$ gets from segment $[a_{k-1}, a_k]$ (which can be $0$ for some buyer-segment pairs).
        Similarly to the linear case above, we divide each segment  $[a_{k-1}, a_k]$ among the buyers according to their $u^*_{ik}$ and their ordering according $\hat{d}_i$  on interval $k$ (c.f. Lemma~\ref{lemma:all-linear-represent-any-u}).
        In the final pure allocation, each buyer $i$ gets a union of at most $K$ intervals, one from each $[a_{k-1}, a_k]$, which is a subset of its winning set $\{p^* = \beta^*_i v_i\}$.
        The solution is illustrated in Figure~\ref{fig:n-pwl} using $\beta^*_i v_i$ and $p^*$.
        For example, on $[a_0, a_1]$, since $p^* > \beta^*_3 v_3$ everywhere on the segment, buyer $3$ does not get allocated anything from this interval, and thus $u^*_{31} = 0$. The same is true for buyer $4$ on $[a_0, a_1]$.
      \end{example}
    inherits: []
    depends_on: ["Theorem 6"]
    readings: []
  - label: "Lemma 8"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
        Let $\phi(\beta, \theta) = \max_i \beta_i v_i(\theta)$. For any $\theta\in \Theta \subseteq \RR^d$, a subgradient of $\phi(\cdot, \theta)$ at $\beta$ is $ g(\beta, \theta) = v_{i^*}(\theta) \mathbf{e}^{(i^*)}$, where $i^* \in \argmax_i \beta_i v_i(\theta)$ (taking the smallest index if there is a tie). Hence, a subgradient of $\phi$ at $\beta$ is $\phi'(\beta) = \int_{\Theta} g(\beta, \theta) d\theta = \mu(\Theta) \cdot \EE_\theta g(\beta, \theta) \in \partial \phi(\beta)$, where the expectation is taken over the uniform distribution $\theta\sim {\rm Unif}(\Theta)$.
      \end{lemma}
    inherits: ["Section 2 (setup)"]
    depends_on: []
    readings:
      - choice: "integral d theta"
        reading: "with respect to mu"
        evidence: "mu(Theta) appears in the same display"
  - label: "Algorithm 2"
    kind: "definition"
    source: "own"
    statement: |
      \begin{algorithm}
        Initialize: Choose $\beta^1 \in {\rm dom}\, \Psi$ and $\bar{g}^0 = 0$\\
        \noindent\it{For} $t=1,2, \dots$:
          \hspace{10pt} Sample $\theta_t \sim \mathcal{D}$ and compute $g^t \in \partial_\beta f(\beta, \theta_t)$
          \hspace{10pt} $\bar{g}^t = \frac{t-1}{t}\bar{g}^{t-1} + \frac{1}{t}g^t$
          \hspace{10pt} $\beta^{t+1} = \argmin_\beta \left\{ \langle \bar{g}^t, \beta \rangle + \Psi(\beta) \right\}$ $\ (*)$
        \caption{Stochastic dual averaging (SDA)}
      \end{algorithm}
    inherits: []
    depends_on: []
    readings:
      - choice: "g^t in the subdifferential at beta"
        reading: "at beta^t"
        evidence: "the proof of Theorem 9"
      - choice: "argmin"
        reading: "minimum over dom Psi, unique by strong convexity"
        evidence: "Psi is infinite outside its domain"
  - label: "Theorem 9"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
        Assume $v_i \in L^2(\Theta)$, that is, $\langle v_i^2, \ones\rangle = \EE_\theta[v_i(\theta)^2 ] < \infty$ for all $i$.
        Let
        \[ G^2 := \EE_\theta [\max_i v_i(\theta)^2]  < \infty, \ \sigma = \min_i B_i.\]
        Let $\tilde{\beta}^t := \frac{1}{t} \sum_{\tau = 1}^t \beta^\tau$.
        Then,
        \begin{align*}
          & \EE \| \beta^t - \beta^* \|^2 \leq \frac{6 + \log t}{t} \times \frac{G^2}{\sigma^2} , \\
          & \EE \|\tilde{\beta}^t - \beta^* \|^2 \leq \frac{6(1+\log t) + \frac{1}{2}(\log t)^2}{t} \times \frac{G^2}{\sigma^2}.
        \end{align*}
        Further assume that $v_i \leq G$ a.e. for all $i$.
        Then, for any $\delta>0$, with probability at least $ 1 - 4\delta \log t$, we have \[\|\tilde{\beta}^t - \beta^*\|^2 \leq \frac{2M_t}{\sigma},\]
        where
        \begin{align*}
          & M_t = \frac{\Delta_t}{t} + \frac{4 G}{t}\sqrt{\frac{\Delta_t \log (1/\delta)}{\sigma}} + \max \left\{ \frac{16 G^2}{\sigma}, 6V \right\}\frac{\log (1/\delta)}{t}, \\
          & \Delta_t = \frac{G^2}{2\sigma} (6 + \log t), \\
          & V = n + \log \frac{1}{\sigma}.
        \end{align*}
      \end{theorem}
    inherits: ["Section 2 (setup)", "Section 2 (normalizations)"]
    depends_on: ["Algorithm 2", "Lemma 8", "Lemma 4"]
    readings:
      - choice: "G in the second half"
        reading: "any constant with v_i at most G almost everywhere (the essential supremum), not the root mean square"
        evidence: "with G^2 = E max v_i^2 the condition v_i <= G forces max_i v_i = G a.e."
      - choice: "delta"
        reading: "0 < delta < 1"
        evidence: "log(1/delta) is under a square root"
      - choice: "beta^1"
        reading: "any deterministic point of dom Psi = prod [B_i,1]"
        evidence: "Algorithm 2"
      - choice: "theta_t"
        reading: "i.i.d. uniform"
        evidence: "Algorithm 2 and the paragraph after it"
  - label: "Section 6 (QLME)"
    kind: "definition"
    source: "own"
    statement: |
      A market equilibrium under QL utilities (QLME) is a pair of allocations $x^* = (x_i)\in (L_1(\Theta)_+)^n$ and prices $p^*\in L_1(\Theta)_+$ such that
      \begin{itemize}
          \item For each buyer $i$, their allocation is optimal:
              \[ x^*_i \in \argmax \{ \langle v_i - p^*, x_i \rangle: \langle p^*, x_i\rangle \leq B_i,\, x_i \in L_\infty(\Theta)_+\}. \]
          \item Market clears: $\langle p^*,  \ones - \sum_i x^*_i \rangle = 0$.
      \end{itemize}
    inherits: []
    depends_on: []
    readings:
      - choice: "supply feasibility"
        reading: "sum_i x*_i at most 1 is part of the definition"
        evidence: "the linear definition has it, and Theorem 10(d) is false without it"
      - choice: "x* in L_1 or L_infinity"
        reading: "L_infinity"
        evidence: "the demand set and Theorem 10(d) use L_infinity"
  - label: "Programs (P_QLEG) and (D_QLEG)"
    kind: "definition"
    source: "own"
    statement: |
      Here, we consider the infinite-dimensional ``primal'' Eisenberg-Gale convex program:
      \begin{align}
          \begin{split}
          \sup\, & \sum_i (B_i \log u_i - \delta_i) \\
          \st & u_i \leq \langle v_i, x_i \rangle + \delta_i,\, \forall\, i \in [n], \\
          & \sum_i x_i \leq \ones,\,  \\
          & u_i \geq 0,\ \delta_i \geq 0,\ x_i \in L_1(\Theta)_+,\ \forall\, i \in [n].
          \end{split}
          \tag{$\mathcal P_{\rm QLEG}$}
      \end{align}
      The ``dual'' is
      \begin{align}
          \begin{split}
              \inf\, & \langle p, \ones \rangle - \sum_i B_i \log \beta_i \\
              \st & p \geq \beta_i v_i,\ \beta_i \leq 1,\ \forall\, i \in [n], \\
              & p \in L_1(\Theta)_+,\ \beta\in \RR^d_+.
          \end{split}
          \tag{$\mathcal D_{\rm QLEG}$}
      \end{align}
    inherits: []
    depends_on: []
    readings:
      - choice: "beta in R^d_+"
        reading: "R^n_+"
        evidence: "one beta per buyer"
      - choice: "x_i in L_1"
        reading: "pairing with v_i is finite because sum x_i is at most 1"
        evidence: "supply feasibility"
  - label: "Theorem 10"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
          The following results hold regarding \eqref{eq:ql-eg-primal} and \eqref{eq:ql-eg-dual-p-beta}.
          \begin{enumerate}[label=(\alph*)]
              \item The supremum of \eqref{eq:ql-eg-primal} is attained via an optimal solution $(x^*, \delta^*)$, in which $x^* = (x^*_i)$ is a pure allocation, that is, $x^*_i = \ones_{\Theta_i}$ for a.e.-disjoint measurable subsets $\Theta_i \subseteq \Theta$.
              \item The infimum of \eqref{eq:ql-eg-dual-p-beta} is attained via an optimal solution $(p^*, \beta^*)$, in which $\beta^*\in \RR^n_+$ is unique and $p^* = \max_i \beta^*_i v_i$ a.e.
              \item Given a feasible $(x^*, \delta^*)$  to \eqref{eq:ql-eg-primal} and a feasible $(p^*, \beta^*)$ to \eqref{eq:ql-eg-dual-p-beta}, they are both optimal solutions of their respective convex programs if and only if the following KKT conditions hold:
              \begin{align*}
                  & \left \langle p^*, \ones - \sum_i x^*_i \right \rangle = 0, \\
                  & u^*_i := \frac{B_i}{\beta^*_i}, \ \forall\, i, \\
                  & \delta^*_i (1 - \beta^*_i) = 0,\ \forall\, i,\\
                  & \langle p^* - \beta^*_i v_i, x^*_i \rangle = 0, \ \forall \, i.
              \end{align*}
              \item A pair of allocations and prices $(x^*, p^*) \in (L_\infty(\Theta)_+)^n \times L_1(\Theta)_+$ is a QLME if and only if there exists $\delta^* \in \RR_+^n$ and $\beta^*\in \RR_+^n$ such that $(x^*, \delta^*)$ and $(p^*, \beta^*)$ are optimal solutions of \eqref{eq:ql-eg-primal} and \eqref{eq:ql-eg-dual-p-beta}, respectively.
          \end{enumerate}
      \end{theorem}
    inherits: []
    depends_on: ["Section 6 (QLME)", "Programs (P_QLEG) and (D_QLEG)", "Lemma 1"]
    readings:
      - choice: "normalization of values"
        reading: "v_i(Theta) > 0 only"
        evidence: "the paper says valuations and budgets cannot both be normalized"
      - choice: "u*_i := B_i/beta*_i in part (c)"
        reading: "a definition, as printed; the intended condition is u*_i = \\lt v_i, x*_i> + delta*_i = B_i/beta*_i"
        evidence: "the proof reads it as tightness of the second inequality; the difference is a finding"
  - label: "Section 6 (bounds)"
    kind: "result"
    source: "own"
    statement: |
      \paragraph{Stochastic optimization.}
      Similar to the case of linear utilities (Lemma~\ref{lemma:equi-bounds}), we can establish bounds on equilibrium quantities such as the equilibrium utility prices $\beta^*$. For a finite-dimensional Fisher market with buyers having QL utilities, \cite[Lemma~2]{gao2020first} gives bounds on equilibrium prices. Similar to their proof, we can show that
      \[u^*_i \leq v_i(\Theta) + B_i \leq 1+B_i \ \Rightarrow\ \beta^*_i = \frac{B_i}{u^*_i} \geq \frac{B_i}{ v_i(\Theta) +B_i} > 0.  \]
      It follows that we can add the following bounds (together with the existing bound $\beta_i\leq 1$)
      \[ \frac{B_i}{v_i(\Theta) + B_i} \leq \beta_i \leq  1, \]
      to \eqref{eq:ql-eg-dual-p-beta} without affecting its (unique) optimal solution $\beta^*$.
    inherits: []
    depends_on: ["Theorem 10"]
    readings:
      - choice: "u_i* at most 1 + B_i"
        reading: "needs v_i(Theta) at most 1"
        evidence: "Section 6 does not normalize v_i"
  - label: "Lemma EC.1"
    kind: "result"
    source: "cited: Dvoretzky, Wald, and Wolfowitz (1951), Theorems 1 and 4"
    statement: |
      \begin{lemma}
        Let $\mu_i$ be finite measures on $\Theta$, $i\in m$.
        Let
        \begin{align*}
          & \mathcal{X} = \left\{ (x_1, \dots, x_p): \sum_j x_j = \ones, \, \almeve,\, \text{each $x_j$ is a nonnegative measurable function on $\Theta$} \right\}, \\
          & \mathcal{S} = \left\{ (\Theta_1, \dots, \Theta_p) \in \mathcal{M}^p: \text{ $\Theta_i \cap \Theta_j = \emptyset$ for all $i\neq j$, $\cup_i \Theta_i = \Theta$}\right\}.
        \end{align*}
        Define
        \begin{align*}
          & \mathcal{U} = \left\{ u\in \RR^{m\times p}: u_{ij} = \int_{\Theta} x_j d\mu_i,\, (x_1, \dots, x_p)\in\mathcal{X} \right\}, \\
          & \mathcal{U}' = \left\{ u\in \RR^{m\times p}: u_{ij} = \mu_i(\Theta_j),\, (\Theta_1, \dots, \Theta_p) \in \mathcal{S} \right\}.
        \end{align*}
        The set $\mathcal{U}$ is convex and compact. Furthermore, if each $\mu_i$ is atomless, then, $\mathcal{U}' = \mathcal{U}$.
      \end{lemma}
    inherits: []
    depends_on: []
    readings: []
symbols:
  - name: "v_i"
    meaning: "both the function and the measure A -> integral of v_i over A; v_i(Theta_i) is a measure, v_i(theta) a value"
  - name: "p^*(A)"
    meaning: "the integral of p* over A"
  - name: "\\mathcal{C}"
    meaning: "the epigraph of the square, {(t_1,t_2): t_1^2 <= t_2}, not a cone; C without calligraphy is the constant ||B||_1 - sum B_i log B_i"
  - name: "G, G_i"
    meaning: "G_i is a 2x2 matrix in Theorem 4; G is a bound on values in Theorem 9, with two meanings (see its readings)"
  - name: "D, D_i(p)"
    meaning: "D is a diagonal matrix in Theorem 5; D_i(p) is the demand set"
  - name: "\\sigma"
    meaning: "a permutation in Theorem 5, Algorithm 1, and the examples; the strong convexity modulus min_i B_i in Theorem 9"
  - name: "w^*"
    meaning: "the dual infimum; in the proof of Theorem 10(a) it is the primal supremum"
  - name: "z_i, w_i"
    meaning: "auxiliary variables of Theorem 4: the first i buyers' last share seen by buyer i, and minus the share seen by buyer i+1"
  - name: "\\hat{d}_i"
    meaning: "normalized value at the left end of the interval, not of the original intercept"
  - name: "u^*_i in Section 6"
    meaning: "value plus unspent budget, B_i/beta_i, not the equilibrium utility"
```

## Findings

### Lemma 6: Pareto optimal allocations need not be equilibrium allocations (moderate)

**Counterexample.** `Θ = [0, 1]`, `v₁(θ) = 4 max(1 − 2θ, 0)`, `v₂ = 1`, so
`v₁(Θ) = v₂(Θ) = 1`. Take `x₁ = 1` on `[0, 1/2]` and `x₂ = 1` on `[1/2, 1]`; the utilities are
`(1, 1/2)`.

- *Pareto optimal.* Utility 1 is the most buyer 1 can get, and it forces `x₁ = 1` almost everywhere
  on `[0, 1/2)`. Buyer 2 then gets at most `1/2`.
- *No budgets and prices support it.* Suppose `(x, p)` is an equilibrium for `(B₁, B₂)`.
  - If both budgets are positive, Corollary 1 gives `p ≥ β_i v_i` with equality where `x_i > 0`,
    for `β_i = B_i/u_i > 0`. On `[0, 1/2]` this needs `β₁v₁ ≥ β₂`, which fails near `1/2`, where
    `v₁` tends to 0.
  - If `B₂ = 0`, buyer 2's demand has a maximizer only if `p > 0` almost everywhere. Then
    `⟨p, x₂⟩ > 0 = B₂`, so `x₂` is not affordable.
  - If `B₁ = 0`, the same argument gives `p > 0` almost everywhere on `[0, 1/2)`, and `x₁` is not
    affordable.

**The failing step.** The proof takes a supporting vector `β°` of the utility set at `u°`, sets
`B_i = β°_i u°_i`, and concludes from `β°_i ⟨v_i, x_i⟩ ≤ B_i` that `⟨v_i, x_i⟩ ≤ u°_i`. That needs
`β°_i > 0`, and the proof shows only `β°_i ≥ 0`. In the example the only supporting direction is
`β° = (1, 0)`. The proof also treats a pure allocation with the same utilities, not the given
`x°`.

**Repair (by hand).** Assume `v_i > 0` almost everywhere for each `i`. Give zero-utility buyers
budget 0. If `β°_i = 0` for some buyer with `u°_i > 0`, then `p° = max_j β°_j v_j` vanishes almost
everywhere on `{x°_i > 0}`, while some `β°_j v_j > 0` there, a contradiction. So `p° > 0` almost
everywhere, zero-budget buyers demand only 0, and the printed argument finishes. It works for `x°`
directly: `β°` maximizes at `u°`, so `Σ_i ∫ (p° − β°_i v_i) x°_i + ∫ p° (1 − Σ_i x°_i) = 0`, and
each term is zero. This needs a separating hyperplane in `R^n` for the convex set `U`, not
compactness or Lyapunov's theorem.

**Severity.** Moderate: the lemma is advertised as a "technical contribution" for "general `L¹`
buyer valuations", but nothing else in the paper needs the general case. Normalized linear
valuations are positive on `(0, 1)`, so Lemma 7 survives. This is a judgment call; `major` is
defensible if the lemma is read as a main result. The finite theorem in cslib-frontier
(`Market/Welfare.lean`) has the same boundary: a quasi-equilibrium in general, a full equilibrium
only with positive incomes.

### Lemma 3(b): strong duality is asserted, not proved (moderate)

The proof of "both optimal implies the KKT conditions" says `C + z* = w*` if and only if the chain
of inequalities is tight. That is correct, but the equality `C + z* = w*` is never established. The
text after the lemma says it has been shown. A construction appears only in commented-out LaTeX.
Theorem 1(c), the forward half of Theorem 2, Corollary 2, and Theorem 10(c) and (d) rest on it. (The
converse half of Theorem 2, Corollary 1, Theorem 3, and Lemma 4 need only weak duality.)

**Repair (by hand).** Let `u*` maximize `Σ B_i log u_i` over `U`, and let `β_i = B_i/u*_i`. For
`u ∈ U` the segment from `u*` to `u` lies in `U`, so the derivative at `u*` gives
`Σ β_i u_i ≤ Σ B_i`. Choosing `x` to give each item to a buyer with the largest `β_i v_i` gives
`∫ max_i β_i v_i ≤ Σ B_i`. So `p = max_i β_i v_i` has dual value at most
`Σ B_i − Σ B_i log β_i = C + z*`, and weak duality makes it an equality. The finite version of the
first step is this repo's `Fisher.IsEGOptimal.sum_ratio_le`.

### Theorem 8: the time bound does not match its proof (moderate)

- **Exponent.** The statement gives `O(n⁴K(log(nK) + log(κ/ε)))`. The proof ends with
  `O((nK)⁴(log(nK) + log(κ/ε)))`, which is larger by `K³`. The introduction claims only a
  polynomial-time algorithm, which survives.
- **No interior.** The relaxed constraints `u = Λû + ε` and `G(s, t) = (z, w) + (ε, ε)` are still
  equalities, so the region lies in a proper affine subspace and contains no ball. "It can be
  easily verified" that it contains one of radius `ε/2` is false as printed. Two-sided
  inequalities, or eliminating variables, fix it.
- **Missing square root.** An objective gap `ε` with modulus `σ = 1/κ` gives
  `‖u − u*‖² ≤ 2εκ`, not `‖u − u*‖ ≤ 2εκ`. The inequality also takes `u*` to be the minimizer over
  the enlarged region, which it is not.
- **Unbounded variables.** The bound on `R` uses `|s|, |t| ≤ 1`, which fails with ties (Theorem 4).

With `ε` replaced by a polynomial in `ε`, `1/κ`, `1/n`, and `1/K`, only logarithms change, so the
`(nK)⁴` bound survives by my derivation. "Sum over `i` of `u_ik`" should be over `k`.

### Theorem 4: the bounds on s and t fail with ties (minor)

The theorem allows `d_i = d_{i+1}` and says the constraints imply `0 ≤ s_i ≤ 1` and
`0 ≤ t_i ≤ 1`. In general `z_i + w_i = (d_i − d_{i+1})(s_i − t_i)`. If `d_i > d_{i+1}`, the
constraint `z_i + w_i ≥ 0` gives `s_i² ≤ t_i ≤ s_i`, and the claim follows. If `d_i = d_{i+1}` it
says nothing:

| `d_i = d_{i+1}` | feasible `(s, t)` | `(z, w)` |
|---|---|---|
| 1 | `(0, 100)` | `(0, 0)` |
| 2 | `(3/2, 5/2)` | `(1/2, −1/2)` |
| 0 | `(−1/2, 1/2)` | `(1/2, −1/2)` |

So "the first `n` dimensions of a convex compact set" also fails. The equivalence itself is true
with ties (by hand; script: 4,000 random feasible points with `n = 3`, ties included). Repair: state
the last sentence for distinct intercepts, or add `0 ≤ s_i, t_i ≤ 1` to the constraints, which
changes nothing else because the "only if" construction uses `t_i = s_i²` with `s_i ∈ [0, 1]`.

### Theorem 10(c): one condition is missing (minor)

The second condition is printed `u*_i := B_i/β*_i`, a definition, so nothing ties `β*` to
`(x*, δ*)`. With one buyer, `v = 1`, `B = 1`, `x* = 1`, `p* = β* = 1`, and `δ* = 1`, every printed
condition holds, and so does `u ≤ ⟨v, x⟩ + δ`. But the objective at `δ = 1` is at most
`log 2 − 1 < 0`, its value at `δ = 0`. The intended condition is
`⟨v_i, x*_i⟩ + δ*_i = B_i/β*_i`; with it the equivalence holds, given strong duality as in Lemma 3.
Parts (a), (b), and (d) are true under the outline's readings.

### Theorem 9: two meanings of G, and what the proof cites (minor)

**Second half.** `G² = E max_i v_i²`, and then "further assume `v_i ≤ G`". The two force
`max_i v_i = G` almost everywhere. The bound needs `‖g^t‖ ≤ G` surely, so `G` should be an
essential supremum.

**First half, true (by hand).** The paper cites Xiao's Corollary 4 (whose proof gives
`(6 + ln t)/t · G²/σ²`), but Xiao starts at the minimizer of the regularizer, and Algorithm 2 allows
any starting point. A direct argument covers it. Let `A_s = min_β (⟨Σ_{r≤s} g^r, β⟩ + sΨ(β))`,
attained at `β^{s+1}`. Strong convexity with modulus `(s−1)σ` gives, for `s ≥ 2`,

`A_s ≥ A_{s−1} + ⟨g^s, β^s⟩ + Ψ(β^{s+1}) − ‖g^s‖²/(2(s−1)σ)`.

Sum to `m`, compare `A_m` with its value at `β*` minus `(mσ/2)‖β^{m+1} − β*‖²`, and take
expectations: for `s ≥ 2` the terms `⟨g^s, β^s − β*⟩ + Ψ(β^s) − Ψ(β*)` have nonnegative mean,
because `β^s` is independent of `θ_s` and `β*` is optimal. With `0 ≤ Ψ ≤ log(1/σ)` this gives

`E‖β^{m+1} − β*‖² ≤ (2/(mσ)) [ (G²/(2σ)) H_{m−1} + log(1/σ) + G ]`,

where `H` is the harmonic number. The normalizations give `G ≥ 1` and `σ ≤ 1/n`, so the right side
is at most `(6 + log(m+1))/(m+1) · G²/σ²` for `n ≥ 2`; for `n = 1` the box is a point, and `t = 1`
is `n(1−σ)² ≤ 6G²/σ²`. The first iterate enters only through `g¹`. The bound on the average follows
by convexity. Script: on a grid of `n` and `m` with `G = 1`,
this bound is at most 0.74 times the paper's, and the ratio of simulated error to the paper's bound is at most 0.003 on a small market.

**Constant `V`.** `V = n + log(1/σ)` bounds the expected loss, while Kakade and Tewari need a
pointwise bound `G + log(1/σ)`. This has no effect: `6V` and `6(G + log(1/σ))` are both at most
`12G²/σ`, so the maximum in `M_t` is always `16G²/σ`.

**Proof typos.** `‖g^t‖² ≤ max_i v_i` lacks a square on the right; `Δ_t` is printed with `G³`.

### Smaller slips

Remarks and nits; none changes a result once read as the outline says.

- **QLME definition (Section 6).** It omits `Σ x_i ≤ 1`. Without it Theorem 10(d) fails: `n = 1`,
  `B = 1`, `v = 2`, `p = 1`, `x = 2` on `[0, 1/2]` satisfies both bullets and is infeasible.
- **Cut formula (Section 4.1).** The discriminant should be `d² + c(ca² + 2da + 2u₀)`. At `c = 1`,
  `d = a = 0`, `u₀ = 1/2` the printed one is `−1`; the answer is `b = 1`. The formula also needs
  `c ≠ 0`.
- **Theorem 5.** `v_i(θ) = (c_i/2)θ + d_i` should be `c_i θ + d_i`.
- **Theorem 6 (remark).** A valuation that vanishes on a whole piece makes `Λ_ik = 0`, so Theorem 5
  does not apply. Dropping that buyer from the piece fixes it.
- **Corollary 3 (remark).** With `v_i(Θ_i) = 0` the quotient `B_i/v_i(Θ_i)` is undefined; under
  Lean's convention `B/0 = 0` the empty allocation with `n = 1` would meet both conditions and is not
  an equilibrium. The hypothesis `v_i(Θ_i) > 0` is needed.
- **Section 3 (Weller).** `β*_i = 1/(n v_i(Θ))` should have `v_i(Θ_i)`.
- **Section 6 (bounds).** `u*_i ≤ 1 + B_i` needs `v_i(Θ) ≤ 1`, which Section 6 does not assume. The
  second bound, with `v_i(Θ)`, is right.
- **Example 1.** The integral printed `23/120` uses `0.1θ`; with the stated `0.1θ²` it is `14/75`.
- **Example 2, convex hull (found while formalizing).** The hull of the arc `{(a, a²) : 0 ≤ a ≤ 1}`
  is `{s² ≤ t ≤ s}`. The printed set `{0 ≤ s ≤ 1, 0 ≤ t ≤ 1, s² ≤ t}` also contains `(0, 1)`. The
  representation of `U` is right, because its constraint `z₁ + w₁ ≥ 0` gives `t ≤ s` when
  `d₁ > d₂`.
- **Example 2, frontier.** It is printed with `d₁/2` and `(d₂/2)(1 − a)` for `d₁a` and `d₂(1 − a)`.
- **Example 3.** `D_jj = Λ_σ(j)` contradicts Theorem 5's `D_ii = Λ_i`. Its utilities
  `(0, .0732, .0036, .5646)` are consistent with its own cuts but are not those of Example 5, which
  it says it is taken from: solving that market again gives `(0, .0579, .0190, .6090)`.
- **Example 4.** Recomputed: `β* = (.8059, .8136, .7057, .6880)`, cuts `.3713, .4921, .8199`; it
  agrees with print to the last digit. The appendix text calls buyer 4 "buyer 3" in the first cut.
- **Example 5, appendix.** The utility matrix is right. The text swaps `u*_22` and `u*_32`, prints
  `[0.1148, 1]` for `[0.1148, 0.3741]`, and gives the last piece to buyer 4 where the matrix gives it to buyer 3.
- **Proof of Theorem 1(a).** The threshold `ε` uses `‖B‖_∞` where `min_i B_i` is needed.
- **Proof of Theorem 2.** The converse divides by `p*(A)`, which can be 0. Then `A` is free and
  `v_i(A) > 0`, so demand has no maximizer, and the conclusion stands.
- **Proof of Corollary 2.** `Θ_i = {p* = β*_i v_i}` holds only as an inclusion.
- **Proof of Lemma 7.** It cites itself where Lemma 6 is meant.
- **Proof of Theorem 2.** The forward direction cites the quasilinear dual in place of the linear one.
- **Proof of Theorem 4.** It uses the hull of Example 2 in the same too large form. The bounds on `s_i`
  and `t_i` still follow from `z_i + w_i ≥ 0` when the intercepts differ.
- **Proof of Theorem 5.** In the display for `Λ_i`, `(l − h)(c_i l + d_i)` should have `h − l`.
- **Proof of Theorem 6.** In the program (CP), `w_nk` should be `w_{n−1,k}`, the box constraints should
  range over `i ≤ n − 1`, and `w′_ik = −w′_ik` should be `w′_ik = −w_ik`.
- **Proof of Theorem 10(d).** From equilibrium to optimality, it replaces the equilibrium price by `max_i
  β*_i v_i` without showing that they agree. From optimality to equilibrium, it never checks the budget
  constraint, which follows from the equation missing in Theorem 10(c). The Lean proof has both steps.
- **Notation.** The `L^q` norm lacks the power `1/q`, the quasilinear dual has `β ∈ R^d` for `R^n`, and the
  norm for countably many items ignores the weights `μ(θ)`.
- **Proof of Theorem 10(a).** The claimed bound `Σ B_i log v_i(Θ)` is wrong when `v_i(Θ) < B_i`
  (for `v(Θ) = 1/2`, `B = 1` the supremum is `−1/2`, above `log(1/2)`). A finite bound exists. "`u* ∈
  U`" should be `u* − δ*`, up to free disposal.

## Assumption ledger

These are the hypotheses in the Lean that the paper does not state.

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| All market results | A measurable space with a finite measure `μ`, in place of compact `Θ ⊂ R^d` | Generalizes; topology is never used | implied by the setting |
| Lemma 1 (`U = U'`), Theorems 1(a) and 10(a) | `μ` atomless | Lyapunov; false for discrete `Θ` | implied by the setting (Lebesgue measure) |
| Lemma 3, Corollary 3 | `β_i > 0`; `v_i(Θ_i) > 0` | `B_i/β_i` and `B_i/v_i(Θ_i)` appear | regularity the expressions presuppose |
| Lemma 6 (repair) | `v_i > 0` almost everywhere for each `i` | The counterexample | omitted by the paper (a finding) |
| Theorem 4 | `n ≥ 2`; distinct intercepts for the last sentence | Indices; ties | the second is omitted by the paper (a finding) |
| Theorem 5 | `l < h` | `Λ_i > 0` | implied by the setting |
| Theorem 6 | None for the value, the equilibrium, and the intervals: a buyer may have no value for a piece. For the conic form of a piece, all buyers have positive value there | Theorem 5 | the second is omitted by the paper (remark) |
| Theorem 6 | Linear formula required on the open pieces only | Two pieces share a breakpoint | implied by the setting (null sets) |
| Theorem 9 | `θ_t` measurable, i.i.d. with law `μ`, a probability measure; ties go to the smallest index, as in Lemma 8; the start is not random | Expectations | implied by the setting |
| Theorem 9 | `v_i` has a measurable representative, which the algorithm samples | `v_i(θ_t)` must be a random variable | implied by the setting |
| Theorem 9, second half (not formalized) | `G` an almost sure bound; `0 < δ < 1` | See the finding | omitted by the paper (a finding) |
| Theorem 10(d) | `Σ x_i ≤ 1` in QLME | See the finding | omitted by the paper (a finding) |

## What is formalized

Everything with mathematical content except Theorem 8, the high-probability half of Theorem 9, the
assembled standard form in Theorem 6, and cited or numerical items. Market results hold on any
measurable space, with a finite measure where existence is claimed and an atomless one where purity
is.

| Label | Lean | Verdict (severity) |
|---|---|---|
| Theorem 1 | `exists_isPrimalOptimal_pure`, `exists_dual_unique`, `isEquilibrium_iff_isOptimal` | as stated |
| Lemma 1 | `pureUtilitySet_eq`, `convex_utilitySet`, `isCompact_utilitySet` | as stated |
| Lemma 2 | `existsUnique_reducedDual`, `IsPrimalOptimal.dual_unique` | as stated |
| Lemma 3 | `weak_duality`, `isOptimal_iff_isKKT`; the missing step is `IsPrimalOptimal.isDualOptimal` | as stated (moderate) |
| Theorem 2, Corollaries 1 to 3 | `Continuum/Duality.lean`, `Continuum/Fairness.lean` | as stated (Corollary 3: remark) |
| Theorem 3, Lemma 4, Weller, discrete spaces | `Continuum/Fairness.lean`, `exists_isEquilibrium`, `exists_no_pure_solution` | as stated (Weller: nit) |
| Lemma 5 | `exists_unique_interval_equilibrium` | as stated |
| Lemma 6 | `IsParetoOptimal.exists_isEquilibrium` for values positive almost everywhere; `pareto_not_equilibrium` | corrected (moderate) |
| Lemma 7, Theorem 5, Algorithm 1 | `exists_cuts_lin`, `utilitySet_eq_image`, `greedy_partition` | as stated (nit) |
| Theorem 4 | `mem_utilitySet_iff_conicRep` with ties; `IsConicRep.mem_Icc` for distinct intercepts; `conicRep_bounds_counterexample` | corrected (minor) |
| Theorem 6 | `exists_isPieceOptimal`, `IsPieceOptimal.exists_equilibrium`, and each constraint as a linear or conic one | partial proof (remark) |
| Lemma 8 | `add_sum_subgrad_le`, `add_sum_integral_subgrad_le` | as stated |
| Algorithm 2, Theorem 9 | `IsSDA`, `integral_sq_dist_le`, `integral_sq_dist_average_le`; witness: two buyers, uniform items | partial proof (minor) |
| Theorem 10 | `Continuum/Quasilinear.lean`; `printed_kkt_not_optimal` | corrected (minor) |
| Section 4.1, Examples 1 and 2, Section 6 | `Interval.lean`, `Linear.lean`, `Counterexamples.lean` | corrected (nit) |

**Where the proofs differ from the paper's.** Lemma 7 is proved by a direct greedy cut for values
with ordered ratios, without Lemmas 5 and 6 or Lyapunov's theorem. Strong duality comes from the
first-order condition at a primal optimum. Theorem 9 is proved from a pathwise inequality, not from
Xiao's theorem, so it covers every start. It bounds the first gradient's term by `(1 + G²)/2` and
`σ log(1/σ)` by `1 − σ`, which covers `n = 1` as well.

**Readings that shape the statements.** Primal and dual optimality compare only points with positive
utilities and multipliers, because the objective is infinite otherwise. Iterates are numbered from
zero, so Theorem 9 speaks of `β (t − 1)` for the paper's `β^t`. In `sdaStep`, `B_i/ḡ_i` is `+∞` when
`ḡ_i = 0`, which the printed projection needs too.

**Relation to the finite market file.** `ExperimentLib/Economics/Market/Fisher.lean` is, in
substance, the case of finitely many atoms. Its `IsWalrasian` requires full allocation where this
paper leaves free items unsold. No bridge lemma is proved.

## What is not formalized, and why

- **Theorem 8** (claim, moderate). It bounds the number of operations by an explicit polynomial. That
  needs Theorem 7 for convex programs with an operation count. PaperLib certifies polynomial time for a
  rational ellipsoid method that finds a feasible point, with no exponent and no optimization form, so
  a weaker claim of polynomial time may be within reach. It was not attempted.
- **The high-probability half of Theorem 9.** It rests on a theorem of Kakade and Tewari that was not
  obtained, and its `G` has two meanings.
- **The assembled standard form in Theorem 6**, with its dimensions and nonzero count. The Lean has
  the equivalent linear, second-order cone, and exponential cone constraints one at a time.
- **Theorem 7 and Lemma EC.1** (scope `cited`). The case of Lemma EC.1 that the paper uses is proved
  as Lemma 1.
- **Remark 1** (scope `noClaim`), a discussion of general duality theory.
- **Examples 3, 4, and 5** (scope `numerical`), rounded solver output; the script checks them.
- **Section 2 (normalizations)** (scope `definition`). Results that need them assume them.

## Upstream search

Logs are `~/data/experiment-lib/logs/upstream-search/2026-12-27-gao-kroer-<slug>.txt`, with slugs
`lyapunov`, `weakstar`, `convex`, `sda`, and `fair`, all from `scripts/find-upstream.py`. Statements quoted
below were opened and read. The ones listed under "Upstream results used" were also built and applied.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Lyapunov convexity theorem | present | PaperLib `MeasureTheory/VectorMeasure/Lyapunov.lean` (`convex_range_of_isAtomless`) and `MeasureTheory/Integral/LyapunovConvexity.lean` |
| Purification: a fractional allocation has a pure one with equal integrals (Dvoretzky, Wald, and Wolfowitz, Theorem 4) | present | PaperLib `MeasureTheory.exists_measurable_simplex_partition_integral_eq` (same file): finite atomless `μ`, weights in the simplex, integrable vector `v_j`. With `v_j = v_j e_j` and one extra index for leftover it gives `U ⊆ U'` directly |
| Compactness of the range (Dvoretzky, Wald, and Wolfowitz, Theorem 1) | partial | Not stated in the Lyapunov files read. Follows from the next row. By name: `Dvoretzky` matches other theorems of Dvoretzky (DKW, Dvoretzky–Rogers, martingale and Banach space results) (slug `lyapunov`) |
| Weak-star compactness of the unit ball of `L^∞` | present | PaperLib `ProbabilityTheory.exists_subseq_isRandomizedTest_tendsto_integral_mul` (`Probability/Decision/WeakCompactness.lean`): sequences of `[0, 1]`-valued functions, σ-finite `μ`, all integrable test functions. This is the form needed, applied once per buyer. TauCeti `exists_tendsto_integral_mul_of_eventually_eLpNorm_le` (`MeasureTheory/Function/Lp/Dual.lean`) gives ultrafilter limits, and `ae_le_of_tendsto_integral_mul` keeps bounds |
| Banach–Alaoglu | present | Mathlib `Analysis/Normed/Module/WeakDual.lean`; not needed directly |
| Dubins–Spanier theorem | partial | cslib-frontier `GameTheory/FairDivision/Proportional.lean` (`dubinsSpanierQ`, `isProportional_dubinsSpanierQ`) is the moving-knife protocol, not the convexity and compactness of the partition range. The rows above replace it |
| Existence of a fair division of a continuum (Weller), or a Fisher market with a continuum of items | absent | Slug `fair`, terms `Weller`, `cake.?cutting\|fair division`, `envy.?free`, `continuum of (goods\|items\|commodities)\|infinitely many (goods\|items)`; slug `convex` for the market terms. `Weller` matches only combinatorics files. cslib-frontier `GameTheory/FairDivision/` has query protocols and indivisible goods, none with Pareto optimality on a continuum |
| Atomless measures | present | PaperLib `MeasureTheory.IsAtomless`, `instIsAtomlessVolumeReal`, `IsAtomless.restrict`, `isAtomless_iff_nullSingletonClass` (`MeasureTheory/Measure/Atomless.lean`) |
| Envelope and Danskin theorems | present | PaperLib `Optimization/Minimax/{CompactDanskinSubdiff,DanskinEnvelope}.lean`. Lemma 8 needs only the subgradient inequality, proved directly |
| Supporting hyperplane in `R^n` | present | TauCeti `Convex.exists_strongDual_ne_zero_forall_le_of_notMem_interior` (`Analysis/Convex/Separation.lean`); Mathlib `geometric_hahn_banach_open` (`Analysis/LocallyConvex/Separation.lean`) |
| Eisenberg–Gale, linear Fisher market | partial | cslib-frontier `GameTheory/Market/EisenbergGale.lean` (`isEquilibrium_iff_isMaxOn_eisenbergGaleObjective`) and this repo's `Fisher.lean`: finite items only |
| Second welfare theorem | partial | cslib-frontier `ExchangeMarket.exists_isCompetitiveEquilibrium_reendow_of_isParetoOptimal` (`GameTheory/Market/Welfare.lean`): finite goods and a strictly positive allocation |
| Quasilinear Eisenberg–Gale | partial | This repo's `EisenbergGale.lean` and `FPPE.lean` (`egObjective_sub_ge`, `beta_unique`): finite items |
| Second-order cone | present | PaperLib `Optimization/Conic/SecondOrderCone.lean` (`secondOrderCone`, `rotatedSecondOrderCone`, `rotatedSecondOrderEquiv_mem_secondOrderCone_iff`), enough for `s² ≤ t` |
| Exponential cone | present | PaperLib `le_log_iff_expTriple_mem_exponentialCone` (`Optimization/Conic/ExponentialCone.lean`) |
| Stochastic dual averaging, strongly convex regularizer | partial | cslib-frontier `IsTimeVaryingFTRL.regret_le_add_sum_sub` (`MachineLearning/OnlineLearning/FTRL/Core.lean`) covers regularizers `tΨ`, without the iterate bound; PaperLib `Optimization.le_of_isMinOn_strongConvexOn` and `ftrl_one_step_le` (`Optimization/OnlineConvex/FTRL.lean`) give each step. Slug `sda`, terms `dual averaging`, `Xiao\|Nesterov`, `FTRL`, and slug `fair`, term `regularized dual averaging`: no composite RDA theorem |
| Online-to-batch in expectation | partial | TauCeti `integral_risk_weightedAverage_le` (`Analysis/Optimization/Online/OnlineToBatch.lean`) assumes a bounded loss; Theorem 9 has only square-integrable values |
| Kakade–Tewari fast rate with high probability | partial | cslib-frontier `measureReal_trueRisk_sgd_average_gt_le_log_bernstein` (`MachineLearning/LossMinimization/SGDHighProb.lean`): SGD, with a uniform variance term. LMLExplore `measure_exists_three_mul_sqrt_add_lt_sum_le` (`Probability/Martingale/Freedman.lean`): the peeled Freedman inequality behind such a proof, with different constants |
| Ellipsoid method | partial | cslib-frontier `center_mem_of_ball_subset` (`Algorithms/Ellipsoid/Basic.lean`): feasibility with a strong separation oracle, step counts only. PaperLib `RationalEllipsoid.finds_point_of_ball_subset` and `computableInPolyTime_run` (`Optimization/LinearProgramming/RationalEllipsoidRun.lean`, `EllipsoidPolyTime.lean`): a rational runner that finds a feasible point, in polynomial time on a Turing machine. Both lack the optimization form for convex programs and an explicit operation count |
| Values ordered by likelihood ratio (Lemma 7) | partial | TauCeti `Probability/StochasticOrder/LikelihoodRatio.lean` orders probability laws; `IsRatioOrdered` is a pointwise condition on values. Found by the reviewer; hypotheses not compared in detail |
| Cuts of the unit interval | partial | TauCeti `GameTheory/FairDivision/CutSet.lean`, with no equilibrium or Pareto statement. Found by the reviewer; hypotheses not compared in detail |

## Statement grades

<!--
Written by the step-9 back-translation reviewer, who reads only the Lean (docs/proof-check-guide.md,
section 2). One entry per paper_result alias; the grades and what each verdict needs are in the
guide's "Grades" table. scripts/check-grades.py checks this block against the aliases and their
verdicts. Keep it valid YAML: quote one-line values, and use | for the back-translation.
-->

```yaml
- alias: "sec_2_valuations"
  label: "Section 2 (setup)"
  grade: "matched"
  back_translation: |
    Definition. On any measure space (Theta, mu), a family v_i is a valuation profile when each v_i is
    integrable, v_i >= 0 almost everywhere, and the integral of v_i is positive. Budgets are separate
    hypotheses of the results.
- alias: "sec_2_feasible"
  label: "Section 2 (setup)"
  grade: "matched"
  back_translation: |
    Definition. For finitely many buyers, x is feasible when each x_i is a.e. strongly measurable,
    x_i >= 0 a.e., and sum_i x_i <= 1 a.e.
- alias: "sec_2_pure"
  label: "Section 2 (setup)"
  grade: "matched"
  back_translation: |
    Definition. x is pure when there are measurable sets A_i, pairwise disjoint up to null sets, with
    x_i equal a.e. to the indicator of A_i. The sets need not cover Theta.
- alias: "sec_2_demand"
  label: "Section 2 (market equilibrium)"
  grade: "matched"
  back_translation: |
    Definition. The demand at values w, prices p, budget b is the set of y that are a.e. measurable,
    a.e. nonnegative, a.e. bounded, with integral of p y at most b, and with integral of w y at least
    that of every such z. Supply does not enter.
- alias: "sec_2_equilibrium"
  label: "Section 2 (market equilibrium)"
  grade: "matched"
  back_translation: |
    Definition. (x, p) is an equilibrium when p is integrable and a.e. nonnegative, x is feasible, each
    x_i is in buyer i's demand at (v_i, p, B_i), and the integral of p (1 - sum_i x_i) is zero.
- alias: "example_1"
  label: "Example 1"
  grade: "repair"
  back_translation: |
    The integral of theta^2 over [0, 1/2] is 1/24, and the integral over [0, 1] of
    theta^2 (0.5 + 0.1 theta^2) is 14/75.
- alias: "example_1_printed"
  label: "Example 1"
  grade: "counterexample"
  back_translation: |
    The integral over [0, 1] of theta^2 (0.5 + 0.1 theta) is 23/120, and the integral of
    theta^2 (0.5 + 0.1 theta^2) is not 23/120.
- alias: "p_eg_obj"
  label: "Program (P_EG)"
  grade: "regularity"
  back_translation: |
    Definition. The objective of x is sum_i B_i log(integral of v_i x_i), with Lean's log 0 = 0. It is
    the paper's objective where every utility is positive.
- alias: "p_eg"
  label: "Program (P_EG)"
  grade: "matched"
  back_translation: |
    Definition. x solves the program when it is feasible, every utility (integral of v_i x_i) is
    positive, and its objective is at least that of every feasible y with all utilities positive.
- alias: "d_eg_obj"
  label: "Program (D_EG)"
  grade: "regularity"
  back_translation: |
    Definition. The dual objective of (p, beta) is the integral of p minus sum_i B_i log beta_i, with
    log 0 = 0. It is the paper's objective where every beta_i is positive.
- alias: "d_eg_feasible"
  label: "Program (D_EG)"
  grade: "matched"
  back_translation: |
    Definition. (p, beta) is dual feasible when p is integrable and a.e. nonnegative, beta_i >= 0, and
    beta_i v_i <= p a.e. for every i.
- alias: "d_eg"
  label: "Program (D_EG)"
  grade: "matched"
  back_translation: |
    Definition. (p, beta) solves the dual when it is dual feasible, every beta_i is positive, and its
    objective is at most that of every dual feasible (p', beta') with beta' positive.
- alias: "thm_1_a"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    For a finite atomless measure (every measurable set of positive measure has a subset of strictly
    smaller positive measure), valuations v (integrable, nonnegative, positive total) and budgets
    B_i > 0: there is x that solves the Eisenberg-Gale program and is pure.
- alias: "thm_1_b"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    For at least one buyer, a finite measure, valuations v, and B_i > 0: there is beta > 0 such that
    (max_i beta_i v_i, beta) solves the dual, and every dual solution (p', beta') has beta' = beta and
    p' = max_i beta_i v_i a.e.
- alias: "thm_1_c"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    For at least one buyer, valuations v, and B_i > 0, and any x and p: (x, p) is a market equilibrium
    if and only if x solves the Eisenberg-Gale program and there is beta such that (p, beta) solves the
    dual.
- alias: "lemma_1_pure"
  label: "Lemma 1"
  grade: "matched"
  back_translation: |
    For a finite atomless measure and integrable v (signs arbitrary): the set of vectors
    (integral of v_i x_i) over feasible x equals the set of vectors (integral of v_i over A_i) over
    measurable, a.e. disjoint A_i.
- alias: "lemma_1_convex"
  label: "Lemma 1"
  grade: "matched"
  back_translation: |
    For integrable v on any measure space, the set of utility vectors of feasible allocations is convex.
- alias: "lemma_1_compact"
  label: "Lemma 1"
  grade: "matched"
  back_translation: |
    For a finite measure and integrable v, the set of utility vectors of feasible allocations is
    compact.
- alias: "lemma_2"
  label: "Lemma 2"
  grade: "matched"
  back_translation: |
    For at least one buyer, a finite measure, valuations v, and B_i > 0: there is exactly one beta > 0
    that minimizes integral of max_i beta_i v_i minus sum_i B_i log beta_i over positive beta.
- alias: "lemma_2_dual"
  label: "Lemma 2"
  grade: "regularity"
  back_translation: |
    Given a solution x of the Eisenberg-Gale program (a hypothesis here; it exists on a finite measure
    space), valuations v, B_i > 0: every dual solution (p, beta) has beta_i = B_i / (integral of v_i x_i)
    and p = max_i beta_i v_i a.e.
- alias: "lemma_3_a"
  label: "Lemma 3"
  grade: "matched"
  back_translation: |
    For integrable v, B_i > 0, feasible x with all utilities positive, and dual feasible (p, beta) with
    beta > 0: sum B_i - sum B_i log B_i + sum B_i log u_i(x) <= integral of p - sum B_i log beta_i.
- alias: "lemma_3_b"
  label: "Lemma 3"
  grade: "regularity"
  back_translation: |
    For at least one buyer, valuations v, B_i > 0, feasible x, dual feasible (p, beta) with beta > 0:
    x solves the primal and (p, beta) the dual if and only if the integral of p (1 - sum x_i) is 0,
    each utility of x_i equals B_i / beta_i, and the integral of (p - beta_i v_i) x_i is 0 for each i.
- alias: "lemma_3_strong_duality"
  label: "Lemma 3"
  grade: "side result"
  back_translation: |
    For at least one buyer, valuations v, B_i > 0, and a primal solution x: with
    beta_i = B_i / (integral of v_i x_i), the pair (max_i beta_i v_i, beta) solves the dual.
- alias: "thm_2"
  label: "Theorem 2"
  grade: "matched"
  back_translation: |
    For at least one buyer, valuations v, B_i > 0, a primal solution x and a dual solution (p, beta):
    (x, p) is an equilibrium, and for every i the cost integral of p x_i is B_i and the utility of x_i
    is B_i / beta_i.
- alias: "thm_2_converse"
  label: "Theorem 2"
  grade: "matched"
  back_translation: |
    If (x, p) is an equilibrium, v are valuations and B_i > 0, then x solves the primal and (p, beta)
    with beta_i = B_i / (integral of v_i x_i) solves the dual.
- alias: "cor_1_feasible"
  label: "Corollary 1"
  grade: "side result"
  back_translation: |
    At an equilibrium (x, p) with valuations v and B_i > 0, (p, beta) with beta_i = B_i / utility of x_i
    is dual feasible.
- alias: "cor_1"
  label: "Corollary 1"
  grade: "matched"
  back_translation: |
    At an equilibrium (x, p) with valuations v and B_i > 0, and beta_i = B_i / utility of x_i: unsold
    items cost zero in total, each utility equals B_i / beta_i, and the integral of
    (p - beta_i v_i) x_i is zero.
- alias: "cor_1_winning"
  label: "Corollary 1"
  grade: "matched"
  back_translation: |
    If x is feasible, (p, beta) dual feasible, v integrable, and (x, p, beta) satisfies the three KKT
    conditions, then for each i, almost everywhere, x_i(theta) != 0 implies p(theta) = beta_i v_i(theta).
- alias: "cor_2"
  label: "Corollary 2"
  grade: "matched"
  back_translation: |
    For at least one buyer, valuations v, B_i > 0, measurable A_i whose indicator allocation solves the
    primal, and beta_i = B_i / (integral of v_i over A_i): beta_j v_j <= beta_i v_i a.e. on A_i for all
    i, j; for every measurable S, the integral of max_k beta_k v_k over S is
    sum_i beta_i (integral of v_i over S intersect A_i); (max beta v, beta) solves the dual; and the
    KKT conditions hold.
- alias: "cor_3"
  label: "Corollary 3"
  grade: "regularity"
  back_translation: |
    For at least one buyer, valuations v, B_i > 0, and measurable a.e. disjoint A_i, with
    beta_i = B_i / (integral of v_i over A_i) and p = max beta v: there are prices making the indicator
    allocation of A an equilibrium if and only if every integral of v_i over A_i is positive, p =
    beta_i v_i a.e. on each A_i, and the integral of p over the complement of the union is zero.
    Moreover, if any prices work, then p does.
- alias: "sec_3_pareto"
  label: "Section 3 (fairness definitions)"
  grade: "matched"
  back_translation: |
    Definition. x is Pareto optimal when it is feasible and no feasible y gives every buyer at least as
    much utility and some buyer strictly more.
- alias: "sec_3_envy_free"
  label: "Section 3 (fairness definitions)"
  grade: "matched"
  back_translation: |
    Definition. x is envy-free when (utility to i of x_j) / B_j <= (utility to i of x_i) / B_i for all
    i, j.
- alias: "sec_3_proportional"
  label: "Section 3 (fairness definitions)"
  grade: "matched"
  back_translation: |
    Definition. x is proportional when (B_i / sum B) times the integral of v_i is at most the utility of
    x_i, for every i.
- alias: "thm_3_pareto"
  label: "Theorem 3"
  grade: "matched"
  back_translation: |
    At an equilibrium (x, p) with valuations v and B_i > 0, x is Pareto optimal.
- alias: "thm_3_envy_free"
  label: "Theorem 3"
  grade: "matched"
  back_translation: |
    At an equilibrium (x, p) with valuations v and B_i > 0, x is budget-weighted envy-free.
- alias: "thm_3_proportional"
  label: "Theorem 3"
  grade: "matched"
  back_translation: |
    At an equilibrium (x, p) with valuations v and B_i > 0, x is proportional.
- alias: "sec_3_weller"
  label: "Section 3 (Weller's fair division)"
  grade: "matched"
  back_translation: |
    For n >= 1 buyers with valuations v, measurable A_i, and an equilibrium (indicators of A, p) with all
    budgets 1/n: the allocation is Pareto optimal; integral of v_i over A_j is at most that over A_i;
    p(A_i) = 1/n; every measurable S with p(S) <= 1/n has v_i(S) <= v_i(A_i); and for every measurable
    S, p(S) = (1/n) sum_i v_i(S intersect A_i) / v_i(A_i).
- alias: "lemma_4"
  label: "Lemma 4"
  grade: "matched"
  back_translation: |
    At an equilibrium with valuations v, B_i > 0, sum B_i = 1 and every integral of v_i equal to 1: the
    integral of p is 1, and for every i the utility u_i satisfies B_i <= u_i <= 1 and
    beta_i = B_i / u_i satisfies B_i <= beta_i <= 1.
- alias: "sec_3_discrete"
  label: "Section 3 (discrete item spaces)"
  grade: "matched"
  back_translation: |
    For at least one buyer, any finite measure (atoms allowed), valuations v, and B_i > 0, an
    equilibrium (x, p) exists. The rest of the claim (other results hold on discrete spaces) rests on
    those results being stated on arbitrary measure spaces.
- alias: "sec_3_discrete_no_pure"
  label: "Section 3 (discrete item spaces)"
  grade: "matched"
  back_translation: |
    There are a finite measure on a one-point space, two buyers, valuations, and positive budgets such
    that the Eisenberg-Gale program has a solution and no pure solution.
- alias: "sec_4_1_eval"
  label: "Section 4.1 (eval and cut)"
  grade: "matched"
  back_translation: |
    For a <= b and any c, d: the integral of c theta + d over [a, b] is
    c/2 (b^2 - a^2) + d (b - a).
- alias: "sec_4_1_cut"
  label: "Section 4.1 (eval and cut)"
  grade: "repair"
  back_translation: |
    If c != 0, c b + d >= 0, and c/2 (b^2 - a^2) + d (b - a) = u, then
    b = (-d + sqrt(d^2 + c (c a^2 + 2 d a + 2 u))) / c. (Any such b is given by the formula; existence
    of b in [a, 1] is not stated.)
- alias: "sec_4_1_cut_counterexample"
  label: "Section 4.1 (eval and cut)"
  grade: "counterexample"
  back_translation: |
    For c = 1, d = 0, a = 0, u = 1/2: the interval [0, 1] has value 1/2, the printed discriminant
    d^2 - c (c a^2 + 2 d a + 2 u) is negative, and the printed expression (with sqrt of a negative
    number read as 0) is not 1.
- alias: "assumption_1"
  label: "Assumption 1"
  grade: "matched"
  back_translation: |
    Definition. For n buyers, coefficients (c, d) are normalized linear values when c_i theta + d_i >= 0
    for every theta in [0, 1], c_i/2 + d_i = 1, every d_i is in [0, 2], and d is strictly decreasing in
    the buyer index. The values are v_i(theta) = c_i theta + d_i on the items [0, 1].
- alias: "lemma_5"
  label: "Lemma 5"
  grade: "matched"
  back_translation: |
    For n >= 1 buyers with c_i/2 + d_i = 1, strictly decreasing d_i in [0, 2], B_i > 0, on [0, 1] with
    Lebesgue measure: there are strictly increasing cuts a_0 = 0, ..., a_n = 1 and positive beta such that max_j beta_j v_j =
    beta_i v_i on [a_{i-1}, a_i]; inside that interval every other buyer is strictly below; no other
    cuts from 0 to 1 have the first property; the intervals with prices max beta v form an equilibrium;
    and every equilibrium has these prices and this allocation a.e.
- alias: "lemma_6"
  label: "Lemma 6"
  grade: "repair"
  back_translation: |
    For at least one buyer, integrable v_i that are positive a.e., and a Pareto optimal x: there are
    budgets B_i >= 0 and prices p with (x, p) an equilibrium.
- alias: "lemma_6_counterexample"
  label: "Lemma 6"
  grade: "counterexample"
  back_translation: |
    There are two buyers on [0, 1] with normalized valuations and a pure, Pareto optimal allocation x
    such that no budgets B >= 0 and prices p make (x, p) an equilibrium.
- alias: "lemma_7"
  label: "Lemma 7"
  grade: "matched"
  back_translation: |
    For n >= 1 buyers with c_i/2 + d_i = 1, nonincreasing d_i in [0, 2], and a feasible utility vector u
    on [0, 1]: there are 0 = a_0 <= ... <= a_n = 1 with u_i at most the value to i of [a_{i-1}, a_i].
- alias: "thm_4_rep"
  label: "Theorem 4"
  grade: "matched"
  back_translation: |
    Definition, n = m + 1 buyers, auxiliary z, w, s, t in R^m: u >= 0; u_1 <= z_1,
    u_i <= z_i + w_{i-1} for 1 < i < n, u_n <= 1 + w_{n-1} (for n = 1, u_1 <= 1);
    z_i = d_i s_i + (c_i/2) t_i; w_i = -d_{i+1} s_i - (c_{i+1}/2) t_i; s_i^2 <= t_i; z_i in [0, 1];
    w_i in [-1, 0]; z_i + w_i >= 0.
- alias: "thm_4"
  label: "Theorem 4"
  grade: "matched"
  back_translation: |
    For c_i/2 + d_i = 1 and nonincreasing d_i in [0, 2]: u is a feasible utility vector on [0, 1] if and
    only if there are z, w, s, t satisfying those constraints.
- alias: "thm_4_bounds"
  label: "Theorem 4"
  grade: "repair"
  back_translation: |
    If (u, z, w, s, t) satisfies the constraints, c_i/2 + d_i = 1, and d is strictly decreasing, then
    every s_i and t_i is in [0, 1].
- alias: "thm_4_counterexample"
  label: "Theorem 4"
  grade: "counterexample"
  back_translation: |
    There are two buyers with c_i/2 + d_i = 1, nonincreasing d in [0, 2], and a point satisfying the
    constraints with t_1 > 1.
- alias: "example_2"
  label: "Example 2"
  grade: "matched"
  back_translation: |
    For two buyers with c_i/2 + d_i = 1 and d_1 >= d_2 in [0, 2] (ties allowed): u is feasible on [0, 1]
    if and only if u >= 0 and there is a in [0, 1] with u_1 <= c_1 a^2/2 + d_1 a and
    u_2 <= c_2 (1 - a^2)/2 + d_2 (1 - a).
- alias: "example_2_hull"
  label: "Example 2"
  grade: "repair"
  back_translation: |
    The convex hull of {(s, s^2) : 0 <= s <= 1} is {(s, t) : s^2 <= t <= s}.
- alias: "example_2_hull_counterexample"
  label: "Example 2"
  grade: "counterexample"
  back_translation: |
    (0, 1) lies in {0 <= s <= 1, 0 <= t <= 1, s^2 <= t} and not in the convex hull of the arc.
- alias: "thm_5"
  label: "Theorem 5"
  grade: "matched"
  back_translation: |
    For v_i = c_i theta + d_i nonnegative on [l, h], h above l, Lambda_i its positive integral, and sigma sorting
    dhat_i = (h - l)(c_i l + d_i)/Lambda_i in nonincreasing order: the feasible utilities on [l, h] are
    the image under diag(Lambda) P, P_ij = 1{i = sigma(j)}, of the feasible utilities on [0, 1] of
    chat_{sigma j} theta + dhat_{sigma j}, chat_i = (h - l)^2 c_i / Lambda_i. That each normalized value
    integrates to 1 is the separate statement thm_5_normalized.
- alias: "thm_5_normalized"
  label: "Theorem 5"
  grade: "matched"
  back_translation: |
    For any c, d, l, h with every Lambda_i = c_i/2 (h^2 - l^2) + d_i (h - l) positive, and
    chat_i = (h - l)^2 c_i / Lambda_i, dhat_i = (h - l)(c_i l + d_i) / Lambda_i: the integral of
    chat_i theta + dhat_i over [0, 1] is 1 for every i.
- alias: "algorithm_1"
  label: "Algorithm 1"
  grade: "regularity"
  back_translation: |
    Under the hypotheses of Theorem 5 and u feasible on [l, h]: call cuts greedy when they are
    nondecreasing from l to h and each of the first n - 1 buyers in the order sigma gets exactly u.
    Greedy cuts exist, and for every greedy choice the last buyer's piece is worth at least their u.
- alias: "sec_4_3_values"
  label: "Section 4.3 (program in u_ik)"
  grade: "matched"
  back_translation: |
    Definition. With nondecreasing breakpoints from 0 to 1: c_ik theta + d_ik >= 0 on each closed piece,
    and v_i equals it on each open piece.
- alias: "sec_4_3_program"
  label: "Section 4.3 (program in u_ik)"
  grade: "matched"
  back_translation: |
    Definition. u_ik solves the program when each column (u_1k, ..., u_nk) is a feasible utility vector
    on piece k, each total sum_k u_ik is positive, and sum_i B_i log(sum_k u_ik) is maximal among such.
- alias: "thm_6_value"
  label: "Theorem 6"
  grade: "matched"
  back_translation: |
    For piecewise linear valuations v and B_i > 0: the program in u_ik has a solution, and for every
    solution U and every solution x of the Eisenberg-Gale program on [0, 1], the two objective values
    are equal.
- alias: "thm_6_equilibrium"
  label: "Theorem 6"
  grade: "matched"
  back_translation: |
    For piecewise linear valuations v, B_i > 0, and a solution U: every equilibrium gives buyer i the
    utility sum_k U_ik; and there are intervals [q_ik, r_ik] inside piece k, a.e. disjoint across
    buyers (not stated to cover the piece), with value U_ik, such that giving buyer i the union over k
    is an equilibrium allocation for some prices.
- alias: "thm_6_piece"
  label: "Theorem 6"
  grade: "weaker"
  back_translation: |
    On [l, h] with l < h, nonnegative linear values all with positive integral, and sigma sorting the
    normalized intercepts: u is feasible if and only if u_{sigma j} = Lambda_{sigma j} u'_j for some u'
    satisfying the constraints of Theorem 4 for the normalized values. It is one ingredient of the conic
    reformulation and needs every buyer to value the piece.
- alias: "thm_6_quadratic"
  label: "Theorem 6"
  grade: "side result"
  back_translation: |
    s^2 <= t if and only if ((t, 1/2), s) is in the rotated second-order cone
    {a, b >= 0, x^2 <= 2 a b}.
- alias: "thm_6_log"
  label: "Theorem 6"
  grade: "side result"
  back_translation: |
    For u > 0: r <= log u if and only if the triple (r, 1, u) is in PaperLib's exponential cone.
- alias: "lemma_8_item"
  label: "Lemma 8"
  grade: "matched"
  back_translation: |
    For n >= 1, any beta, beta' in R^n and any item theta: with i* the smallest maximizer of
    beta_i v_i(theta) and g = v_{i*}(theta) e_{i*}:
    max_i beta_i v_i(theta) + g . (beta' - beta) <= max_i beta'_i v_i(theta).
- alias: "lemma_8"
  label: "Lemma 8"
  grade: "matched"
  back_translation: |
    For integrable v: with G_i the integral of g_i(theta),
    integral of max beta v + G . (beta' - beta) <= integral of max beta' v.
- alias: "algorithm_2_general"
  label: "Algorithm 2"
  grade: "matched"
  back_translation: |
    Definition. In a real inner product space, for a set M, a function Psi, and any sequence of vectors
    g_t: a sequence beta_t is a dual averaging run when every beta_t (the start included) is in M and
    beta_{t+1} minimizes gbar . b + Psi(b) over b in M, gbar the average of g_0, ..., g_t. The vectors
    g_t are given inputs (no objective f, sampling law, or subgradient condition), and Psi and M are
    arbitrary (no strong convexity or closedness).
- alias: "algorithm_2"
  label: "Algorithm 2"
  grade: "matched"
  back_translation: |
    Definition (the market instance). Along items theta_1, theta_2, ..., a sequence beta^t is a run when
    every beta^t is in the box prod [B_i, 1] and beta^{t+1} minimizes gbar^t . b - sum B_i log b_i over
    the box, gbar^t the average of the subgradients v_{i*}(theta_r) e_{i*} at beta^r, r <= t, with ties
    to the smallest index. algorithm_2_general is the general form.
- alias: "algorithm_2_exists"
  label: "Algorithm 2"
  grade: "side result"
  back_translation: |
    For 0 < B_i <= 1, any start in the box, and any item sequence, the explicit recursion
    beta^{t+1}_i = B_i / min(1, max(gbar^t_i, B_i)) is a run.
- alias: "algorithm_2_unique"
  label: "Algorithm 2"
  grade: "side result"
  back_translation: |
    For 0 < B_i <= 1, every run equals the explicit recursion started at its first iterate.
- alias: "algorithm_2_projection"
  label: "Algorithm 2"
  grade: "side result"
  back_translation: |
    For B_i in (0, 1] and positive g_i: B_i / min(1, max(g_i, B_i)) = min(max(B_i, B_i / g_i), 1).
- alias: "thm_9_iterates"
  label: "Theorem 9"
  grade: "weaker"
  back_translation: |
    Setting: B_i > 0 summing to 1; measurable v_i, a.e. nonnegative, square integrable, with integral 1 under
    mu; items theta_t independent, each with law mu (hence mu is a probability); a run of Algorithm 2 for
    every outcome from one fixed start; a dual solution (p, beta*); sigma = min_i B_i;
    G^2 = integral of max_i v_i^2.
    For every t >= 1: E ||beta^t - beta*||^2 <= (6 + log t)/t * G^2/sigma^2. This is the first of the
    paper's three bounds, matching it up to the setting's side conditions.
- alias: "thm_9_averages"
  label: "Theorem 9"
  grade: "weaker"
  back_translation: |
    Setting: B_i > 0 summing to 1; measurable v_i, a.e. nonnegative, square integrable, with integral 1 under
    mu; items theta_t independent, each with law mu (hence mu is a probability); a run of Algorithm 2 for
    every outcome from one fixed start; a dual solution (p, beta*); sigma = min_i B_i;
    G^2 = integral of max_i v_i^2.
    For every t >= 1, with betabar^t the average of beta^1..beta^t:
    E ||betabar^t - beta*||^2 <= (6 (1 + log t) + (log t)^2/2)/t * G^2/sigma^2. This is the second
    bound; the high-probability bound is absent.
- alias: "sec_6_demand"
  label: "Section 6 (QLME)"
  grade: "matched"
  back_translation: |
    Definition. The quasilinear demand is the set of a.e. measurable, nonnegative, bounded y with cost
    integral of p y <= b that maximize the integral of (w - p) y among such bundles.
- alias: "sec_6_qlme"
  label: "Section 6 (QLME)"
  grade: "repair"
  back_translation: |
    Definition. (x, p) is a quasilinear equilibrium when p is integrable and nonnegative, x is feasible
    (including sum x_i <= 1), each x_i is in quasilinear demand, and the integral of p (1 - sum x_i)
    is zero.
- alias: "sec_6_qlme_counterexample"
  label: "Section 6 (QLME)"
  grade: "counterexample"
  back_translation: |
    There are one buyer on [0, 1], valuations, a positive budget, and prices p >= 0 with x in
    quasilinear demand and integral of p (1 - x) = 0, such that x is not feasible.
- alias: "p_qleg_obj"
  label: "Programs (P_QLEG) and (D_QLEG)"
  grade: "regularity"
  back_translation: |
    Definition. sum_i (B_i log(utility of x_i + delta_i) - delta_i), with u_i eliminated at its largest
    allowed value and log 0 = 0.
- alias: "p_qleg"
  label: "Programs (P_QLEG) and (D_QLEG)"
  grade: "matched"
  back_translation: |
    Definition. (x, delta) solves the primal when x is feasible, delta >= 0, every utility plus delta_i
    is positive, and the objective is maximal among such points.
- alias: "d_qleg"
  label: "Programs (P_QLEG) and (D_QLEG)"
  grade: "matched"
  back_translation: |
    Definition. (p, beta) solves the quasilinear dual when it is dual feasible, 0 < beta_i <= 1, and
    integral of p - sum B_i log beta_i is minimal among such points.
- alias: "thm_10_a"
  label: "Theorem 10"
  grade: "matched"
  back_translation: |
    For a finite atomless measure, integrable v, and B_i > 0: the quasilinear primal has a solution
    (x, delta) with x pure.
- alias: "thm_10_b"
  label: "Theorem 10"
  grade: "matched"
  back_translation: |
    For at least one buyer, a finite measure, integrable nonnegative v, B_i > 0: there is beta such that
    (max beta v, beta) solves the quasilinear dual, and every dual solution has the same beta and
    p = max beta v a.e.
- alias: "thm_10_c"
  label: "Theorem 10"
  grade: "repair"
  back_translation: |
    For integrable nonnegative v, B_i > 0, feasible x, delta >= 0, dual feasible (p, beta) with
    0 < beta <= 1: (x, delta) and (p, beta) are both optimal if and only if unsold items cost zero,
    utility of x_i + delta_i = B_i / beta_i, delta_i (1 - beta_i) = 0, and the integral of
    (p - beta_i v_i) x_i is zero.
- alias: "thm_10_c_counterexample"
  label: "Theorem 10"
  grade: "counterexample"
  back_translation: |
    With one buyer, v = B = 1 on [0, 1] and x = p = beta = delta = 1: everything is feasible, unsold
    items cost zero, B/beta <= utility + delta, delta (1 - beta) = 0, complementary slackness holds, and
    (x, delta) is not optimal.
- alias: "thm_10_d"
  label: "Theorem 10"
  grade: "repair"
  back_translation: |
    For at least one buyer, integrable nonnegative v and B_i > 0: (x, p) is a quasilinear equilibrium
    (with supply feasibility) if and only if there are delta and beta with (x, delta) primal optimal and
    (p, beta) dual optimal.
- alias: "sec_6_bounds"
  label: "Section 6 (bounds)"
  grade: "repair"
  back_translation: |
    At a point satisfying the quasilinear KKT conditions with x feasible, beta > 0, integrable
    nonnegative v and B_i > 0: B_i/beta_i <= integral of v_i + B_i, and
    B_i / (integral of v_i + B_i) <= beta_i.
- alias: "sec_6_bounds_counterexample"
  label: "Section 6 (bounds)"
  grade: "counterexample"
  back_translation: |
    With one buyer, v = 10 and B = 1 on [0, 1], there is an optimal primal and dual pair with
    B / beta > 1 + B.
```

## Proof sketches

<!--
Written by the step-9 re-derivation reviewer (docs/proof-check-guide.md, section 3), one entry per
label with a Lean proof; a label that is not formalized may have one too. The results page shows
each sketch beside its label. scripts/check-sketches.py checks this block against the tagged
labels. Keep it valid YAML: quote the label, and use | for the sketch.
-->

```yaml
- label: "Section 2 (setup)"
  sketch: |
    Definitions only. Values are integrable, nonnegative almost everywhere, and have positive
    integral (`IsValuations`). An allocation is feasible when each share is measurable up to null
    sets, nonnegative, and the shares sum to at most one almost everywhere (`IsFeasible`). It is
    pure when the shares are indicators of almost everywhere disjoint measurable sets (`IsPure`).
    The value of a bundle and the cost of a bundle are both the pairing \(\int w y\,d\mu\).
- label: "Section 2 (market equilibrium)"
  sketch: |
    Definitions only. The demand of a buyer is the set of nonnegative bounded bundles that cost at
    most the budget and have the highest value among such bundles, with no supply cap. An
    equilibrium is an integrable nonnegative price and a feasible allocation of demanded bundles
    with \(\int p\,(1-\sum_i x_i)\,d\mu = 0\).
- label: "Example 1"
  sketch: |
    Direct integration of polynomials (`setIntegral_pow_add`). The left half is worth
    \(\int_0^{1/2}\theta^2 = 1/24\) and the share \(0.5+0.1\theta^2\) is worth
    \(0.5/3 + 0.1/5 = 14/75\). The printed \(23/120 = 0.5/3 + 0.1/4\) is the value of the share
    \(0.5+0.1\theta\), so one of the two printed expressions is a typo.
- label: "Program (P_EG)"
  sketch: |
    Definitions only. The objective is \(\sum_i B_i \log \langle v_i, x_i\rangle\). A solution is a
    feasible allocation with all utilities positive whose objective is at least that of every
    other feasible allocation with positive utilities, which avoids the convention
    \(\log 0 = -\infty\).
- label: "Program (D_EG)"
  sketch: |
    Definitions only. Dual feasibility asks for an integrable nonnegative price and
    \(\beta \ge 0\) with \(p \ge \beta_i v_i\) almost everywhere. A solution has \(\beta > 0\)
    and minimizes \(\int p - \sum_i B_i \log\beta_i\) over dual feasible points with positive
    multipliers.
- label: "Theorem 1"
  sketch: |
    For (a), the utility set is compact, so \(\prod_i u_i^{B_i}\) attains its maximum on it, and
    the maximum is positive because an equal split gives everyone positive value; on an atomless
    space the same utilities come from a pure allocation (`pureUtilitySet_eq`). For (b),
    perturbing a primal solution toward any feasible allocation and letting the step go to zero
    gives \(\sum_i \beta_i \langle v_i, y_i\rangle \le \sum_i B_i\) with
    \(\beta_i = B_i/u_i\). Giving each item to the buyers with the largest \(\beta_i v_i\) then
    shows that \(p = \max_i \beta_i v_i\) satisfies the KKT conditions, and strict concavity of
    the logarithm in the gap identity (`gap_eq`) gives uniqueness. For (c), an equilibrium
    satisfies KKT with \(\beta_i = B_i/u_i\), and conversely optimal pairs satisfy KKT, which
    says each share is demanded. The paper instead derives (b) through its reduced dual and cites
    nothing for strong duality.
- label: "Lemma 1"
  sketch: |
    Convexity is convexity of the feasible allocations. For compactness, take a weakly convergent
    subsequence of each buyer's shares against integrable functions
    (`exists_subseq_isRandomizedTest_tendsto_integral_mul`), one buyer at a time; the supply
    constraint survives the limit by testing against indicators. For \(U = U'\), add a slack
    buyer for the unallocated mass and apply the Lyapunov-type partition theorem
    `exists_measurable_simplex_partition_integral_eq` to the vector densities \(v_i e_i\). The
    paper cites Dvoretzky, Wald, and Wolfowitz for this step.
- label: "Lemma 2"
  sketch: |
    Existence: the multipliers \(B_i/u_i\) of a primal solution, with price
    \(\max_i \beta_i v_i\), solve the dual, so they minimize the reduced objective. Uniqueness:
    any other minimizer with price \(\max_i\beta'_i v_i\) is also a dual solution, so it closes
    the duality gap with the same primal solution; the gap identity then forces
    \(\beta'_i u_i = B_i\) and \(p' = \max_i \beta'_i v_i\) almost everywhere. The paper uses
    compactness and strict convexity of the reduced dual instead.
- label: "Lemma 3"
  sketch: |
    Weak duality: the dual value minus the primal value minus the constant equals
    \(\int p(1-\sum x_i) + \sum_i \int (p-\beta_i v_i)x_i + \sum_i
    (\beta_i u_i - B_i - B_i\log(\beta_i u_i/B_i))\), and every term is nonnegative (`gap_eq`,
    `weak_duality`). The gap is zero exactly when the KKT conditions hold, so KKT points are
    optimal. The converse needs a dual point that attains the primal value, which the paper does
    not prove. It comes from the first-order condition at a primal solution
    (`IsPrimalOptimal.sum_multiplier_le`, a limit of \(\log(1+tr)\) inequalities) applied to the
    allocation that gives each item to the largest \(\beta_i v_i\).
- label: "Theorem 2"
  sketch: |
    If \(x\) and \((p,\beta)\) are optimal, strong duality makes the gap zero, so the KKT
    conditions hold. Then \(u_i = B_i/\beta_i\), buyer \(i\) pays
    \(\int p x_i = \beta_i u_i = B_i\), and any affordable bundle \(z\) has value at most
    \(\int p z/\beta_i \le u_i\) because \(p \ge \beta_i v_i\). Conversely an equilibrium gives
    KKT with \(\beta_i = B_i/u_i\), hence optimality.
- label: "Corollary 1"
  sketch: |
    Demand implies \(p \ge (B_i/u_i)\, v_i\) almost everywhere (buying any set cannot beat the
    share) and that each buyer with positive utility spends the whole budget. So the price with
    \(\beta_i = B_i/u_i\) is dual feasible and the three KKT conditions hold. Complementary
    slackness, \(\int (p-\beta_i v_i)x_i = 0\) with a nonnegative integrand, gives
    \(p = \beta_i v_i\) wherever \(x_i \ne 0\) (`IsKKT.ae_eq`).
- label: "Corollary 2"
  sketch: |
    Apply the KKT conditions to the pure solution \(x_i = 1_{A_i}\) with
    \(\beta_i = B_i/v_i(A_i)\). On \(A_i\) the price equals \(\beta_i v_i\), which is at least
    every \(\beta_j v_j\). The price is \(\sum_i \beta_i v_i 1_{A_i}\) almost everywhere
    (`IsKKT.price_eq_sum`), so integrating over \(S\) gives
    \(p(S) = \sum_i \beta_i v_i(S\cap A_i)\).
- label: "Corollary 3"
  sketch: |
    Necessity reads the three conditions off the KKT conditions of an equilibrium, using
    \(\beta_i = B_i/v_i(A_i)\). Sufficiency checks that
    \((1_{A}, \max_i\beta_i v_i, \beta)\) satisfies KKT, which needs \(v_i(A_i) > 0\) for every
    buyer; the paper leaves that condition implicit. The second claim is that whenever some price
    supports the sets, \(\max_i \beta_i v_i\) does.
- label: "Section 3 (fairness definitions)"
  sketch: |
    Definitions only: Pareto optimality among feasible allocations, budget-weighted envy-freeness
    \(\langle v_i, x_j\rangle/B_j \le \langle v_i, x_i\rangle/B_i\), and proportionality, each
    buyer getting at least \(B_i/\sum_j B_j\) of the value of everything.
- label: "Theorem 3"
  sketch: |
    Pareto optimality: \(p \ge \beta_i v_i\) gives
    \(\beta_i \langle v_i, y_i\rangle \le \int p\, y_i\), so an allocation that dominates the
    equilibrium would cost more than \(\sum_i B_i = \int p\), which is all there is to pay.
    Envy-freeness: buyer \(i\) can afford \((B_i/B_j)\, x_j\). Proportionality: buyer \(i\) can
    afford the constant share \(B_i/\sum_j B_j\), since total price equals total budget.
- label: "Section 3 (Weller's fair division)"
  sketch: |
    With equal budgets \(1/n\), Pareto optimality and envy-freeness are Theorem 3, each share
    costs \(1/n\) because budgets are spent, and a set costing at most \(1/n\) is affordable, so
    it is not worth more than \(A_i\). The price formula is the sum
    \(p = \sum_i \beta_i v_i 1_{A_i}\) with \(\beta_i = (1/n)/v_i(A_i)\). The paper prints
    \(v_i(\Theta)\) in that denominator.
- label: "Lemma 4"
  sketch: |
    Budgets are spent and unsold items are free, so \(\int p = \sum_i B_i = 1\). Proportionality
    gives \(u_i \ge B_i\), and \(x_i \le 1\) with \(v_i(\Theta) = 1\) gives \(u_i \le 1\). The
    bounds on \(\beta_i = B_i/u_i\) follow.
- label: "Section 3 (discrete item spaces)"
  sketch: |
    Existence of an equilibrium never uses atomlessness: compactness gives a primal solution and
    Theorem 1(c) turns it into an equilibrium on any finite measure. For the failure of pure
    solutions, take one item of unit mass and two identical buyers. Both need positive utility,
    so both sets would contain the single point, which contradicts disjointness.
- label: "Section 4.1 (eval and cut)"
  sketch: |
    The value of \([a,b]\) is the elementary integral. For the cut, substituting
    \(u = \tfrac c2(b^2-a^2) + d(b-a)\) shows
    \(d^2 + c(ca^2+2da+2u) = (cb+d)^2\), and \(cb+d \ge 0\) lets the square root be taken,
    given \(c \ne 0\). The paper prints a minus sign after \(d^2\); with \(v(\theta) = \theta\),
    \(a = 0\), and \(u = 1/2\) that discriminant is negative.
- label: "Assumption 1"
  sketch: |
    Definition only: \(v_i(\theta) = c_i\theta + d_i\) on \([0,1]\). Normalization
    \(c_i/2 + d_i = 1\), the range \(d_i \in [0,2]\), and the order of the intercepts are
    hypotheses of the results that use them.
- label: "Lemma 5"
  sketch: |
    Take a primal solution and replace it by the consecutive intervals of Lemma 7, which give
    every buyer at least as much, so the interval allocation is also optimal and has strictly
    positive pieces. KKT gives \(p = \beta_i v_i\) almost everywhere on piece \(i\), and by
    continuity of linear functions on its closure. If some other buyer tied at an interior point,
    two linear functions with a one-sided order would coincide, and normalization with distinct
    intercepts rules that out, so the winner is strict inside each piece. Strictness gives
    uniqueness of the cuts, and since dual solutions are unique, every equilibrium has the same
    price and, away from the finitely many cuts, the same allocation.
- label: "Lemma 6"
  sketch: |
    Separate the Pareto utility vector from the interior of the set of vectors below the utility
    set, which gives weights \(\beta \ge 0\), not all zero, that the allocation maximizes. With
    \(p = \max_i\beta_i v_i\) and \(B_i = \beta_i u_i\), maximality gives market clearing and
    complementary slackness, and \(p > 0\) almost everywhere because every value is positive, so
    zero-budget buyers can buy only null sets. Without positivity the lemma fails: with
    \(v_1 = 4\max(1-2\theta, 0)\) and \(v_2 = 1\), giving buyer 1 the left half and buyer 2 the
    right half is Pareto optimal, but supporting it forces buyer 2 to pay nothing and still have
    positive value, which no price allows. The printed proof takes \(B_i = \beta_i u_i\) with
    \(\beta_i\) possibly zero and then treats the pair as an equilibrium.
- label: "Lemma 7"
  sketch: |
    Linear normalized values with descending intercepts are ratio ordered:
    \(v_j(\theta) v_i(\theta') \le v_i(\theta) v_j(\theta')\) for \(i<j\) and
    \(\theta \le \theta'\). Induct on the number of buyers. Move buyer 1 to an interval at the
    left end with the same utility; what others held there is exchanged for buyer 1's holdings
    on the right in proportion to its value for them, and the ratio order shows nobody loses
    (`exists_first_cut`). Recursing on the remainder gives the cuts. The paper instead takes an
    equilibrium of an auxiliary market.
- label: "Theorem 4"
  sketch: |
    Write \(V_i(a) = d_i a + (1-d_i)a^2\) for the value of \([0,a]\). Necessity takes the cuts of
    Lemma 7 and sets \(s = a\) and \(t = a^2\). Sufficiency takes, for each constraint pair, the
    cut \(b_i\) with \(V_{i+1}(b_i) = -w_i\) by the intermediate value theorem, shows
    \(z_i \le V_i(b_i)\) from \(s_i^2 \le t_i\) by a convexity argument
    (`le_cum_of_epigraph`), and shows the cuts are monotone, so they allocate at least \(u\).
    With \(d_i > d_{i+1}\) the constraints force \(s_i, t_i \in [0,1]\) since
    \(z_i+w_i = (d_i-d_{i+1})(s_i-t_i)\). With tied intercepts that difference is zero, and two
    constant buyers admit \((s,t) = (0,100)\), which refutes the printed bounds.
- label: "Example 2"
  sketch: |
    With two buyers the cuts are \(0, a, 1\), which gives the description of the utility set. The
    convex hull of \(\{(s,s^2): s\in[0,1]\}\) is \(\{s^2 \le t \le s\}\): one inclusion is
    convexity of that set, and the other writes a point as a mixture of a diagonal point and an
    arc point. The printed set \(\{0 \le s,t \le 1,\ s^2 \le t\}\) contains \((0,1)\), which has
    \(t > s\).
- label: "Theorem 5"
  sketch: |
    Substituting \(\theta = l + (h-l)x\) turns the integral of \(v_i\) over a subinterval into
    \(\Lambda_i\) times the integral of a normalized linear value over the preimage, with
    \(\Lambda_i = v_i([l,h])\). Sorting the normalized intercepts in descending order makes the
    cut characterization apply on both sides, so the cuts map affinely into each other. Written
    with \(D = \mathrm{diag}(\Lambda)\) and the permutation matrix, this is
    \(U = DP\,\hat U\).
- label: "Algorithm 1"
  sketch: |
    Lemma 7 gives cuts that meet the utilities of all buyers. A buyer with positive values has a
    strictly increasing integral in the right endpoint, so any greedy run that gives each of the
    first \(n-1\) buyers exactly \(u_i\) has the same cuts, by induction. The last buyer then
    gets the same final interval, which is worth at least \(u_n\).
- label: "Section 4.3 (program in u_ik)"
  sketch: |
    Definitions only: values that are linear on each of the \(K\) pieces, and solutions of the
    program that maximizes \(\sum_i B_i \log \sum_k u_{ik}\) over vectors
    \((u_{1k},\dots,u_{nk})\) in the utility set of piece \(k\).
- label: "Theorem 6"
  sketch: |
    An allocation on \([0,1]\) is the same as independent allocations on the pieces, so
    \(u\) is feasible exactly when it is a sum of feasible \(u_{\cdot k}\)
    (`mem_utilitySet_iff_pieces`); hence the program in \(u_{ik}\) has the value of the
    Eisenberg-Gale program. On each piece, buyers sorted by normalized intercept can be given
    intervals worth at least \(u_{ik}\), including buyers with no value on the piece, and
    optimality with strict monotonicity of the logarithm makes these exact. The conic
    constraints are the set of Theorem 4 on pieces with all values positive, together with the
    rotated second-order cone form of \(s^2\le t\) and the exponential cone form of the
    logarithm. The paper's assembled standard form, its dimensions, its nonzero count, and the
    recovery of the dual optimum are not formalized.
- label: "Lemma 8"
  sketch: |
    Let \(i^*\) be the smallest index attaining \(\max_i \beta_i v_i(\theta)\). Then
    \(\max_i \beta'_i v_i \ge \beta'_{i^*}v_{i^*}\), which equals the value at \(\beta\) plus
    \(v_{i^*}(\beta'_{i^*}-\beta_{i^*})\), so \(v_{i^*} e_{i^*}\) is a subgradient. The selection
    is measurable, so integrating gives the subgradient of the expected maximum.
- label: "Algorithm 2"
  sketch: |
    The update minimizes a separable function over the box \(\prod_i [B_i,1]\), and the
    one-dimensional inequality \(\log x \le x-1\) shows the minimizer is
    \(B_i/\min(1,\max(g_i,B_i))\), the printed projection when \(g_i>0\). The regularizer is
    strongly convex with modulus \(\min_i B_i\), so the minimizer is unique and the run is
    determined by its start and the items. A witness with two buyers and independent uniform
    items shows the assumptions can all hold.
- label: "Theorem 9"
  sketch: |
    Algorithm 2 is dual averaging, and a pathwise bound, proved by strong convexity of the
    cumulative objective and induction, controls
    \(\tfrac{t\sigma}{2}\|\beta^t-\beta^*\|^2\) plus the regret terms by a first-step term and
    \(\sum \|g\|^2/(2\tau\sigma)\). Each iterate is independent of the next item and
    \(\beta^*\) minimizes the dual objective, so the regret terms have nonnegative mean.
    Bounding the harmonic number and the first step gives
    \((6+\log t)G^2/(t\sigma^2)\) for \(t \ge 2\), and \(t = 1\) follows from
    \(n \le 1/\sigma^2\). The bound for the averages follows from convexity of the squared norm
    and \(\sum_{\tau\le t}(6+\log\tau)/\tau \le 6(1+\log t) + \tfrac12\log^2 t\). The paper
    cites Xiao (2010) for both; the high-probability bound is not formalized.
- label: "Section 6 (QLME)"
  sketch: |
    Definitions only. A quasilinear buyer maximizes \(\langle v_i - p, x\rangle\) within the
    budget, and an equilibrium includes supply feasibility and free unsold items. The printed
    definition omits feasibility: one buyer with value 2 can then hold two units of each item on
    the left half.
- label: "Programs (P_QLEG) and (D_QLEG)"
  sketch: |
    Definitions only. The primal maximizes
    \(\sum_i (B_i\log(\langle v_i,x_i\rangle+\delta_i) - \delta_i)\) over feasible \(x\) and
    \(\delta\ge0\), and the dual is the Eisenberg-Gale dual with the added cap \(\beta_i\le1\).
- label: "Theorem 10"
  sketch: |
    For a solution, the first-order condition toward any feasible \((y,\delta')\), with
    \(\beta_i = B_i/(\langle v_i,x_i\rangle+\delta_i)\), gives \(\beta_i\le1\),
    \(\delta_i(1-\beta_i)=0\) (vary one slack), and welfare maximality of \(x\) (keep the
    slacks), so \(p=\max_i\beta_i v_i\) satisfies the KKT conditions; a gap identity gives weak
    duality, uniqueness, and the converse. Existence maximizes a continuous function of the
    utilities on the compact utility set, with the best slack \(\max(u_i,B_i)-u_i\), and
    purification gives a pure solution. An equilibrium satisfies KKT with \(\delta_i\) the
    unspent budget, using its own price, and KKT points are equilibria. The printed conditions in
    (c) omit \(\langle v_i,x_i\rangle+\delta_i = B_i/\beta_i\): with one buyer and
    \(v=B=1\), the point \(x=1\), \(\delta=1\), \(p=\beta=1\) passes them although
    \(\delta=0\) is strictly better.
- label: "Section 6 (bounds)"
  sketch: |
    Feasibility gives \(\langle v_i,x_i\rangle \le v_i(\Theta)\), and
    \(\delta_i(1-\beta_i)=0\) with the utility equation gives \(\delta_i\le B_i\). So
    \(B_i/\beta_i \le v_i(\Theta)+B_i\) and \(\beta_i \ge B_i/(v_i(\Theta)+B_i)\). The printed
    bound \(1+B_i\) needs \(v_i(\Theta)\le1\): a single buyer with \(v=10\) and \(B=1\) has
    \(\beta = 1/10\).
```

## Verification

- **By hand.** Every numbered result except Theorem 7, Lemma EC.1, and the second half of Theorem 9
  was rederived.
- **Script.** `~/data/experiment-lib/papers/2010.03025/checks/referee_checks.py` (run with `uv run
  --with numpy --with scipy`). Exact fractions: Example 1, the cut formula, and the ties of Theorem
  4. Floating point: sufficiency in Theorem 4, the winning-set failure in Lemma 6 on a grid of
  budgets, the counterexamples to Theorem 10(c) and (d), Examples 3 to 5, and a simulation of
  Theorem 9.
- **Cited sources.** Xiao (2010), Theorem 1, Corollary 4, and pages 2558 to 2559, supports the use
  made of it, except for the starting point. Dvoretzky, Wald, and Wolfowitz (1951): Theorem 1
  (compact and convex, for finite measures) was read, and Theorem 4 only as its introduction
  describes it. Kakade and Tewari and the Ben-Tal and Nemirovski notes were not read.
- **Lean.** `scripts/axcheck.sh GaoKroer` passes: standard axioms only, no alias flagged vacuous, and
  a witness for each sequence label. The full library builds, and `scripts/check-witness-deps.py --only GaoKroer` passes.
- **Mirror test.** `tests/test_exact_gao_kroer.py`, in exact fractions except for logarithms: the
  counterexamples, Theorem 4 on a grid, Theorem 5 on three examples, the update of Algorithm 2, and Theorem 9 by exact
  enumeration of ten steps in a two-item market.

## Upstream results used

- PaperLib `MeasureTheory.exists_measurable_simplex_partition_integral_eq`: purity (Lemma 1).
- PaperLib `ProbabilityTheory.exists_subseq_isRandomizedTest_tendsto_integral_mul`: compactness of the
  utility set (Lemma 1).
- TauCeti `Convex.exists_strongDual_ne_zero_forall_le_of_notMem_interior`: supporting weights (Lemma
  6).
- PaperLib `Optimization.le_of_isMinOn_strongConvexOn`: each step of dual averaging (Theorem 9).
- PaperLib `ProperCone.rotatedSecondOrderCone` and
  `ProperCone.le_log_iff_expTriple_mem_exponentialCone`: the conic constraints (Theorem 6).
- Mathlib: `Real.log` inequalities, `harmonic_le_one_add_log`, and independence of past and present
  through `indep_iSup_of_disjoint`.
