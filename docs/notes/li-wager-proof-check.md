# Proof check: Li & Wager, "Random graph asymptotics for treatment effect estimation under network interference" (arXiv:2007.13302)

Lean: `ExperimentLib/Papers/LiWager/` (namespace `ExperimentLib`; the index is
`ExperimentLib.LiWager.Paper`). It has no `sorry`. `#print axioms` on every `Paper.lean`
alias and witness shows only `propext`, `Classical.choice` and `Quot.sound`. The
`ExperimentLib.Papers.LiWager.+` glob in `lakefile.toml` builds it. Python mirror:
`tests/test_exact_li_wager.py` (exact `Fraction` enumeration of Bernoulli designs on small graphs,
the step-graphon examples and the sensitivity numbers).

Read from: LaTeX source (this backfill read the LaTeX on 2026-12-22; the original check also read
the LaTeX source, as the Source line below records).

Source: arXiv v6 (updated 2022-03-16; Ann. Statist. 50(4), 2022), LaTeX source, arXiv
non-exclusive distribution licence 1.0, so the paper is ineligible for formal-papers. A copy and
`SOURCE.md` are in `~/data/experiment-lib/papers/2007.13302/`. Propositions, lemmas,
theorems, corollaries and conjectures share one counter, and the appendix continues it:
Proposition 1 (`prop:estimands`), Lemma 2 (`lemm:direct`), Proposition 3 (`prop:function_mi_ni`),
Theorem 4 (`theo:directCLT`), Proposition 5 (`prop:unbiased_rate`), Theorem 6 (`theo:IND_CLT`),
Corollary 7, Lemma 8 (`lemm:a_psi_close`), Propositions 9–14 (`term_2` to `CLT_leading`),
appendix Lemmas 15–30, Theorem 31 (Ross's Stein CLT, cited) and Proposition 32 (the variance
estimator). Assumptions 1–5, Examples 1–3 and Procedure 1 have separate counters. The earlier WIP
Lean (M32) and the triage note called `prop:unbiased_rate` "Prop 3"; it is Proposition 5.

## Summary

The direct-effect half of the paper holds up. The indirect-effect half has one wrong result:
Proposition 5's limiting variance constant is wrong (moderate). Its rate `nρₙ²` is right, but the
proof relabels a double sum incorrectly and drops a factor `1/(π(1 − π))`. Lean proves the
corrected relabeling, the exact variance of the leading term, and two counterexamples: a finite
one on a three-unit path and an asymptotic one on `Kₙ`, where `Var(τ̂ᵁ_IND)/n → c²/(π(1 − π))`
while the paper's `ν` is `c²`. Example 2's bound needs an unstated sign condition (`φ` sign-definite); Lean
proves a counterexample without it and the bound with it. The rest are typos.

Theorem 4 (the direct-effect CLT) is formalized for HT, design-based and conditional on the
graph, with the limiting variance as a hypothesis. The triage note had called it infeasible. Park
& Wager's route makes it short: Li & Wager's treated fraction `Mᵢ/Nᵢ` is Park & Wager's share
(`fracTreated_eq_share`), their `Rᵢ + Qᵢ` is Park & Wager's `ψᵢ` (`lw_psi_eq`), and Park & Wager's
`tendstoInDistribution_htPW_of_var` then gives the CLT. The same bridge gives Lemma 2 for HT as an `L²` bound of
exactly the paper's order `δ²` (`E_htEst_remainder_sq_le`). A witness on `Kₙ` discharges every hypothesis
at once.

Not formalized: the graphon identification of the variance and the population-level CLT, the
Hájek half of Theorem 4, and the whole PC-balancing CLT for the indirect effect (Theorem 6,
Corollary 7, Lemma 8, Propositions 9–14 and the random-matrix lemmas). Those need random graphs,
eigenvector perturbation and a Stein CLT for local dependence, none of which the library has.

## Paper outline

Transcribed from `main.tex` and `appendix-interference.tex` by line range, with TeX comments and the
inactive `\ifaos` branches removed. Macros are left as printed (`\p{}` parentheses, `\EE{}` expectation
with square brackets, `\btau` = $\bar\tau$, `\htau` = $\hat\tau$, `\oo` = $\mathcal O$, `\nn` = $\mathcal N$). Each
entry's `lines` comment gives the source lines.

```yaml
estimand: "\\btau_{DIR}(\\pi), \\btau_{IND}(\\pi), \\btau_{TOT}(\\pi) of eq. HH (bar tau), and their population limits tau_{DIR}, tau_{IND}, tau_{TOT}"
settings:
  design:
    random: "the assignments W only"
    fixed: "the graph E and the outcome functions f_i (or all potential outcomes Y_i(w))"
    law: "W_i i.i.d. Bernoulli(pi), 0 < pi < 1"
    results: ["Eq. HT_unb", "Proposition 1", "Lemma 2", "Proposition 3", "§4.1", "Lemma 24"]
  graphon:
    random: "types U_i, outcome functions f_i, edges E and assignments W"
    fixed: "the graphon G, the sequence rho_n and pi"
    law: "(U_i, f_i) i.i.d. with U_i uniform; E_ij Bernoulli(min{1, rho_n G(U_i,U_j)}) independent for i<j; W_i i.i.d. Bernoulli(pi); n to infinity"
    results: ["Proposition 1", "Theorem 4", "Theorem 4 (Hájek)", "Eq. CLT_DIR_POP", "Theorem 4: variance comparison", "Eq. CS_bound", "Example 1", "Example 2", "Example 3", "Proposition 5", "Theorem 6", "Corollary 7", "Lemma 8", "Proposition 9", "Proposition 10", "Proposition 11", "Proposition 12", "Proposition 13", "Proposition 14", "Lemma 15", "Lemma 16", "Lemma 17", "Lemma 19", "Lemma 23", "Lemma 25", "Lemma 26", "Lemma 27", "Lemma 28", "Lemma 29", "Lemma 30", "Proposition 32"]
  generic:
    random: "the variables named in each statement"
    fixed: "the constants named in each statement"
    law: "as hypothesised in each statement"
    results: ["Lemma 18", "Lemma 20", "Lemma 21", "Lemma 22", "Theorem 31"]
  application:
    random: "nothing further; arithmetic on the Theorem 4 limit under assumed bounds"
    fixed: "the Duflo et al. estimate, n = 473, pi = 0.5 and the standard error"
    law: "the Gaussian limit of Theorem 4 with the bound on E[Q_i^2]"
    results: ["§5 sensitivity analysis"]
results:
  - label: "§2 potential outcomes"
    kind: "definition"
    source: "own"
    # lines: main.tex 309-323
    statement: |2
      Suppose that we collect data on subjects indexed $i = 1, \, ..., \, n$, where each subject is
      randomly assigned a binary treatment $W_i \in \cb{0, \, 1}$, $W_i \sim \text{Bernoulli}(\pi)$ for some $0 \leq \pi \leq 1$,
      and then experiences an outcome $Y_i \in \RR$. Following the Neyman-Rubin causal model \citep{imbens2015causal}, we
      posit the existence of potential outcomes $Y_i(w) \in \RR$ for all $w \in \cb{0, \, 1}^n$, such that the
      observed outcomes satisfy $Y_i = Y_i(W)$.
      For notational convenience,
      we will often write $Y_i(w_j = x; \, W_{-j})$
      to reference specific potential outcomes; here, $Y_i(w_j = x; \, W_{-j})$ means the outcome we
      would observe for the $i$-th unit if we assigned the $j$-th unit to treatment status $x \in \cb{0, \, 1}$, and
      otherwise maintained all but the $j$-th unit at their realized treatments
      $\smash{W_{-j} \in \cb{0, \, 1}^{n-1}}$. We sometimes use shorthand $Y_i(x; W_{-i}) := Y_i(w_i = x; W_{-i})$ for the $i$-th index.
      Finally, we posit a graph with edge set $\cb{E_{ij}}_{i, \, j = 1}^n$ and vertices at the $n$ experimental subjects
      that constrains how potential outcomes may vary with $w$: The $i$-th outcome may only depend on the $j$-th
      treatment assignment if there is an edge from $i$ to $j$, i.e., $Y_i(w) = Y_i(w')$ if $w_i = w'_i$ and
      $w_j = w'_j$ for all $j \neq i$ with $E_{ij} = 1$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Eq. HH"
    kind: "definition"
    source: "own"
    # lines: main.tex 327-337, main.tex 350-350
    statement: |2
      We seek to estimate the direct, indirect and total effects of the treatment on the outcome,
      \begin{equation}
      \label{eq:HH}
      \setlength{\jot}{3pt}
      \begin{split}
      &\btau_{\DIR}(\pi) = \frac{1}{n} \sum_i  \EE[\pi]{Y_i(w_i = 1; \, W_{-i}) - Y_i(w_i = 0; \, W_{-i})| Y(\cdot)}, \\
      &\btau_{\IND}(\pi) =  \frac{1}{n} \sum_i  \sum_{j \neq i}\EE[\pi]{Y_j(w_i = 1; \, W_{-i}) - Y_j(w_i = 0; \, W_{-i})| Y(\cdot)},\\
      &\btau_{\TOT}(\pi) = \frac{d}{d\pi} \bigg\{\frac{1}{n} \sum_i  \EE[\pi]{Y_i | Y(\cdot)}\bigg\},
      \end{split}
      \end{equation}
      where the expectations above are taken over the random treatment assignment $W_i \sim \text{Bernoulli}(\pi)$.
      \smash{$\btau_{\TOT}(\pi) = \btau_{\DIR}(\pi) + \btau_{\IND}(\pi)$}.
    inherits: []
    depends_on: ["§2 potential outcomes"]
    readings: []
  - label: "Eq. pop_estimand"
    kind: "definition"
    source: "own"
    # lines: main.tex 352-359
    statement: |2
      Given a sampling model on the potential outcomes, we also consider limiting population estimands
      \begin{equation}
      \label{eq:pop_estimand}
      \begin{split}
      \tau_{\TOT}(\pi) = \limn \EE{\btau_{\TOT}(\pi)}, \ \ \ \tau_{\DIR}(\pi) = \limn \EE{\btau_{\DIR}(\pi)}, \ \ \ \ldots
      \end{split}
      \end{equation}
      provided these limiting objects exist. In this paper, we focus on estimating the quantities
    inherits: []
    depends_on: ["Eq. HH"]
    readings: []
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    # lines: main.tex 378-381
    statement: |2
      \begin{assu}[Undirected Relationships]
      \label{assu:undirected}
      The interference graph is undirected, i.e., $E_{ij} = E_{ji}$ for all $i \neq j$.
      \end{assu}
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    # lines: main.tex 383-388
    statement: |2
      \begin{assu}[Random Graph]
      \label{assu:random_graph}
      The interference graph is randomly generated as follows. Each subject has
      a random type \smash{$U_i \simiid \operatorname{Uniform}[0, \, 1]$}, and there is a symmetric measurable function $G_n : [0, \, 1]^2 \rightarrow [0, \, 1]$
      called a \emph{graphon} such that $E_{ij} \sim \operatorname{Bernoulli}\p{G_n(U_i, \, U_j)}$ independently for all $i < j$.
      \end{assu}
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 3"
    kind: "assumption"
    source: "own"
    # lines: main.tex 390-394
    statement: |2
      \begin{assu}[Anonymous Interference]
      \label{assu:anon}
      The potential outcomes do not depend on the identities of their neighbors, and
      instead only depend on the fraction of treated neighbors: $Y_i(w_i; \, w_{-i}) = f_i(w_i; \, \sum_{j \neq i} E_{ij} w_j / \sum_{j \neq i} E_{ij})$,\footnote{We take the convention of $0/0 = 0$.} where $f_i \in \mathcal{F}$ is the potential outcome function of the $i$-th subject, which may depend arbitrarily on $U_i$. We assume the pairs $(U_i, \, f_i)$ are independent and identically sampled from some distribution on $[0,1] \times \mathcal{F}$.
      \end{assu}
    inherits: []
    depends_on: ["§2 potential outcomes"]
    readings:
      - choice: "Whether the f_i are random or fixed"
        reading: "Random, i.i.d. with U_i, in the assumption; fixed in every result stated conditionally on the graph and the outcome functions"
        evidence: "The assumption states the sampling; Proposition 1 and Lemma 2 say \"conditionally\""
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    # lines: main.tex 453-460
    statement: |2
      \begin{assu}[Graphon Sequence]
      \label{assu:graphon}
      The graphon sequence $G_n(\cdot, \, \cdot)$ described in Assumption \ref{assu:random_graph}
      satisfies $G_n(U_i, U_j) = \min\cb{1,  \rhon \Gfcnc(U_i, U_j)}$, where $\Gfcnc(\cdot, \, \cdot)$ is
      a symmetric, non-negative function on $[0, \, 1]^2$ and $0< \rhon \leq 1$ satisfies one of the following
      two conditions: $\rhon = 1$ (dense graph), or $\limn \rhon = 0$ and $\limn n \rhon = \infty$ (sparse graph).
      In the case of dense graphs, we simply write $\Gfcn = \Gfcnc$.
      \end{assu}
    inherits: []
    depends_on: ["Assumption 2"]
    readings:
      - choice: "Whether G is bounded by 1 in the dense case"
        reading: "G_n = G when rho_n = 1, so G <= 1 there"
        evidence: "The assumption writes G_n = min{1, rho_n G} and then \"In the case of dense graphs, we simply write G_n = G\""
  - label: "Assumption 5"
    kind: "assumption"
    source: "own"
    # lines: main.tex 464-473
    statement: |2
      \begin{assu}[Smoothness]
      \label{assu:smooth}
      The potential outcome functions $f(w, \, x)$ satisfy
      \begin{equation}
      \label{eq:deriv}
      \abs{f \p{w, x}}, \, \abs{f' \p{w, x}}, \, \abs{f'' \p{w, x}}, \, \abs{f''' \p{w, x}} \leq B
      \end{equation}
      uniformly in $f \in \mathcal{F}$, $w \in \cb{0, \, 1}$ and $x \in [0, \, 1]$,
      where all derivatives of $f$ are taken with respect to the second argument.
      \end{assu}
    inherits: []
    depends_on: []
    readings: []
  - label: "§1.3 notation"
    kind: "definition"
    source: "own"
    # lines: main.tex 540-544, main.tex 546-553
    statement: |2
      Throughout this paper, we use $C, C_1, C_2 \dots$ for constants not depending on $n$. Note that $C$ might mean different things in different settings.
      We let $f'_i \p{w, x}$, $f''_i \p{w, x}$, etc., denote derivatives of $f$ with respect to the second argument $x$.
      We write $N_i = \sum_{j \neq i} E_{ij}$ for the number of neighbors of subject $i$, and $M_i = \sum_{j \neq i} E_{ij} W_j$ for the number of treated neighbors.
      We use $\Omega(), \oo(), \oo_p(), \Omega_p(), o_p(), \sim, \asymp, \ll$ in the following sense: $a_n = \Omega(b_n)$ if $a_n \geq C b_n$ for $n$ large enough, where $C$ is a positive constant. $a_n = \oo(b_n)$ if $|a_n| \leq C b_n$ for $n$ large enough. $X_n = \oo_p(b_n)$, if for any $\delta>0$, there exists $M,N > 0$, s.t. $\PP{|X_n| \geq M b_n} \leq \delta$ for any $n > N$. $X_n = \Omega_p(b_n)$, if for any $\delta>0$, there exists $M,N > 0$, s.t. $\PP{|X_n| \leq M b_n} \leq \delta$ for any $n > N$. $X_n = o_p(b_n)$, if $\lim\PP{|X_n| \geq \epsilon b_n} \to 0$ for any $\epsilon > 0$. $a_n \sim b_n$ if $\lim a_n/b_n = 1$. $a_n \asymp b_n$ if there exist $C>0$, s.t. $\limsup a_n/b_n \leq C$ and $\liminf a_n/b_n \geq 1/C$. $a_n \ll b_n$ if $\lim a_n/b_n = 0$.
      Finally, the following functions of the limiting graphon $\Gfcnc$ from Assumption \ref{assu:graphon}
      For $i,j,k$ all different, we define expected neighbor count metrics
      \begin{equation}
      \begin{split}
      &\gsmlc(U_i) = \EE{ \Gfcnc(U_i, U_j)| U_i }, \ \ \ \
      \gbsmc = \EE{\Gfcnc(U_i,U_j)} = \EE{ \gsmlc(U_i)},
      \end{split}
      \end{equation}
      and write related quantities of the graphon $G_n$ with an $n$-superscript.
    inherits: []
    depends_on: ["Assumption 4"]
    readings: []
  - label: "Eq. HT"
    kind: "definition"
    source: "own"
    # lines: main.tex 580-584
    statement: |2
      \begin{equation}
      \label{eq:HT}
      \hat{\tau}^{\HT}_{\DIR} = \frac{1}{n}\sum_i \frac{W_i Y_i }{\pi} - \frac{1}{n}\sum_i \frac{(1-W_i) Y_i}{1-\pi},
      \end{equation}
       where as always $0 < \pi < 1$ denotes the randomization probability $W_i \simiid \text{Bernoulli}(\pi)$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Eq. hajek"
    kind: "definition"
    source: "own"
    # lines: main.tex 628-631
    statement: |2
      \begin{equation}
      \label{eq:hajek}
      \hat{\tau}^{\HAJ}_{\DIR} = \frac{\sum_{i = 1}^n W_i Y_i }{\sum_{i = 1}^n W_i} -  \frac{\sum_{i = 1}^n (1-W_i) Y_i}{\sum_{i = 1}^n 1-W_i}.
      \end{equation}
    inherits: []
    depends_on: []
    readings: []
  - label: "Eq. HT_unb"
    kind: "result"
    source: "own"
    # lines: main.tex 585-601
    statement: |2
      A simple calculation then verifies that, under interference, the Horvitz-Thompson estimator is unbiased
      for the $\btau_{\DIR}$ from \eqref{eq:HH} conditionally on potential outcomes (i.e., conditionally on both the
      exposure graph and each unit's response functions):
      \begin{align}
      \notag
      \EE{\hat{\tau}^{\HT}_{\DIR} \cond Y(\cdot)}
      &=  \frac{1}{n}\sum_{i = 1}^n\frac{\EE{W_i Y_i(1,W_{-i}) \cond Y_i(\cdot)}}{\pi}  -  \frac{1}{n}\sum_i \frac{\EE{(1-W_i) Y_i(0,W_{-i}) \cond Y_i(\cdot)}}{1-\pi} \\
      \label{eq:HT_unb}
      &=  \frac{1}{n}\sum_{i = 1}^n \frac{\EE{W_i \cond Y_i(\cdot)} \EE{Y_i(1,W_{-i}) \cond Y_i(\cdot)}}{\pi} \\
      \notag
      &\ \ \ \ \ \ \ \ \ -  \frac{1}{n}\sum_{i = 1}^n \frac{ \EE{1-W_i \cond Y_i(\cdot)} \EE{Y_i(0,W_{-i}) \cond Y_i(\cdot)}}{1-\pi}
      = \bar{\tau}_{\DIR}.
      \end{align}
    inherits: []
    depends_on: ["Eq. HT", "Eq. HH"]
    readings:
      - choice: "Which interference structure the unbiasedness needs"
        reading: "Any potential outcomes Y_i(w), conditionally on them, with W_i i.i.d. Bernoulli(pi); Assumption 3 is not used"
        evidence: "The display uses only Y_i(1,W_{-i}), Y_i(0,W_{-i}) and independence of W_i from W_{-i}"
  - label: "Proposition 1"
    kind: "result"
    source: "own"
    # lines: main.tex 487-505
    statement: |2
      \begin{prop}
      \label{prop:estimands}
      Consider a randomized trial under network interference satisfying Assumptions
      \ref{assu:undirected}, \ref{assu:anon} and \ref{assu:smooth}, with treatment assigned independently as
      $W_i \sim \text{Bernoulli}(\pi)$ for some $0 < \pi < 1$. Let $N_i = \sum_{j \neq i} E_{ij}$ be the number of neighbors of subject $i$ in the interference graph. Conditional on the interference graph and the potential outcome functions, the estimands
      \eqref{eq:HH} can be expressed as follows, where $B$ is the smoothness constant in \eqref{eq:deriv}:
      \begin{equation}
      \label{eq:HH_graphon}
      \begin{split}
      &\btau_{\DIR} = \frac{1}{n} \sum_{i = 1}\p{f_i(1,\pi) - f_i(0,\pi)} + \oo\p{\frac{B}{\min_i N_i}}, \\
      &\btau_{\IND} = \frac{1}{n}\sum_i \p{\pi f'_i(1,\pi) + (1-\pi) f'_i(0,\pi)}  + \oo\p{\frac{B}{\sqrt{\min_i N_i}}}.
       \end{split}
      \end{equation}
      Furthermore, if $\EE{1/(\min_i N_i)} = o(1)$, then the limits taken in \eqref{eq:pop_estimand} exist, and satisfy
      \begin{equation}
      \label{eq:pop_graphon}
      \tau_{\DIR} = \EE{f_i(1,\pi) - f_i(0,\pi)}, \ \ \ \tau_{\IND} = \EE{\pi f'_i(1,\pi) + (1-\pi) f'_i(0,\pi)}.
      \end{equation}
      \end{prop}
    inherits: ["Assumption 1", "Assumption 3", "Assumption 5"]
    depends_on: ["Eq. HH", "Eq. pop_estimand"]
    readings:
      - choice: "Whether Assumptions 2 and 4 are used for the limits"
        reading: "The finite-n expansions are conditional on the graph and f; the limits use the i.i.d. sampling of (U_i, f_i) and E[1/min_i N_i] = o(1)"
        evidence: "The statement lists Assumptions 1, 3 and 5 for the first part"
  - label: "Lemma 2"
    kind: "result"
    source: "own"
    # lines: main.tex 637-655
    statement: |2
      \begin{lemm}
      \label{lemm:direct}
      Under the conditions of Proposition \ref{prop:estimands} and conditionally on the graph and the potential outcome functions, the estimators of the direct effect defined in \eqref{eq:HT} and \eqref{eq:hajek} respectively satisfy
      \begin{equation}
      \label{eq:direct_result}
      \begin{split}
      &\htau^{\HT}_{\DIR} - \btau_{\DIR} = \frac{1}{n} \sum_{i = 1}^n \p{\frac{f_i(1,\pi)}{\pi} + \frac{f_i(0,\pi)}{1-\pi}} (W_i - \pi) \\
      & \quad\quad\quad\quad+ \frac{1}{n} \sum_{i = 1}^n \p{\sum_{j \neq i} \frac{E_{ij}}{\sum_{k \neq j} E_{jk}}\p{f'_j(1,\pi) - f'_j(0,\pi)}} (W_i - \pi)+ \oo_p\p{\delta}, \\
      &\htau^{\HAJ}_{\DIR} - \btau_{\DIR} = \frac{1}{n} \sum_{i = 1}^n \p{\frac{f_i(1,\pi)}{\pi} + \frac{f_i(0,\pi)}{1-\pi} - \EE{\frac{f_i(1,\pi)}{\pi} + \frac{f_i(0,\pi)}{1-\pi}} } (W_i - \pi)\\
      & \quad\quad\quad\quad + \frac{1}{n} \sum_{i = 1}^n \p{\sum_{j \neq i} \frac{E_{ij}}{\sum_{k \neq j} E_{jk}}\p{f'_j(1,\pi) - f'_j(0,\pi)}} (W_i - \pi)+ \oo_p\p{\delta},
      \end{split}
      \end{equation}
      where $\btau_{\DIR}$ is as defined in \eqref{eq:HH} and
      \begin{equation}
      \label{eqn:delta}
      \delta = \frac{B}{\sqrt{n \min_i N_i}} + \frac{B\sqrt{\sum_{i,j} \gamma_{i,j}}}{n \min N_i^{3/2}}, \quad\quad
      \gamma_{i,j} = \sum_{k \neq i,j} E_{ik} E_{jk}.
      \end{equation}
      \end{lemm}
    inherits: ["Assumption 1", "Assumption 3", "Assumption 5"]
    depends_on: ["Proposition 1", "Eq. HT", "Eq. hajek", "Eq. HH"]
    readings:
      - choice: "What E[f_i(1,pi)/pi + f_i(0,pi)/(1-pi)] means in the Hajek line, conditionally on f"
        reading: "Not settled by the text; the sample mean of R_i is the natural centering and changes the estimator by O_p(1/n)"
        evidence: "The lemma conditions on the outcome functions; the difference is within O_p(delta) (finding 4)"
      - choice: "min N_i^{3/2} in eq. delta"
        reading: "(min_i N_i)^{3/2}"
        evidence: "The other term of delta uses min_i N_i"
  - label: "Proposition 3"
    kind: "result"
    source: "own"
    # lines: main.tex 729-738
    statement: |2
      \begin{prop}
      \label{prop:function_mi_ni}
      Under the conditions of Lemma \ref{lemm:direct},
      let $\alpha_i : [0,\, 1] \to \RR$ be measurable with respect to \smash{$\{f_j\}_{j = 1}^n$}, and suppose that
      \smash{$\mathbb{E}[\alpha_i(M_i/N_i)^2 \mid G, f(\cdot)] \leq C B^2/N_i^2$} almost surely for some universal constant $C$.
      Then, conditionally on $G$ and \smash{$\cb{f_i(\cdot)}_{i = 1}^n$},
      \begin{equation}
      \frac{1}{n} \sum_{i = 1}^n (W_i - \pi) \, \alpha_i(M_i/N_i) = \oo_p\p{ \frac{B}{\sqrt{n \min_i N_i}} }.
      \end{equation}
      \end{prop}
    inherits: ["Assumption 1", "Assumption 3", "Assumption 5"]
    depends_on: ["Lemma 2"]
    readings: []
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    # lines: main.tex 767-812
    statement: |2
      \begin{theo}
      \label{theo:directCLT}
      Consider a randomized trial under network interference satisfying Assumptions
      \ref{assu:undirected}--\ref{assu:smooth}, with treatment assigned independently as
      $W_i \sim \text{Bernoulli}(\pi)$ for some $0 < \pi < 1$. Suppose that the function
      $g_1(u) := \int_0^1\min(1,\Gfcnc(u,t)) dt$ is bounded away from 0,
      \begin{equation}
      \label{eqn:G_lower_bound}
      g_1(u_1) \geq \clower \text{ for any } u_1,
      \end{equation}
      and that the graphon has a finite second moment, i.e.
      \begin{equation}
      \label{eqn:G_upper_bound}
      \EE{\Gfcnc(U_1, U_2)^k} \leq \cupper^k, \text{ for } k = 1, 2.
      \end{equation}
      Finally, suppose that
          \smash{$\liminf  { \log\rhon}\,/\,{\log n} > - 1$}.
      Then, both the Horvitz-Thompson and H\'ajek estimators
      have a limiting Gaussian distribution around the direct effect \eqref{eq:HH},
      \begin{equation}
      \label{eq:CLT_DIR}
      \begin{split}
      &\sqrt{n}\p{\hat{\tau}_{\DIR}^{\HT} -\bar{\tau}_{\DIR}} \Rightarrow \mathcal{N}\p{0, \pi(1-\pi) \EE{(R_i+Q_i)^2}},\\
      &\sqrt{n}\p{\hat{\tau}_{\DIR}^{\HAJ} -\bar{\tau}_{\DIR}} \Rightarrow \mathcal{N}\p{0, \pi(1-\pi)\p{\Var{R_i+Q_i} + \p{\EE {Q_i}}^2}}.
      \end{split}
      \end{equation}
      where
      \begin{equation}
      \begin{split}
      &R_i = \frac{f_i(1,\pi)}{\pi} + \frac{f_i(0,\pi)}{1-\pi},\ \ \ \
      Q_i = \EE{\frac{\Gfcnc(U_i, U_j)(f'_j(1,\pi) - f'_j(0,\pi))}{\gsmlc(U_j)} \,\Big|\, U_i}.
      \end{split}
      \end{equation}
      If furthermore $\sqrt{n} \rhon \to \infty$, then similar results hold for the population-level estimand \eqref{eq:pop_estimand},
      with $\sigma_0^2 = \Var{f_i(1,\pi) - f_i(0,\pi)}$:
      \begin{equation}
      \label{eq:CLT_DIR_POP}
      \begin{split}
      &\sqrt{n}\p{\hat{\tau}_{\DIR}^{\HT} - {\tau}_{\DIR}} \Rightarrow \mathcal{N}\p{0, \sigma_0^2 +  \pi(1-\pi) \EE{(R_i+Q_i)^2}},\\
      &\sqrt{n}\p{\hat{\tau}_{\DIR}^{\HAJ} - {\tau}_{\DIR}} \Rightarrow \mathcal{N}\p{0, \sigma_0^2 + \pi(1-\pi)\p{\Var{R_i+Q_i} + \EE{Q_i}^2}}.
      \end{split}
      \end{equation}
      \end{theo}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5"]
    depends_on: ["Eq. HT", "Eq. hajek", "Eq. HH", "Eq. pop_estimand", "§1.3 notation"]
    readings:
      - choice: "The randomness in the limit law"
        reading: "Joint over (U_i, f_i), the graph and W; the centering tau-bar is random through the graph and f"
        evidence: "The limiting variance takes expectations over U_i and f_i"
      - choice: "Which graphon enters g_n(U_j) in finite n versus Q_i"
        reading: "Q_i uses the limit G and g; the finite-n coefficient uses G_n = min{1, rho_n G}"
        evidence: "The appendix proof defines Q_{n,i} with G_n and passes to Q_i"
  - label: "Theorem 4 (Hájek)"
    kind: "result"
    source: "own"
    # lines: main.tex 787-802
    statement: |2
      Then, both the Horvitz-Thompson and H\'ajek estimators
      have a limiting Gaussian distribution around the direct effect \eqref{eq:HH},
      \begin{equation}
      \label{eq:CLT_DIR}
      \begin{split}
      &\sqrt{n}\p{\hat{\tau}_{\DIR}^{\HT} -\bar{\tau}_{\DIR}} \Rightarrow \mathcal{N}\p{0, \pi(1-\pi) \EE{(R_i+Q_i)^2}},\\
      &\sqrt{n}\p{\hat{\tau}_{\DIR}^{\HAJ} -\bar{\tau}_{\DIR}} \Rightarrow \mathcal{N}\p{0, \pi(1-\pi)\p{\Var{R_i+Q_i} + \p{\EE {Q_i}}^2}}.
      \end{split}
      \end{equation}
      where
      \begin{equation}
      \begin{split}
      &R_i = \frac{f_i(1,\pi)}{\pi} + \frac{f_i(0,\pi)}{1-\pi},\ \ \ \
      Q_i = \EE{\frac{\Gfcnc(U_i, U_j)(f'_j(1,\pi) - f'_j(0,\pi))}{\gsmlc(U_j)} \,\Big|\, U_i}.
      \end{split}
      \end{equation}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5"]
    depends_on: ["Theorem 4", "Eq. hajek"]
    readings: []
  - label: "Eq. CLT_DIR_POP"
    kind: "result"
    source: "own"
    # lines: main.tex 803-811
    statement: |2
      If furthermore $\sqrt{n} \rhon \to \infty$, then similar results hold for the population-level estimand \eqref{eq:pop_estimand},
      with $\sigma_0^2 = \Var{f_i(1,\pi) - f_i(0,\pi)}$:
      \begin{equation}
      \label{eq:CLT_DIR_POP}
      \begin{split}
      &\sqrt{n}\p{\hat{\tau}_{\DIR}^{\HT} - {\tau}_{\DIR}} \Rightarrow \mathcal{N}\p{0, \sigma_0^2 +  \pi(1-\pi) \EE{(R_i+Q_i)^2}},\\
      &\sqrt{n}\p{\hat{\tau}_{\DIR}^{\HAJ} - {\tau}_{\DIR}} \Rightarrow \mathcal{N}\p{0, \sigma_0^2 + \pi(1-\pi)\p{\Var{R_i+Q_i} + \EE{Q_i}^2}}.
      \end{split}
      \end{equation}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5"]
    depends_on: ["Theorem 4", "Eq. pop_estimand", "Proposition 1"]
    readings: []
  - label: "Theorem 4: variance comparison"
    kind: "result"
    source: "own"
    # lines: main.tex 833-843
    statement: |2
      \sloppy{Theorem \ref{theo:directCLT} also enables us to compare the asymptotics of the Horvitz-Thompson and
      H\'ajek estimators. Here, interestingly, the picture is more nuanced. The asymptotic variance of the
      Horvitz-Thompson estimator depends on \smash{$\EE{(R_i+Q_i)^2} = \Var{R_i+Q_i} + \EE{R_i+Q_i}^2$}, and so the
      H\'ajek estimator is asymptotically more accurate than the Horvitz-Thompson estimator if and only if
      \smash{$\EE{Q_i}^2 \leq \EE{R_i+Q_i}^2$}.
      Thus, neither estimator dominates the other one in general.
      This presents a marked contrast to the case without interference, where the H\'ajek estimator always
      has a better asymptotic variance than the Horvitz-Thompson estimator (unless $\EE{R_i} = 0$, in which case
      they have the same asymptotic variance).}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5"]
    depends_on: ["Theorem 4"]
    readings:
      - choice: "The meaning of E{X}^2"
        reading: "(E[X])^2, the square of the expectation"
        evidence: "The macro for E puts the bracket before the exponent, and Var + E{.}^2 is used as the second moment"
  - label: "§4.1"
    kind: "definition"
    source: "own"
    # lines: main.tex 1151-1175, main.tex 1177-1178, main.tex 1181-1190
    statement: |2
      We start by discussing a natural unbiased estimator for the indirect effect that starts
      from a simple generalization of Horvitz-Thompson weighting. Recall that the total effect is
      \begin{equation}
      \label{eq:Vbar}
      \btau_{\TOT}(\pi) = \frac{d}{d\pi} \bV(\pi), \ \ \ \  \bV(\pi) =  \frac{1}{n} \sum_i  \EE[\pi]{Y_i | Y(\cdot)}.
      \end{equation}
      For any $\pi' \in (0, \,1)$, the Horvitz-Thompson estimate of $\bV(\pi')$ is
      \begin{equation}
      \label{eq:Vhat}
      \hV(\pi') = \frac{1}{n} \sum_{i = 1}^n Y_i \p{\frac{\pi'}{\pi}}^{M_i + W_i} \p{\frac{1-\pi'}{1-\pi}}^{(N_i - M_i) + (1-W_i)},
      \end{equation}
      where as usual $M_i$ is number of treated numbers and $N_i$ the number of neighbors.\footnote{One might
      also be tempted to study the problem of off-policy evaluation in our setting, i.e., using notation from \eqref{eq:Vbar},
      estimating $\bV(\pi')$ for $\pi' \neq \pi$. This, however, appears to be a difficult problem outside of very sparse graphs.
      For example, in Proposition 9 of the first arXiv version of this paper, we showed the
      estimator \eqref{eq:Vhat} for $\bV(\pi')$ diverges in a random graph model graph whenever its average degree
      grows faster than $\log(n)$.}
      Thus, as $\btau_{\TOT}(\pi)$ is the derivative of $\bV(\pi)$, one natural idea is to estimate $\btau_{\TOT}(\pi)$ by
      taking the derivative of \smash{$\hV(\pi')$}:
      \begin{equation}
      \label{eqn:tau_tot_unbiased}
      \begin{split}
      \hat{\tau}^{\U}_{\TOT}(\pi) = \sqb{\frac{d}{d\pi'} \hV(\pi')}_{\pi' = \pi}
      = \frac{1}{n} \sum_i Y_i \p{\frac{M_i+W_i}{\pi} - \frac{N_i - M_i + 1 - W_i}{1-\pi}}.
      \end{split}
      One can immediately verify that this estimator is unbiased for $\btau_{\TOT}(\pi)$ (hence the superscript $U$)
      by noting that \smash{$\hV(\pi')$} is unbiased for $\bV(\pi')$ following the line of argumentation used in \eqref{eq:HT_unb}.
      Next, the unbiased estimator of the total effect can be naturally decomposed into two parts:
      \begin{equation}
      \label{eqn:tau_ind_unbiased_def}
      \begin{split}
      \hat{\tau}^{\U}_{\TOT} &= \frac{1}{n} \sum_i Y_i \p{\frac{M_i+W_i}{\pi} - \frac{N_i - M_i + 1 - W_i}{1-\pi}}\\
      &=  \frac{1}{n} \sum_i Y_i \p{\frac{W_i}{\pi} - \frac{1-W_i}{1-\pi}} +  \frac{1}{n} \sum_i Y_i \p{\frac{M_i}{\pi} - \frac{N_i-M_i}{1-\pi}}
       = \hat{\tau}^{\HT}_{\DIR} + \hat{\tau}^{\U}_{\IND}
      \end{split}
      \end{equation}
      Recalling that $\hat{\tau}^{\HT}_{\DIR}$ is unbiased for $\btau_{\DIR}$, we see that $\hat{\tau}^{\U}_{\IND} $ is also unbiased for $\btau_{\IND}$.
    inherits: []
    depends_on: ["Eq. HH", "Eq. HT"]
    readings: []
  - label: "Eq. CS_bound"
    kind: "result"
    source: "own"
    # lines: main.tex 962-981
    statement: |2
      \begin{equation*}
      \label{eq:dir_recap}
      \begin{split}
      &\sqrt{n}\p{\htau - \btau_{\DIR}} \Rightarrow \nn\p{0, \, \sigma_0^2 + \pi (1 - \pi) V}, \ \ \ \ V = \Var{R_i} +2 \Cov{R_i, \, Q_i} + \EE{Q_i^2} \\
      &Q_i = Q(U_i) = \EE{\frac{\Gfcnc(U_i, U_j)(f'_j(1,\pi) - f'_j(0,\pi))}{\gsmlc(U_j)} \,\Big|\, U_i}.
      \end{split}
      \end{equation*}
      Now, let $V_0 = \Var{R_i}$ measure the asymptotic variance of the H\'ajek estimator for the average treatment effect that ignores
      interference effects and note that, by Cauchy-Schwarz,\footnote{One
      point left implicit here is that standard variance estimators that ignore interference should be seen as
      estimators of $\sigma_0^2 + \pi (1 - \pi) V_0$ in our model. We discuss this point further in
      Appendix \ref{section:variance_estimator},
       and provide a formal result for the basic plug-in variance estimator that could be used without interference.}
      \begin{equation}
      \label{eq:CS_bound}
      V \leq V_0 + 2\sqrt{V_0  \EE{Q_i^2}} + \EE{Q_i^2}.
      \end{equation}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5"]
    depends_on: ["Theorem 4"]
    readings:
      - choice: "The variance V that is bounded"
        reading: "V = Var R_i + 2 Cov(R_i, Q_i) + E[Q_i^2]"
        evidence: "The display just above; the Hajek variance of Theorem 4 is Var(R+Q) + (E Q)^2, which equals it"
  - label: "Example 1"
    kind: "result"
    source: "own"
    # lines: main.tex 991-997
    statement: |2
      \begin{exam}[Additive Interference]
      Suppose interference is additive and that units respond to their neighbors treatment
      in the same way regardless of their own treatment status, i.e., $f_i(w, \, \pi) = a_i(w) + b_i(\pi)$.
      Then \smash{$f'_j(0,\pi) = f'_j(1,\pi)$} and \smash{$\EE{Q_i^2} = 0$}, meaning that interference has no effect on the
      asymptotic variance in \eqref{eq:dir_recap}, i.e., $V = V_0$. Thus interference only affects the precision of the
      H\'ajek estimator if $f_i(w, \, \pi)$ is non-additive in its arguments, regardless of the graphon $G$.
      \end{exam}
    inherits: []
    depends_on: ["Theorem 4", "Eq. CS_bound"]
    readings: []
  - label: "Example 2"
    kind: "result"
    source: "own"
    # lines: main.tex 999-1027
    statement: |2
      \begin{exam}[Disjoint Communities Model]
      \label{ex:disjoint}
      Now suppose that we can divide the graphon $G$ into $k = 1, \ ..., \, K$ non-overlapping communities,
      such that the $G$ is the sum of an overall rank-1 term and $K$ community-specific rank-1 terms. More
      specifically, we assume that there exist intervals $I_k \subset [0, \, 1]$ such that
      $G(u, \, v) = a_0(u)a_0(v) + \sum_{k = 1}^K 1\p{\cb{u, \, v \in I_k}} a_k(u) a_k(v)$ for some
      functions $a_k : I_k \rightarrow [0,\, 1]$. Given this setting, we can check that for any $u \in I_k$
      \begin{equation*}
      g(u) =  a_0(u) \bar{a}_0 +  a_k(u) \bar{a}_k, \ \ \ \ \bar{a}_0 =  \int_{0}^1 a_0(v) \ dv, \ \ \ \ \bar{a}_k =  \int_{I_k} a_k(v) \ dv,
      \end{equation*}
      and so
      \begin{equation*}
      \begin{split}
      Q(u) &= \int_0^1 \frac{a_0(u)a_0(v) + 1\p{\cb{v \in I_k}} a_k(u)a_k(v)}{a_0(v) \bar{a}_0 +  \sum_{k' = 1}^K 1\p{\cb{v \in I_{k'}}} a_{k'}(v) \bar{a}_{k'}} \EE{f'_j(1,\pi) - f'_j(0,\pi)) \cond U_j = v} \\
      &\leq \frac{a_0(u)}{\bar{a}_0} \EE{f'_j(1,\pi) - f'_j(0,\pi))} + \frac{a_k(u)}{\bar{a}_k}  \EE{f'_j(1,\pi) - f'_j(0,\pi)) ; U_j \in I_k}.
      \end{split}
      \end{equation*}
      Pursuing this line of reasoning and applying Cauchy-Schwarz, we then find that
      \begin{equation}
      \label{eq:disjoint_bound}
      \begin{split}
      &\frac{1}{2} \EE{Q_i^2} \leq \frac{\EE{a_0^2(U_i)}}{\EE{a_0(U_i)}^2}  \EE{f'_i(1,\pi) - f'_i(0,\pi))}^2 \\
      & \ \ \ \ \ \ \ \ + \sum_{k = 1}^K \PP{U_i \in I_k}\frac{\EE{a_k^2(U_i) \cond U_i \in I_k}}{\EE{a_k(U_i) \cond U_i \in I_k}^2}  \EE{f'_i(1,\pi) - f'_i(0,\pi)) \cond U_i \in I_j}^2.
      \end{split}
      \end{equation}
      In other words, we've found that \smash{$\EE{Q_i^2}$} can be bounded in terms of moments of $f'_i(1,\pi) - f'_i(0,\pi)$
      across the disjoint communities, and in terms of the coefficient of variation of the functions $a_k(u)$ that determine
      the average degree of different nodes.
      \end{exam}
    inherits: []
    depends_on: ["Theorem 4", "§1.3 notation"]
    readings:
      - choice: "The event in the last factor of eq. disjoint_bound"
        reading: "U_i in I_k"
        evidence: "The sum is over k; I_j is a slip"
      - choice: "Sign of E[f'_j(1,pi) - f'_j(0,pi) | U_j = v]"
        reading: "No sign condition is stated; the termwise bound needs one"
        evidence: "Finding 2"
  - label: "Example 3"
    kind: "result"
    source: "own"
    # lines: main.tex 1029-1047
    statement: |2
      \begin{exam}[Star Graphon]
      We end with star-shape interference graphs, and find that they exhibit strong variance inflation due to interference. Pick some small $\eta > 0$ and
      some $a \in (0, \, 1)$, and let $G(u, \ v) = 1\p{\cb{u \leq \eta \text{ or } v \leq \eta}} \, a$. Then $g(u) = a$ if
      $u \leq \eta$ and $g(u) = \eta a$ if $u > \eta$, meaning that
      \begin{equation*}
      \begin{split}
      Q(u) &=
      \int_0^\eta \EE{f'_j(1,\pi) - f'_j(0,\pi)) \cond U_j = v} \ dv \\
      &\ \ \ \ \ \ \ \ \ \ \ \ \ \ \ + \eta^{-1} 1 \p{\cb{u \leq \eta}} \int_\eta^1 \EE{f'_j(1,\pi) - f'_j(0,\pi)) \cond U_j = v} \ dv.
      \end{split}
      \end{equation*}
      Then, in the limit where the nucleus of the ``star'' gets small, i.e., $\eta \rightarrow 0$, we see that
      \begin{equation*}
      \lim_{\eta \rightarrow 0} \eta \EE{Q_i^2} =  \EE{f'_i(1,\pi) - f'_i(0,\pi)}^2,
      \end{equation*}
      i.e., the variance inflation term diverges at rate $\eta^{-1}$. The reason this phenomenon occurs is that
      the treatment assignments for a small number units in the nucleus has a large effect on the outcomes
      of everyone in the system, and this leads to a considerable amount of variance.
      \end{exam}
    inherits: []
    depends_on: ["Theorem 4", "§1.3 notation"]
    readings: []
  - label: "§5 sensitivity analysis"
    kind: "result"
    source: "own"
    # lines: main.tex 909-918, main.tex 955-955, main.tex 962-969, main.tex 982-984, main.tex 1051-1067, main.tex 1069-1087, main.tex 1100-1101
    statement: |2
      To test this hypothesis, \citet{duflo2013truth} considered a sample of
      $n = 473$ audit-eligible plants in Gujarat, and randomly assigned half of these plants (i.e., $\pi = 0.5$) to a treatment designed to make
      auditors work more independently, while the control group remained with the status quo. The treatment had multiple components,
      including pre-specifying the auditor (instead of letting the plants hire their own auditors), and using a fixed fee
      rather than a fee negotiated between the plant and the auditor; see \citet{duflo2013truth} for details. The authors found
      a substantial effect of changing the audit mechanism. In particular, they found that plants in the treatment condition reduced
      combined water and air pollutant emissions by $\htau = 0.211$ standard deviations of the pollutant emission distribution
      for control plants, with an associated standard error estimate of 0.99 and a 95\% confidence interval $\tau \in (0.017, \, 0.405)$.

      The analysis used in \citet{duflo2013truth} did not consider interference effects, i.e., it assumed that enrolling a specific plant $i$
      To this end recall that, under the assumptions of Theorem \ref{theo:directCLT}, the H\'ajek estimator $\htau$ satisfies
      \begin{equation*}
      \label{eq:dir_recap}
      \begin{split}
      &\sqrt{n}\p{\htau - \btau_{\DIR}} \Rightarrow \nn\p{0, \, \sigma_0^2 + \pi (1 - \pi) V}, \ \ \ \ V = \Var{R_i} +2 \Cov{R_i, \, Q_i} + \EE{Q_i^2} \\
      &Q_i = Q(U_i) = \EE{\frac{\Gfcnc(U_i, U_j)(f'_j(1,\pi) - f'_j(0,\pi))}{\gsmlc(U_j)} \,\Big|\, U_i}.
      \end{split}
      \end{equation*}
      Now, let $V_0 = \Var{R_i}$ measure the asymptotic variance of the H\'ajek estimator for the average treatment effect that ignores
      Thus, if we use the original standard error estimate from \citet{duflo2013truth} for $V_0$,
      i.e., we set $(\sigma_0^2 + \pi ( 1 - \pi) V_0)/n = 0.099^2$,
      then bounding the asymptotic variance term in \eqref{eq:dir_recap} reduces to bounding $\EE{Q_i^2}$.
      i.e., under the assumption that interference effects is dominated by links between disjoint and unstructured communities.
      It thus remains to bound the terms in \eqref{eq:disjoint_bound}. We consider the following:
      \begin{enumerate}
      \item We assume that both the main effects and interference effects are negative (i.e., independent audits reduce
      pollution overall), and that indirect effects are weaker than the main effects,
      i.e., $f_i(1, \, \pi) - f_i(0, \, \pi) \leq   f'_i(0, \, \pi), \,  f'_i(1, \, \pi) \leq 0$,
      and in particular \smash{$\EE{f'_i(1,\pi) - f'_i(0,\pi))}^2 \leq \tau_{\DIR}^2$}.
      \item We assume that all terms in \eqref{eq:disjoint_bound} that depend on stochastic fluctuations
      of $a_k(u)$ and $\EE{f'_i(1,\pi) \cond U_i = u}$ can be controlled by considering these terms
      constant and then inflating the resulting bound by a factor 2.
      \end{enumerate}
      Pooling all this together, we get that
      \begin{equation}
      \label{eq:sensi_bound}
      \EE{Q_i^2} \leq 8 \, \tau^2_{\DIR}.
      \end{equation}
      We do not claim that all the steps leading to \eqref{eq:sensi_bound} are all undisputable, but simply that it's a
      \eqref{eq:sensi_bound} that can be discussed when interpreting results of an application.

      Our final goal is the to use this bound on $\EE{Q_i^2}$ to see how much we might need to inflate confidence intervals to account
      for interference. To do so, we proceed by inverting a level-$\alpha$ hypothesis test. Given \eqref{eq:CS_bound} and
      \eqref{eq:sensi_bound}, the following chi-squared test will only reject with probability at most $\alpha$ under the null-hypothesis
      $H_0: \tau_{\DIR} = \tau_0$:
      \begin{equation}
      \label{eq:hypt}
      1\p{\cb{\p{\htau - \tau_0}^2 \geq \frac{\Phi(1- \alpha/2)^2}{n} \p{\sigma_0^2 + \pi(1 - \pi)\p{V_0 + 2\sqrt{8V_0\tau_0^2} + 8\tau_0^2}}}}
      \end{equation}
      In our specific case, recall that $\pi = 1/2$ and $n = 473$, and we assumed that $(\sigma_0^2 + \pi ( 1 - \pi) V_0)/n = 0.099^2$.
      This leaves the relationship between $\sigma_0^2$ and $V_0$ unspecified; however, we can maximize the
      noise term in \eqref{eq:hypt} by setting $\sigma_0^2 = 0$ and $V_0 = 4 \times 473 \times 0.99^2$, which is what we do here,
      resulting in a fully specified hypothesis test,
      \begin{equation}
      \label{eq:hyp_quant}
      1\p{\cb{\p{\htau - \tau_0}^2 \geq \Phi(1- \alpha/2)^2 \p{0.0098 + 0.0129 \abs{\tau_0} + 0.0042\tau_0^2}}},
      \end{equation}
      which we can now invert.
      By applying this strategy, we obtain the following interference-robust 95\% confidence interval:
      $\tau_{\DIR} \in (0.015, \,  0.464)$. Recall that, in contrast, the unadjusted Gaussian confidence
    inherits: []
    depends_on: ["Eq. CS_bound", "Example 2", "Theorem 4"]
    readings:
      - choice: "Phi(1 - alpha/2) in the test"
        reading: "The standard normal quantile of order 1 - alpha/2"
        evidence: "The printed interval is a 95% interval"
  - label: "Proposition 5"
    kind: "result"
    source: "own"
    # lines: main.tex 1197-1202
    statement: |2
      \begin{prop}
      \label{prop:unbiased_rate}
      Let \smash{$\nu = \EE{\p{\pi f_1(1,\pi) + (1-\pi)f_1(0,\pi)} \gsmlc(U_1) }^2$}. If $\sqrt{n}\rhon \to \infty$, then
      under the conditions of Theorem \ref{theo:directCLT},
      \smash{$\Var{\htau^{\U}_{\IND}} \sim \nu n \rhon^2$} and \smash{$\Var{\htau^{\U}_{\TOT}} \sim \nu n \rhon^2$}.
      \end{prop}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5"]
    depends_on: ["Theorem 4", "§4.1", "§1.3 notation"]
    readings:
      - choice: "Where the square sits in nu"
        reading: "As printed with the macros expanded, (E[b_1 g(U_1)])^2; the last line of the proof has E[b_1^2 g(U_1)^2]"
        evidence: "The E macro closes its bracket before the exponent; the two differ unless b g is constant, and both lack the factor 1/(pi(1-pi)) (finding 1)"
  - label: "Eq. low_rank_graphon"
    kind: "assumption"
    source: "own"
    # lines: main.tex 1213-1217
    statement: |2
      \begin{equation}
      \label{eqn:low_rank_graphon}
      \Gfcnc(U_i, U_j) =  \sum_{k = 1}^r \lambda_k \psi_k(U_i) \psi_k(U_j)
      \end{equation}
      for some function $\psi_k$.
    inherits: []
    depends_on: ["Assumption 4"]
    readings: []
  - label: "Eq. berstein"
    kind: "definition"
    source: "own"
    # lines: main.tex 1318-1323
    statement: |2
      Given a random variable $X$ with mean $\mu=\mathbb{E}[X]$ and variance $\sigma^{2}=\mathbb{E}\left[X^{2}\right]-\mu^{2},$ we say that Bernstein's condition with parameter $b$
          holds if
          \begin{equation}
          \label{eqn:berstein}
          \left|\mathbb{E}\left[(X-\mu)^{k}\right]\right| \leq \frac{1}{2} k ! \sigma^{2} b^{k-2} \quad \text { for } k=2,3,4, \ldots.
          \end{equation}
    inherits: []
    depends_on: []
    readings: []
  - label: "Procedure 1"
    kind: "definition"
    source: "own"
    # lines: main.tex 1271-1278, main.tex 1291-1313
    statement: |2
      \begin{equation}
      \label{eq:PC_oracle}
      \begin{split}
      &\tilde{\tau}^{\PC}_{\IND} = \frac{1}{n} \sum_i Y_i
      \p{\frac{M_i}{\pi} -  \frac{N_i - M_i}{1-\pi} +  \sum_{k=1}^r \tilde{\beta}_k \psi_k(U_i)}\!, \text{ where  $\tilde{\beta}$ solves} \\
      &\sum_i \psi_l(U_i) \p{\frac{M_i}{\pi} -  \frac{N_i - M_i}{1-\pi} +  \sum_{k=1}^r \tilde{\beta}_l \psi_k(U_i)} = 0, \text{ for all } l = 1, \, 2, \, \dots, \, r.
       \end{split}
       \end{equation}
      \myalg{alg:pc_balance}{PC balancing estimator}{
      The following algorithm estimates the indirect treatment effect by modifying the weights in the unbiased estimator and balancing the estimated principal components of the graphon. The algorithm requires an input of rank $r$.

      \begin{enumerate}

      \item Let $E$ be the adjacency matrix with off-diagonal terms $E_{ij}$ and 0 on the diagonal.

      \item Eigen-decompose $E$: Extract the first $r$ eigenvectors. Let $\lambda_1, \lambda_2, \dots, \lambda_r$ be the first $r$ eigenvalues of $E$ s.t. $|\lambda_1| \geq  |\lambda_2| \geq \dots \geq |\lambda_r|$. Let $\psih_k$ be the eigenvector of $k$ corresponding to the eigenvalue $\lambda_k$.

      \item Compute the PC balancing estimator
      \begin{equation}
      \htau_{\IND}^{\PC} = \frac{1}{n} \sum_i Y_i \p{\frac{M_i}{\pi} -  \frac{N_i - M_i}{1-\pi} +  \sum_{k=1}^r \hat{\beta}_k {\hat{\psi}_k(U_i)}},
       \end{equation}
      where $ \hat{\beta}$ is determined by solving the following equations
      \begin{equation}
      \label{eq:beta_solve}
      \sum_i {\hat{\psi}_l(U_i)} \p{\frac{M_i}{\pi} -  \frac{N_i - M_i}{1-\pi} +  \sum_{k=1}^r \hat{\beta}_k {\hat{\psi}_k(U_i)}} = 0,
       \end{equation}
      for all $l = 1,2, \dots, r$.

      \end{enumerate}
      }
      \end{algbox}
    inherits: []
    depends_on: ["Eq. low_rank_graphon", "§4.1"]
    readings:
      - choice: "The index of beta-tilde in eq. PC_oracle"
        reading: "beta-tilde_k in the sum over k"
        evidence: "The equations are solved for l = 1..r with a sum over k; Procedure 1 writes beta_k"
  - label: "Theorem 6"
    kind: "result"
    source: "own"
    # lines: main.tex 1327-1350
    statement: |2
      \begin{theo}
          \label{theo:IND_CLT}
          Under the conditions of Theorem \ref{theo:directCLT}, assume furthermore that we have a sparse graph such that
          \begin{equation}
          \label{eqn:rate_of_rhon}
          \liminf  \frac{ \log\rhon}{\log n} > -\frac{1}{2} \ \ \text{ and } \ \ \limsup \frac{ \log\rhon}{\log n} < 0.
          \end{equation}
      Finally suppose that we have a rank-$r$ graphon of the form \eqref{eqn:low_rank_graphon} such that
      \begin{equation}
      \label{eqn:rankr_assumption}
      \abs{\lambda_1} \geq \abs{\lambda_2} \geq  \dots \geq \abs{\lambda_r} > 0, \ \EE{\psi_k(U_i)^2} = 1, \text{ and } \EE{\psi_k(U_i) \psi_l(U_j)} = 0 \text{ for } k\neq l,
      \end{equation}
      and that for $U_1, U_2 \overset{\text{i.i.d}}{\sim} \operatorname{Uniform}[0, \, 1]$,
          \begin{equation}
          \label{eqn:satisfy_bernstein}
          \psi_k(U_i) \text{ satisfies the Bernstein condition (\ref{eqn:berstein}) with parameter } b.
          \end{equation}
      Then the PC balancing estimator satisfies
          \begin{equation}
          \label{eq:IND_CLT}
          \frac{\tauc_{\IND} - \tau_{\IND}}{\sqrt{\rhon}\sigma_{\IND}}  \Rightarrow \mathcal{N}(0,1),   \quad  \frac{\tauc_{\IND} - \btau_{\IND}}{\sqrt{\rhon}\sigma_{\IND}}  \Rightarrow \mathcal{N}(0,1),
          \end{equation}
      where $\sigma_{\IND}^2 = \EE{\Gfcnc(U_1,U_2)\p{\alpha_1^2+ \alpha_1\alpha_2}} + \EE{\gsmlc(U_1) \eta_1^2}/(\pi(1-\pi))$, $\alpha_i  = f_i(1,\pi) - f_i(0,\pi)$, $b_i = \pi f_i(1,\pi) + (1-\pi)f_i(0,\pi)$ and $\eta_i = b_i - \sum_{k=1}^r \EE{b_i \psi_k(U_i)}\psi_k(U_i)$.
      \end{theo}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5"]
    depends_on: ["Theorem 4", "Procedure 1", "Eq. low_rank_graphon", "Eq. berstein", "§1.3 notation", "Eq. pop_estimand", "Eq. HH"]
    readings: []
  - label: "Corollary 7"
    kind: "result"
    source: "own"
    # lines: main.tex 1365-1371
    statement: |2
      \begin{coro}
      Under the conditions of Theorem \ref{theo:IND_CLT}, the PC balancing estimator is asymptotically normally distributed around the total effect
      \begin{equation}
      \frac{\tauc_{\TOT} - \tau_{\TOT}}{\sqrt{\rhon}\sigma_{\IND}}  \Rightarrow \mathcal{N}(0,1),   \quad  \frac{\tauc_{\TOT} - \btau_{\TOT}}{\sqrt{\rhon}\sigma_{\IND}}  \Rightarrow \mathcal{N}(0,1),
      \end{equation}
      where $\sigma_{\IND}$ is defined the same way as in Theorem \ref{theo:IND_CLT}.
      \end{coro}
    inherits: []
    depends_on: ["Theorem 6", "Eq. HT"]
    readings: []
  - label: "Appendix notation"
    kind: "definition"
    source: "own"
    # lines: appendix 74-81, appendix 85-87, appendix 106-107
    statement: |2
      For $i,j,k$ all different, let
      \begin{equation}
      \begin{split}
      &\Hfcnc(U_i, U_j) = \EE{ \Gfcnc(U_i, U_k)\Gfcnc(U_j, U_k) | U_i,U_j }  \\
      &\hsmlc(U_i) = \EE{ \Gfcnc(U_i, U_k)\Gfcnc(U_j, U_k) | U_i } = \EE{ \Gfcnc(U_i, U_j) \gsmlc(U_j) | U_i },\\
      &\hbsmc = \EE{\hsmlc(U_i)} = \EE{ \Gfcnc(U_i, U_j)\Gfcnc(U_j, U_k)}  = \EE{ \gsmlc(U_i)^2}.
      \end{split}
      \end{equation}
      Let $E$ be the adjacency (edge) matrix with entries $E_{ij}$ and 0 on diagonal. Let $\Es = \EE{E|U}$ is the probability matrix with entries $\Gfcn(U_i, U_j)$ and 0 on diagonal. Let $\Gm = \sum_{k = 1}^r \lambda_k \psi_k \psi_k^T$, where $\psi$ is a vector with $\psi_i = \psi(U_i)$ as defined in (\ref{eqn:low_rank_graphon}). Hence $\Gm$ has entries of the form $\Gm_{ij} = \Gfcnc(U_i, U_j)$. Note that we make the diagonal of $\Gm$ non-zero, but putting $\Gm_{ii} = \sum_{k = 1}^r \lambda_k \psi(U_i)^2$. Thus $\Gm$ is low rank with rank $r$.

      Recall that as in Procedure \ref{alg:pc_balance}, $\psih_{k}$ is the $k$-th (scaled) eigenvector of $E$. Specifically we scale it so that $\Norm{\smash{\psih_{k}}} = \sqrt{n}$. We scale it this way so that it's easier to compare $\smash{\psih_{ki}}$ with $\psi_k(U_i)$. Let $\smash{\psis_{k}}$ and $\smash{\psit_{k}}$ be the $k$-th (scaled) eigenvector of $\Es$ and $\Gm$ respectively, again with  $\Norm{\psis_{k}} = \sqrt{n}$ and $\Norm{\smash{\psit_{k}}} = \sqrt{n}$. Let $\lambdah_k$, $\lambdas_k$, $\lambdat_k$ be the $k$-th eigenvalue of $E$, $\Es$ and $\Gm$, i.e. $E \smash{\psih_k} = \lambdah_k \smash{\psih_k}$, $\Es \psis_k = \lambdas_k \psis_k$, and $\Gm \smash{\psit_k} = \lambdat_k \smash{\psit_k}$. Let $\Psi = \sqb{\psi_1, \dots, \psi_r}$ be the $n \times r$ matrix whose $k$-th column is $\psi_k$. Define $\Psit$, $\Psis$ and $\Psih$ in the same fashion.
      \end{table}
    inherits: []
    depends_on: ["§1.3 notation", "Procedure 1", "Eq. low_rank_graphon"]
    readings: []
  - label: "Lemma 8"
    kind: "result"
    source: "own"
    # lines: main.tex 1383-1394
    statement: |2
      \begin{lemm}
      \label{lemm:a_psi_close}
      Under Assumptions \ref{assu:undirected}, \ref{assu:random_graph} and \ref{assu:graphon}, suppose
      furthermore that \eqref{eqn:rate_of_rhon}, \eqref{eqn:rankr_assumption} and \eqref{eqn:satisfy_bernstein} hold.
      Let $\psi_k$ denote the vector of $\psi_k(U_i)$. There exists an $r \times r$ orthogonal matrix $\hat{R}$,
      such that if we write $\PsiRh = \Psih \hat{R}$, and let $\psiRh_k$ be the $k$-th column of $\PsiRh$, then,
      for any vector $a$ that is independent of $E$ given $U_i$'s, we have
      \begin{equation}
      \label{eq:hpsi_consistent}
      \abs{a^T \p{\psiRh_k - \psi_k}} \,\big/\, \Norm{a}_2 = \oo_p\p{1}.
      \end{equation}
      \end{lemm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 4"]
    depends_on: ["Procedure 1", "Eq. low_rank_graphon", "Eq. berstein", "Theorem 6"]
    readings: []
  - label: "Eq. ind_decomp"
    kind: "definition"
    source: "own"
    # lines: main.tex 1405-1417, main.tex 1451-1464, main.tex 1471-1477
    statement: |2
      We are now ready to study $\tauc_{\IND}$ itself. To this end, we start by decomposing the estimator into parts
      using the Taylor expansion as justified by \eqref{eq:deriv}:
      \begin{equation}
      \label{eq:ind_decomp}
      \begin{split}
      \tauc_{\IND} &= \frac{1}{n}\sum_i \p{\frac{M_i}{\pi} -\frac{N_i - M_i}{1 - \pi} + \sum_{k=1}^r \hbeta_k \psih_{k i}} Y_i \\
      &= \frac{1}{n}\sum_i \p{\frac{M_i}{\pi} -\frac{N_i - M_i}{1 - \pi} + \sum_{k=1}^r \hbeta_k \psih_{k i}} f_i(W_i, \pi)  \\
      &\ \ \ \ \ \ + \frac{1}{n}\sum_i \p{\frac{M_i}{\pi} -\frac{N_i - M_i}{1 - \pi}}  \p{\frac{M_i}{N_i} - \pi} f'_i(W_i, \pi) \\
      &\ \ \ \ \ \ + \frac{1}{n}\sum_i \p{\sum_{k=1}^r \hbeta_k \psih_{k i}}  \p{\frac{M_i}{N_i} - \pi} f'_i(W_i, \pi) \\
      &\ \ \ \ \ \ + \frac{1}{n}\sum_i \p{\frac{M_i}{\pi} -\frac{N_i - M_i}{1 - \pi} + \sum_{k=1}^r \hbeta_k \psih_{k i}}  \p{\frac{M_i}{N_i} - \pi}^2 f''_i(W_i, \pi_i^{\star}),
      \end{split}
      \end{equation}
      where $\pi_i^{\star}$ is some value between $\pi$ and $M_i/N_i$.
      To this end, we introduce some helpful notation. Let $b_i = \pi f_i(1, \, \pi) + (1 - \pi) f_i(0, \, \pi)$,
      and let $\mu_k$ be the projection of $b_i$ onto $\psi_k(U_i)$, i.e., $\mu_k = \EE{b_i \psi_k(U_i)}$ (recall that
      $\EE{\psi_k^2(U_i)} = 1$). Then, we can express $f_i(W_i , \pi)$ as
      \begin{equation}
      \label{eq:baseline_split}
      \begin{split}
      f_i(W_i, \pi)
       &= (W_i - \pi)\sqb{f_i(1 , \pi) - f_i(0 , \pi)} + \p{\pi f_i(1 , \pi) + (1-\pi)f_i(0, \pi)}\\
       &= (W_i - \pi)\sqb{f_i(1 , \pi) - f_i(0 , \pi)} + \sum_{k = 1}^r \mu_k \psi_k(U_i) + \eta_i,
       \end{split}
      \end{equation}
      where $\eta_i$ is the residual term implied by the above notation. The key property of this decomposition is that,
      because $\mu_k$ capture the projection of $b_i$ onto the $\psi_k(U_i)$, then $\EE{\eta_i \psi_k(U_i)} = 0$ for
      all $k = 1, \, \ldots, \, r$.
      \begin{equation}
      \label{eq:align_remainder}
      \begin{split}
      &\frac{1}{n}\sum_i \p{\frac{M_i}{\pi} -\frac{N_i - M_i}{1 - \pi} + \sum_{k=1}^r \hbeta_k \psih_{k i}}  \sum_{k = 1}^r \mu_k \psi_k(U_i) \\
      &\ \ \ \ \ \ =\frac{1}{n} \sum_{k = 1}^r \mu_k  \sum_i \p{\frac{M_i}{\pi} -\frac{N_i - M_i}{1 - \pi} + \sum_{k=1}^r \hbeta_k \psih_{k i}} \p{\psi_k(U_i) - \psiRh_{ki}},
      \end{split}
      \end{equation}
    inherits: []
    depends_on: ["Procedure 1", "Lemma 8", "Assumption 5"]
    readings: []
  - label: "Proposition 9"
    kind: "result"
    source: "own"
    # lines: main.tex 1422-1428
    statement: |2
      \begin{prop}
      \label{prop:term_2}
      Under the conditions of Theorem \ref{theo:IND_CLT},
      \begin{equation}
      \frac{1}{n}\sum_i \p{\frac{M_i}{\pi} -\frac{N_i - M_i}{1 - \pi}}  \p{\frac{M_i}{N_i} - \pi} f'_i(W_i, \pi) = \tau_{\IND} + \oo_p\p{B\rhon}.
      \end{equation}
      \end{prop}
    inherits: []
    depends_on: ["Theorem 6", "Eq. ind_decomp"]
    readings: []
  - label: "Proposition 10"
    kind: "result"
    source: "own"
    # lines: main.tex 1430-1436
    statement: |2
      \begin{prop}
      \label{prop:term_3}
      Under the conditions of Theorem \ref{theo:IND_CLT},
      \begin{equation}
      \frac{1}{n}\sum_i \p{\sum_{k=1}^r \hbeta_k \psih_{k i}}  \p{\frac{M_i}{N_i} - \pi} f'_i(W_i, \pi) = \oo_p\p{B\rhon}.
      \end{equation}
      \end{prop}
    inherits: []
    depends_on: ["Theorem 6", "Eq. ind_decomp"]
    readings: []
  - label: "Proposition 11"
    kind: "result"
    source: "own"
    # lines: main.tex 1438-1444
    statement: |2
      \begin{prop}
      \label{prop:term_4}
      Under the conditions of Theorem \ref{theo:IND_CLT},
      \begin{equation}
       \frac{1}{n}\sum_i \p{\frac{M_i}{\pi} -\frac{N_i - M_i}{1 - \pi} + \sum_{k=1}^r \hbeta_k \psih_{k i}}\p{\frac{M_i}{N_i} - \pi}^2 f''_i(W_i, \pi_i^{\star}) = \oo_p\p{\frac{B}{\sqrt{n \rhon}}}.
      \end{equation}
      \end{prop}
    inherits: []
    depends_on: ["Theorem 6", "Eq. ind_decomp"]
    readings: []
  - label: "Proposition 12"
    kind: "result"
    source: "own"
    # lines: main.tex 1481-1484
    statement: |2
      \begin{prop}
      \label{prop:term_5}
      Under the conditions of Theorem \ref{theo:IND_CLT}, \eqref{eq:align_remainder} is bounded as $\oo_p\p{B\rhon}$.
      \end{prop}
    inherits: []
    depends_on: ["Theorem 6", "Eq. ind_decomp"]
    readings: []
  - label: "Proposition 13"
    kind: "result"
    source: "own"
    # lines: main.tex 1493-1503
    statement: |2
      \begin{prop}
      \label{prop:summary}
      Under the conditions of Theorem \ref{theo:IND_CLT},
      \begin{equation}
      \label{eq:ind_summary}
      \begin{split}
      &\tauc_{\IND} - \tau_{\IND} = \frac{1}{n \pi (1 - \pi)} \sum_{(i,j), i \neq j} (W_i - \pi) E_{ij} \xi_j + o_p\p{\sqrt{\rho_n}} \\
      &\xi_j = (W_j - \pi) \p{f_i(1, \, \pi) - f_i(0, \, \pi)} + \eta_j.
      \end{split}
      \end{equation}
      \end{prop}
    inherits: []
    depends_on: ["Theorem 6", "Eq. ind_decomp"]
    readings:
      - choice: "The index of f in xi_j"
        reading: "f_j(1,pi) - f_j(0,pi)"
        evidence: "The appendix defines xi_i with f_i"
  - label: "Proposition 14"
    kind: "result"
    source: "own"
    # lines: main.tex 1510-1521
    statement: |2
      \begin{prop}
      \label{prop:CLT_leading}
      Under the conditions of Theorem \ref{theo:IND_CLT} and using notation from \eqref{eq:align_remainder},
      $\epsilon_n = \p{n \pi (1 - \pi)}^{-1} \sum_{i \neq j} (W_i - \pi) E_{ij} \xi_j$ has
      a Gaussian limiting distribution:
      \begin{equation}
      \begin{split}
      &\frac{\epsilon_n}{\sqrt{\rhon}} \Rightarrow \mathcal{N}(0,\sigma_{\IND}^2), \quad\quad \alpha_i  = f_i(1,\pi) - f_i(0,\pi), \\
      &\sigma_{\IND}^2 = \EE{\Gfcnc(U_1,U_2)\p{\alpha_1^2+ \alpha_1\alpha_2}} + \EE{\gsmlc(U_1) \eta_1^2}/(\pi(1-\pi)).
      \end{split}
      \end{equation}
      \end{prop}
    inherits: []
    depends_on: ["Theorem 6", "Eq. ind_decomp"]
    readings: []
  - label: "Lemma 15"
    kind: "result"
    source: "own"
    # lines: appendix 114-150
    statement: |2
      \begin{lemm}
          \label{lemma:boundMN}
          Consider a randomized trial under network interference satisfying Assumptions
      \ref{assu:undirected}, \ref{assu:random_graph} and \ref{assu:graphon}, with treatment assigned independently as $W_i \sim \text{Bernoulli}(\pi)$ for some $0 < \pi < 1$.

          \begin{enumerate}
              \item
              Suppose furthermore that if we define $g_1(u) = \int_0^1\min(1,\Gfcnc(u,t)) dt$, then the function $g_1$ is bounded away from 0, i.e.
          \begin{equation}
          \label{eqn:G_lower_boundk}
          g_1(u_1) \geq \clower \text{ for any } u_1.
          \end{equation}

       Then for any $k\in \mathbb{N}, k \geq 1$, there exist some constant $C_k$ depending on $k$, s.t.
          \begin{enumerate}
              \item     \[\EE{\p{\frac{1}{N_i}}^{k}  1_{\cb{N_i >0}} \Bigg  | U_i } \leq \frac{C_k}{(n \rhon \clower)^k},\]
              \item     \[\EE{\p{\frac{1}{N_i}}^{k} 1_{\cb{N_i >0}} } \leq \frac{C_k}{(n \rhon \clower)^k},\]
              \item     \[\EE{\p{\frac{M_i - \pi N_i}{N_i}}^{2k}} \leq \frac{C_k}{(n \rhon \clower)^k},\]
              \item   \[ \PP{N_i < \frac{\clower}{2}\rhon n} \leq e^{-Cn \rhon}.\]
              \item   \[ \PP{ \min_i \cb{N_i} < \frac{\clower}{2}\rhon n} \leq n e^{-Cn \rhon }.\]
          \end{enumerate}

          \item Assume the graphon has a finite $K^{\text{th}}$ moment, i.e.
          \begin{equation}
          \label{eqn:G_upper_boundk}
          \EE{\Gfcnc(U_1, U_2)^k} \leq \cupper^k, \text{ for } k = 1, 2, \dots K.
          \end{equation}
          Then
              \begin{enumerate}
              \item     \[\EE{N_i ^ k} \leq C_k(n \rhon \cupper)^k,\]
              \item     \[\EE{\p{M_i - \pi N_i}^{2k}} \leq C_k(n \rhon \cupper)^k,\]
          \end{enumerate}
          for $k = 1, \dots, K$, where $C_k$ is some constant depending on $k$.
      \end{enumerate}
      \end{lemm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 4"]
    depends_on: ["§1.3 notation"]
    readings: []
  - label: "Lemma 16"
    kind: "result"
    source: "own"
    # lines: appendix 162-178
    statement: |2
      \begin{lemm}
          \label{lemma:Eij_expectaions}

          Under the conditions of Lemma \ref{lemma:boundMN} (2), then
          for $i, j, k$ distinct, let
          \[X_n = \Gfcn(U_i,U_j)^{a_1} \Gfcn(U_j,U_k)^{a_2} \gsml(U_i)^{a_3}\gsml(U_j)^{a_4} \gbsm^{a_5},\]
          \[Y_n = \Hfcn(U_i,U_j)^{b_1} \Hfcn(U_j,U_k)^{b_2} \hsml(U_i)^{b_3}\hsml(U_j)^{b_4} \hbsm^{b_5}, \]
          \[Z_n = E_{ij}^{c_1} E_{jk}^{c_2},\]
          \[X = \Gfcnc(U_i,U_j)^{a_1} \Gfcnc(U_j,U_k)^{a_2} \gsmlc(U_i)^{a_3}\gsmlc(U_j)^{a_4} \gbsmc^{a_5},\]
          \[Y = \Hfcnc(U_i,U_j)^{b_1} \Hfcnc(U_j,U_k)^{b_2} \hsmlc(U_i)^{b_3}\hsmlc(U_j)^{b_4} \hbsmc^{b_5}, \]
          \[Z =\Gfcnc(U_i,U_j)^{c_1} \Gfcnc(U_j,U_k)^{c_2}.\]

          If $k  = \sum a_i + 2 \sum b_i$, then $X_n Y_n/\rhon^k \to X Y$.

          If $c_1 \leq 1, c_2 \leq 1, k  = \sum a_i + 2 \sum b_i + \sum c_i \leq K$, then
          \[\EE{X_n Y_n Z_n} \leq C \rhon^k \cupper^k, \text{ and } \EE{X_n Y_n Z_n}/\rhon^k \to \EE{X Y Z}. \]
      \end{lemm}
    inherits: []
    depends_on: ["Lemma 15", "Appendix notation"]
    readings: []
  - label: "Lemma 17"
    kind: "result"
    source: "own"
    # lines: appendix 183-186
    statement: |2
      \begin{lemm}
      \label{lemma:gamma_small}
      Under the conditions of Lemma \ref{lemma:boundMN}, assume furthermore that \eqref{eqn:G_upper_bound} holds, then the number of common neighbors $\gamma_{i,j} = \sum_{k \neq i,j} E_{ik} E_{ij}$ satisfy $\sum_{i,j} \gamma_{i,j} = \oo_p\p{n^3 \rhon^2}$.
      \end{lemm}
    inherits: []
    depends_on: ["Lemma 15"]
    readings:
      - choice: "The product in gamma_{ij}"
        reading: "sum_k E_ik E_jk"
        evidence: "Eq. delta in Lemma 2 defines it that way"
  - label: "Lemma 18"
    kind: "result"
    source: "own"
    # lines: appendix 202-214
    statement: |2
      \begin{lemm}
          \label{lemma:cov_ineq}
          For random variables $X \geq 0$, $Z_1 \geq Y_1 \geq 0$ and $Z_2 \geq Y_2 \geq 0$, if $Y_1 \independent (Y_2, Z_2)$, $Y_2 \independent (Y_1, Z_1)$, and $Z_i <  X$ only when $Z_i = 0$ for $i \in \{0,1\}$, then
          \begin{align*}
          \Cov{\frac{Y_1}{X+Z_1} , \frac{Y_2}{X+Z_2}} &\leq \EE{\frac{Y_1}{Z_1}}\EE{\frac{Y_2 X}{Z_2^2}} + \EE{\frac{Y_2}{Z_2}}\EE{\frac{Y_1 X}{Z_1^2}}\\
          &\quad \quad + \frac{1}{\EE{Z_1}\EE{Z_2}}\sqrt{\EE{\p{Y_1\frac{Z_1 - \EE{Z_1}}{Z_1}}^2}\EE{\p{Y_2\frac{Z_2 - \EE{Z_2}}{Z_2}}^2}},
          \end{align*}
          with the convention that $0/0 = 0$. In particular if $(X_1, Y_1, X) \stackrel{\text{d}}{=} (X_2, Y_2, X)$, then
          \[\Cov{\frac{Y_1}{X+Z_1} , \frac{Y_2}{X+Z_2}} \leq
          2\EE{\frac{Y_1}{Z_1}}\EE{\frac{Y_2 X}{Z_2^2}} + \frac{1}{\EE{Z_1}^2}\EE{\p{Y_1\frac{Z_1 - \EE{Z_1}}{Z_1}}^2}.\]

      \end{lemm}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma 19"
    kind: "result"
    source: "own"
    # lines: appendix 243-246
    statement: |2
      \begin{lemm}
      \label{lemm:finite_8_moment}
      Under Assumptions \ref{assu:undirected}, \ref{assu:random_graph} and \ref{assu:graphon}, assume (\ref{eqn:G_lower_bound}), (\ref{eqn:rankr_assumption}) and (\ref{eqn:satisfy_bernstein}). Then $G(U_i, U_j)$ has a finite $4^{\text{th}}$ moment, and Lemma \ref{lemma:boundMN} holds for $K = 4$.
      \end{lemm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 4"]
    depends_on: ["Lemma 15", "Eq. low_rank_graphon", "Eq. berstein", "Theorem 4"]
    readings: []
  - label: "Lemma 20"
    kind: "result"
    source: "own"
    # lines: appendix 251-301
    statement: |2
      \begin{lemm}
      \label{lemma:summation_decompose}
      For indexes in $\cb{1, \dots, n}$, for random variables $X$ indexed by $(i,j)$,
      \begin{enumerate}
      \item
      \begin{align*}
      \p{\sum_{(i,j), i \neq j} X_{ij}}^2 &= \sum_{\substack{(i,j)\\    i \neq j}} X_{ij}(X_{ij} + X_{ji})
      + \sum_{\substack{(i,j,k) \\\text{all distinct}}} X_{ij}(X_{ik} + X_{jk} + X_{ki} + X_{kj} )\\
      & \quad \quad + \sum_{\substack{(i,j,k,l) \\\text{all distinct}}} X_{ij}X_{kl}
      \end{align*}

      \item
      \begin{align*}
      \Var{\sum_{(i,j), i \neq j} X_{ij}} &= \sum_{\substack{(i,j)\\    i \neq j}} \Cov{X_{ij}, X_{ij} + X_{ji}}
      + \sum_{\substack{(i,j,k) \\\text{all distinct}}} \Cov{X_{ij},X_{ik} + X_{jk} + X_{ki} + X_{kj}}\\
      & \quad \quad + \sum_{\substack{(i,j,k,l) \\\text{all distinct}}} \Cov{X_{ij}, X_{kl}}
      \end{align*}

      \item
      If $\Var{X_{ij}} \leq a$ for any $i,j$, then
      \begin{align*}
      \Var{\sum_{(i,j), i \neq j} X_{ij}} \leq  4n^3 a + \sum_{\substack{(i,j,k,l) \\\text{all distinct}}} \Cov{X_{ij}, X_{kl}}
      \end{align*}

      \end{enumerate}
      \end{lemm}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma 21"
    kind: "result"
    source: "own"
    # lines: appendix 308-311
    statement: |2
      \begin{lemm}
          \label{lemma:cross_vanish}
          Let $X_i$ be i.i.d. random variables in $\mathbb{R}^{d_1}$.  Let $Y_{ij} \in \mathbb{R}^{d_2}$ be some other i.i.d random variables satisfying $Y_{ij} = Y_{ji}$. Assume $Y$'s are independent of $X$'s. Consider a function $\phi$. If $\phi$ satisfies $\EE{\phi(X_i, X_j, Y_{ij})|X_i} = 0$ and $\EE{\phi(X_i, X_j, Y_{ij})|X_j} = 0$, then $\sum_{(i,j), i \neq j}\phi(X_i, X_j, Y_{ij})$ has zero mean. Furthermore, $\Var{\sum_{(i,j), i \neq j}\phi(X_i, X_j, Y_{ij})} = \sum_{(i,j), i \neq j} \Big( \EE{ \phi(X_i, X_j, Y_{ij})^2} + \EE{\phi(X_i, X_j, Y_{ij}) \phi(X_j, X_i, Y_{ij})}\Big)$. Hence an upper bound of the variance is $\Var{\sum_{(i,j), i \neq j}\phi(X_i, X_j, Y_{ij})} \leq  2\sum_{(i,j), i \neq j} \EE{ \phi(X_i, X_j, Y_{ij})^2} $.
      \end{lemm}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma 22"
    kind: "result"
    source: "cited: wainwright2019high, Proposition 2.10"
    # lines: appendix 343-353
    statement: |2
          \begin{lemm}[Bernstein-type bound]
          \label{lemma:berstein_bound}
          For any random variable satisfying the Bernstein condition (\ref{eqn:berstein}) we have
          \[
          \EE{e^{\lambda(X-\mu)}} \leq e^{\frac{\lambda^{2} \sigma^{2} / 2}{1-b|\lambda |}} \quad \text { for all }|\lambda|<\frac{1}{b},
          \]
          and, moreover, the concentration inequality
          \[
          \PP{|X-\mu| \geq t} \leq 2 e^{-\frac{t^{2}}{2\left(\sigma^{2}+b t\right)}} \quad \text { for all } t \geq 0.
          \]
      \end{lemm}
    inherits: []
    depends_on: ["Eq. berstein"]
    readings: []
  - label: "Lemma 23"
    kind: "result"
    source: "own"
    # lines: appendix 359-371
    statement: |2
      \begin{lemm}
          \label{lemm:G_Gn_bound}
          Under Assumption \ref{assu:graphon}, assume (\ref{eqn:rate_of_rhon}), (\ref{eqn:rankr_assumption}) and (\ref{eqn:satisfy_bernstein}).
      \begin{enumerate}
      \item $\EE{\Gfcnc(U_1, U_2)^{2m}} \leq C_m$, where $C_m$ is a constant depending on $m$.
      \item For a sequence $a_n \to \infty$, for $n$ large,
      \[\PP{\Gfcnc(U_1, U_2) \geq a_n} \leq C e^{ - C\sqrt{a_n}}. \]
      \item For $n$ large,
          \[\EE{\abs{\Gfcnc(U_1, U_2)    - \frac{\Gfcn(U_1, U_2)}{\rhon}}^m} \leq C_m e^{- C n^{\kappa_1}},  \]
          where $C_m$ is a constant depending on $m$.
      \end{enumerate}

      \end{lemm}
    inherits: []
    depends_on: ["Assumption 4", "Theorem 6", "Eq. low_rank_graphon", "Eq. berstein"]
    readings: []
  - label: "Lemma 24"
    kind: "result"
    source: "own"
    # lines: appendix 402-406
    statement: |2
      \begin{lemm}
      \label{lemm:M_pi_N_ai}
      For any vector $a$ that are independent of the treatment assignment $W$,
      \[\sum_i (M_i - \pi N_i) a_i =  \oo_p \p{\Norm{E a}}.\]
      \end{lemm}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma 25"
    kind: "result"
    source: "own"
    # lines: appendix 826-826, appendix 828-839
    statement: |2
      Without further specification, all the lemmas in this section will be under assumptions \ref{assu:undirected}, \ref{assu:random_graph} and \ref{assu:graphon}, and assuming (\ref{eqn:rate_of_rhon}), (\ref{eqn:rankr_assumption}) and (\ref{eqn:satisfy_bernstein}).
      \begin{lemm}
      \label{lemm:E_op_norm}
      \begin{enumerate}
      \item
      \[\Norm{\Es - \rhon G}_{op} = \oo_p\p{\sqrt{n} \rhon}\]
      \item
      \[\Norm{E - \Es}_{op} = \oo_p\p{ \p{\log n}^2 \sqrt{n \rhon} }\]
      \item
      \[\Norm{E - \rhon G}_{op} = \oo_p\p{ \p{\log n}^2 \sqrt{n \rhon} }.\]
      \end{enumerate}

      \end{lemm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 4"]
    depends_on: ["Theorem 6", "Appendix notation", "Eq. low_rank_graphon", "Eq. berstein"]
    readings: []
  - label: "Lemma 26"
    kind: "result"
    source: "own"
    # lines: appendix 826-826, appendix 862-868
    statement: |2
      Without further specification, all the lemmas in this section will be under assumptions \ref{assu:undirected}, \ref{assu:random_graph} and \ref{assu:graphon}, and assuming (\ref{eqn:rate_of_rhon}), (\ref{eqn:rankr_assumption}) and (\ref{eqn:satisfy_bernstein}).
      \begin{lemm}
      \label{lemm:tilde_close}
      \begin{enumerate}
      \item $\abs{ \lambdat_k - n \lambda_k} = \oo_p\p{\sqrt{n}}$.
      \item There exists an $r \times r$ orthogonal matrix $\tilde{R}$, such that $\Norm{\Psit \tilde{R} - \Psi}_F =  \oo_p\p{1}$. If we write $\PsiRt = \Psit \tilde{R}$, and let $\psiRt_k$ be the $k$-th column of $\PsiRt$, then $\Norm{\psiRt_k - \psi_k} = \oo_p\p{1}$.
      \end{enumerate}
      \end{lemm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 4"]
    depends_on: ["Theorem 6", "Appendix notation", "Eq. low_rank_graphon", "Eq. berstein"]
    readings: []
  - label: "Lemma 27"
    kind: "result"
    source: "own"
    # lines: appendix 826-826, appendix 935-948
    statement: |2
      Without further specification, all the lemmas in this section will be under assumptions \ref{assu:undirected}, \ref{assu:random_graph} and \ref{assu:graphon}, and assuming (\ref{eqn:rate_of_rhon}), (\ref{eqn:rankr_assumption}) and (\ref{eqn:satisfy_bernstein}).
      \begin{lemm}
      \label{lemm:eigen_value}
      For $k, l \in \cb{1, \dots, r}$, if $\lambda_k \neq \lambda_l$, then
      \begin{enumerate}
      \item
      $\abs{\lambdah_k - n \rhon \lambda_k} = \oo_p\p{\sqrt{n \rhon } \p{\log n}^2}$,
      $\abs{\lambdas_k - n \rhon \lambda_k} = \oo_p\p{\sqrt{n} \rhon}$,
      $\abs{\lambdat_k - n \lambda_k} = \oo_p\p{\sqrt{n}}$,
      \item
      $\abs{\lambdah_k - \lambdah_l} = \Omega_p\p{n \rhon}$,
      $\abs{\lambdas_k - \lambdas_l} = \Omega_p\p{n \rhon}$,
      $\abs{\lambdat_k - \lambdat_l} = \Omega_p\p{n}$.
      \end{enumerate}
      \end{lemm}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 4"]
    depends_on: ["Theorem 6", "Appendix notation", "Eq. low_rank_graphon", "Eq. berstein"]
    readings: []
  - label: "Lemma 28"
    kind: "result"
    source: "own"
    # lines: appendix 1051-1055
    statement: |2
      \begin{lemm}
      \label{lemm:E_psi_close}
      Under assumptions \ref{assu:undirected}, \ref{assu:random_graph} and \ref{assu:graphon}, assume (\ref{eqn:rate_of_rhon}), (\ref{eqn:rankr_assumption}) and (\ref{eqn:satisfy_bernstein}). If we define $\psiRh$ as in Lemma \ref{lemm:a_psi_close}, then
      \[ \Norm{E \p{\psiRh_k - \psi_k}} = \oo_p \p{n \rhon}.  \]
      \end{lemm}
    inherits: []
    depends_on: ["Lemma 8", "Theorem 6", "Appendix notation"]
    readings: []
  - label: "Lemma 29"
    kind: "result"
    source: "own"
    # lines: appendix 1070-1074
    statement: |2
      \begin{lemm}
      \label{lemm:beta_hat_k}
      Under assumptions \ref{assu:undirected}, \ref{assu:random_graph} and \ref{assu:graphon}, assume (\ref{eqn:rate_of_rhon}), (\ref{eqn:rankr_assumption}) and (\ref{eqn:satisfy_bernstein}). Define $\hat{R}$ and $\psiRh$ as in Lemma \ref{lemm:a_psi_close}. Let $\hbetaR = \hat{R}^T \hbeta$, then
      \[\sum_{k=1}^r  \hbeta_k \psih_{k i} = \sum_{k=1}^r  \hbetaR_k \psiRh_{k i}, \quad   \hbetaR_k =\oo_p\p{\sqrt{n} \rhon}\text{ and } \hbeta_k =\oo_p\p{\sqrt{n} \rhon} .\]
      \end{lemm}
    inherits: []
    depends_on: ["Lemma 8", "Procedure 1", "Theorem 6"]
    readings: []
  - label: "Lemma 30"
    kind: "result"
    source: "own"
    # lines: appendix 1404-1406, appendix 1408-1414
    statement: |2
      Define $\Delta_{ij} = (\rhon \Gfcnc(U_i, U_j) - 1) \mathbf{1}\cb{\rhon \Gfcnc(U_i, U_j) >1 }$. Define $F_{ij} = E_{ij} + \Delta_{ij}$. Then $\EE{F_{ij}|U_i, U_j} = \rhon \Gfcnc(U_i, U_j)$. Define
      \[   \vep_n = \frac{1}{n \pi (1-\pi)} \sum_{\substack{(i,j)\\    i \neq j}} (W_i - \pi) F_{ij} \xi_j. \]

      \begin{lemm}
      \label{lemma:bound_F_E}
      For $i,j,k$ distinct, $c_1, c_2 \leq 2$, under the conditions of Theorem \ref{theo:IND_CLT},
      \[\EE{\p{F_{ij}^{c_1} F_{jk}^{c_2} - E_{ij}^{c_1 \wedge 1} E_{jk}^{c_2 \wedge 1}}^2} \leq Ce^{-Cn^{\kappa_1/2
      }},\]
      for some constant $C$.
      \end{lemm}
    inherits: []
    depends_on: ["Theorem 6", "Assumption 4"]
    readings: []
  - label: "Theorem 31"
    kind: "result"
    source: "cited: ross2011fundamentals, Theorem 3.6 and its proof"
    # lines: appendix 1466-1475
    statement: |2
      \begin{theo}[Central limit theorem for sums of random variables with local dependence]
      \label{theo:stein}
      We say that a collection of random variables $\left(X_{1}, \ldots, X_{m}\right)$ has dependency neighborhoods $N_{a} \subseteq\{1, \ldots, m\}, a=1, \ldots, m,$ if $a \in N_{a}$ and $X_{a}$ is independent of $\left\{X_{b}\right\}_{b \notin N_{a}}$. Let $X_{1}, \ldots, X_{m}$ be random variables such that $\EE{X_{a}}=0, \sigma^{2}=\Var{\sum_{a} X_{a}},$ and define $Y=\sum_{i} X_{i} / \sigma .$ Let the collection
      $\left(X_{1}, \ldots, X_{m}\right)$ have dependency neighborhoods $N_{a}, a=1, \ldots, m$. Then for $Z$ a standard normal random variable, the Wasserstein distance between $Y$ and $Z$ is bounded above by
      \begin{equation}
      \label{eqn:stein}
      d_{\mathrm{W}}(Y, Z) \leq\frac{1}{\sigma^{3}} \sum_{a=1}^{m} \mathbb{E}\left|X_{a}\left(\sum_{b \in N_{a}} X_{b}\right)^{2}\right|
      + \frac{\sqrt{2}}{\sqrt{\pi} \sigma^{2}} \sqrt{\Var{\sum_{a=1}^{m} X_{a}   \sum_{b \in N_{a}} X_{b}}}.
      \end{equation}
      \end{theo}
    inherits: []
    depends_on: []
    readings: []
  - label: "Proposition 32"
    kind: "result"
    source: "own"
    # lines: appendix 1607-1613, appendix 1618-1621
    statement: |2
      \begin{align*}
      &\hat{\nu}_0 = \sum_{i=1}^n {(Y_i - \hmu_0)^2 (1-W_i)}/{\p{\sum_{i = 1}^n(1-W_i)}}, \\
      &\hat{\nu}_1 = \sum_{i=1}^n {(Y_i -  \hmu_1)^2 W_i}/{\p{\sum_{i = 1}^n{W_i}}}
      \end{align*}
      where $\hmu_1 = \sum_{i=1}^n Y_i W_i/{(\sum_{i = 1}^n{W_i})}$ is the sample mean of the treated group and $\hmu_0 = \sum_{i=1}^n Y_i (1-W_i)/{(\sum_{i = 1}^n(1 - W_i))}$ is the sample mean of the control group. Then
      $$\hat{\nu} = \hat{\nu}_1/\pi + \hat{\nu}_0/(1- \pi) $$
      is a natural plug-in variance estimator for the H\'ajek estimator in the no-interference setting.
      \begin{prop}
      Under Assumptions
      \ref{assu:undirected}, \ref{assu:anon} and \ref{assu:smooth}, if $\min_i N_i \to \infty$, then $\hat{\nu}$ converges to $\pi(1 - \pi) V_0 + \sigma_0^2$ in probability.
      \end{prop}
    inherits: ["Assumption 1", "Assumption 3", "Assumption 5"]
    depends_on: ["Eq. hajek", "Eq. CS_bound"]
    readings: []
symbols:
  - name: "E{X}^2"
    meaning: "(E[X])^2: the E macro brackets its argument before the exponent"
  - name: "bar tau, tau, hat tau"
    meaning: "bar tau is the finite-sample estimand, tau without a bar its population limit, hat tau an estimator"
  - name: "G, G_n"
    meaning: "G is the limit graphon (also written as the n x n matrix of G(U_i,U_j) in the appendix); G_n = min{1, rho_n G}"
  - name: "g, g_n, g_1"
    meaning: "g(u) = E[G(u,U)]; g_n the same for G_n; g_1(u) = integral of min{1, G(u,t)} dt (Theorem 4)"
  - name: "gamma_{ij}"
    meaning: "number of common neighbours, sum over k of E_ik E_jk (eq. delta)"
  - name: "b_i, eta_i, alpha_i"
    meaning: "b_i = pi f_i(1,pi) + (1-pi) f_i(0,pi); eta_i its residual off the psi_k; alpha_i = f_i(1,pi) - f_i(0,pi). In Proposition 3, alpha_i is instead an arbitrary function"
  - name: "gamma-hat, H"
    meaning: "H in the introduction of Section 3 is the second-neighbour matrix of Savje et al.; H in the appendix is E[G G | U_i, U_j]"
```

## Setting as formalized

- **Graph and outcomes.** A finite simple undirected graph (`Graph U`, Assumption 1). Outcomes
  satisfy Assumption 3 (anonymous interference): `Yᵢ = fᵢ(Wᵢ, Mᵢ/Nᵢ)` with `0/0 = 0`
  (`anonOutcome`). The paper's `fᵢ` are random draws; here they are fixed.
- **Design.** Bernoulli(`π`), `0 < π < 1` (`bernC`). This is the only randomness in the
  design-based results. The paper's graph is `G(n, G, ρₙ)` from a graphon (Assumptions 2 and 4);
  here it is a fixed sequence, and the degree conditions the graphon model supplies with high
  probability are hypotheses.
- **Smoothness.** Assumption 5 asks for bounded derivatives up to order 3. The CLT and Lemma 2 use
  Park & Wager's class `ℱ`: values and two derivatives bounded by `C` on `[0, 1]`
  (`ClassF`, `Statistics/DesignBased/AnonymousInterference/Regularity.lean`). The third
  derivative is never needed.
- **Targets.** `τ̄_DIR` is the average direct effect `(1/n)∑ᵢ E[fᵢ(1, Mᵢ/Nᵢ) − fᵢ(0, Mᵢ/Nᵢ)]`
  (eq. `HH`; `ade` from M22 with `lw_ade_eq_adePW`). `τ̄_IND` and `τ̄_TOT` are M22's AIE and the
  derivative `d/dπ E_π[Ȳ]`.
- **Step graphons.** Example 2 is formalized on a step graphon: finitely many cells with masses
  `p_c` and a community label per cell (`exGraphon`, `exQ`).

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Assumption 3 | anonymous interference respects the graph | As stated | `lw_respectsGraph`, `lw_ade_anon` |
| Eq. `HT_unb` | HT is unbiased for `τ̄_DIR` | As stated | `lw_ht_dir_unbiased` |
| Prop 1 (`estimands`) | `τ̄_DIR`, `τ̄_IND` close to their `π`-expansions; graphon limits | Partial: finite-`n` bounds `O(B/minᵢNᵢ)` and `O(B/√minᵢNᵢ)`; limits not formalized | `abs_ade_sub_le`, `abs_ade_sub_le_of_minDeg`, `abs_aie_sub_le` |
| Lemma 2 (`direct`), HT | `τ̂ᴴᵀ − τ̄ = (1/n)∑(Rᵢ + Qᵢ)(Wᵢ − π) + O_p(δ)` | As stated for HT, sharper (an `L²` bound); the exact seven-term decomposition | `E_htEst_remainder_sq_le`, `Pr_htEst_remainder_ge_le`, `htEst_sub_ade_decomp`, `lw_index_swap_of_nonempty` |
| Lemma 2, Hájek line | Hájek linearization | Not formalized; presentational centering slip (nit, finding 4) | — |
| Prop 3 (`function_mi_ni`) | `(1/n)∑(Wᵢ − π)αᵢ(Mᵢ/Nᵢ) = O_p(B/√(n minᵢNᵢ))` | As stated | `E_sq_sum_dev_mul_frac_le`, `avg_dev_mul_frac_bounds` |
| Thm 4 (`directCLT`), HT | `√n(τ̂ᴴᵀ − τ̄_DIR) ⇒ N(0, π(1 − π)E[(R + Q)²])` | Conditional: given the graph, with the variance limit as a hypothesis | `htEst_clt_of_tendsto_var`, `fracTreated_eq_share`, `lw_psi_eq`; witness `witness_htEst_clt` |
| Thm 4, Hájek | `√n(τ̂ᴴᴬᴶ − τ̄_DIR) ⇒ N(0, Var(R + Q) + (EQ)²)` | Not formalized; the appendix's last display has `E[Q²]` for `(EQ)²` (finding 6) | — |
| Thm 4, variance comparison | the two Hájek variance forms; Hájek ≤ HT iff `(EQ)² ≤ (E[R + Q])²` | As stated | `lw_hajek_var_eq`, `lw_hajek_le_ht_iff` |
| Eq. `CLT_DIR_POP` | CLT around the population target | Not formalized (random graphons) | — |
| §4.1 | `τ̂ᵁ_TOT = τ̂ᴴᵀ + τ̂ᵁ_IND`; both unbiased; `τ̂ᵁ_TOT = V̂′(π)` | As stated | `lw_uTot_eq_ht_add_uInd`, `lw_uInd_unbiased`, `lw_uTot_unbiased`, `lw_unbiased_anon`, `lw_hasDerivAt_vHat` |
| Prop 5 (`unbiased_rate`) | `Var(τ̂ᵁ_IND)/(nρₙ²) → ν` | **Wrong constant** (finding 1); corrected leading term and two counterexamples | `lw_sum_mul_nbrDev`, `lw_var_linear_term`, `lw_uInd_decomp`, `lw_unbiased_rate_counterexample`, `lw_unbiased_rate_complete_tendsto`, `lw_unbiased_rate_ne` |
| Thm 6 (`IND_CLT`), Cor 7 | PC-balancing CLT | Not formalized | — |
| Lemma 8, Props 9–14 | steps of Theorem 6 | Not formalized; Prop 13 typo (finding 7); Prop 14's `σ²_IND` checked exactly in Python | — |
| Eq. `CS_bound` | `V ≤ V₀ + 2√(V₀EQ²) + EQ²` | As stated | `lw_cs_bound` |
| Example 1 | additive interference: `Q = 0` | As stated | `lwQ_eq_zero_of_additive` |
| Example 2 | eq. `disjoint_bound` | **Needs sign-definite `φ`** (finding 2); counterexample and repaired bound (`φ ≥ 0`) | `exQ_sq_bound_fails_of_neg_phi`, `half_E_exQ_sq_le`; witness `witness_half_E_exQ_sq_le` |
| Example 3 | star graphon: `ηE[Q²] → (Eφ)²` | Correct (by hand and Python); not formalized | — |
| §5 sensitivity analysis | the constants and the interval `(0.015, 0.464)` | Correct up to a typo (finding 5); Python | — |
| Procedure 1 | PC balancing | Not formalized; eq. `PC_oracle` typo (finding 7) | — |
| Lemmas 15–23, 25–30 | random-graph and random-matrix lemmas | Not formalized; Lemma 17 typo (finding 7) | — |
| Lemma 24 (`M_pi_N_ai`) | `∑(Mᵢ − πNᵢ)aᵢ = O_p(‖Ea‖)` | As stated, exactly: `E[(·)²] = π(1 − π)‖Ea‖²` | `E_sq_sum_nbrDev_mul_eq` |
| Thm 31 | Ross's local-dependence CLT | Cited; not formalized | — |
| Prop 32 | the plug-in variance estimator targets `π(1 − π)V₀ + σ₀²` | Partial: the identity in the proof | `lw_var_identity` |

## Findings

1. **Proposition 5's constant is wrong (moderate).** The proof writes
   `τ̂ᵁ_IND ≈ (1/(nπ(1 − π)))∑ᵢ bᵢ(Mᵢ − πNᵢ)` with `bᵢ = πfᵢ(1, π) + (1 − π)fᵢ(0, π)` and then
   treats the weight on `Wᵢ − π` as `bᵢNᵢ`. Swapping the double sum gives
   `∑ᵢ bᵢ(Mᵢ − πNᵢ) = ∑ᵢ Aᵢ(Wᵢ − π)` with `Aᵢ = ∑_{j ∈ Nᵢ} bⱼ`, a sum of the neighbors' `b`
   (`lw_sum_mul_nbrDev`). The displayed `ν` also drops a factor `1/(π(1 − π))`. The exact
   variance of the leading term is `∑ᵢ Aᵢ²/(n²π(1 − π))` (`lw_var_linear_term`). On the path
   `0 – 1 – 2` with `Yᵢ ≡ bᵢ`, `b = (0, 1, 0)`, `π = 1/2`, the true variance is `8/9`, the
   proof's weight gives `16/9` and the display `4/9` (`lw_unbiased_rate_counterexample`). On
   `Kₙ` (graphon `G ≡ 1`, `ρₙ = 1`) with `Yᵢ ≡ c`, `Var(τ̂ᵁ_IND) = c²(n − 1)²/(nπ(1 − π))`, so
   `Var/(nρₙ²) → c²/(π(1 − π))`, while the paper's `ν` is `c²` under either reading of its
   display (`lw_unbiased_rate_complete_tendsto`, `lw_unbiased_rate_ne`). The 3-unit path is a finite-`n` illustration that the proof's weight and
   the display differ from the exact variance; the `Kₙ` limit is the actual counterexample to the
   asymptotic proposition. The paper also claims `Var(τ̂ᵁ_TOT) ~ ν nρₙ²`; the `Kₙ` counterexample
   carries over, since `τ̂ᵁ_TOT = τ̂ᵁ_IND +` the HT term and the HT variance is `O(1/n)`. The corrected constant,
   derived by hand, is `ν* = E[(E[b(U′)G(U, U′) | U])²]/(π(1 − π))`. The rate `nρₙ²` and the
   paper's qualitative point (`τ̂ᵁ_IND` is far noisier than the PC-balancing estimator) survive.
   The paper's weight is right when `b` is constant on each neighborhood
   (`lw_nbrSum_of_const`), as in its stochastic-block-model discussion. The proof of the
   bilinear and remainder terms is not formalized.
2. **Example 2 needs sign-definite `φ` (minor).** The display bounds
   `Q(u) = ∫ G(u, v)φ(v)/g(v) dv` term by term using `g(v) ≥ a₀(v)ā₀` and `g(v) ≥ aₖ(v)āₖ`, which
   is valid only when `φ(v) = E[f′(1, π) − f′(0, π) | U = v]` is nonnegative (or after replacing
   `φ` by `|φ|`). Counterexample: two cells of mass `1/2` in one community, `a₀ = (1, 0)`,
   `a = (0, 1)` and `φ = (1, −1)`. Then `g ≡ 1/2`, `Q = (1, −1)`, `½E[Q²] = 1/2`, but both terms
   of eq. `disjoint_bound` are `0` because `∫φ = 0` (`exQ_sq_bound_fails_of_neg_phi`). With
   `φ ≥ 0` the bound holds on every step graphon (`half_E_exQ_sq_le`); by symmetry it also holds
   for `φ ≤ 0`, so the condition is that `φ` be sign-definite, and Lean proves the `φ ≥ 0` case; Python also finds
   failures with strictly positive loadings when `φ` changes sign. The last factor's `U_i ∈ I_j`
   should read `I_k` (nit).
3. **Theorem 4's dense case needs `G ≤ 1` (minor).** The limit `Q` is written with the graphon
   `G` but the finite-`n` coefficient `Qₙ` uses the edge probability `min(1, ρₙG)`. In the dense
   case `ρₙ = 1` the two agree only if `G ≤ 1`. The formalization is conditional on the graph, so
   it does not see this. The paper's own commented-out remark near `main.tex` line 558 says the
   scaling `Gₙ = ρₙG` holds if `G` is bounded by 1: "This is not true in general for `G` not
   bounded by 1."
4. **Lemma 2's Hájek line centers at `E[R]` (nit).** The lemma is stated conditionally on the
   graph and the outcome functions, and there `E[Rᵢ]` is undefined; the natural centering is the
   sample mean `R̄ = (1/n)∑Rᵢ`, which gives the coefficient `Rᵢ − R̄ + Qᵢ`. This is presentational,
   not a defect in the rate. Centering at `E[R]` instead of `R̄` changes the estimator by
   `(R̄ − E R)·(1/n)∑(Wᵢ − π) = O_p(1/n)`, and since `1/n ≲ δ` the paper's `O_p(δ)` statement
   still holds as written. (The coefficient gap `R̄ − E R` is `O_p(n^{-1/2})`, but the estimator
   gap is the smaller `O_p(1/n)`.) The proof also writes `CB` for `CB²` (nit).
5. **Sensitivity analysis typo (nit).** "Standard error estimate of 0.99" and
   `V₀ = 4 × 473 × 0.99²` should be `0.099`. With `0.099` the constants `0.0098`, `0.0129` and
   `0.0042` of eq. `hyp_quant` are right (`0.009801`, `0.012875`, `0.004228`), and inverting the
   test gives `(0.01505, 0.46424)`, the printed `(0.015, 0.464)`; the Gaussian interval
   `0.211 ± 1.96 × 0.099` is `(0.017, 0.405)` (`test_sensitivity_*`).
6. **Theorem 4's appendix display (nit).** The main text gives the Hájek variance as
   `Var(R + Q) + (EQ)²`, which is right and equals `Var R + 2Cov(R, Q) + EQ²`
   (`lw_hajek_var_eq`). The last line of the appendix proof writes `E[Q²]` for `(EQ)²`, and the
   display before it is garbled.
7. **Other typos (nit).** Eq. `PC_oracle` writes `β̃_l` for `β̃_k`. Proposition 13's `ξⱼ` uses `fᵢ`
   for `fⱼ`. Lemma 17 writes `γᵢⱼ = ∑ₖ EᵢₖEᵢⱼ` for `EᵢₖEⱼₖ`. Eq. `taylor2` is missing a `½`.
   Proposition 32's proof drops a factor `π(1 − π)` in one line; the conclusion is unaffected
   (`lw_var_identity`).
8. **Checked and correct.** Example 1, Example 3 (`Q(u ≤ η) = ∫₀^η φ + η⁻¹∫_η^1 φ`,
   `Q(u > η) = ∫₀^η φ`, so `ηE[Q²] → (Eφ)²`), eq. `CS_bound`, the Hájek-versus-HT criterion,
   Proposition 14's `σ²_IND` (the variance of a bilinear-plus-linear form in `Wᵢ − π` is
   `π̄²∑_{i<j}Eᵢⱼ(αᵢ + αⱼ)² + π̄∑ᵢ(∑ⱼEᵢⱼηⱼ)²`, cross terms vanish, and `E[G(u, U)η] = 0` by
   orthogonality; `test_prop14_bilinear_variance`) and Lemma 24 (exact, `E_sq_sum_nbrDev_mul_eq`).

## Severities

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Prop 5 | corrected | moderate | The limiting constant is wrong; the rate is right (finding 1). |
| Example 2 | corrected | minor | Needs sign-definite `φ` (finding 2). |
| Thm 4 | conditional | minor | Variance limit as a hypothesis, given the graph; the dense case needs `G ≤ 1` (finding 3). |
| Lemma 2 | partialProof | minor | The minor is for the HT-only coverage; the Hájek line's centering at `E[R]` is a nit (finding 4). |
| Thm 4 (Hájek) | notFormalized | nit | `E[Q²]` for `(EQ)²` in the appendix (finding 6). |
| §5 sensitivity analysis | notFormalized | nit | `0.99` for `0.099` (finding 5; Python). |
| Prop 13, Lemma 17, Procedure 1 | notFormalized | nit | Typos (finding 7). |
| Prop 32 | partialProof | nit | A dropped factor in the proof (finding 7). |

## Hypotheses added

- **Theorem 4 (HT).** The graph and the outcome functions are fixed; the randomness is the
  Bernoulli assignment only. Added, as Park & Wager's Theorem 1 needs them: `nρₙ → ∞`,
  `∑ᵢNᵢ⁴ ≤ C′n⁵ρₙ⁴` and `minᵢNᵢ ≥ c′nρₙ` eventually (what the graphon model with the paper's
  `G_lower_bound` and a fourth graphon moment gives with high probability), and convergence of
  `π(1 − π)(1/n)∑ᵢ(Rᵢ + Qᵢ)²` to `V`. Outcome functions are in `ℱ` (two derivatives, not three).
- **Lemma 2 (HT).** A minimum degree `δ > 0` and outcome functions in `ℱ`. The bound is explicit:
  `4((A² + 4W²C²)/(nδ) + (A² + 10W²C²)∑ᵢⱼγᵢⱼ/(n²δ³))` with `W = 1/π + 1/(1 − π)`, `A = CW`.
- **Example 2.** `φ ≥ 0`, nonnegative loadings, positive `ā₀` and `āₖ`, on a step graphon whose
  communities partition `[0, 1]`.
- **Proposition 1.** Every unit has a neighbor (the paper's limits need `minᵢNᵢ → ∞` anyway).

## Not formalized

- **The graphon layer.** Random graphs `G(n, G, ρₙ)`, the population CLT (eq. `CLT_DIR_POP`),
  the identification of Theorem 4's variance limit with `π(1 − π)E[(R + Q)²]`, and Proposition
  1's limits. Lemmas 15, 16, 19 and 23 live here.
- **Theorem 4 for Hájek.** Feasible by the same route but not done. The linearization
  `τ̂ᴴᴬᴶ − τ̄ = (1/n)∑(Rᵢ − R̄ + Qᵢ)(Wᵢ − π) + o_p(n^{-1/2})` reuses the HT remainder; the extra
  ratio term is `(π̂ − π)` times an `O_p(n^{-1/2})` factor on the event `|π̂ − π| ≤ min(π, 1 − π)/2`.
- **The indirect-effect CLT.** Theorem 6, Corollary 7, Lemma 8, Propositions 9–14, Procedure 1
  and Lemmas 17, 18, 20–22 and 25–30 need eigenvector perturbation (Davis–Kahan), operator-norm
  concentration for sparse random matrices and Ross's local-dependence Stein CLT (Theorem 31).
  None of these is in Mathlib or the library. Lemma 24 is the exception: it is design-based and
  exact.
- **Proposition 5's remainder terms.** The bilinear term (bounded by Efron–Stein,
  `Var ≤ 16C²∑ₖNₖ/(n²π̄²)`) and the interference remainder are sketched by hand but not
  formalized. The counterexamples do not need them: with constant outcomes the linear term is the
  whole estimator.
- **Example 3 and the sensitivity analysis.** Limits and arithmetic, checked by hand and in Python.

## Modules

| File | Contents |
|---|---|
| `Setting.lean` | Assumptions 1 and 3, `fracTreated`, moments of `Mᵢ/Nᵢ` |
| `Tools.lean` | Efron–Stein flip bound `lw_var_le_sum_flip` (now in `Statistics/DesignBased/FlipBounds.lean`), expectation bounds |
| `Unbiased.lean` | §4.1 |
| `UnbiasedRate.lean` | Proposition 5 (relabeling, leading-term variance, counterexamples), Lemma 24 |
| `Estimands.lean` | Proposition 1 |
| `LemmaDirect.lean` | Lemma 2 (exact decomposition), Proposition 3, `lwR`, `lwQ`, `lwLin` |
| `DirectCLT.lean` | the bridge to Park & Wager's setting in `Statistics/DesignBased/AnonymousInterference/`, Lemma 2 (HT, `L²`), Theorem 4 (HT) |
| `VarianceAlgebra.lean` | Theorem 4's variance forms, eq. `CS_bound`, Proposition 32's identity |
| `Examples.lean` | Examples 1 and 2 |
| `Witness.lean` | witnesses for Theorem 4, Lemma 2 and Example 2 |
| `Paper.lean` | the index, by the paper's numbering |

The WIP files `LiWager.lean` and `LiWagerCLT.lean` (M32) are split into these. The review found
nothing unfaithful in their statements; they cited results by LaTeX label, which are now mapped
to the paper's numbers, and the triage note's "Prop 3" for Proposition 5 is corrected.

## Re-check of the triage

The triage note ranked this paper 5th and called the CLTs and graphon results infeasible. The
direct-effect CLT is feasible design-based, conditional on the graph, and is done here through
Park & Wager's route (exact linearization, Efron–Stein remainder, PaperLib's Lyapunov CLT,
Slutsky). The graphon identification and the indirect-effect CLT remain out of reach.

## Verification

- `lake build` (all 8,195 jobs) succeeds; `ParkWager` was rebuilt against the new
  `LiWager/Tools.lean` import. The only warnings in `LiWager/` are deprecations (`if_pos`, `if_neg`,
  `if_true`, `if_false`) in proofs carried over from M32.
- `lake exe results_index` exits 0 and regenerates `docs/papers.json`.
- `#print axioms` on the 36 `Paper.lean` aliases and the 3 witnesses: all
  `[propext, Classical.choice, Quot.sound]` (script and log:
  `~/data/experiment-lib/lw-axioms.lean`, `lw-axioms.log`).
- `uv run --no-project --with pytest --with numpy python -m pytest -q tests/test_exact_li_wager.py`:
  64 passed.
