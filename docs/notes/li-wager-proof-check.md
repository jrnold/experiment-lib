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

One stated result is wrong. Proposition 5's limiting variance constant fails on the complete graph
with constant outcomes (moderate; Lean counterexample, for the indirect and the total estimator).
Its rate `nρₙ²` is right there, but the proof relabels a double sum incorrectly and drops a factor
`1/(π(1 − π))`. The corrected constant for general outcomes is derived by hand only, so the verdict
is `falseCounterexample`, not `corrected`. Example 2's bound needs `φ` to have one sign (minor);
Lean proves a counterexample without that condition and the bound with it, for general types.

One step in the proof of Theorem 4 is wrong, although the theorem's conclusion survives (minor,
finding 3): the second moment of the degree-fluctuation term is of order `1/n` in a dense graph with
unequal expected degrees, not `1/n²` as printed. In the proof of Lemma 2 one inequality is false
and is repaired by a termwise bound (nit, finding 5). The other findings are typos and remarks.

Theorem 4 is formalized for HT only, design-based and conditional on the graph. The convergence of
the variance, which the paper proves from the graphon model, is a hypothesis, so this is a partial
proof. Park & Wager's route makes it short: Li & Wager's treated fraction `Mᵢ/Nᵢ` is Park & Wager's
share (`fracTreated_eq_share`), their `Rᵢ + Qᵢ` is Park & Wager's `ψᵢ` (`lw_psi_eq`), and Park &
Wager's `tendstoInDistribution_htPW_of_var` then gives the CLT. The same bridge gives Lemma 2 for HT
as an `L²` bound of the paper's order `δ²` (`E_htEst_remainder_sq_le`). A witness on `Kₙ` discharges
every hypothesis at once.

Not formalized: the graphon identification of the variance and the population-level CLT, the
Hájek half of Theorem 4, and the PC-balancing CLT for the indirect effect (Theorem 6, Corollary 7,
Lemma 8, Propositions 9 to 14 and the random-matrix lemmas). Much of what they need exists in
PaperLib or in this library: a local-dependence Stein bound, eigenspace perturbation bounds, a
Hanson–Wright inequality, and an operator-norm bound for inhomogeneous random graphs ("Upstream
search"). What is missing is the sparse graph sampled from a graphon with latent types, and the work
of assembling the pieces.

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
  probability are hypotheses. The exceptions are the variance comparison, eq. `CS_bound` and
  Proposition 32's identity (square-integrable variables on any probability space) and Examples 1
  and 2 (general graphons).
- **Smoothness.** Assumption 5 asks for bounded derivatives up to order 3. The CLT and Lemma 2 use
  Park & Wager's class `ℱ`: values and two derivatives bounded by `C` on `[0, 1]`
  (`ClassF`, `Statistics/DesignBased/AnonymousInterference/Regularity.lean`). The third
  derivative is never needed.
- **Targets.** `τ̄_DIR` is the average direct effect `(1/n)∑ᵢ E[fᵢ(1, Mᵢ/Nᵢ) − fᵢ(0, Mᵢ/Nᵢ)]`
  (eq. `HH`; `ade` from M22 with `lw_ade_eq_adePW`). `τ̄_IND` and `τ̄_TOT` are M22's AIE and the
  derivative `d/dπ E_π[Ȳ]`.
- **Graphons.** Example 1 is stated for any `G`, with `Qᵢ = E[G(Uᵢ, Uⱼ)φⱼ/g(Uⱼ) | Uᵢ]` a
  conditional expectation (`graphonQ`). Example 2 takes types in any probability space, finitely
  many measurable communities and measurable loadings in `[0, 1]` (`comQ`). Its counterexample is a
  step graphon: finitely many cells with masses `p_c` and a community label per cell (`exGraphon`,
  `exQ`).

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Assumption 3 | `Yᵢ = fᵢ(Wᵢ, Mᵢ/Nᵢ)` | As stated (for fixed `fᵢ`) | `anonOutcome`; consequences `lw_respectsGraph`, `lw_ade_anon` |
| Eq. `HT_unb` | HT is unbiased for `τ̄_DIR`, any potential outcomes | As stated | `hlw_ht_ade_unbiased`; anonymous case `lw_ht_dir_unbiased` |
| Prop 1 (`estimands`) | `τ̄_DIR`, `τ̄_IND` close to their `π`-expansions; graphon limits | Partial: finite-`n` bounds `O(B/minᵢNᵢ)` and `O(B/√minᵢNᵢ)`; limits not formalized | `abs_ade_sub_le`, `abs_ade_sub_le_of_minDeg`, `abs_aie_sub_le` |
| Lemma 2 (`direct`), HT | `τ̂ᴴᵀ − τ̄ = (1/n)∑(Rᵢ + Qᵢ)(Wᵢ − π) + O_p(δ)` | Partial: the HT line only, as an `L²` bound; the exact seven-term decomposition; a false step in the paper's proof (nit, finding 5) | `E_htEst_remainder_sq_le`, `Pr_htEst_remainder_ge_le`, `htEst_sub_ade_decomp`, `lw_index_swap_of_nonempty` |
| Lemma 2, Hájek line | Hájek linearization | Not formalized; presentational centering slip (nit, finding 4) | — |
| Prop 3 (`function_mi_ni`) | `(1/n)∑(Wᵢ − π)αᵢ(Mᵢ/Nᵢ) = O_p(B/√(n minᵢNᵢ))` | As stated | `E_sq_sum_dev_mul_frac_le`, `avg_dev_mul_frac_bounds` |
| Thm 4 (`directCLT`), HT | `√n(τ̂ᴴᵀ − τ̄_DIR) ⇒ N(0, π(1 − π)E[(R + Q)²])` | Partial: given the graph, with the convergence of the variance assumed; a false bound in the paper's proof (minor, finding 3) | `htEst_clt_of_tendsto_var`, `fracTreated_eq_share`, `lw_psi_eq`; witness `witness_htEst_clt` |
| Thm 4, Hájek | `√n(τ̂ᴴᴬᴶ − τ̄_DIR) ⇒ N(0, Var(R + Q) + (EQ)²)` | Not formalized; two final displays of the appendix have `E[Q²]` for `(EQ)²` (finding 7) | — |
| Thm 4, variance comparison | the two Hájek variance forms; Hájek ≤ HT iff `(EQ)² ≤ (E[R + Q])²` | As stated, for square-integrable `R`, `Q` on any probability space | `lw_hajek_var_eq`, `lw_hajek_le_ht_iff` |
| Eq. `CLT_DIR_POP` | CLT around the population target | Not formalized (random graphons) | — |
| §4.1 | `τ̂ᵁ_TOT = τ̂ᴴᵀ + τ̂ᵁ_IND`; both unbiased; `τ̂ᵁ_TOT = V̂′(π)` | As stated | `lw_uTot_eq_ht_add_uInd`, `lw_uInd_unbiased`, `lw_uTot_unbiased`, `lw_unbiased_anon`, `lw_hasDerivAt_vHat` |
| Prop 5 (`unbiased_rate`) | `Var(τ̂ᵁ_IND)/(nρₙ²) → ν`, and the same for `τ̂ᵁ_TOT` | **False constant** (finding 1): counterexamples for both estimators; the leading term's exact variance | `lw_unbiased_rate_complete_tendsto`, `lw_unbiased_rate_complete_total_tendsto`, `lw_unbiased_rate_ne`, `lw_unbiased_rate_counterexample`, `lw_sum_mul_nbrDev`, `lw_var_linear_term`, `lw_uInd_decomp` |
| Thm 6 (`IND_CLT`), Cor 7 | PC-balancing CLT | Not formalized | — |
| Lemma 8, Props 9–14 | steps of Theorem 6 | Not formalized; Prop 13 typo (finding 8); Prop 14's `σ²_IND` checked exactly in Python | — |
| Eq. `CS_bound` | `V ≤ V₀ + 2√(V₀EQ²) + EQ²` | As stated, on any probability space | `lw_cs_bound` |
| Example 1 | additive interference: `Q = 0`, `V = V₀` | As stated, for every graphon | `graphonQ_eq_zero_of_additive`; at finite `n`, `lwQ_eq_zero_of_additive` |
| Example 2 | eq. `disjoint_bound` | **Needs `φ` of one sign** (finding 2); counterexample and repaired bound | `exQ_sq_bound_fails_of_neg_phi`, `half_integral_comQ_sq_le`, `half_E_exQ_sq_le`; witnesses `witness_half_integral_comQ_sq_le`, `witness_half_E_exQ_sq_le` |
| Example 3 | star graphon: `ηE[Q²] → (Eφ)²` | Correct (by hand and Python); not formalized | — |
| §5 sensitivity analysis | the constants and the interval `(0.015, 0.464)` | Correct up to typos (findings 6 and 8); Python | — |
| Procedure 1 | PC balancing | Not formalized; eq. `PC_oracle` typo (finding 8) | — |
| Lemmas 15–23, 25–30 | random-graph and random-matrix lemmas | Not formalized; Lemma 17 typo (finding 8) | — |
| Lemma 24 (`M_pi_N_ai`) | `∑(Mᵢ − πNᵢ)aᵢ = O_p(‖Ea‖)` | As stated, exactly: `E[(·)²] = π(1 − π)‖Ea‖²` | `E_sq_sum_nbrDev_mul_eq` |
| Thm 31 | Ross's local-dependence CLT | Cited; not tagged here, but PaperLib has it ("Upstream search") | — |
| Prop 32 | the plug-in variance estimator targets `π(1 − π)V₀ + σ₀²` | Not formalized; the variance identity its proof starts from is proved | `lw_var_identity` |

## Findings

Each finding says what it rests on: Lean, exact computation, numerical computation, or a derivation
by hand.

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
   display (`lw_unbiased_rate_complete_tendsto`, `lw_unbiased_rate_ne`). The 3-unit path is a
   finite-`n` illustration that the proof's weight and the display differ from the exact variance; the `Kₙ` limit is the actual counterexample to the
   asymptotic proposition. The claim for `Var(τ̂ᵁ_TOT)` fails on the same graphs with the
   same limit (`lw_unbiased_rate_complete_total_tendsto`). The statement and the proof also disagree
   with each other: the statement's `ν` is `(E[b₁g(U₁)])²` and the proof ends with
   `E[b₁²g(U₁)²]`. The corrected constant is `ν* = E[(E[b(U′)G(U, U′) | U])²]/(π(1 − π))`, derived
   by hand. That derivation also has to control the remainder's variance: the proof bounds the `B₂`
   term only in first moment, and an `O_p` statement does not give a limit of variances. A flip
   (Efron–Stein) bound gives a remainder variance of at most `C∑ₖ(Nₖ + Nₖ²/minᵢNᵢ)/n²`, which is
   `o(nρₙ²)`. The rate `nρₙ²` and the paper's qualitative point (`τ̂ᵁ_IND` is far noisier than the
   PC-balancing estimator) survive when `ν* > 0`; the paper's remark that the variance goes to
   infinity needs that too.
   The paper's weight is right when `b` is constant on each neighborhood
   (`lw_nbrSum_of_const`), as in its stochastic-block-model discussion. Rests on Lean for the
   counterexamples and on a derivation by hand for `ν*`.
2. **Example 2 needs sign-definite `φ` (minor).** The display bounds
   `Q(u) = ∫ G(u, v)φ(v)/g(v) dv` term by term using `g(v) ≥ a₀(v)ā₀` and `g(v) ≥ aₖ(v)āₖ`, which
   is valid only when `φ(v) = E[f′(1, π) − f′(0, π) | U = v]` is nonnegative (or after replacing
   `φ` by `|φ|`). Counterexample: two cells of mass `1/2` in one community, `a₀ = (1, 0)`,
   `a = (0, 1)` and `φ = (1, −1)`. Then `g ≡ 1/2`, `Q = (1, −1)`, `½E[Q²] = 1/2`, but both terms
   of eq. `disjoint_bound` are `0` because `∫φ = 0` (`exQ_sq_bound_fails_of_neg_phi`). With
   `φ ≥ 0` or `φ ≤ 0` throughout, the bound holds for types in any probability space
   (`half_integral_comQ_sq_le`). Python also finds failures with strictly positive loadings when `φ`
   changes sign. The sensitivity analysis is unaffected, because the bound applied to `|φ|` still
   gives what it uses (by hand). The last factor's `U_i ∈ I_j` should read `I_k` (nit). Rests on
   Lean.
3. **A bound in the proof of Theorem 4 is false (minor).** The proof splits
   `∑_{j≠i} Eᵢⱼφⱼ/Nⱼ` into a main term and the degree-fluctuation term
   `T = ∑_{j≠i} Eᵢⱼφⱼ(Nⱼ − (n − 1)gₙ(Uⱼ))/((n − 1)gₙ(Uⱼ)Nⱼ)`, and bounds `E[T²]` by
   `CB²/(n²ρₙ²)`. It gets there by saying that, conditional on all the types `U`, `Nⱼ − Eᵢⱼ` is
   Binomial with success probability `gₙ(Uⱼ)`. That is its law given `Uⱼ` alone. Given all of `U` it
   is a sum of independent, non-identical indicators, and its mean differs from `(n − 1)gₙ(Uⱼ)` by
   an amount that the terms `j` share, so the cross terms do not vanish. For `ρₙ = 1`,
   `G(u, v) = a(u)a(v)` with `a = 0.4` and `0.8` on half the types each, and `f(1, x) = x`,
   `f(0, x) = 0` (so `φ ≡ 1`), `nE[T²] → E[a²]Var(a)/(E a)⁴ = 10/81`. The limit is derived by hand. The
   values of `nE[T²]` are `0.174`, `0.148` and `0.136` at `n = 200`, `400` and `800`, with the gap to
   `10/81 ≈ 0.1235` halving each time; they are computed in floating point from a conditional
   formula that is checked exactly against full enumeration at `n = 4`
   (`test_theorem4_degree_term_is_order_one_over_n`, `test_theorem4_degree_term_formula`). With a
   constant graphon the printed order holds. The theorem's conclusion survives: the correct bound
   `C(1/(n²ρₙ²) + 1/n)` still tends to zero, and is no larger than the `C/(nρₙ)` error of the main
   term (by hand for sparse `ρₙ`). The Lean theorem does not use this step.
4. **Lemma 2's Hájek line centers at `E[R]` (nit).** The lemma is stated conditionally on the
   graph and the outcome functions, and there `E[Rᵢ]` is undefined; the natural centering is the
   sample mean `R̄ = (1/n)∑Rᵢ`, which gives the coefficient `Rᵢ − R̄ + Qᵢ`. This is presentational,
   not a defect in the rate. Centering at `E[R]` instead of `R̄` changes the estimator by
   `(R̄ − E R)·(1/n)∑(Wᵢ − π) = O_p(1/n)`, and since `1/n ≲ δ` the paper's `O_p(δ)` statement
   still holds as written. (The coefficient gap `R̄ − E R` is `O_p(n^{-1/2})`, but the estimator
   gap is the smaller `O_p(1/n)`.) The proof also writes `CB` for `CB²` (nit).
5. **A step in the proof of Lemma 2 is false (nit).** The sixth summand's second moment is bounded
   by `C∑γᵢⱼ²/minᵢNᵢ⁴ ≤ C∑γᵢⱼ/minᵢNᵢ³`, which needs `γᵢⱼ ≤ minᵢNᵢ`. On the complete bipartite graph
   `K_{m,m}` with one disjoint edge added, the left sum is `m` times the right one, so no constant
   works (`test_lemma2_sixth_term_chain`, exact for `m = 2, 5, 20`; by hand for every `m`). The
   lemma is unaffected: keeping the degrees, `γᵢⱼ²/(Nᵢ²Nⱼ²) ≤ γᵢⱼ/minᵢNᵢ³` holds termwise since
   `γᵢⱼ ≤ min(Nᵢ, Nⱼ)`. For HT the order is also proved in Lean by another route.
6. **Sensitivity analysis typo (nit).** "Standard error estimate of 0.99" and
   `V₀ = 4 × 473 × 0.99²` should be `0.099`. With `0.099` the constants `0.0098`, `0.0129` and
   `0.0042` of eq. `hyp_quant` are right (`0.009801`, `0.012875`, `0.004228`), and inverting the
   test gives `(0.01505, 0.46424)`, the printed `(0.015, 0.464)`; the Gaussian interval
   `0.211 ± 1.96 × 0.099` is `(0.017, 0.405)`. Rests on computation (`test_sensitivity_*`).
7. **Theorem 4's appendix displays (nit).** The main text gives the Hájek variance as
   `Var(R + Q) + (EQ)²`, which is right and equals `Var R + 2Cov(R, Q) + EQ²`
   (`lw_hajek_var_eq`, Lean). The final Hájek displays of the appendix, for the sample target and
   for the population target, both write `E[Q²]` for `(EQ)²`. The population displays also omit
   `− τ_DIR` on the left.
8. **Other typos (nit, by reading).** Eq. `PC_oracle` writes `β̃_l` for `β̃_k`. Proposition 13's
   `ξⱼ` uses `fᵢ` for `fⱼ`. Lemma 17 writes `γᵢⱼ = ∑ₖ EᵢₖEᵢⱼ` for `EᵢₖEⱼₖ`. Eq. `taylor2` is
   missing a `½`. The proof of Lemma 2 defines `Mᵢⱼ = ζᵢEᵢⱼ/Nⱼ` where the quadratic form needs
   `/Nᵢ`. Eqs. `hypt` and `hyp_quant` write `Φ(1 − α/2)` for the normal quantile. Eq. `dir_recap`
   centers at `τ̄_DIR` but includes `σ₀²`, which belongs to the population target `τ_DIR`.
   Proposition 32's proof writes `=` for `≤` where it drops `π(1 − π)` in the bound on `E[Δ₁²]`; its
   variance identity is right as printed (`lw_var_identity`, Lean).
9. **The dense case (remark, not an error).** An earlier version of this note said Theorem 4 needs an
   unstated `G ≤ 1` when `ρₙ = 1`. Assumption 2 takes `Gₙ` with values in `[0, 1]`, and Assumption 4
   sets `Gₙ = min(1, ρₙG)` and writes `Gₙ = G` for dense graphs, so `G ≤ 1` is already assumed.
10. **Checked and correct.** Example 1 (Lean), Example 3 (`Q(u ≤ η) = ∫₀^η φ + η⁻¹∫_η^1 φ`,
   `Q(u > η) = ∫₀^η φ`, so `ηE[Q²] → (Eφ)²`; by hand and Python), eq. `CS_bound` and the
   Hájek-versus-HT criterion (Lean), Proposition 14's `σ²_IND` (the variance of a
   bilinear-plus-linear form in `Wᵢ − π` is `π̄²∑_{i<j}Eᵢⱼ(αᵢ + αⱼ)² + π̄∑ᵢ(∑ⱼEᵢⱼηⱼ)²`, cross terms
   vanish, and `E[G(u, U)η] = 0` by orthogonality; by hand and `test_prop14_bilinear_variance`) and
   Lemma 24 (Lean, exact, `E_sq_sum_nbrDev_mul_eq`).

## Severities

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Prop 5 | falseCounterexample | moderate | The limiting constant is wrong; the rate is right; the repair is by hand (finding 1). |
| Example 2 | corrected | minor | Needs `φ` of one sign (finding 2). |
| Thm 4 | partialProof | minor | A false bound in the proof, conclusion unaffected (finding 3). Lean assumes the variance limit. |
| Lemma 2 | partialProof | nit | A false step with a termwise repair (finding 5), and centering at `E[R]` (finding 4). Lean covers HT only. |
| Thm 4 (Hájek) | notFormalized | nit | `E[Q²]` for `(EQ)²` in the appendix (finding 7). |
| §5 sensitivity analysis | notFormalized | nit | `0.99` for `0.099`, and notation (findings 6 and 8). |
| Prop 13, Lemma 17, Procedure 1 | notFormalized | nit | Typos (finding 8). |
| Prop 32 | notFormalized | nit | `=` for `≤` in the proof (finding 8). |

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Lemma 2, Prop 3, Thm 4, §4.1 | the graph and the outcome functions are fixed | the randomness is the Bernoulli assignment | the paper's conditional reading of these results; its unconditional limits are not proved |
| Prop 1, Lemma 2 | every unit has a neighbor | the bounds divide by `Nᵢ` | regularity: the paper needs `minᵢNᵢ → ∞` |
| Prop 1, direct | a second-order expansion at `π` with error `(B/2)(x − π)²` | replaces Assumption 5 | implied by bounded second derivatives |
| Prop 1, indirect | the error of `f(x) − f(x′) ≈ d(x − x′)` is at most `B` times the distance from `x` to `x′` times the sum of their distances to `π` | the pair effect of `i` on `j` | implied by bounded second derivatives |
| Lemma 2, Thm 4 | `f`, `f′`, `f″` bounded by `C` on `[0, 1]` (`ClassF`) | the Taylor remainder | weaker than Assumption 5, which has three derivatives |
| Lemma 2 | a lower bound `0 < δ ≤ Nᵢ` | the bound `4((A² + 4W²C²)/(nδ) + (A² + 10W²C²)∑ᵢⱼγᵢⱼ/(n²δ³))`, `W = 1/π + 1/(1 − π)`, `A = CW` | the paper's `minᵢNᵢ` |
| Thm 4 (HT) | `π(1 − π)(1/n)∑ᵢ(Rᵢ + Qᵢ)² → V` | the limit law's variance | **assumed; the paper proves it** from the graphon model |
| Thm 4 (HT) | `∑ᵢNᵢ⁴ ≤ C′n⁵ρₙ⁴` eventually | Lyapunov's condition | stronger than the paper, which assumes graphon moments of order 1 and 2; a fourth moment would give it |
| Thm 4 (HT) | `minᵢNᵢ ≥ c′nρₙ` eventually | the remainder | a consequence, with high probability, of the paper's `G_lower_bound` |
| Variance comparison, eq. `CS_bound`, Prop 32's identity | square-integrable variables, probability measure | the moments exist | implied by Assumption 5 and the moment conditions |
| Example 2 (repair) | `φ` of one sign | false without it (finding 2) | added |
| Example 2 (repair) | `φ` integrable; loadings measurable, in `[0, 1]`; `ā₀ > 0` and `āₖ > 0` | the integrals and the divisions by `ā₀`, `āₖ` | regularity; the display divides by them |

## Upstream search

Searched with `scripts/find-upstream.py`; logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-22-li-wager-rev.txt` and `2026-12-23-li-wager-fixes.txt`. An earlier version of this note
said that none of the tools for Theorem 6 is in Mathlib or the library; that was wrong. PaperLib
paths are relative to `.lake/packages/PaperLib/PaperLib/`. The statements named here were read.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Local-dependence Stein bound in Wasserstein distance (Theorem 31) | present, normalized | `ProbabilityTheory.wassersteinEDist_one_localDependence_variance_le` (`Probability/SteinMethod/LocalDependence.lean`), for variance 1 and fourth moments, with the same two terms. In this library, `w1_stdNormal_of_dependencyGraph_fourthMoment` (`Probability/CentralLimitTheorem/DependencyGraphW1.lean`) and `IsPairDependencyNeighborhood.wassersteinEDist_one_sum_div_gaussianReal_le_ross` (`PairDependencyW1.lean` beside it) |
| Davis–Kahan with an aligning rotation (Lemma 8, Lemma 26) | partial | `Matrix.IsTopEigenBasis.symmetric_procrustes_frobenius_le` (`Analysis/Matrix/JordanWielandtProcrustes.lean`) aligns by the same SVD rotation, but only for the top `r` eigenvalues, with the denominator `gap − ‖W‖`; the paper's version covers any block of eigenvalues. `Matrix.OrderedSVD.davis_kahan_yu_wang_samworth` (`LinearAlgebra/Matrix/OrderedSVD/DavisKahanWedin.lean`) is the sin-Theta form, without the rotation; `Matrix.yuWangSamworth_oneDim_opNorm` (`Analysis/Matrix/DavisKahan.lean`) is one-dimensional |
| Operator norm of a sparse random adjacency matrix (Lemma 25) | partial | `SimpleGraph.inhomogeneousRandomMeasure_l2_opNorm_adj_sub_expected_two_exp_le` (`Probability/Concentration/InhomogeneousSpectral.lean`), for fixed edge probabilities, so conditional on the types |
| Hanson–Wright inequality (Lemma 2's third summand) | present | `hanson_wright_abs_ge` (`Probability/Concentration/Quadratic/HansonWrightBound.lean`), for independent sub-Gaussian coordinates. Not used: the Lean proof bounds second moments |
| Covariance Cauchy–Schwarz (eq. `CS_bound`) | present, used | `ProbabilityTheory.covariance_sq_le_variance_mul` (`Statistics/Dependence/Correlation.lean`) |
| Graphons | present | `Combinatorics/DenseGraphLimits/` (directory and module titles seen; statements not read) |
| A graph sampled from `min(1, ρₙG(Uᵢ, Uⱼ))` with latent types `Uᵢ` | not found | terms `graphon`, `latent (position\|type)`, `inhomogeneous.{0,20}random`, `sparse graphon`, `W-random`. The candidates listed for `inhomogeneous` have fixed edge probabilities; the graphon files were not read one by one |

## Not formalized

- **The graphon layer.** Random graphs `G(n, G, ρₙ)`, the population CLT (eq. `CLT_DIR_POP`),
  the identification of Theorem 4's variance limit with `π(1 − π)E[(R + Q)²]`, and Proposition
  1's limits. Lemmas 15, 16, 19 and 23 live here.
- **Theorem 4 for Hájek.** Feasible by the same route but not done. The linearization
  `τ̂ᴴᴬᴶ − τ̄ = (1/n)∑(Rᵢ − R̄ + Qᵢ)(Wᵢ − π) + o_p(n^{-1/2})` reuses the HT remainder; the extra
  ratio term is `(π̂ − π)` times an `O_p(n^{-1/2})` factor on the event `|π̂ − π| ≤ min(π, 1 − π)/2`.
- **The indirect-effect CLT.** Theorem 6, Corollary 7, Lemma 8, Propositions 9–14, Procedure 1
  and Lemmas 17, 18, 20–22 and 25–30 need eigenvector perturbation, operator-norm concentration for
  sparse random matrices and a local-dependence Stein bound. Each exists upstream in full or in part
  ("Upstream search"). What stops the formalization is the missing sampled-graph model and the length
  of the argument. Lemma 24 is the exception: it is design-based and exact.
- **Proposition 5's corrected limit.** It needs the graphon model. The bilinear term (bounded by Efron–Stein,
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
| `Examples.lean` | Example 1 at finite `n`; Example 2 on step graphons, with the counterexample |
| `Graphon.lean` | Example 1 for every graphon; Example 2's repaired bound for general types |
| `Witness.lean` | witnesses for Theorem 4, Lemma 2 and Example 2 |
| `WitnessApplied.lean` | Proposition 5's limit at `π = 1/2`, `c = 1` |
| `Paper.lean` | the index, by the paper's numbering |

The WIP files `LiWager.lean` and `LiWagerCLT.lean` (M32) are split into these. The review found
nothing unfaithful in their statements; they cited results by LaTeX label, which are now mapped
to the paper's numbers, and the triage note's "Prop 3" for Proposition 5 is corrected.

## Re-check of the triage

The triage note ranked this paper 5th and called the CLTs and graphon results infeasible. The
direct-effect CLT is feasible design-based, conditional on the graph, and is done here through
Park & Wager's route (exact linearization, Efron–Stein remainder, PaperLib's Lyapunov CLT,
Slutsky). The graphon identification and the indirect-effect CLT are not attempted.

## Verification

Run on 2026-12-23, after the review fixes:

- `scripts/lake-locked.sh build ExperimentLib.Papers.LiWager.Paper` succeeds. The full library was
  not rebuilt.
- `scripts/axcheck.sh LiWager`: 37 `paper_result` aliases and 5 witnesses pass (standard axioms
  only, no vacuous alias, no missing witness).
- `tests/test_exact_li_wager.py`: 77 passed.
- `docs/papers.json` was not regenerated in this pass.

A re-derivation reviewer and a separate back-translation reviewer read the paper and the Lean on
2026-12-22. Their findings were checked against the LaTeX and the Lean before being recorded here.

## Statement grades

Back-translated from the Lean by a reviewer (2026-12-22), then compared with the Paper outline. The
agent that applied the review fixes wrote the entries for the aliases that are new or changed since
then: `assumption_3`, `eq_ht_unbiased`, `thm_4_hajek_var`, `thm_4_hajek_le_ht`,
`prop_5_total_limit`, `eq_cs_bound`, `example_1`, `example_2_repair` and `prop_32_identity`. A separate reader then read the Lean of the new and changed statements, compared it
with the outline's quotations (2026-12-23), and agreed with every grade. It also regraded three. `thm_4_ht` went from assumed crux to
weaker, with the verdict lowered to `partialProof`: the assumed step is the convergence of
`π(1 − π)(1/n)∑ᵢ(Rᵢ + Qᵢ)²`. `example_1_graph` (formerly `example_1`) and `example_2_bound` went to
side result and weaker, since general statements now carry those labels; the separate reader did not
check the regrade of `example_2_bound`.

```yaml
- alias: assumption_3
  label: "Assumption 3"
  grade: matched
  back_translation: |
    A definition. For a finite undirected graph G without self-neighbors and functions
    f_i : {0,1} x R -> R, the outcome of unit i at assignment w is
    Y_i(w) = f_i(w_i, M_i/N_i), where M_i is the number of treated neighbors of i, N_i the number of
    neighbors, and 0/0 = 0. The functions f_i are fixed, not random.
- alias: assumption_3_respects_graph
  label: "Assumption 3"
  grade: side result
  back_translation: |
    For every set U (finiteness not needed), graph G and functions f, the anonymous
    outcomes Y_i(W) = f_i(W_i, X_i(W)) respect G: if i != j and j is not a neighbor of i, then
    changing w_i from 0 to 1 leaves Y_j unchanged, at every assignment.
- alias: eq_ht_unbiased
  label: "Eq. HT_unb"
  grade: matched
  back_translation: |
    For every finite U, arbitrary potential outcomes Y_i(w), and unit-specific probabilities
    0 < pi_i < 1, under independent W_i ~ Ber(pi_i): E[HT(W)] = tau_DIR, the average over i of
    E[Y_i(W with w_i = 1) - Y_i(W with w_i = 0)]. No graph or interference condition.
- alias: prop_1_direct
  label: "Proposition 1"
  grade: weaker
  back_translation: |
    Let 0 < pi < 1, every unit have at least one neighbor, and f, numbers d_i(w), and B real be
    such that for every i, w and x in [0,1]:
    |f_i(w,x) - f_i(w,pi) - d_i(w)(x - pi)| ≤ (B/2)(x - pi)^2.
    Then under Ber(pi),
    |tau_DIR - (1/n) sum_i (f_i(1,pi) - f_i(0,pi))| ≤ B pi(1-pi) (1/n) sum_i 1/N_i.
- alias: prop_1_direct_min
  label: "Proposition 1"
  grade: weaker
  back_translation: |
    Let 0 < pi < 1, B ≥ 0,
    m > 0 with m ≤ N_i for all i (so no unit is isolated), and f, d_i(w)
    satisfy |f_i(w,x) - f_i(w,pi) - d_i(w)(x - pi)| ≤ (B/2)(x - pi)^2 for all i, w, x in [0,1].
    Then under Ber(pi) both
    |tau_DIR - (1/n) sum_i (f_i(1,pi) - f_i(0,pi))| ≤ B pi(1-pi)/m
    and B pi(1-pi)/m ≤ B/(4m).
- alias: prop_1_indirect
  label: "Proposition 1"
  grade: weaker
  back_translation: |
    Let 0 < pi < 1, B ≥ 0, every unit have a neighbor, and f, d satisfy, for all i, w and
    x, x' in [0,1]:
    |f_i(w,x) - f_i(w,x') - d_i(w)(x - x')| ≤ B |x - x'| (|x - pi| + |x' - pi|).
    Then under Ber(pi),
    |tau_IND - (1/n) sum_j (pi d_j(1) + (1-pi) d_j(0))|
      ≤ B (1/n) sum_j (2 sqrt(pi(1-pi)/N_j) + 2/N_j).
- alias: lemma_2_decomposition
  label: "Lemma 2"
  grade: side result
  back_translation: |
    Let 0 < pi < 1, every unit have a neighbor, f arbitrary, d_i(w), s_i(w) arbitrary numbers, and
    r_i(w,x) = f_i(w,x) - f_i(w,pi) - d_i(w)(x-pi) - (s_i(w)/2)(x-pi)^2.
    For every assignment W (not in probability), with V_i = W_i - pi and X_i = X_i(W),
    HT(W) - tau_DIR =
        (1/n) sum_i V_i (f_i(1,pi)/pi + f_i(0,pi)/(1-pi))
      + (1/n) sum_i V_i sum_{j in N(i)} (d_j(1) - d_j(0))/N_j
      + (1/n) sum_i V_i (X_i - pi)(d_i(1)/pi + d_i(0)/(1-pi))
      + (1/(2n)) sum_i V_i (X_i - pi)^2 (s_i(1)/pi + s_i(0)/(1-pi))
      + (1/n) sum_i V_i (r_i(1,X_i)/pi + r_i(0,X_i)/(1-pi))
      + (1/(2n)) sum_i ((X_i - pi)^2 - pi(1-pi)/N_i)(s_i(1) - s_i(0))
      + (1/n) sum_i ((r_i(1,X_i) - E r_i(1,X_i)) - (r_i(0,X_i) - E r_i(0,X_i))).
- alias: lemma_2_index_swap
  label: "Lemma 2"
  grade: side result
  back_translation: |
    For every graph with no isolated unit, assignment W, real pi and numbers d_j:
    sum_j (X_j - pi) d_j = sum_i (W_i - pi) sum_{j in N(i)} d_j/N_j.
- alias: lemma_2_ht
  label: "Lemma 2"
  grade: weaker
  back_translation: |
    Let 0 < pi < 1, C ≥ 0, n ≥ 1, and f, f', f'' such that for each i, w: on [0,1], f_i(w,.) has
    derivative f'_i(w,.) and f'_i(w,.) has derivative f''_i(w,.) (one-sided at the endpoints), with
    |f|, |f'|, |f''| ≤ C there. Let delta > 0 be real with delta ≤ N_i for all i. Put
    a = 1/pi + 1/(1-pi), A = C a, gamma_ij = |N(i) cap N(j)| (diagonal included, gamma_ii = N_i),
    L(W) = (1/n) sum_i (W_i - pi)(R_i + Q_i), R_i = f_i(1,pi)/pi + f_i(0,pi)/(1-pi),
    Q_i = sum_{j in N(i)} (f'_j(1,pi) - f'_j(0,pi))/N_j. Then under Ber(pi):
    E[(HT - tau_DIR - L)^2]
      ≤ 4 ( (A^2 + 4 a^2 C^2)/(n delta)
             + (A^2 + 10 a^2 C^2) (sum_{i,j} gamma_ij)/(n^2 delta^3) ).
- alias: lemma_2_ht_prob
  label: "Lemma 2"
  grade: weaker
  back_translation: |
    Let 0 < pi < 1, C ≥ 0, n ≥ 1, and f, f', f'' such that for each i, w: on [0,1], f_i(w,.) has
    derivative f'_i(w,.) and f'_i(w,.) has derivative f''_i(w,.) (one-sided at the endpoints), with
    |f|, |f'|, |f''| ≤ C there. Let delta > 0 be real with delta ≤ N_i for all i. Put
    a = 1/pi + 1/(1-pi), A = C a, gamma_ij = |N(i) cap N(j)| (diagonal included, gamma_ii = N_i),
    L(W) = (1/n) sum_i (W_i - pi)(R_i + Q_i), R_i = f_i(1,pi)/pi + f_i(0,pi)/(1-pi),
    Q_i = sum_{j in N(i)} (f'_j(1,pi) - f'_j(0,pi))/N_j. Then under Ber(pi), for every t > 0,
    Pr(|HT - tau_DIR - L| ≥ t) ≤ (4/t^2) ( (A^2 + 4 a^2 C^2)/(n delta)
      + (A^2 + 10 a^2 C^2) (sum_{i,j} gamma_ij)/(n^2 delta^3) ).
- alias: prop_3_sq
  label: "Proposition 3"
  grade: matched
  back_translation: |
    For every graph (isolated units allowed, X_i = 0 there), 0 ≤ pi ≤ 1, arbitrary functions
    alpha_i : R → R and numbers c_i with E[alpha_i(X_i)^2] ≤ c_i under Ber(pi):
    E[(sum_i (W_i - pi) alpha_i(X_i))^2] ≤ sum_i (pi(1-pi) + N_i) c_i.
- alias: prop_3
  label: "Proposition 3"
  grade: regularity
  back_translation: |
    Let 0 ≤ pi ≤ 1, m ≥ 1 real with m ≤ N_i for all i, K ≥ 0, and
    E[alpha_i(X_i)^2] ≤ K/N_i^2 for all i. Put S = (1/n) sum_i (W_i - pi) alpha_i(X_i). Under
    Ber(pi): E S = 0; E S^2 ≤ 2K/(n m); and for every t > 0, Pr(|S| ≥ t) ≤ 2K/(n m t^2).
- alias: thm_4_ht
  label: "Theorem 4"
  grade: weaker
  back_translation: |
    Fix 0 < pi < 1. For each n, a graph G_n on {1..n} and f_n, f'_n, f''_n in the smoothness class
    of lemma_2_ht with one constant C ≥ 0 for all n. Let rho_n > 0 (all n) with n rho_n → infinity,
    C' ≥ 0, c' > 0, and for all large n: sum_i N_i^4 ≤ C' n^5 rho_n^4 and N_i ≥ c' n rho_n for all i.
    Let V ≥ 0 and assume
    pi(1-pi) (1/n) sum_i (R_{n,i} + Q_{n,i})^2 → V,
    with R, Q as in lemma_2_ht. Let Z be any random variable with law N(0,V) (a point mass at 0 if
    V = 0). Then, the only randomness being W ~ Ber(pi)^n,
    sqrt(n) (HT_n - tau_DIR,n) → Z in distribution.
- alias: thm_4_bridge
  label: "Theorem 4"
  grade: side result
  back_translation: |
    For every graph, assignment and unit: M_i/N_i (0 if N_i = 0) = (sum_{j in N(i)} W_j)/max(1, N_i).
- alias: thm_4_psi
  label: "Theorem 4"
  grade: side result
  back_translation: |
    With no isolated unit, any real pi and any f, d: R_i + Q_i equals
    f_i(1,pi)/pi + f_i(0,pi)/(1-pi) + sum_{j in N(i)} (d_j(1) - d_j(0))/max(1, N_j),
    the upstream coefficient psi_i.
- alias: thm_4_hajek_var
  label: "Theorem 4: variance comparison"
  grade: side result
  back_translation: |
    For every probability space and square-integrable real random variables R, Q:
    Var(R+Q) + (E Q)^2 = Var R + 2 Cov(R,Q) + E[Q^2].
- alias: thm_4_hajek_le_ht
  label: "Theorem 4: variance comparison"
  grade: regularity
  back_translation: |
    For every probability space and square-integrable real random variables R, Q:
    Var(R+Q) + (E Q)^2 <= E[(R+Q)^2]  if and only if  (E Q)^2 <= (E[R+Q])^2.
- alias: sec_4_1_split
  label: "§4.1"
  grade: matched
  back_translation: |
    Define TOT(W) = (1/n) sum_i Y_i ((M_i + W_i)/pi - (N_i - M_i + 1 - W_i)/(1-pi)) and
    IND(W) = (1/n) sum_i Y_i (M_i/pi - (N_i - M_i)/(1-pi)).
    For every graph, any real pi, any outcomes Y_i(W) and every W: TOT = HT + IND.
- alias: sec_4_1_ind_unbiased
  label: "§4.1"
  grade: matched
  back_translation: |
    For 0 < pi < 1 and any outcomes Y that respect G: E[IND] = tau_IND under Ber(pi).
- alias: sec_4_1_tot_unbiased
  label: "§4.1"
  grade: matched
  back_translation: |
    For 0 < pi < 1 and outcomes Y that respect G, both: E[TOT] equals the derivative at s = pi of
    s → sum_W s^{#treated}(1-s)^{#control} (1/n) sum_i Y_i(W), and E[TOT] = tau_AOE under Ber(pi).
- alias: sec_4_1_anon
  label: "§4.1"
  grade: side result
  back_translation: |
    For anonymous outcomes f, any graph and 0 < pi < 1: E[TOT] = d/ds E_s[mean outcome] at s = pi,
    and E[IND] = tau_IND. No further conditions.
- alias: sec_4_1_derivative
  label: "§4.1"
  grade: matched
  back_translation: |
    Let T_i = number of treated and K_i = number of control units in {i} union N(i). Define
    Vhat(p) = (1/n) sum_i Y_i(W) (p/pi)^{T_i} ((1-p)/(1-pi))^{K_i}.
    For every real pi with pi != 0 and pi != 1, outcomes Y and assignment W, Vhat is differentiable
    at p = pi with derivative TOT(W).
- alias: prop_5_relabel
  label: "Proposition 5"
  grade: side result
  back_translation: |
    With A_i = sum_{j in N(i)} b_j: for any weights b, real pi and assignment,
    sum_i b_i (M_i - pi N_i) = sum_i A_i (W_i - pi).
- alias: prop_5_linear_variance
  label: "Proposition 5"
  grade: side result
  back_translation: |
    For 0 < pi < 1 and any b: under Ber(pi),
    Var( (1/(n pi(1-pi))) sum_i A_i (W_i - pi) ) = (sum_i A_i^2)/(n^2 pi(1-pi)).
- alias: prop_5_decomposition
  label: "Proposition 5"
  grade: side result
  back_translation: |
    Let pi != 0, 1, b_j = pi f_j(1,pi) + (1-pi) f_j(0,pi), alpha_i = f_i(1,pi) - f_i(0,pi),
    k = 1/(n pi(1-pi)). For anonymous outcomes and every W:
    IND = k sum_i A_i (W_i - pi) + k sum_i (W_i - pi) alpha_i (M_i - pi N_i)
          + k sum_i (f_i(W_i,X_i) - f_i(W_i,pi)) (M_i - pi N_i).
- alias: prop_5_counterexample
  label: "Proposition 5"
  grade: side result
  back_translation: |
    On the path 0 - 1 - 2, pi = 1/2, outcomes not depending on W with Y = (0,1,0), three facts:
    Var(IND) = 8/9; (sum_i (b_i N_i)^2)/(9 * 1/4) = 16/9; (sum_i (b_i N_i)^2)/9 = 4/9,
    where b = (0,1,0).
- alias: prop_5_complete_limit
  label: "Proposition 5"
  grade: counterexample
  back_translation: |
    For 0 < pi < 1 and any real c: with G_n the complete graph on n units and all outcomes
    constant c, Var(IND_n)/(n * 1^2) → c^2/(pi(1-pi)) as n → infinity.
- alias: prop_5_total_limit
  label: "Proposition 5"
  grade: counterexample
  back_translation: |
    For 0 < pi < 1 and any real c: with G_n the complete graph on n units and all outcomes
    constant c, Var(TOT_n)/(n * 1^2) -> c^2/(pi(1-pi)) as n -> infinity.
- alias: prop_5_limit_ne
  label: "Proposition 5"
  grade: side result
  back_translation: |
    For 0 < pi < 1 and c != 0: c^2/(pi(1-pi)) != c^2.
- alias: eq_cs_bound
  label: "Eq. CS_bound"
  grade: regularity
  back_translation: |
    For every probability space and square-integrable real random variables R, Q:
    Var R + 2 Cov(R,Q) + E[Q^2] <= Var R + 2 sqrt(Var R * E[Q^2]) + E[Q^2].
- alias: example_1
  label: "Example 1"
  grade: matched
  back_translation: |
    For any measure, any G : R x R -> R, maps U_i, U_j, any R, real pi, and
    f(w,x) = a(w) + b(x) pointwise (a and b random): f'(1,pi) = f'(0,pi) everywhere;
    Q_i = E[G(U_i,U_j)(f'(1,pi) - f'(0,pi))/g(U_j) | U_i], with g(u) the integral of G(u,t) over
    t in [0,1], is identically 0; and Var R + 2 Cov(R,Q_i) + E[Q_i^2] = Var R.
- alias: example_1_graph
  label: "Example 1"
  grade: side result
  back_translation: |
    For any graph and numbers d_j(w) with d_j(1) = d_j(0) for every j:
    Q_i = sum_{j in N(i)} (d_j(1) - d_j(0))/N_j = 0 for every i.
- alias: example_2_counterexample
  label: "Example 2"
  grade: counterexample
  back_translation: |
    Setup: finitely many cells with masses p, loadings a0, a, a community map com;
    G(c,d) = a0(c)a0(d) + 1{com c = com d} a(c)a(d); g(d) = sum_e p_e G(d,e);
    Q(c) = sum_d p_d G(c,d) phi(d)/g(d); abar0 = sum p a0; abar_k = sum_{com c = k} p_c a(c);
    Phi_k = sum_{com c = k} p_c phi(c).
    Instance: two cells of mass 1/2, one community, a0 = (1,0), a = (0,1), phi = (1,-1). Then
    (1/2) sum_c p_c Q(c)^2 = 1/2, while
    (sum p a0^2)/abar0^2 * (sum p phi)^2 + sum_c p_c (a(c)^2/abar_{com c}^2) Phi_{com c}^2 = 0.
- alias: example_2_repair
  label: "Example 2"
  grade: repair
  back_translation: |
    Types v in any probability space, finitely many measurable communities I_k; measurable
    loadings a0, a with values in [0,1]; G(u,v) = a0(u)a0(v) + 1{same community} a(u)a(v);
    g(v) = integral of G(v,.); phi integrable, and either phi >= 0 everywhere or phi <= 0 everywhere;
    E a0 > 0 and the integral of a over each I_k positive. With Q(u) the integral of
    G(u,v) phi(v)/g(v) over v,
    (1/2) E[Q^2] <= E[a0^2]/(E a0)^2 (E phi)^2
      + sum_k P(I_k) E[a^2 | I_k]/E[a | I_k]^2 (E[phi | I_k])^2.
- alias: example_2_bound
  label: "Example 2"
  grade: weaker
  back_translation: |
    Setup: finitely many cells with masses p, loadings a0, a, a community map com;
    G(c,d) = a0(c)a0(d) + 1{com c = com d} a(c)a(d); g(d) = sum_e p_e G(d,e);
    Q(c) = sum_d p_d G(c,d) phi(d)/g(d); abar0 = sum p a0; abar_k = sum_{com c = k} p_c a(c);
    Phi_k = sum_{com c = k} p_c phi(c).
    For any finite set of cells and community type K: Assume p, a0, a, phi all pointwise
    ≥ 0, abar0 > 0, and abar_k > 0 for every k in K. Then
    (1/2) sum_c p_c Q(c)^2 ≤ (sum p a0^2)/abar0^2 * (sum p phi)^2
                              + sum_c p_c (a(c)^2/abar_{com c}^2) Phi_{com c}^2.
- alias: prop_32_identity
  label: "Proposition 32"
  grade: side result
  back_translation: |
    For every probability space, square-integrable f1, f0 and 0 < pi < 1:
    pi(1-pi) Var(f1/pi + f0/(1-pi)) + Var(f1 - f0) = Var(f1)/pi + Var(f0)/(1-pi).
- alias: lemma_24
  label: "Lemma 24"
  grade: matched
  back_translation: |
    For every graph, 0 ≤ pi ≤ 1 and fixed numbers a_i: under Ber(pi),
    E[(sum_i (M_i - pi N_i) a_i)^2] = pi(1-pi) sum_i (sum_{j in N(i)} a_j)^2.
```

## Proof sketches

```yaml
- label: "Assumption 3"
  sketch: |
    The label is a definition, `anonOutcome`, so there is nothing to prove. `lw_respectsGraph`
    checks its main consequence: for `j ≠ i` with `j` not a neighbor of `i`, symmetry of the graph puts
    `i` outside `j`'s neighborhood, so changing `Wᵢ` changes neither `Wⱼ` nor the treated fraction
    `Mⱼ/Nⱼ` (`fracTreated_update_of_not_mem`), and the pair effect of `i` on `j` is zero.
- label: "Eq. HT_unb"
  sketch: |
    `hlw_ht_ade_unbiased` holds for arbitrary potential outcomes and independent Bernoulli
    assignment. It identifies `τ̄_DIR` with Causalean's expected average treatment effect
    (`ade_eq_EATE`) and applies `htEst_unbiased`. As in the paper, the point is that `Wᵢ` is independent
    of the other coordinates that move unit `i`'s outcome.
- label: "Proposition 1"
  sketch: |
    Direct part: take expectations of the second-order Taylor bound at `π`; the linear term
    vanishes and `E[(Mᵢ/Nᵢ − π)²] = π(1 − π)/Nᵢ` (`abs_ade_sub_le`, then the minimum-degree form).
    Indirect part: `abs_aie_sub_le` keeps only neighbor pairs, swaps the double sum
    (`sum_nbr_swap`), and approximates each pair effect of `i` on `j` by `d_j(Wⱼ)/Nⱼ` using a
    remainder-Lipschitz condition, with error of order `|Mⱼ/Nⱼ − π|/Nⱼ + 1/Nⱼ²`; summing over the
    `Nⱼ` neighbors and using `E|X| ≤ √(E X²)` gives `O(B/√Nⱼ)`. The paper instead writes the
    indirect effect as `E[Yᵢ(Mᵢ − πNᵢ)]` and expands `fᵢ`. The graphon limits are not proved.
- label: "Lemma 2"
  sketch: |
    `htEst_sub_ade_decomp` is the paper's seven-term identity: rewrite the HT summand, Taylor
    expand to second order with an exact remainder, subtract the expectation, and swap the sum in
    the second term (`lw_index_swap_of_nonempty`). The `O_p(δ)` bound does not bound those terms
    one by one as the paper does (Hanson–Wright and moment bounds). `E_htEst_remainder_sq_le`
    identifies the outcomes and linear coefficient with Park and Wager's (`fracTreated_eq_share`,
    `lw_psi_eq`) and applies their flip-bound argument `E_remHT_sq_le` (Efron–Stein,
    `lw_var_le_sum_flip`), which needs only two derivatives; Chebyshev gives
    `Pr_htEst_remainder_ge_le`. The Hájek line is not formalized.
- label: "Proposition 3"
  sketch: |
    Expand the square into pairs. Non-adjacent distinct pairs have mean zero because `Wᵢ` is
    independent of every other factor, diagonal terms equal `π(1 − π)E[αᵢ²]`, and adjacent pairs
    are bounded by `(E[αᵢ²] + E[αⱼ²])/2` (`E_sq_sum_dev_mul_frac_le`, using AM–GM where the paper
    uses Cauchy–Schwarz). With `E[αᵢ²] ≤ K/Nᵢ²` and every degree at least `m ≥ 1`, the average has
    mean zero and second moment at most `2K/(nm)`, and Chebyshev finishes.
- label: "Theorem 4"
  sketch: |
    For Horvitz–Thompson only, conditionally on the graph. With every degree positive, `Mᵢ/Nᵢ` is
    Park and Wager's share and `Rᵢ + Qᵢ` their coefficient `ψᵢ`, so
    `htEst_clt_of_tendsto_var` is `tendstoInDistribution_htPW_of_var`: an Efron–Stein bound makes
    the remainder negligible, a fourth-moment bound on `ψᵢ` gives Lyapunov's condition for the
    linear term, and Slutsky combines them. The variance limit is assumed, not identified with the
    graphon formula, and the degree condition on `∑ Nᵢ⁴` is stronger than the paper's second
    moment. The paper instead replaces `Qᵢ` by a graphon limit and treats i.i.d. averages.
- label: "Theorem 4: variance comparison"
  sketch: |
    Both results are algebra for square-integrable `R`, `Q` on a probability space.
    `lw_hajek_var_eq` expands the variance of the sum and writes `Var Q = E[Q²] − (EQ)²`, which turns
    `Var(R + Q) + (EQ)²` into `Var R + 2 Cov(R, Q) + EQ²`. `lw_hajek_le_ht_iff` rewrites `Var(R + Q)` as
    `E[(R + Q)²] − (E[R + Q])²`.
- label: "§4.1"
  sketch: |
    The split `τ̂ᵁ_TOT = τ̂ᴴᵀ + τ̂ᵁ_IND` is termwise algebra. Swapping the double sum over an
    undirected graph shows that `τ̂ᵁ_IND` is the HT estimator of the average indirect effect
    (`lw_uInd_eq_htAIE`), so `E_htAIE_eq_aie_of_respectsGraph` gives its unbiasedness, and adding
    the direct part with `deriv_bernPoly_const_eq_aoe` identifies the total effect with
    `d/dπ E_π[Ȳ]`. The derivative identity differentiates each reweighting factor in `π′` and
    evaluates at `π′ = π` (`lw_hasDerivAt_vHat`).
- label: "Proposition 5"
  sketch: |
    Swapping the double sum gives `∑ᵢ bᵢ(Mᵢ − πNᵢ) = ∑ᵢ Aᵢ(Wᵢ − π)` with `Aᵢ` the sum of the
    neighbors' `b` (`lw_sum_mul_nbrDev`); the printed proof uses `bᵢNᵢ` there and drops
    `1/(π(1 − π))`. The linear term then has variance `∑ Aᵢ²/(n²π(1 − π))`, and `lw_uInd_decomp`
    splits the estimator exactly. With constant outcomes `c` the linear term is the whole
    estimator, so on `Kₙ` the variance over `n` tends to `c²/(π(1 − π))`, not `c²`. The total
    estimator adds the direct term `bᵢ` to `Aᵢ` (`lw_var_uTot_const`) and has the same limit. A three-unit
    path shows the same gap at finite `n`. The general corrected limit is not formalized.
- label: "Eq. CS_bound"
  sketch: |
    `lw_cs_bound` applies the Cauchy–Schwarz inequality for the covariance (PaperLib's
    `covariance_sq_le_variance_mul`), bounds `Var Q` by `E[Q²]`, and takes square roots.
- label: "Example 1"
  sketch: |
    If `f(w, x) = a(w) + b(x)`, then `f′(1, π)` and `f′(0, π)` are both `b′(π)`, so the integrand
    in the conditional expectation that defines `Q` is zero, hence `Q = 0` and both extra terms of `V`
    vanish (`graphonQ_eq_zero_of_additive`). `lwQ_eq_zero_of_additive` is the same observation for the
    finite-graph coefficient.
- label: "Example 2"
  sketch: |
    The printed bound fails when `φ` changes sign: with two equal cells in one community,
    `a₀ = (1, 0)`, `a = (0, 1)` and `φ = (1, −1)`, the left side is `1/2` and the right side `0`
    (`exQ_sq_bound_fails_of_neg_phi`), because dropping a nonnegative term from the denominator `g(v)`
    only bounds the integrand when its numerator is nonnegative. With `φ ≥ 0`, `comDeg_eq` gives
    `g(v) = a₀(v)ā₀ + a(v)āₖ`, `comQ_nonneg_le` drops one term at a time under the integral, and
    `half_integral_comQ_sq_le_of_nonneg` squares with `(x + y)² ≤ 2(x² + y²)` and integrates community
    by community. The case `φ ≤ 0` follows by replacing `φ` with `−φ`.
- label: "Lemma 24"
  sketch: |
    Swap the double sum to write `∑ᵢ (Mᵢ − πNᵢ)aᵢ = ∑ᵢ (Ea)ᵢ(Wᵢ − π)` (`lw_sum_mul_nbrDev`);
    independence of the coins then gives second moment `π(1 − π)‖Ea‖²` exactly (`E_linForm_sq`),
    and the paper's `O_p` statement follows by Chebyshev.
- label: "Proposition 32"
  sketch: |
    Only the variance identity is proved. `lw_var_identity` expands the two variances of linear
    combinations of `f₁` and `f₀` into variances and a covariance, and the covariance terms cancel.
    Consistency of the plug-in estimator is not formalized.
```
