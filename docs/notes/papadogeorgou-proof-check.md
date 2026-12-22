# Proof check: Papadogeorgou, Song, Imbens & Mealli, "Causal inference when intervention units and outcome units differ" (arXiv:2507.20231)

Lean: `ExperimentLib/Papers/PapadogeorgouSongImbensMealli/` (namespace
`ExperimentLib.PSIM`). Sorry-free; `scripts/axcheck.sh` finds only `propext`, `Classical.choice`,
and `Quot.sound` behind every alias. Built by the
`ExperimentLib.Papers.PapadogeorgouSongImbensMealli.+` glob in `lakefile.toml`;
`ExperimentLib.lean` does not import it. `Paper.lean` indexes the numbered results by the
paper's numbering (`Paper.thm_1_b`, `Paper.prop_3`, `Paper.thm_5_counterexample`, ...). Python
mirror: `tests/test_exact_papadogeorgou.py` (exact `Fraction` enumeration of Bernoulli and
completely randomized designs).

Source: arXiv v1, LaTeX source (`~/data/experiment-lib/papers/2507.20231/tex/main.tex`),
licence CC BY-NC-ND 4.0. The paper numbers each environment with its own counter
(`\newtheorem{theorem}{Theorem}`, `\newtheorem{proposition}{Proposition}`, ...), so the results
are Theorems 1–5, Propositions 1–3, Corollary 1, Assumptions 1–2, Definitions 1–6, Remarks 1–3 and
Special Cases 1–12. The text after `\end{document}` (line 3150 on) is dead and was ignored.

Read from: LaTeX source (`~/data/experiment-lib/papers/2507.20231/tex/main.tex`). This outline was
backfilled from the LaTeX on 2026-12-21, after the Lean; the original check also read the LaTeX
source, as the Source paragraph above records. An independent re-derivation and a back-translation
of the Lean were done the same day, and their corrections are in this version.

## Summary

The all-or-none and stochastic-intervention theorems are correct as printed: unbiasedness and the
exact variances (Theorems 1 and 3), the conservative variance estimators (Propositions 1–3, with
equality in Proposition 1 when every pair can be jointly at `a`), the claims about which terms can be
dropped, the status-quo variance remark, the consistency theorem for `Ŷ(a)` (Theorem 2) and its Bernoulli corollary (Corollary 1, including
`κ` = number of overlapping pairs).

Three findings:

1. **Theorem 5 (the `+K` estimator) is wrong for `K ≥ 2`.** The weight `ρ_m` counts the ways to
   choose the outside controls with `N^c_m` of the target vector; the count belongs to the source
   vector `w^{*k}`. Counterexample: complete randomization of one treated unit among three, an
   outcome unit connected to one of them, `K = 2`: the printed estimator has mean `(5/3) Y(1)`
   while `E Ȳ^{+2} = Y(1)`. This holds under the reading that `N^c_m` is the control count of the
   argument `w`, which is the paper's own definition, the proof's last display and the form
   Special Cases 11 and 12 specialize. With the source count the estimator is unbiased under the paper's own
   assumptions; for `K = 1` the two weights agree, so Special Cases 11 and 12 stand.
2. **Theorem 4's proof has a false step; the theorem holds.** The proof bounds
   `∑_{w,w'} |r − 1| h h'` by `Γ_{mm'} = E[|r − 1| h h'/(π π')] = ∑ r |r − 1| h h'`, which fails
   where `r < 1`, in particular where `π_{mm'} = 0`. The theorem survives with constant 2:
   `Var Ŷ_h ≤ 2B²(MΔ + κΓ*)/M²`. The negative covariances are bounded by the positive ones because
   the variance of the IPW estimator with outcomes `|Y|` (that is, `M⁻¹ ∑_m |X_m|` when `h ≥ 0`)
   is non-negative.
3. **Two remarks are off (minor).** The prose after Theorem 4 says its correlation condition
   "reverts" to Theorem 2's for point masses. It does not: for a point mass `Γ = r|r − 1|`, not
   `|r − 1|`, and neither condition implies the other. (The positivity condition does revert.)
   Remark 3's bound `d_o ≥ N/M` needs every intervention unit to be connected to some outcome unit.

All three findings rest on Lean counterexamples; the exact Python test repeats them. Two further
observations about the prose, on Remark 3's "required" and on the necessity claim after Theorem 5,
are listed after the findings with the evidence each rests on.

## Paper outline

Statements are copied by line range from `main.tex`, with TeX comments removed. Entries with a
section number in the label are unnumbered definitions that the results inherit.

```yaml
estimand: "overline Y(a), tau^aon, tau^sq_a, overline Y_{h_alpha}, tau(alpha, alpha'), and overline\
  \ Y^{+K}"
settings:
  finite-design:
    random: "the assignment vector W of the intervention units"
    fixed: "the bipartite graph and the potential outcomes of the outcome units; N and M"
    law: "a known design pi on {0,1}^N"
    results:
    - "Theorem 1(a)"
    - "Theorem 1(b)"
    - "Theorem 1(c)"
    - "Remark 1"
    - "Proposition 1"
    - "Remark after Propositions 1 and 2"
    - "Remark 2"
    - "Theorem 3(a)"
    - "Theorem 3(b)"
    - "Theorem 3(c)"
    - "Proposition 2"
    - "Proposition 3"
    - "Example after Definition 6"
    - "Special Case 9"
  sequence:
    random: "W_s under pi_s, separately for each s"
    fixed: "the graph G_s and bounded potential outcomes, for each s"
    law: "a sequence of designs pi_s with M_s tending to infinity; Bernoulli(p) with p fixed in Corollary\
      \ 1 and Remark 3"
    results:
    - "Theorem 2"
    - "Corollary 1"
    - "Remark 3"
    - "Theorem 4"
    - "Remark after Theorem 4"
  fixed-treated-count:
    random: "W; the estimand overline Y^{+K} is random through W"
    fixed: "the graph, the potential outcomes, N^t and N^c"
    law: "a design that treats exactly N^t of N units, with upward-closed local supports; complete\
      \ randomization in Special Case 12"
    results:
    - "Theorem 5"
    - "Special Case 11"
    - "Special Case 12"
  sharp-null:
    random: "W"
    fixed: "outcomes, which do not depend on the assignment under H_0"
    law: "a known design pi"
    results:
    - "§3 randomization tests"
results:
- label: "Setup (§2)"
  kind: "definition"
  source: "own"
  statement: |
    The setting we consider is characterized by the presence of two populations. The first population is composed of $N$ \textit{intervention} units (also referred to as  \textit{diversion} units in the literature \citep{Harshawetal2023}), $\caln = \{1, 2, \dots, N\}$, where unit  $n \in \caln$ is eligible to receive a treatment.
    For most of the discussion we focus on the case with a binary treatment, $W_n\in{\cal W}=\{0,1\}$,
    with $W_n = 1$ denoting that intervention unit $n$ receives the active treatment level, and $W_n = 0$  denoting that it receives the control level.
    $\mathbf{W}\in {\cal W}^N$ denotes the $N$-vector of treatment assignments.
    We denote the set of indices for the treated units as $\caln^t = \{n \in \caln: W_n = 1\}$ and the set of indices for the control units as $\caln^c = \caln \setminus \caln^t$.

    The second population is composed of $M$ \textit{outcome} units, $\mathcal{M} = \{1, 2, \dots, M\}$. Outcomes for these outcome units may be affected by the treatments applied to the intervention units.\footnote{As a trick to remember notation: we use variations of the letter \textit{n} for i\textit{\textbf{n}}terventional units, and variations of the letter \textit{m} for outco\textit{\textbf{m}}e units. We use calligraphic notation for sets, capital notation for the number of units in a set, and lower-case notation for a unit.}
    At the most  general level an outcome unit $m$ could be influenced by the treatment level assigned to all $N$ intervention units. Then, the outcome unit $m$ has $2^N$ potential outcomes $Y_m(\bm w) \in \mathbb{R}$, for $\bm w \in {\cal W}^N$. The potential outcomes for all outcome units under the $N$-component treatment vector $\bm w$ is denoted by the $M$-component vector $\bm Y(\bm w) = (Y_1(\bm w), Y_2(\bm w), \dots, Y_M(\bm w)) \in \mathbb{R}^M$.

    We focus on the setting where the dependence of the potential outcomes on the treatments of the intervention units is restricted through a bipartite graph.
    We assume there exists a bipartite graph $\calg$ with two sets of nodes, the intervention units $\caln$ and the outcome units $\calm$, and edges which can only exist between an intervention and an outcome unit. Then, this graph can be described by $\calg = \{ \caln, \calm, A\}$ where $A$ is an $N \times M$ binary matrix, $A_{nm} = 1 $ if nodes $n, m$ are connected with respect to $\calg$, and $A_{nm} = 0$ otherwise. We consider  the graph $\calg$  a fixed quantity that characterizes the populations. An example is given in \cref{fig:full_graph}. We do not assume that we know the strength of the connection between nodes, often described through a weighted adjacency matrix, but only the existence of a connection between an outcome and an intervention unit (\iteg, \cite{zigler2023air, pouget-abadie_variance_2019}).
  inherits: []
  depends_on: []
  readings: []
- label: "Definition 1"
  kind: "definition"
  source: "own"
  statement: |
    \begin{definition}{\sc (Intervention Set for Outcome Unit $m$)}
    Let $\caln_m = \{n \in \caln: A_{nm} = 1\}$ be the intervention set for unit $m$, that is, the set of indices of interventional units that are connected to outcome unit $m$ through $\cal G$. Let also $N_m$ denote the size of the intervention set of outcome unit $m$, as $N_m = |\caln_m|$.
    \label{def:interventional_set}
    \end{definition}

    Given an intervention set $\caln_m$, let  $\bm w_{\caln_m}$ denote the subvector
    of the treatment vector $\bm w \in \calw^N$
  inherits: []
  depends_on:
  - "Setup (§2)"
  readings: []
- label: "Definition 2"
  kind: "definition"
  source: "own"
  statement: |
    \begin{definition}{\sc (Outcome Set for Intervention Unit $n$)}
    The outcome set for intervention unit $n$, denoted by
     $\calm_n = \{m \in \calm: A_{nm} = 1\}$,  is the set of indices of outcome units that are connected to intervention unit $n$ through $\calg$.
    \label{def:outcome_set}
    \end{definition}
  inherits: []
  depends_on:
  - "Setup (§2)"
  readings: []
- label: "Definition 3"
  kind: "definition"
  source: "own"
  statement: |
    \begin{definition}{\sc (Consistent Experience for Outcome Unit $m$)}
    Given assignment vectors $\bm w, \bm w'$, an outcome unit $m$ has a consistent experience if $w_n=w_n'$ for all $n$ such that $A_{nm}=1$; that is, if $\bm w_{\caln_m} = \bm w'_{\caln_m}$.
    \label{def:constant_experience}
    \end{definition}
  inherits: []
  depends_on:
  - "Definition 1"
  readings: []
- label: "Assumption 1"
  kind: "assumption"
  source: "own"
  statement: |
    \begin{assumption}[{\sc B-SUTVA: Bipartite Stable Unit Treatment Value Assumption}]
    If the assignment vectors $\bm w, \bm w' \in \{0, 1\}^N$ provide unit $m$ a consistent experience, it holds that $Y_m(\bm w) = Y_m(\bm w')$. Then, potential outcomes for unit $m$ can be denoted using only the treatment level of its intervention set as $Y_m(\bm w_{\caln_m}$).
    \label{ass:b-sutva}
    \end{assumption}
  inherits: []
  depends_on:
  - "Definition 1"
  - "Definition 3"
  readings: []
- label: "Definition 4"
  kind: "definition"
  source: "own"
  statement: |
    \begin{definition}{\sc (total and average experience)}
    Given an observed assignment vector $\bm W$, the total experience for an outcome unit $m$ is
    \[
    {W}_m^{tot}=\sum_{n=1}^N A_{nm} W_n,
    \]
    and the average experience for an outcome unit $m$ is

    \[
    \overline{W}_m=\frac{1}{N_m} \sum_{n=1}^N A_{nm} W_n.
    \]
    \end{definition}
  inherits: []
  depends_on:
  - "Definition 1"
  readings: []
- label: "Estimands: all-or-none and status quo (§4)"
  kind: "definition"
  source: "own"
  statement: |
    Define the average potential outcome under treatment vector $\bm w$ as
    \begin{equation}
    \overline Y(\bm w) = \frac{1}{M}\sum_{m = 1}^M Y_m(\bm w).
    \label{eq:y_estimand_general_w}
    \end{equation}

    we define the \emph{all-or-none} causal effect as the difference in the average potential outcome when everyone is treated versus when nobody is treated as
    \begin{equation}
    \tau^\textrm{aon} = \overline Y(\bm 1_N) - \overline Y(\bm 0_N) =
    \frac{1}{M} \sum_{m = 1}^M Y_m(\bm 1_N) -
    \frac{1}{M} \sum_{m = 1}^M Y_m(\bm 0_N),
    \label{eq:tau_estimand_all_or_nothing}
    \end{equation}

    It is often also of interest to study the effect of the realized treatment versus withholding treatment from everyone, defined as
    \begin{equation}
    \tau^\textrm{sq}_1 = \overline Y(\bm W) - \overline Y(\bm 0_N).
    \label{eq:tau_estimand_status_quo}
    \end{equation}

    \begin{equation}
    \tau^\textrm{sq}_0 = \overline Y(\bm 1_N) - \overline Y(\bm W).
    \label{eq:tau_estimand_status_quocontrol}
    \end{equation}
  inherits:
  - "Assumption 1"
  depends_on:
  - "Setup (§2)"
  readings: []
- label: "Estimands: stochastic interventions (§4)"
  kind: "definition"
  source: "own"
  statement: |
    We start by defining a stochastic intervention. For outcome unit $m \in \calm$, we hypothesize a distribution $h_{m,\alpha}: \calw^{N_m} \mapsto [0, 1]$ with parameter $\alpha$ over the treatment assignment of its intervention set, $\caln_m$.
    We define the average outcome for unit $m$ under this hypothesized assignment on its intervention set, as
    \begin{equation*}
    \overline Y_{m, h_{m,\alpha}}
    = \sum_{\bm w_{\caln_m} \in \calw^{N_m}} Y_m(\bm w_{\caln_m}) h_{m,\alpha}(\bm w_{\caln_m}).
    \label{eq:stochastic_outcome_m}
    \end{equation*}
    Then, under stochastic interventions for all the outcome units, we define the average outcome in the population for the collective stochastic intervention $h_\alpha = (h_{1, \alpha}, h_{2, \alpha}, \dots, h_{M, \alpha})$ as
    \begin{equation}
    \overline Y_{h_\alpha} =
    \frac1M \sum_{m = 1}^M \overline Y_{m, h_{m,\alpha}}.
    \label{eq:stochastic_outcome}
    \end{equation}
    We define the causal effect of switching the hypothetical distribution from parameter $\alpha$ to $\alpha'$ as
    \begin{equation}
    \tau(\alpha, \alpha') = \overline Y_{h_{\alpha'}} - \overline Y_{h_\alpha}.
    \label{eq:stochastic_effect}
    \end{equation}
  inherits:
  - "Assumption 1"
  depends_on: []
  readings: []
- label: "Definition 5"
  kind: "definition"
  source: "own"
  statement: |
    \begin{definition} \label{def:implied_trt_strategy}
    Let $\pi: \mathcal{W}^N \mapsto [0,1]$ describe a distribution over the treatment assignment of all intervention units, and let $\mathcal{S} \subset \caln$ be a subset of size $S$. Then, the implied distribution over the treatment assignment of units in $\mathcal{S}$ is denoted by
    $\pi_{\mathcal{S}}: \mathcal{W}^{S} \mapsto [0,1]$. For $\bm a_{\mathcal{S}} = (a_1, a_2, \dots, a_S) \in \mathcal{W}^{S}$, $\pi_{\mathcal{S}}(\bm a_{\mathcal{S}})$ describes the probability of assigning treatment levels $\bm a_{\mathcal{S}}$ over the units in $\mathcal{S}$, and it is defined as
    \[
    \pi_{\mathcal{S}}(\bm a_{\mathcal{S}}) =
    \sum_{\substack{\bm w \in \mathcal{W}^N \\
    \bm w_{\mathcal{S}} = \bm a_{\mathcal{S}}}} \pi(\bm w).
    \]
    \end{definition}
  inherits: []
  depends_on: []
  readings: []
- label: "Definition 6"
  kind: "definition"
  source: "own"
  statement: |
    \begin{definition}[Implementable policies]
    A stochastic intervention $h_\alpha = (h_{1, \alpha}, h_{2,\alpha}, \dots, h_{M, \alpha})$ is an implementable policy if there exists distribution $g_\alpha: \calw^N \mapsto [0,1]$ over the treatment assignment of all intervention units whose implied distribution over $\caln_m$ is $h_{m,\alpha}$ for all $m \in \calm$, i.e.,
    \[
    h_{m, \alpha}(\bm a_{\caln_m}) = \sum_{\substack{\bm w \in \calw^N \\ \bm w_{\caln_m} = \bm a_{\caln_m}}} g_\alpha(\bm w) ,
    \quad
    \forall m \in \calm, \text{ and } \bm a_{\caln_m} \in \calw^{N_m}.
    \]
    \end{definition}

    For an implementable policy, the average effect over the population of outcome units in \cref{eq:stochastic_outcome} can also be written as
    \[
    \overline Y_{h_\alpha}
    = \sum_{\bm w \in \calw^N} \Big( \frac1M \sum_{j = 1}^m Y_j(\bm w) \Big) h_\alpha(\bm w)
    =
    \sum_{\bm w \in \calw^N} \overline Y(\bm w) h_\alpha(\bm w),
    \]
    where $\overline Y(\bm w)$ is defined in \cref{eq:y_estimand_general_w}.
  inherits: []
  depends_on:
  - "Estimands: stochastic interventions (§4)"
  - "Definition 5"
  readings:
  - choice: "The display after the definition sums over j = 1..m and weights by h_alpha(w), which\
      \ is defined on intervention sets only."
    reading: "The inner sum is M^{-1} sum_{j=1}^{M} Y_j(w) and the weight is g_alpha(w) from the\
      \ definition."
    evidence: "The text says the inner average is the one in eq. (y_estimand_general_w), and only\
      \ g_alpha is a distribution on W^N."
- label: "Example after Definition 6"
  kind: "result"
  source: "own"
  statement: |
    The estimands in all of these special cases can provide interesting and useful insights on how treatment effects manifest and propagate across units. However, they do not necessarily provide an {\it implementable} policy over the whole population of intervention units. The reason is that stochastic interventions across different outcome units can impose different, non-compliant information on the treatment assignment of the complete set of intervention units. As an example, consider outcome units $m, m'$ that share at least one intervention unit, $\caln_m \cap \caln_{m'} \neq \emptyset.$ Assume that a stochastic intervention for $m$ specifies that its intervention set is fully treated, whereas the stochastic intervention on $m'$ specifies that its intervention set is fully under control. Then, there is no implementable policy over the whole set of intervention units that would satisfy both. Even though this is an extreme example, similar issues arise under stochastic interventions that are not point-mass distributions, such as in \cref{case:stochastic_CR} of completely randomized experiments when intervention sets are of different sizes, or in \cref{case:stochastic_keyassociated} in the presence of units with different key-associated intervention units.
  inherits: []
  depends_on:
  - "Definition 6"
  readings:
  - choice: "The example is printed in the paragraph before Definition 6, not after it."
    reading: "If two intervention sets intersect and h_m is the point mass at all treated and h_m'\
      \ the point mass at all control, then no g has both as marginals."
    evidence: "The label is the one in Paper.lean; the text is the paragraph that introduces Definition\
      \ 6."
- label: "Special Case 9"
  kind: "result"
  source: "own"
  statement: |
    \begin{specialcase}[The Bernoulli allocation is an implementable policy]
    The Bernoulli allocation in \cref{case:stochastic_Bernoulli} is an implementable policy with $g_\alpha(\bm w) = \prod_{n \in \caln} \alpha^{w_n}(1 - \alpha)^{1 - w_n}$.
    \end{specialcase}
  inherits: []
  depends_on:
  - "Definition 6"
  readings: []
- label: "Estimand: +K (§4)"
  kind: "definition"
  source: "own"
  statement: |
    Define the average potential outcome on all outcome units if, out of the control units  $\caln^c$, $K$ were to be randomly chosen to be treated as
    \[
    \overline Y^\textrm{+K}=\frac{1}{\binom{N^c}{K}}\sum_{\bm n }
    \frac1M \sum_{m\in{\cal M}} Y_m(\bm W+e_{\bm n}),
    \]
    where $\bm n = (n_1, n_2, \dots, n_K)$ is a vector of distinct control units $n_i \in \caln^c$ with $n_i \neq n_{i'}$, and $e_{\bm n}$ is the $N$-vector with all elements equal to 0 other than the ones in $\bm n$ which are equal to one.
    For example, for $K = 1$ we have:
    \[
    \overline Y^\textrm{+1}=\frac{1}{N^c}\sum_{n \in \caln^c}
    \frac1M \sum_{m\in{\cal M}} Y_m(\bm W+e_{\bm n}),
    \]
    where $e_n$ is the vector of all zeros, except for the $n^{th}$ element which is equal to 1.
    Then, the effect of intervening on additional  $K$  units  is defined as
    \[
    \tau^\textrm{+K}=\overline Y^\textrm{+K} -
    \frac1M \sum_{m \in \calm} Y_m(\bm W).
    \]
    These effects, as the status quo estimands, are random estimands from a design-based perspective \citep{sekhon2020inference}, because they depend on the random $\bm W$.
  inherits:
  - "Assumption 1"
  depends_on: []
  readings:
  - choice: "The sum over vectors n of distinct control units could run over ordered tuples, while\
      \ the divisor is binom(N^c, K)."
    reading: "n ranges over the K-element subsets of the controls."
    evidence: "Only then is the expression an average; the proof of Theorem 5 counts subsets with\
      \ binomial coefficients."
- label: "Notation (§5)"
  kind: "definition"
  source: "own"
  statement: |
    For two outcome units $m$ and $m'$ we  use $\pi_{\caln_m, \caln_{m'}}(\bm a, \bm b) = \pi(\bm W_{\caln_m} = \bm a, \bm W_{\caln_{m'}} = \bm b)$ to denote the probability that the intervention set of outcome unit $m$ receives treatment $\bm a$ and the intervention set of outcome unit $m'$ receives treatment $\bm b$, simultaneously, under the experimental design. If the two outcome units have overlapping intervention sets and $\bm a, \bm b$ specify a different assignment for at least one of their common units, this probability will be equal to 0. We also use $\bm a_k$ denote the vector of length $k$ repeating the value $a$, $\bm a_k = (a, a, \dots, a)$.

    Furthermore, we use $\sum\limits_{m, m'} = \sum\limits_{m = 1}^M \sum\limits_{m' = 1}^M$ to denote the sum over all pairs of outcome units, and $\sum\limits_{m \neq m'} = \sum\limits_{m = 1} ^ M \sum\limits_{\substack{m' = 1 \\ m' \neq m}}^M$ to denote the double summation over all {\it ordered} pairs of distinct outcome units.
    Similarly, we use $\sum\limits_{\bm w_{\caln_m} \neq \bm w_{\caln_m}'}$ to denote the double summation over ${\bm w_{\caln_m} \in \calw^{N_m}}$ and
    $\bm w_{\caln_m}' \in \calw^{N_m} \setminus \{ \bm w_{\caln_m} \}$
    and $ \sum\limits_{\bm w_{\caln_m}, \bm w_{\caln_{m'}}}$ to denote the double summation over $\bm w_{\caln_m} \in \calw^{N_m}$ and $\bm w_{\caln_{m'}} \in \calw^{N_{m'}}$. We note that {\footnotesize $\displaystyle \sum_{m \neq m'}$} includes each pair of distinct outcome units {\it twice} (for example $(m,m') = (1,2)$ and $(m,m')=(2,1)$), and similarly for {\footnotesize $\displaystyle \smashoperator{ \sum_{\bm w_{\caln_m} \neq \bm w_{\caln_m}'} }$}.
  inherits: []
  depends_on:
  - "Definition 5"
  readings: []
- label: "Estimators: all-or-none and status quo (§5)"
  kind: "definition"
  source: "own"
  statement: |
    Estimating $\overline Y(\bm 0_N), \overline Y(\bm 1_N)$ would suffice for estimating both the all-or-none effect $\tau$ in \cref{eq:tau_estimand_all_or_nothing} and the status quo effects $\tau_0^{sq}$ and  $\tau_1^{sq}$ in \cref{eq:tau_estimand_status_quo} and \cref{eq:tau_estimand_status_quocontrol} (since $\overline Y(\bm W)$ is the observed average outcome).

    To do so, we consider a weighting estimator, where the weight for each outcome unit involves the probability of the realized treatment for the unit's intervention set.
    Since $\pi$ denotes the treatment assignment over all interventional units, $\pi_{\caln_m}: \calw^{N_m} \mapsto [0, 1]$ is the implied strategy on the intervention set of outcome unit $m \in \calm$, according to \cref{def:implied_trt_strategy}.
    Consider estimators for the average potential outcomes defined as
    \begin{equation}
    \widehat Y(\bm 0_N) =
    \frac1M \sum_{m = 1}^M
    \frac{I(\bm W_{\caln_m} = \bm 0_{N_m})}
    {\pi_{\caln_m}(\bm W_{\caln_m})}
    Y_m,
    \quad \text{and} \quad
    \widehat Y(\bm 1_N) =
    \frac1M \sum_{m = 1}^M
    \frac{I(\bm W_{\caln_m} = \bm 1_{N_m})}
    {\pi_{\caln_m}(\bm W_{\caln_m})}
    Y_m,
    \label{eq:forwards_estimator}
    \end{equation}
    where $I(\bm W_{\caln_m} = \bm 0_{N_m})$ is the indicator that all elements in $\bm W_{\caln_m}$ are equal to zero, and
    $I(\bm W_{\caln_m} = \bm 1_{N_m})$ is the indicator that all elements in $\bm W_{\caln_m}$ are equal to one. Consider also estimators of the all-or-none or status quo effects that are defined as
    $\widehat \tau^\text{aon} = \widehat Y(\bm 1_N) - \widehat Y(\bm 0_N)$, $\widehat \tau_1^\text{sq} = \overline Y - \widehat Y(\bm 0_N)$, and $\widehat \tau_0^\text{sq} = \widehat Y(\bm 1_N) - \overline Y$, where $\overline Y = M^{-1} \sum_m Y_m$ is the average observed outcome.
  inherits: []
  depends_on:
  - "Definition 5"
  - "Estimands: all-or-none and status quo (§4)"
  readings: []
- label: "Theorem 1(a)"
  kind: "result"
  source: "own"
  statement: |
    \begin{theorem}
    Assume that $\pi$ is a treatment allocation strategy with $\pi_{\caln_m}(\bm 0_{N_m}) > 0$ and $\pi_{\caln_m}(\bm 1_{N_m}) > 0$ for all $m \in \calm$. Then, for $\bm a = \bm 0_N, \bm 1_N$ and $\bm a_{N_m} = \bm 0_{N_m}, \bm 1_{N_m}$ , we have
    \begin{enumerate}[leftmargin=*,label=(\alph*)]

    \item \label{item:bias_yhat}

    $\E \Big[ \widehat Y(\bm a) \Big] = \overline Y(\bm a)$. As a result,
    $\widehat \tau^\text{aon}$, $\widehat \tau_1^\text{sq}$ and $\widehat \tau_0^\text{sq}$ are unbiased for $\tau^\text{aon}$, $\tau_1^\text{sq},$ and $\tau_0^\text{sq}$, respectively.
  inherits:
  - "Assumption 1"
  depends_on:
  - "Estimators: all-or-none and status quo (§5)"
  readings: []
- label: "Theorem 1(b)"
  kind: "result"
  source: "own"
  statement: |
    \begin{theorem}
    Assume that $\pi$ is a treatment allocation strategy with $\pi_{\caln_m}(\bm 0_{N_m}) > 0$ and $\pi_{\caln_m}(\bm 1_{N_m}) > 0$ for all $m \in \calm$. Then, for $\bm a = \bm 0_N, \bm 1_N$ and $\bm a_{N_m} = \bm 0_{N_m}, \bm 1_{N_m}$ , we have
    \begin{enumerate}[leftmargin=*,label=(\alph*)]

    \item \label{item:var_y0_y1}
    $\displaystyle \Var \Big[ \widehat Y(\bm a) \Big] = \frac1{M^2}
    \smashoperator{\sum_{m, m'}}
    c_{m,m'}
    \frac{Y_m(\bm a_{N_m})Y_{m'}(\bm a_{N_{m'}})} {\pi_{\caln_m}(\bm a_{N_m}) \pi_{\caln_{m'}}(\bm a_{N_{m'}})}
    $,
    where $c_{m, m'}$ is equal to $\pi_{\caln_m \cup \caln_{m'}}(\bm a_{|\caln_m \cup \caln_{m'}|}) - $ $ \pi_{\caln_m}(\bm a_{N_m}) \pi_{\caln_{m'}}(\bm a_{N_{m'}})$.
    For $m = m'$, $c_{m, m'}$ simplifies to $c_{m, m} = \pi_{\caln_m}(\bm a_{N_m}) \left( 1 - \pi_{\caln_m}(\bm a_{N_m}) \right)$.
  inherits:
  - "Assumption 1"
  depends_on:
  - "Estimators: all-or-none and status quo (§5)"
  - "Notation (§5)"
  readings: []
- label: "Theorem 1(c)"
  kind: "result"
  source: "own"
  statement: |
    \begin{theorem}
    Assume that $\pi$ is a treatment allocation strategy with $\pi_{\caln_m}(\bm 0_{N_m}) > 0$ and $\pi_{\caln_m}(\bm 1_{N_m}) > 0$ for all $m \in \calm$. Then, for $\bm a = \bm 0_N, \bm 1_N$ and $\bm a_{N_m} = \bm 0_{N_m}, \bm 1_{N_m}$ , we have
    \begin{enumerate}[leftmargin=*,label=(\alph*)]

    \item \label{item:var_aon}
    $\Var \left( \widehat \tau^\text{aon} \right) = \Var \Big[ \widehat Y(\bm 0_N) \Big] + \Var \Big[ \widehat Y(\bm 1_N) \Big] - 2 \mathrm{Cov}\Big[ \widehat Y(\bm 0_N), \widehat Y(\bm 1_N) \Big]$, where $M^2 \mathrm{Cov}\Big[ \widehat Y(\bm 0_N), \widehat Y(\bm 1_N) \Big]$ is equal to
    \begin{align*}
    \smashoperator{\sum_{\substack{m, m': \\ \pi_{\caln_m, \caln_{m'}}(\bm 0_{N_m}, \bm 1_{N_{m'}}) \neq 0}}}
        \left[ \pi_{\caln_m, \caln_{m'}}(\bm 0_{N_m}, \bm 1_{N_{m'}}) - \pi_{\caln_m}(\bm 0_{N_m}) \pi_{\caln_{m'}}(\bm 1_{N_{m'}}) \right] \frac{Y_m(\bm 0_{N_m}) Y_{m'}(\bm 1_{N_{m'}})}{\pi_{\caln_m}(\bm 0_{N_m}) \pi_{\caln_{m'}}(\bm 1_{N_{m'}})}
        \ &- \\[-5pt] \smashoperator{\sum_{\substack{m, m': \\ \pi_{\caln_m, \caln_{m'}}(\bm 0_{N_m}, \bm 1_{N_{m'}}) = 0}}}
        Y_m(\bm 0_{N_m}) & Y_{m'}(\bm 1_{N_{m'}}).
    \label{eq:cov_aon}
    \end{align*}
    \end{enumerate}
    \label{theorem:unbiasedness}
    \end{theorem}
  inherits:
  - "Assumption 1"
  depends_on:
  - "Theorem 1(b)"
  - "Notation (§5)"
  readings: []
- label: "Remark 1"
  kind: "result"
  source: "own"
  statement: |
    \begin{remark}
       A necessary condition for $\pi_{\caln_m, \caln_{m'}}(\bm 0_{N_m}, \bm 1_{N_{m'}}) \neq 0$ in the variance of the all-or-none estimator is that the two units $m$ and $m'$ have non-overlapping intervention sets.
       If the experimental design specifies that the treatment assignment is independent for the non-overlapping intervention sets of two outcome units (a condition satisfied by, for example, a Bernoulli design), then
       the corresponding term in \cref{theorem:unbiasedness}\ref{item:var_aon} would be equal to zero, and the pair would not contribute to the covariance term.
    \end{remark}
  inherits:
  - "Assumption 1"
  depends_on:
  - "Theorem 1(c)"
  readings: []
- label: "Estimators: variance of the all-or-none estimators (§5)"
  kind: "definition"
  source: "own"
  statement: |
    These theoretical design-based variances involve products of potential outcomes for the same or different outcome units, under the same or different treatment assignments on their intervention sets. When these variances involve products of potential outcomes that are possible to observe simultaneously, simple inverse weighting estimators for the variance can be used. However, as we discuss in \cref{sec:application}, in the presence of interference and complex experimental designs, positivity assumptions are often violated. For this reason, we propose variance estimators that are conservative when pairs of units cannot simultaneously experience a given treatment on their intervention sets \citep{aronow2013conservative}. Specifically, for the variance of the average potential outcome, we define the estimator
    \begin{align*}
    \widehat \Var \left[ \widehat Y(\bm a) \right] &= \frac1{M^2} \Bigg[ \sum_{m = 1}^M
    \frac{I(\bm W_{\caln_m} = \bm a_{N_m})}
    {\pi_{\caln_m}(\bm a_{N_m})^2}
    \left( 1 - \pi_{\caln_m}(\bm a_{N_m}) \right) Y_m^2 + \\
    & \hspace{40pt} + \ \
    \smashoperator{\sum_{\substack{m \neq m': \\ \pi_{\caln_m \cup \caln_{m'}}(\bm a_{|\caln_m \cup \caln_{m'}|}) \neq 0}}} \ \
    \frac{
    I(\bm W_{\caln_m \cup \caln_{m'}} = \bm a_{|\caln_m \cup \caln_{m'}|})}
    {
    \pi_{\caln_m}(\bm a_{N_m}) \pi_{\caln_{m'}}(\bm a_{N_{m'}})
    }
    \left(1 -
    \frac{\pi_{\caln_m}(\bm a_{N_m}) \pi_{\caln_{m'}}(\bm a_{N_{m'}})}{\pi_{\caln_m \cup \caln_{m'}}(\bm a_{|\caln_m \cup \caln_{m'}|})} \right)
    Y_m Y_{m'} \\
    & \hspace{40pt} + \ \ \frac12 \ \
    \smashoperator{\sum_{\substack{m \neq m': \\ \pi_{\caln_m \cup \caln_{m'}}(\bm a_{|\caln_m \cup \caln_{m'}|}) = 0}}} \ \
    \left(
    \frac{I(\bm W_{\caln_m} = \bm a_{N_m}) Y_m^2}{\pi_{\caln_m}(\bm a_{N_m})} +
    \frac{I(\bm W_{\caln_{m'}} = \bm a_{N_{m'}}) Y_{m'}^2}{\pi_{\caln_{m'}}(\bm a_{N_{m'}})}
    \right)
    \Bigg].
    \end{align*}
    Similarly, we introduce the following estimator for the variance of the all-or-none estimator
    \begin{align*}
    \widehat \Var\left( \widehat \tau^\text{aon} \right) &=
    \widehat \Var \left[ \widehat Y(\bm 0_N) \right] + \widehat \Var \left[ \widehat Y(\bm 1_N) \right] -
    2 \widehat{\mathrm{Cov}}^{\mathrm{LB}}\Big[ \widehat Y(\bm 0_N), \widehat Y(\bm 1_N) \Big]
    \end{align*}
    where
    $\widehat{\mathrm{Cov}}^{\mathrm{LB}}\Big[ \widehat Y(\bm 0_N), \widehat Y(\bm 1_N) \Big]$ is defined as
    \begin{align*}
    & \hspace{20pt} \frac1{M^2}
    \smashoperator{\sum_{\substack{m, m': \\ \pi_{\caln_m, \caln_{m'}}(\bm 0_{N_m}, \bm 1_{N_{m'}}) \neq 0}}}
    \frac
    {
    I(\bm W_{\caln_m} = \bm 0_{N_m}) I(\bm W_{\caln_{m'}} = \bm 1_{N_{m'}})
    }
    {
    \pi_{\caln_m}(\bm 0_{N_m}) \pi_{\caln_{m'}}(\bm 1_{N_{m'}})
    }
        \left[ 1 - \frac{\pi_{\caln_m}(\bm 0_{N_m}) \pi_{\caln_{m'}}(\bm 1_{N_{m'}})}{\pi_{\caln_m, \caln_{m'}}(\bm 0_{N_m}, \bm 1_{N_{m'}})} \right]
        Y_m Y_{m'}  \\
    & \hspace{20pt} -
    \frac1{2M^2}
    \smashoperator{\sum_{\substack{m, m': \\ \pi_{\caln_m, \caln_{m'}}(\bm 0_{N_m}, \bm 1_{N_{m'}}) = 0}}}
    \left(
    \frac{I(\bm W_{\caln_m} = \bm 0_{N_m}) Y_m^2}{\pi_{\caln_m}(\bm 0_{N_m})} +
    \frac{I(\bm W_{\caln_{m'}} = \bm 1_{N_{m'}}) Y_{m'}^2}{\pi_{\caln_{m'}}(\bm 1_{N_{m'}})}
    \right).
    \end{align*}
  inherits: []
  depends_on:
  - "Theorem 1(c)"
  readings: []
- label: "Proposition 1"
  kind: "result"
  source: "own"
  statement: |
    \begin{proposition}[Variance estimation]
    \label{prop:var_estimation}
    Assume that the conditions of \cref{theorem:unbiasedness} hold. Then, we have that $\E \left\{ \widehat \Var \left[ \widehat Y(\bm a) \right] \right\} \geq \Var \left [\widehat Y(\bm a) \right]$ and
    $\E \left[ \widehat \Var \left( \widehat \tau^\text{aon} \right) \right] \geq \Var \left( \widehat \tau^\text{aon} \right)$.
    Moreover, if $\pi_{\caln_m \cup\caln_{m'}}(\bm a_{|\caln_m \cup\caln_{m'}|}) > 0$ for all pairs $(m, m')$, then $\E \left\{ \widehat \Var \left[ \widehat Y(\bm a) \right] \right\} = \Var \left [\widehat Y(\bm a) \right]$.
    \end{proposition}
  inherits:
  - "Assumption 1"
  depends_on:
  - "Theorem 1(a)"
  - "Estimators: variance of the all-or-none estimators (§5)"
  readings: []
- label: "Stochastic estimators (§5)"
  kind: "definition"
  source: "own"
  statement: |
    For stochastic intervention, $h_\alpha$, define the estimator for the average potential outcome under this intervention in \cref{eq:stochastic_outcome} as
    \[
    \widehat Y_{h_\alpha} = \frac1M \sum_{m = 1}^M \frac{h_{m, \alpha}(\bm W_{\caln_m})}{\pi_{\caln_m}(\bm W_{\caln_m})} Y_m,
    \]
    and the estimator for a change in the intervention parameter from $\alpha$ to $\alpha'$ in \cref{eq:stochastic_effect} as
    \[
    \widehat \tau(\alpha, \alpha') = \widehat Y_{h_{\alpha'}} - \widehat Y_{h_\alpha}.
    \]
  inherits: []
  depends_on:
  - "Definition 5"
  - "Estimands: stochastic interventions (§4)"
  readings: []
- label: "Theorem 3(a)"
  kind: "result"
  source: "own"
  statement: |
    \begin{theorem}
    Assume that $\pi$ is a treatment allocation strategy with $\pi_{\caln_m}(\bm a_{N_m}) > 0$ for all $(m, \bm a_{N_m})$ pairs where $\bm a \in \calw^{N_m}$ and $h_{m, \alpha}(\bm a_{N_m}) > 0$ or $h_{m, \alpha'}(\bm a_{N_m}) > 0$. Then,
    \begin{enumerate}[leftmargin=*,label=(\alph*)]

    \item $\E \Big( \widehat Y_{h_\alpha} \Big) = \overline Y_{h_\alpha}$, and as a result, $\E \big[ \widehat \tau(\alpha, \alpha') \big] = \tau(\alpha, \alpha')$.
  inherits:
  - "Assumption 1"
  depends_on:
  - "Stochastic estimators (§5)"
  readings: []
- label: "Theorem 3(b)"
  kind: "result"
  source: "own"
  statement: |
    \begin{theorem}
    Assume that $\pi$ is a treatment allocation strategy with $\pi_{\caln_m}(\bm a_{N_m}) > 0$ for all $(m, \bm a_{N_m})$ pairs where $\bm a \in \calw^{N_m}$ and $h_{m, \alpha}(\bm a_{N_m}) > 0$ or $h_{m, \alpha'}(\bm a_{N_m}) > 0$. Then,
    \begin{enumerate}[leftmargin=*,label=(\alph*)]

    \item
    \label{item:var_stoch}
    $M^2 \Var \Big( \widehat Y_{h_\alpha} \Big)$ is equal to
    \begin{align*}
    & \sum_{m = 1}^M \left[ \sum_{\bm w_{\caln_m}}
    \pi_{\caln_m}(\bm w_{\caln_m}) \left( 1 - \pi_{\caln_m}(\bm w_{\caln_m}) \right)
     \left[ \frac{Y_m(\bm w_{\caln_m}) h_{m, \alpha}(\bm w_{\caln_m})}{\pi_{\caln_m}(\bm w_{\caln_m})} \right]^2 - \right. \\
     & \hspace{80pt} \left.
    \sum_{\bm w_{\caln_m} \neq \bm w_{\caln_m}'}
    Y_m(\bm w_{\caln_m}) Y_m(\bm w_{\caln_m}')
    h_{m, \alpha}(\bm w_{\caln_m}) h_{m, \alpha}(\bm w_{\caln_m}')
    \right] + \\
    + &
    \sum_{m \neq m'}
    \sum_{\bm w_{\caln_m}, \bm w_{\caln_{m'}}}
    \left(
    \frac{
    \pi_{\caln_m, \caln_{m'}}(\bm w_{\caln_m}, \bm w_{\caln_{m'}})}
    {
    \pi_{\caln_m}(\bm w_{\caln_m}) \pi_{\caln_{m'}}(\bm w_{\caln_{m'}})
    }
    -
    1
    \right)
    Y_m(\bm w_{\caln_m}) Y_{m'}(\bm w_{\caln_{m'}})
    h_{m, \alpha}(\bm w_{\caln_m}) h_{m', \alpha}(\bm w_{\caln_{m'}}).
    \end{align*}
  inherits:
  - "Assumption 1"
  depends_on:
  - "Stochastic estimators (§5)"
  - "Notation (§5)"
  readings:
  - choice: "The positivity condition quantifies over a in W^{N_m} and writes a_{N_m}; the double\
      \ sums do not say that zero-probability vectors are skipped."
    reading: "pi_{N_m}(w) > 0 for every m and w with h_{m,alpha}(w) > 0 or h_{m,alpha'}(w) > 0, and\
      \ a term whose h factor is zero is zero."
    evidence: "Part (a) needs exactly the support of h, and the ratios are only defined there."
- label: "Theorem 3(c)"
  kind: "result"
  source: "own"
  statement: |
    \begin{theorem}
    Assume that $\pi$ is a treatment allocation strategy with $\pi_{\caln_m}(\bm a_{N_m}) > 0$ for all $(m, \bm a_{N_m})$ pairs where $\bm a \in \calw^{N_m}$ and $h_{m, \alpha}(\bm a_{N_m}) > 0$ or $h_{m, \alpha'}(\bm a_{N_m}) > 0$. Then,
    \begin{enumerate}[leftmargin=*,label=(\alph*)]

    \item $\Var\left[ \widehat \tau(\alpha, \alpha') \right]$ has the same form as $\Var \left( \widehat Y_{h_{\alpha}} \right)$ in part \ref{item:var_stoch}, except $h_{m,\alpha}(\cdot)$ is substituted by $h_{m,\alpha'}(\cdot) - h_{m,\alpha}(\cdot)$, and similarly for $h_{m',\alpha}(\cdot)$.
  inherits:
  - "Assumption 1"
  depends_on:
  - "Theorem 3(b)"
  readings: []
- label: "Estimator: variance under stochastic interventions (§5)"
  kind: "definition"
  source: "own"
  statement: |
    \begin{align*}
    & \sum_m \Bigg[
    \left( 1 - \pi_{\caln_m}(\bm W_{\caln_m}) \right)
     \left( \frac{h_{m, \alpha}(\bm W_{\caln_m})}{\pi_{\caln_m}(\bm W_{\caln_m})} Y_m \right)^2 +
    \frac{h_{m, \alpha}(\bm W_{\caln_m})}{\pi_{\caln_m}(\bm W_{\caln_m})}(1-h_{m, \alpha}(\bm W_{\caln_m})) Y_m^2
    \Bigg] + \\
    & \sum_{m \neq m'} \Bigg[
     \dfrac{h_{m, \alpha}(\bm W_{\caln_m}) h_{m', \alpha}(\bm W_{\caln_{m'}})}
    {\pi_{\caln_m, \caln_{m'}}(\bm W_{\caln_m}, \bm W_{\caln_{m'}})}
    \left(
    \dfrac{
    \pi_{\caln_m, \caln_{m'}}(\bm W_{\caln_m}, \bm W_{\caln_{m'}})}
    {
    \pi_{\caln_m}(\bm W_{\caln_m}) \pi_{\caln_{m'}}(\bm W_{\caln_{m'}})
    }
    -
    1
    \right)
    Y_m Y_{m'} + \\
    & \hspace{40pt}
    + \frac{h_{m, \alpha}(\bm W_{\caln_m})}{2 \pi_{\caln_m}(\bm W_{\caln_m})} \lambda_{m,m'}(\bm W_{\caln_m}) Y_m^2 +
    \frac{h_{m', \alpha}(\bm W_{\caln_{m'}})}{2 \pi_{\caln_{m'}}(\bm W_{\caln_{m'}})} \lambda_{m',m}(\bm W_{\caln_{m'}}) Y_{m'}^2 \Bigg]
    ,
    \end{align*}
    for
    \[
    \lambda_{m,m'}(\bm w_{\caln_m}) = \ \
    \smashoperator{\sum_{\substack{\bm w_{\caln_{m'}}: \\
    \pi_{\caln_m, \caln_{m'}}(\bm w_{\caln_m}, \bm w_{\caln_{m'}}) = 0
    }}} \ \
    h_{m',\alpha}(\bm w_{\caln_{m'}}),
    \]
    and similarly for $\lambda_{m',m}(\bm w_{\caln_{m'}})$.
    In the following proposition, we establish that this variance estimator is, in expectation, an upper bound for the theoretical variance of the stochastic intervention estimators.
  inherits: []
  depends_on:
  - "Theorem 3(b)"
  readings: []
- label: "Proposition 2"
  kind: "result"
  source: "own"
  statement: |
    \begin{proposition}[Variance estimator of the average potential outcome under stochastic interventions]
    \label{prop:var_estimation_stoch}
    Under the assumptions of \cref{theorem:stochastic_unbiased}, it holds that
    $\E \left[ \widehat \Var \left( \widehat Y_{h_\alpha} \right) \right]
    \geq \Var \left( \widehat Y_{h_\alpha} \right) $.
    \end{proposition}
  inherits:
  - "Assumption 1"
  depends_on:
  - "Theorem 3(b)"
  - "Estimator: variance under stochastic interventions (§5)"
  readings: []
- label: "Remark after Propositions 1 and 2"
  kind: "result"
  source: "own"
  statement: |
    The result in \cref{prop:var_estimation} holds irrespective of the experimental design and the form of the outcome. However, if all potential outcomes have the same sign, excluding the third term in $\widehat \Var \left[ \widehat Y(\bm a) \right]$ results in a sharper upper bound of the variance, hence we recommend using that.

    The result on the estimation of the variance upper bound in \cref{prop:var_estimation_stoch} holds assuming only the stochastic positivity assumption in \cref{theorem:stochastic_unbiased}. If, additionally, all potential outcomes have the same sign (for example, when the outcome is binary), we can exclude the second term in the summation over $m$, and the second and third terms in the summation over $m$ and $m'$ in $\widehat \Var \left( \widehat Y_{h_\alpha} \right)$. Under this additional assumption, the new estimator will be a sharper upper bound of the variance, and should be preferred.
  inherits:
  - "Assumption 1"
  depends_on:
  - "Proposition 1"
  - "Proposition 2"
  readings:
  - choice: "\"Same sign\" could be across units only or across all units and treatment vectors,\
      \ and \"sharper upper bound\" assumes the trimmed terms have non-negative expectation."
    reading: "Y_m(w) Y_{m'}(w') >= 0 for all m, m', w, w', and h >= 0; the trimmed estimator is still\
      \ at least the variance in expectation."
    evidence: "The text says all potential outcomes have the same sign, and h is a distribution."
- label: "Estimator: variance of the contrast (§5)"
  kind: "definition"
  source: "own"
  statement: |
    Next, we propose an estimator for the variance of the estimator of the contrast of average potential outcomes under stochastic interventions, and we show that it is, in expectation, at least as large as the true variance.
    This estimator, denoted by $\widehat\Var\left[ \widehat \tau(\alpha, \alpha') \right]$, is similar to $\widehat\Var \left( \widehat Y_{h_\alpha} \right)$ with some additional book-keeping for the terms that cannot be estimated unbiasedly. Specifically, we set $M^2 \widehat \Var \left[ \widehat \tau(\alpha, \alpha') \right]$ equal to
    \begin{align*}
        & \sum_{m = 1}^M \Bigg[
        \left( 1 - \pi_{\caln_m}(\bm W_{\caln_m}) \right)
        \left( \frac{h_{m, \alpha'}(\bm W_{\caln_m}) - h_{m, \alpha}(\bm W_{\caln_m})}{\pi_{\caln_m}(\bm W_{\caln_m})} Y_m \right)^2 \\
        & \hspace{40pt} +
        Y_m^2 \frac{\left| h_{m, \alpha'}(\bm W_{\caln_m}) - h_{m, \alpha}(\bm W_{\caln_m}) \right| }{\pi_{\caln_m}(\bm W_{\caln_m})}
    \ \ \smashoperator{\sum_{\bm w_{\caln_m}': \bm w_{\caln_m}' \neq \bm W_{\caln_m}}} \ \
    \left| h_{m, \alpha'}(\bm w_{\caln_m}') - h_{m, \alpha}(\bm w_{\caln_m}') \right|
        \Bigg] + \\
    &
    \sum_{m \neq m'} \Bigg[
    \frac{\left[ h_{m, \alpha'}(\bm W_{\caln_m}) - h_{m, \alpha}(\bm W_{\caln_m}) \right] \left[h_{m', \alpha'}(\bm W_{\caln_{m'}}) - h_{m', \alpha}(\bm W_{\caln_{m'}}) \right]}{\pi_{\caln_m, \caln_{m'}}(\bm W_{\caln_m}, \bm W_{\caln_{m'}})}
    \left(
    \frac{
    \pi_{\caln_m, \caln_{m'}}(\bm W_{\caln_m}, \bm W_{\caln_{m'}})}
    {
    \pi_{\caln_m}(\bm W_{\caln_m}) \pi_{\caln_{m'}}(\bm W_{\caln_{m'}})
    }
    -
    1
    \right)
    Y_m Y_{m'} \\
    & \hspace{40pt} +
    \frac{ \left| h_{m, \alpha'}(\bm W_{\caln_m}) - h_{m, \alpha}(\bm W_{\caln_m}) \right| }{2 \pi_{\caln_m}(\bm W_{\caln_m})}
    \lambda^\tau_{m,m'}(\bm W_{\caln_m}) Y_m^2 \\
    & \hspace{40pt}
    + \frac{\left| h_{m', \alpha'}(\bm W_{\caln_{m'}}) - h_{m', \alpha}(\bm W_{\caln_{m'}})  \right|}{2 \pi_{\caln_{m'}}(\bm W_{\caln_{m'}})}
    \lambda^\tau_{m',m}(\bm W_{\caln_{m'}}) Y_{m'}^2 \Bigg]
    \end{align*}
    where
    \[
    \lambda^\tau_{m,m'}(\bm w_{\caln_m}) = \smashoperator{\sum_{\substack{\bm w_{\caln_{m'}} \\
    \pi_{\caln_m, \caln_{m'}}(\bm w_{\caln_m}, \bm w_{\caln_{m'}}) = 0 }}} \ \
    \left| h_{m', \alpha'}(\bm w_{\caln_{m'}}) - h_{m', \alpha}(\bm w_{\caln_{m'}})  \right|,
    \]
    and similarly for  $\lambda^\tau_{m',m}(\bm w_{\caln_{m'}})$.
    The following holds.
  inherits: []
  depends_on:
  - "Theorem 3(c)"
  readings: []
- label: "Proposition 3"
  kind: "result"
  source: "own"
  statement: |
    \begin{proposition}[Variance estimator of the contrast of average potential outcomes under stochastic interventions]
    \label{prop:var_estimation_tau_stoch}
        Under the assumptions of \cref{theorem:stochastic_unbiased}, $\E \left\{ \widehat \Var \left[ \widehat \tau(\alpha, \alpha') \right] \right\} \geq \Var \left[ \widehat \tau (\alpha, \alpha') \right] $.
    \end{proposition}

    Importantly, all the terms in $\widehat \Var \left[ \widehat \tau(\alpha, \alpha') \right]$ are necessary for a valid upper bound of the true variance, {\it even when} all potential outcomes have the same sign. This is in contrast to the estimator of the average potential outcome under stochastic interventions, and unlike scenarios in the literature for estimating average treatment effects.
  inherits:
  - "Assumption 1"
  depends_on:
  - "Theorem 3(c)"
  - "Estimator: variance of the contrast (§5)"
  readings: []
- label: "Remark 2"
  kind: "result"
  source: "own"
  statement: |
    \begin{remark}[Variance of estimators for the status quo effects]
    As already noted, from a design-based perspective the status quo estimands are random estimands \citep{sekhon2020inference} since they depend on the random treatment assignment $\bm W$. \cref{theorem:unbiasedness} establishes the unbiasedness of our status quo estimators. For their variance, we can consider the variance of $\widehat{\tau}^\text{sq}_a$ around $\tau^\text{sq}_a$, namely $\Var (\widehat{\tau}^\text{sq}_a -\tau^\text{sq}_a)$, which reduces to $\Var (\widehat Y(\bm 1_N- \bm a) - \overline Y(\bm 1_N - \bm a)) = \Var (\widehat Y(\bm 1_N - a))$ since $\overline Y(1 - \bm a)$ is constant with respect to the treatment assignment. Therefore, the variance estimators $\widehat \Var(\widehat Y(\bm a))$ provided in \cref{prop:var_estimation} can be used for quantifying the variability of the status quo estimators.
    \end{remark}
  inherits:
  - "Assumption 1"
  depends_on:
  - "Theorem 1(a)"
  - "Proposition 1"
  readings: []
- label: "Assumption 2"
  kind: "assumption"
  source: "own"
  statement: |
    \begin{assumption}
    All potential outcomes for all outcome units are bounded, \iteg, there exists $B \in \mathbb{R}^+$ such that $|Y_m (\bm w_{\caln_m})| \leq B$ for all $m$ and $\bm w \in \calw^{N_m}$.
    \label{ass:po_bounded}
    \end{assumption}
  inherits: []
  depends_on: []
  readings: []
- label: "Theorem 2"
  kind: "result"
  source: "own"
  statement: |
    \begin{theorem}[Consistency of the IPW estimator of the all-or-none estimand]
    Consider a sequence of bipartite graphs $\calg_s = \{\caln_s, \calm_s, A_s\}$ for which the treatment assignment over the intervention units is $\pi_s$, $s = 1, 2, \dots$.
    Assume that $\pi_s$ satisfies the conditions of \cref{theorem:unbiasedness}, and that potential outcomes for units in $\calm_s$ satisfy \cref{ass:po_bounded}.
    Let
    $M_s = |\calm_s|$ be the number of outcome units,
    $\gamma_{s, a} = \min_{m \in \calm_S} \pi_{s, \caln_m}(\bm a_{N_m})$ be the minimum probability across outcome units that their intervention set has constant treatment $a$,
    $\mathcal{K}_s = \{ (m, m'): m \neq m' \text{ and } \pi_{s,\caln_m \cup \caln_{m'}}(\bm a_{|\caln_m \cup \caln_{m'}|}) \neq \pi_{s,\caln_m}(\bm a_{N_m}) \pi_{s,\caln_{m'}}(\bm a_{N_{m'}}) \}$ be the set of pairs of outcome units whose intervention sets' treatment assignment is correlated with cardinality $\kappa_s = |\mathcal{K}_s|$,
    and $\gamma_{s, a}^* = \max_{(m, m') \in \mathcal{K}_s} \big| \pi_{s,\caln_m \cup \caln_{m'}}(\bm a_{|\caln_m \cup \caln_{m'}|}) / [\pi_{s,\caln_m}(\bm a_{N_m}) \pi_{s,\caln_{m'}}(\bm a_{N_{m'}})] - 1 \big| $ be a measure of dependence in the treatment assignments of outcome unit pairs.
    If $M_s \rightarrow \infty$,
    $\gamma_{s, a}^{-1} = o(M_s)$,
    and
    $\kappa_s \gamma_{s, a} ^ * = o(M_s^2)$,
    then $\widehat Y(\bm a)$ is consistent for $\overline Y(\bm a)$.
    \label{theorem:consistency}
    \end{theorem}
  inherits:
  - "Assumption 1"
  - "Assumption 2"
  depends_on:
  - "Theorem 1(a)"
  - "Theorem 1(b)"
  readings:
  - choice: "gamma_{s,a}^* is a maximum over K_s, which may be empty."
    reading: "gamma_{s,a}^* = 0 (the product kappa_s gamma_{s,a}^* is 0) when K_s is empty."
    evidence: "The product has no terms to bound."
  - choice: "Consistency could be in probability or almost sure, over designs on different finite\
      \ populations."
    reading: "widehat Y(a) - overline Y(a) tends to 0 in probability along s."
    evidence: "Each s is a separate finite experiment, and the conditions are variance conditions."
- label: "Corollary 1"
  kind: "result"
  source: "own"
  statement: |
    \begin{corollary}[Consistency of the IPW estimator of all-or-none under a Bernoulli experimental design]
         In the setting of \cref{theorem:consistency}, assume that the treatment assignment on the interventional units for graph $s$, $\pi_s$, is a Bernoulli design with probability of treatment $p \in (0, 1)$. Then, $\kappa_s$ is equal to the number of pairs of outcome units with overlapping intervention sets, $\kappa_{s} = \sum_{m\neq m'} I(\caln_{s, m} \cap \caln_{s, m'} \neq \emptyset)$.
         Let $d_{s, o} = \max_{m \in \calm_s} |\caln_{s, m}|$, denote the maximum size of the intervention set for all outcome units, and $d_{s, \kappa} = \max_{m \neq m'} |\caln_{s, m} \cap \caln_{s, m'}|$ the maximum number of common interventional units across all outcome unit pairs. If $M_s \rightarrow \infty$, $d_{s, o} = o (\log M_s)$, and $d_{s, \kappa} = o(\log(M_s^2 / \kappa_s))$, then $\widehat Y(\bm  a)$ is consistent for $\overline Y( \bm a)$.
    \label{cor:consistency_bernoulli}
    \end{corollary}
  inherits:
  - "Assumption 1"
  - "Assumption 2"
  depends_on:
  - "Theorem 2"
  readings:
  - choice: "log(M_s^2 / kappa_s) is undefined when kappa_s = 0."
    reading: "The overlap condition is vacuous when kappa_s = 0."
    evidence: "There is then no correlated pair."
- label: "Remark 3"
  kind: "result"
  source: "own"
  statement: |
    \begin{remark}[Relative growth of intervention and outcome unit sample sizes]
        For Bernoulli designs, the maximum size of intervention sets across outcome units, $d_{s,o}$, introduced in  \cref{cor:consistency_bernoulli}, is bounded below by $N_s / M_s$, where $N_s = |\caln_s|$. Therefore, the condition that $d_{s,o} = o(\log M_s)$ imposes restrictions on the relative growth of the number of intervention and outcome units in the graph sequence that $N_s = o(M_s \log M_s)$. Despite this condition being required for consistency within our framework, it is not sufficient to substitute the condition on $d_{s,o}$, since the graph structure can impose highly imbalanced sizes for intervention sets which would violate positivity. Importantly, alternative treatment assignments, which are not as simplistic as a Bernoulli allocation, could bypass restrictions on relative sample size growth by incorporating $d_{s,o}$ in the experimental design to ensure that positivity is guaranteed.
    \end{remark}
  inherits: []
  depends_on:
  - "Corollary 1"
  readings: []
- label: "Theorem 4"
  kind: "result"
  source: "own"
  statement: |
    \begin{theorem}[Consistency of the IPW estimator of estimands under stochastic intervention]
    Consider a sequence of bipartite graphs $\calg_s = \{\caln_s, \calm_s, A_s\}$, $s = 1, 2, \dots$ for which all potential outcomes are bounded and that the treatment assignment over the interventional units is $\pi_s$. Let
    $M_s = |\calm_s|$ be the number of outcome units under graph $\calg_s$, and
    $\E_{\pi_s}$ denote the expectation with respect to the treatment assignment.
    Let
    \begin{itemize}[topsep=0pt,itemsep=0pt,leftmargin=*]
        \item $ \displaystyle \Delta_{s, \alpha} = \max_{m \in \calm_S} \E_{\pi_s} \left\{ \left[ \frac{h_{m, \alpha}(\bm W_{\caln_m})}{\pi_{s, \caln_m}(\bm W_{\caln_m})}  \right]^2 \right\}$ be the largest expected squared weight across outcome units,
        \item $\mathcal{K}_s = \{ (m, m'): m \neq m' \text{ and }  \pi_{s, \caln_m, \caln_{m'}}(\bm w_{\caln_m}, \bm w_{\caln_{m'}}) \neq \pi_{s, \caln_m}(\bm w_{\caln_m}) \pi_{s, \caln_{m'}}(\bm w_{\caln_{m'}}) \text{ for some } \bm w_{\caln_m}$, $\bm w_{\caln_{m'}} \}$ be the set of pairs of outcome units whose intervention sets' treatment assignment is correlated, with cardinality $\kappa_s = |\mathcal{K}_s|$, and
        \item $ \displaystyle \Gamma_{s, \alpha}^* =
        \max_{(m, m') \in \mathcal{K}_s} \E_{\pi_s} \left\{
        \left| \frac{\pi_{s, \caln_m, \caln_{m'}}(\bm W_{\caln_m}, \bm W_{\caln_{m'}})}{\pi_{s, \caln_m}(\bm W_{\caln_m}) \pi_{s, \caln_{m'}}(\bm W_{\caln_{m'}})} - 1\right|
        \frac{h_{m, \alpha}(\bm W_{\caln_m}) h_{m', \alpha}(\bm W_{\caln_{m'}})}{\pi_{s, \caln_m}(\bm W_{\caln_m}) \pi_{s, \caln_{m'}}(\bm W_{\caln_{m'}})}
        \right\}$ be a measure of dependence in the treatment assignments of intervention sets corresponding to pairs of outcome units.
    \end{itemize}
    If $M_s \rightarrow \infty$,
    $\Delta_{s, \alpha} = o(M_s)$,
    and
    $\kappa_s \Gamma_{s, a} ^ * = o(M_s^2)$,
    then $\widehat Y_{h_\alpha}$ is consistent for $\overline Y_{h_\alpha}$.
    \label{theorem:consistency_stochastic}
    \end{theorem}
  inherits:
  - "Assumption 1"
  - "Assumption 2"
  depends_on:
  - "Theorem 3(a)"
  - "Theorem 3(b)"
  readings:
  - choice: "The theorem states no positivity condition."
    reading: "The positivity condition of Theorem 3 holds for every s."
    evidence: "The estimator divides by pi_{s,N_m} and the proof uses unbiasedness."
  - choice: "The correlation condition writes Gamma_{s,a}^*, while the bullet defines Gamma_{s,alpha}^*."
    reading: "a is a typo for alpha."
    evidence: "No other Gamma is defined."
  - choice: "Gamma_{s,alpha}^* is a maximum over K_s, which may be empty."
    reading: "Gamma^* = 0 when K_s is empty."
    evidence: "The product kappa_s Gamma^* has no terms to bound."
- label: "Remark after Theorem 4"
  kind: "result"
  source: "own"
  statement: |
    If the stochastic intervention is equal to a point-mass distribution for each outcome unit, $h_{m, \alpha}(\bm w_{\caln_m}) = I(\bm w_{\caln_m} = \bm a_{N_m})$, the condition reverts to the positivity condition on $\gamma_{s, a}$ for the all-or-none estimand in \cref{theorem:consistency}.

    As for the correlation condition, the one in \cref{theorem:consistency_stochastic} reverts back to the one in \cref{theorem:consistency} for point-mass distributions $h_{m, \alpha}$. In principle, in certain scenarios, carefully designed stochastic interventions that down-weigh ``problematic'' treatment vectors can render the correlation condition more plausible compared to point-mass distributions such as in the all-or-none effect. However, this might not be possible to achieve under general experimental designs $\pi_s$ and network structure that lead to a large correlation constant $\Gamma_{s, \alpha}^*$ irrespective of the stochastic intervention chosen. Investigating specific cases where this might be the case is outside the scope of this work.
  inherits: []
  depends_on:
  - "Theorem 4"
  - "Theorem 2"
  readings: []
- label: "+K weights (§5)"
  kind: "definition"
  source: "own"
  statement: |
    For simplicity, we consider experimental designs that pre-specify the number of treated intervention units. Specifically, under treatment assignment $\pi$, $N^t$ units in $\caln$ are assigned to treatment and the remaining $N^c = N - N^t$ units in $\caln$ are assigned to control. A completely randomized experiment on the set of intervention units satisfies this structure, though it is not the only assignment that is allowed here, and the assignment in \cref{sec:application} is another example.

    For outcome unit $m \in \calm$, we use
    $N_m^t = \sum_{n \in \caln_m} I(W_n = 1)$ to denote the number of units in its intervention set that are treated, and
    $N_m^c = \sum_{n \in \caln_m} I(W_n = 0)$ for the number of units that are control.
    The following definition of function $\rho_m$ specifies the weight that will be given to the outcome unit $m$ under each possible treatment vector on its intervention set.

    We define the function $\rho_m : \calw^{N_m} \mapsto \mathbb{R}$ as
    \[
    \rho_m(\bm w_{\caln_m}) = \frac1{\binom{N^c}{K} \pi_{\caln_m}(\bm w_{\caln_m})} \left[
    \sum_{k = 0}^K \binom{N^c - N^c_m}{K - k}
    \sum_{\bm w_{\caln_m}^{*k}} \pi_{\caln_m}(\bm w_{\caln_m}^{*k})
    \right],
    \]
    where $\bm w_{\caln_m}^{*k}$ represents treatment vectors for the intervention set $\caln_m$ which are equal to $\bm w_{\caln_m}$ except with $k$ fewer units assigned to treatment. Specifically, the vector $\bm w_{\caln_m}^{*k}$ is of length $N_m$ and satisfies the following condition: there exists indices $k$ indices $i_1, i_2, \dots, i_k \in \{1,2, \dots, N_m\}$ such that
    $[\bm w_{\caln_m}]_{i_l} = 1$, and $[\bm w_{\caln_m}^{*k}]_{i_l} = 0$ for $l = 1, 2, \dots, k$, and for all other indices they are equal:
    $[\bm w_{\caln_m}]_j = [\bm w_{\caln_m}^{*k}]_j$ for all $j \in \{1, 2, \dots, N_m\} \setminus \{i_1, i_2, \dots, i_k\}$.
    For example, if $\caln_m$ includes three units and \(\bm w_{\caln_m} = (0, 1,1 )\), then \( \bm w_{\caln_m}^{*1} \in \{ (0, 1, 0), (0, 0, 1) \}, \)
    and \( \bm w_{\caln_m}^{*2} = (0, 0, 0). \)
    If the number of controls in the intervention set is smaller than $k$, then the corresponding terms in the summation are equal to 0.
  inherits: []
  depends_on:
  - "Definition 5"
  - "Estimand: +K (§4)"
  readings:
  - choice: "N_m^c inside the sum over w^{*k} could be the control count of the argument w or of\
      \ w^{*k}."
    reading: "N_m^c is the control count of the argument w, as printed."
    evidence: "N_m^c is defined from the realized W, and the last display of the proof keeps it outside\
      \ the sum over w^{*k}. See finding 1."
- label: "Theorem 5"
  kind: "result"
  source: "own"
  statement: |
    \begin{theorem}
    Assume that treatments are assigned on the interventional units $\caln$ following a design $\pi$ under which $N^t$ units are assigned to treatment and $N^c = N - N^t$ to control. Assume that for this experimental design, if $\pi_{\caln_m}(\bm w_{\caln_m}) > 0$ for some $\bm w_{\caln_m}$, then it also holds that
    $\pi_{\caln_m}(\bm w_{\caln_m}') > 0$ for all $\bm w_{\caln_m}'$ that are like $\bm w_{\caln_m}$ with any number of additional treated units, i.e., $\bm w'_{\caln_m} \in \{0, 1\}^{N_m}$ such that $[\bm w'_{\caln_m}]_j = 1$ if $[\bm w_{\caln_m}]_j = 1$. Then, the estimator
    \[
    \widehat Y^{+K} = \frac1M \sum_{m \in \calm} \rho_m(\bm W_{\caln_m}) Y_m
    \]
    is an unbiased estimator for $\overline Y^{+K}$.
    \label{theorem:plusK_unbiasedness}
    \end{theorem}
  inherits:
  - "Assumption 1"
  depends_on:
  - "+K weights (§5)"
  - "Estimand: +K (§4)"
  readings:
  - choice: "The theorem does not say N^c >= K."
    reading: "N^c >= K."
    evidence: "binom(N^c, K) is a divisor."
- label: "Special Case 11"
  kind: "result"
  source: "own"
  statement: |
    \begin{specialcase}
    For interventions that assign $K = 1$ additional units to treatment, the weights simplify to
    \[
    \rho_m(\bm W_{\caln_m}) = \frac1{N^c} \left[ N^c - N^c_m + \frac{\sum_{\bm w_{\caln_m}^{*1}}\pi_{\caln_m}(\bm W_{\caln_m}^{*1})}{\pi_{\caln_m}(\bm W_{\caln_m})} \right].
    \]
    The first term, $(N^c - N^c_m) / N^c$, describes how likely it is under the intervention that the control unit that receives the treatment is {\it not} connected to $m$. In that case, the observed outcome for $m$ is also the outcome under the intervention. Then, the second term describes how likely it is under the experimental design that one fewer units in $m$'s intervention set is treated than actually occurred. In that case, the observed treatment corresponds to what would have happened in that scenario the additional unit receives the treatment.
    \end{specialcase}
  inherits: []
  depends_on:
  - "Theorem 5"
  readings: []
- label: "Special Case 12"
  kind: "result"
  source: "own"
  statement: |
    \begin{specialcase}
    When $\pi$ specifies a completely randomized experiment on the set of interventional units $\caln$, the function of weights $\rho_m$ for the intervention that assign $K = 1$ additional units to treatment simplifies to
    \[
    \rho_m(\bm W_{\caln_m}) = \frac{1}{N^c} \left( N^c - N^c_m + N^t_m \frac{N^c - N^c_m}{N^t - N^t_m + 1} \right).
    \]
    In this special case, we can clearly see that the weight given to each outcome unit is intrinsically related to the number of interventional units it is connected to, and how many of these units are treated. Therefore, the structure of the graph is informative of the weight that each unit should be given. In that sense, the form of these weights are related to the work in \cite{doudchenko_causal_2020} where the authors discuss confounding by the graph structure.
    \end{specialcase}
  inherits: []
  depends_on:
  - "Theorem 5"
  - "Special Case 11"
  readings: []
- label: "§3 randomization tests"
  kind: "result"
  source: "own"
  statement: |
    We discuss how to assess null hypotheses of no effect. We focus  on the case where assignment is random, with
    \( \bm W \sim \pi(\cdot),\)
    with $\pi:{\cal W}^N \mapsto [0,1]$ known. The Fisher sharp null hypothesis of no effect can be formalized as follows:
    \[ H_0:\ \bm Y(\bm w)=\bm Y(\bm w')\ \forall \ \bm w,\bm w',\]
    \noindent and we are interested in testing it against the alternative hypothesis
    \[ H_a: \exists \bm w,\bm w'\ \ \textrm{such that } \bm Y(\bm w)\neq \bm Y(\bm w').\]

    \noindent Fisher's null of no effect says that every outcome unit would exhibit the same response under any treatment assignment of the intervention units. So, if this hypothesis is true there is no effect from any of the treatments applied to any of the intervention units. Consequently, Fisher's randomization test of no effect has the correct level for any non trivial test statistic. This was also observed for randomized experiments with unit-to-unit interference \citep{Rosenbaum2007}.

    Different test statistics would have varying power based on the underlying truth on the bipartite structure.
  inherits: []
  depends_on:
  - "Setup (§2)"
  readings: []
- label: "Special Cases 1–8 and 10"
  kind: "definition"
  source: "own"
  statement: |
    \begin{specialcase}
    Most of the causal literature is concerned with the case where there is a one-to-one relation between intervention units and outcome units, and the treatment of a unit can only affect its own outcome. This case corresponds to $N=M$, and $A$ is the identity matrix. This case is depicted in \cref{fig:case_iid}.
    \label{case:iid}
    \end{specialcase}

    \begin{specialcase}
    There are at least as many outcome units as intervention units, $M \geq N$, and each outcome unit is affected by only one intervention unit, $\sum_n A_{nm}=1$ for all $m$. Therefore, the outcome units can be partitioned in groups with a single corresponding intervention unit. This case is depicted in \cref{fig:case_1_cluster}.
    \label{case:1_cluster}
    \end{specialcase}

    \begin{specialcase}
    We can partition the set of intervention units and the set of outcome units so that each subset of intervention units only affects a corresponding subset of outcome units (depicted in \cref{fig:partial_graph}). So, ${\cal M}=\cup_{r=1}^R {\cal M}_r$, non-overlapping, ${\cal N}=\cup_{r=1}^R {\cal N}_r$, nonoverlapping, and
    \[ A_{nm}=1 \Longrightarrow \exists \text{ unique } r\ \  \textrm{s.t. } m\in {\cal M}_r, n \in{\cal N}_r.\]
    This is a case of partial bipartite interference.
    \label{case:partial_graph}
    \end{specialcase}

    \begin{specialcase}[Bernoulli intervention]
    For a Bernoulli intervention over the outcome unit's intervention set with probability of treatment $\alpha$, we have $h_{m, \alpha} (\bm w_{\caln_m}) = \prod_{n \in \caln_m} \alpha^{w_n} (1 - \alpha)^{1 - w_n}.$
    Larger values of $\alpha$ imply larger values for the expected number of treated interventional units. This stochastic intervention has been described previously for causal inference with partial interference in the unipartite setting \citep{tchetgen_causal_2012,liu_inverse_2016}.
    \label{case:stochastic_Bernoulli}
    \end{specialcase}

    \begin{specialcase}    [Completely randomized intervention]
    Similarly, the stochastic intervention $h_{m, \alpha}$ might describe a completely randomized experiment over the intervention set of outcome unit $m$. In this case, $\alpha$ will describe the number of units that are treated under the intervention. Since the size of the intervention set might vary across outcome units, $\alpha$ might include information pertaining to the number of treated intervention units for each outcome unit. Similar estimands in the unipartite setting with partial interference were described in \cite{hudgens_toward_2008}.
    \label{case:stochastic_CR}
    \end{specialcase}

    \begin{specialcase}[Direct and spillover effects]
    In the bipartite interference setting of \cite{zigler2021bipartite}, each outcome unit $m$ has a ``key-associated'' intervention unit that is believed to be the most influential, denoted as $n_m^*$. Consider a stochastic intervention $h_{m, \alpha}$ that fixes the treatment value of $n_m^*$ to $a\in\{0, 1\}$, while the treatment of the rest are Bernoulli draws with a fixed probability $p$, specified as
    \( h_{m,\alpha}(\bm w_{\caln_m}) = I(w_{n_m^*} = a)
    \prod_{\substack{n \in \caln_m \\ n \neq n_m^*}} p^{w_n} (1 - p)^{1 - w_n} . \)
    Then, causal estimands under these interventions would allow evaluation of direct and indirect effects of the treatment for a change in the treatment of the key-associated intervention unit through $a$, or the others through $p$, respectively. Again, here the parameter $\alpha$ is high-dimensional and includes the information on the key-associated intervention unit for all outcome units.
    \label{case:stochastic_keyassociated}
    \end{specialcase}

    \begin{specialcase}
    The all-or-none effect in \cref{eq:tau_estimand_all_or_nothing} can be expressed based on stochastic interventions where $h_{m,\alpha}(\bm 1_{N_m}) = 1$ and 0 otherwise, or $h_{m,\alpha}(\bm 0_{N_m}) = 1$ and 0 otherwise. Therefore, the interventions $h_{\alpha}$ need not necessarily be stochastic, and they can be specified to be point-mass distributions over a specific treatment vector.
    \end{specialcase}

    \begin{specialcase}[Estimands under target exposures]
    Specifically, consider an $N \times M$ adjacency matrix $A^*$ over the set of intervention and outcome units (it could be the same as the adjacency matrix $A$ or not).
    Suppose that we are interested in the effect of the outcome units' exposure to a function of the intervention units' treatments, which for outcome unit $m$ is defined as $e_m = f_m(A^*, \bm w)$ for some function $f_m$. For example, $f_m(A^*, \bm w) = \sum_n A_{nm}^* w_n / \sum_n A_{nm}^*$ describes the proportion of treated units connected to $m$.

    To study this question within the stochastic intervention framework, we can design an appropriate collective stochastic intervention $h_\alpha$. For $m \in \calm$, we define $h_m^*$ as a uniform distribution over the treatment assignment of all intervention units that lead to the targeted exposure. Specifically, set $h_m^*: \calw^N \mapsto [0,1]$ such that $h_m^*(\bm w) = 1 / c_m$, for all $\bm w \in \calw^N$ for which $f_m(A^*, \bm w) = e_m$ where $c_m = | \{\bm w \in \calw^N : f_m(A^*, \bm w) = e_m \}|,$ and 0 otherwise. Then, the stochastic intervention over outcome unit $m$'s intervention set, $h_{m, \alpha}$ is the one implied from $h_m^*$,  according to \cref{def:implied_trt_strategy}.
    Note that estimands based on targeted exposures could capture a relevant part of the causal effect of the interventional units' treatment, or not.

    Even though estimands are defined based on an exposure mapping definition, the estimation discussed in \cref{sec:estimation} does not rely on an assumption that the exposure mapping is a correct specification for how potential outcome vary \citep{Savje2024}.
    \end{specialcase}

    \begin{specialcase}[An implementable completely randomized policy]
    Even though the stochastic intervention in \cref{case:stochastic_CR} is not an implementable policy in general, we can consider implementable policies under completely randomized designs. Consider a design that specifies that $\alpha$ intervention units are treated by specifying a distribution of the treatment assignment that is equal to $g_\alpha(\bm w) = 1 / {N \choose \alpha}$ when $\sum_n w_n = \alpha$, and 0 otherwise.
    Then, $\overline Y_{h_\alpha}$ describes the average potential outcome over outcome units if the treatment of the intervention units was assigned randomly according to $g_\alpha$. Therefore, by setting $\alpha' = \alpha + 1$, the effect $\tau(\alpha, \alpha')$ describes the effect on the outcome units for increasing the number of treated interventional units by 1.
    \label{spec_case:implementable_CRD}
    \end{specialcase}
  inherits: []
  depends_on:
  - "Definition 1"
  - "Definition 5"
  - "Definition 6"
  readings: []
- label: "§6 application and Appendix B"
  kind: "definition"
  source: "own"
  statement: |
    \section{Application}
    \label{sec:application}

    \section{Application results under alternative graph structure}
    \label{supp_sec:application-second-degree}

    Here, we discuss results from our application under a second-degree bipartite graph.
  inherits: []
  depends_on: []
  readings: []
symbols:
- name: "bm a"
  meaning: "the constant vector 0_N or 1_N; a_k is the constant vector of length k"
- name: "sum over m neq m'"
  meaning: "ordered pairs of distinct outcome units, so each unordered pair appears twice"
- name: "sum over m, m'"
  meaning: "all ordered pairs, including m = m'"
- name: "K_s, kappa_s"
  meaning: "correlated ordered pairs; at constant a in Theorem 2, at some pair of local vectors in\
    \ Theorem 4"
- name: "gamma_{s,a}^*, Gamma_{s,alpha}^*"
  meaning: "max of |r - 1| (Theorem 2) against max of E[|r - 1| h h'/(pi pi')] (Theorem 4), r the\
    \ joint over the product of marginals"
- name: "K"
  meaning: "the number of extra treated units in Theorem 5; script K_s is a set of pairs"
- name: "N_m^c, N_m^t"
  meaning: "numbers of control and treated units in the intervention set of m, functions of the assignment"
```

## Setting as formalized

Intervention units `N` and outcome units `M` are finite types; `S : M → Finset N` gives the
intervention sets. A design is a Causalean `FiniteDesign (N → Bool)`. Under B-SUTVA outcomes are
functions on local assignments `Loc S m = ↥(S m) → Bool` (`bsutva_factor` shows the reduction).
`pi1 D S m v` is the implied design (Definition 5) and `pi2` the joint law of two restrictions.
The IPW estimator is `hatY D S g Y` for any real weights `g`: `pt S a` gives `Ŷ(a)`, a stochastic
intervention `h` gives `Ŷ_h`, and `h' − h` gives `τ̂(α, α')`. Positivity is
`Pos D S g : g m v ≠ 0 → π_m(v) ≠ 0`. Consistency results take a sequence `E : ℕ → Exp` of finite
experiments and state convergence in probability. The `+K` estimand is a function of the realized
assignment, averaging over `K`-subsets of its controls (`barYplus`).

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Assumption 1 | B-SUTVA | definition | `BSUTVA`, `bsutva_factor` |
| Definition 5 | implied design `π_𝒮` | definition | `pi1` |
| Definition 6 + display | implementable policies; `Ȳ_h = ∑_w Ȳ(w) g(w)` | correct | `Implementable`, `barY_of_implied` |
| Example just before Def. 6 (label "Example after Definition 6") | overlapping all-treated / all-control is not implementable | correct | `not_implementable_conflict` |
| Special Case 9 | Bernoulli allocation is implementable, with product law `h_{m,α}` | correct | `bern_implementable`, `pi1_bern` |
| Theorem 1(a) | `Ŷ(a)`, `τ̂^aon`, `τ̂^sq_1`, `τ̂^sq_0` unbiased | correct | `E_hatYa`, `E_tauAon`, `E_tauSq1`, `E_tauSq0` |
| Theorem 1(b) | `Var Ŷ(a)` with `c_mm' = π_∪(a) − ππ'` | correct | `var_hatYa_eq`, `pi2_self_sub_pi1_mul_eq`, `pi2_cst_eq_Pr` |
| Theorem 1(c) | `Cov(Ŷ(0), Ŷ(1))`, `Var τ̂^aon` | correct | `cov_hatYa_eq_and_var_sub` |
| Remark 1 | overlap gives `π_{mm'}(0,1) = 0`; the term is zero for independently assigned sets, in particular under a Bernoulli design with disjoint sets | correct | `pi2_cst_false_true_eq_zero_of_mem`, `cov_term_eq_zero_of_indep`, `cov_term_bern_eq_zero`; beside it, `corr_iff_overlap` |
| Proposition 1 | `V̂[Ŷ(a)]`, `V̂(τ̂^aon)` conservative; equality if all `π_∪(a) > 0` | correct | `var_hatYa_le_E_vhatA`, `E_vhatA_eq_var_hatYa`, `E_covLB_le`, `var_hatYa_sub_le_E_vhatAon` |
| Remark after Prop. 1/2 | same-sign outcomes: the estimator without the named terms is still conservative and no larger in expectation | correct | `trim_sharper_allOrNone`, `trim_sharper_stoch` (from `trim_conservative`, `E_vhatTrim_le`) |
| Remark 2 | `Var(τ̂^sq_a − τ^sq_a) = Var Ŷ(1 − a)` | correct | `Var_tauSq1`, `Var_tauSq0` |
| Theorem 2 | consistency of `Ŷ(a)` | correct | `var_hatYa_le`, `hatYa_consistent` |
| Corollary 1 | Bernoulli: `κ` = overlapping pairs; `d_o = o(log M)`, `d_κ = o(log(M²/κ))` suffice | correct | `kappa_bern`, `hatYa_consistent_bern` |
| Remark 3 | `d_o ≥ N/M`, hence `N = o(M log M)` | needs covering (finding 3) | `card_le_mul_dO`, `card_isLittleO_of_dO`, `dO_lt_ratio_counterexample` |
| Theorem 3(a) | `Ŷ_h`, `τ̂(α, α')` unbiased | correct | `E_hatY`, `E_hatTau` |
| Theorem 3(b)–(c) | `Var Ŷ_h`, `Var τ̂(α, α')` | correct | `var_hatY_eq`, `var_hatTau_eq` |
| Proposition 2 | `E V̂(Ŷ_h) ≥ Var Ŷ_h` | correct | `var_hatY_le_E_vhatStoch` (`vhatStoch_eq`) |
| Proposition 3 and the sentence after it | `E V̂(τ̂) ≥ Var τ̂`; all terms needed even with outcomes of one sign | correct | `var_hatY_sub_le_E_vhat`, `vhat_terms_needed`; exact biases `E_vhat`, `E_vhatNoB`, `E_vhatNoD` |
| Theorem 4 | consistency of `Ŷ_h` | true; proof step false (finding 2) | `var_hatY_le_stoch`, `hatY_consistent`, `gammaMM_bound_counterexample` |
| Prose after Theorem 4 | reverts to Theorem 2 for point masses | right for positivity, wrong for correlation (finding 3) | `deltaM_pt`, `gamma_pt`, `thm2_condition_not_thm4`, `thm4_condition_not_thm2` |
| Theorem 5 | `+K` estimator unbiased | false for `K ≥ 2` (finding 1) | `plusK_counterexample`, `plusK_unbiased` (corrected) |
| Special Case 11 | closed form of the `K = 1` weight | correct | `rhoP_one_eq`; also `rhoP_eq_rhoC_one` |
| Special Case 12 | CRD `K = 1` weight | correct | Python only |

## Witnesses

`Witness.lean`: three intervention units, two outcome units with `𝒩_0 = {0, 1}` and
`𝒩_1 = {1, 2}`, Bernoulli(1/2). Each outcome unit is connected to two intervention units, the
shared unit correlates the two all-`a` events (`π_∪ = 1/8 ≠ 1/16`, `Witness.corr`; `κ = 2`,
`Witness.kappa`). Theorem 1 and Proposition 1 apply (`Witness.hatYa_unbiased_and_conservative`); the Bernoulli(1/3)
stochastic intervention is implementable and satisfies Theorem 3 and Proposition 2
(`Witness.stoch_unbiased_and_conservative`). For Theorem 5, `crd32_unbiased` (in `PlusK.lean`) takes complete
randomization of two treated among three with the same overlapping sets `{0, 1}` and `{1, 2}`,
proves both assumptions of Theorem 5 (one control on the support; richer local vectors stay
possible) and applies the corrected theorem for every `K`. There `N^c = 1`, so for `K ≥ 2` both sides
are zero; `K = 2` is exercised by `plusK_counterexample`, whose design (one treated of three) also
meets both assumptions. Python adds overlapping checks on `CRD(5, 2)` and `CRD(6, 3)`.
`gammaMM_bound_model` applies the counterexample to Theorem 4's proof step.

`WitnessApplied.lean` applies Theorems 1(b), 2, 3(b), and 4 to concrete experiments (`s + 1` outcome
units, each with its own intervention unit, for the sequences).

`PointMass.lean` applies Corollary 1 (`hatYa_consistent_bern_model`) and the corrected rate of
Remark 3 (`card_isLittleO_model`) to `s + 1` intervention units under Bernoulli(1/2), each connected
to its own two outcome units. The sets overlap there (`κ_s = M_s = 2(s + 1)`, `d_κ = 1`), so the
overlap condition of Corollary 1 is not vacuous.

## Findings

1. **Theorem 5, wrong weights for `K ≥ 2` (major).** The display before Theorem 5 defines
   `ρ_m(w) = [C(N^c, K) π(w)]⁻¹ ∑_k C(N^c − N^c_m, K − k) ∑_{w^{*k}} π(w^{*k})` with `N^c_m` the
   controls of `w`. In the proof (appendix, "For a general `K ≥ 1`"), the factor
   `C(N^c − N^c_m, K − k)` is the number of ways to treat `K − k` controls outside `𝒩_m` when the
   realized local vector is `w^{*k}`, so `N^c_m` is the number of controls of `w^{*k}`, which is
   `k` more than in `w`. The last display re-indexes from `w^{*k}` to `w` but keeps the count.
   Correct weight: `C(N^c − N^c_m(w^{*k}), K − k)` (`rhoC`). Lean: `plusK_unbiased` proves the
   corrected estimator unbiased under a fixed number of controls on the support and the paper's
   positivity condition; `plusK_counterexample` gives `CRD(3, 1)`, `𝒩 = {0}`, `K = 2`: printed
   `ρ(1) = 5`, `ρ(0) = 0`, mean `(5/3) Y(1)`; truth and corrected mean `Y(1)`. Python adds the
   four-unit example (`CRD(4, 2)`, `𝒩 = {0, 1}`, `Y ≡ 1`: printed mean 2, printed `ρ(1,1) = 10`,
   corrected 6) and random checks with `K` up to 3. For `K = 1` the two agree
   (`C(·, 0) = 1`), so Special Cases 11 and 12 are correct.

   Reading caveat: the notation is ambiguous. If `N^c_m` inside the sum is read as the control
   count of `w^{*k}`, the printed display is the corrected weight and is right. That reading does
   not match the paper's definition of `N^c_m` (the controls of the realized vector, just before
   the display), the proof's last display, which keeps the target's count while summing over
   `w^{*k}`, or Special Cases 11 and 12, which are then no longer specializations of it. The
   finding is stated under the paper's reading (`rhoP`'s docstring says so).
2. **Theorem 4, false proof step (moderate; the statement holds).** The proof bounds
   `|Cov(X_m, X_{m'})| ≤ B² ∑_{w,w'} |r − 1| h h'` and then claims
   `∑_{w,w'} |r − 1| h h' ≤ Γ_{mm'}`. Since `Γ_{mm'} = ∑ r|r − 1| h h'`, this fails wherever
   `r < 1`. Counterexample (`gammaMM_bound_counterexample`): two outcome units sharing one unit,
   `h_m = δ_all-treated`, `h_{m'} = δ_none`, `Y ≡ 1`: `Γ_{mm'} = 0`, the left side is 1 and the
   covariance is `−1`. Repair (`var_hatY_le_stoch`): with `X_m = h Y/π`, `|r − 1| = 2(r − 1)⁺ −
   (r − 1)`, `(r − 1)⁺ ≤ r|r − 1|`, and non-negativity of `Var(hatY D S h |Y|)` (the variance of
   `M⁻¹ ∑_m |X_m|`, since `h ≥ 0`) give
   `M² Var Ŷ_h ≤ 2B²(MΔ + κΓ*)`, so the consistency conditions are unchanged (`hatY_consistent`). Needs
   `h ≥ 0`, which stochastic interventions satisfy.
3. **Two remarks (minor).**

   (a) The paragraphs after Theorem 4 say that its conditions "revert back" to Theorem 2's for
   point-mass interventions. The positivity condition does: at a point mass `Δ_m = 1/π_m(a)`
   (`deltaM_pt`). The correlation condition does not. With
   `r = π_∪(a)/(π_m(a)π_{m'}(a))`, Theorem 4 bounds `Γ_{mm'} = r|r − 1|` (`gamma_pt`) and Theorem 2
   bounds `|r − 1|`. The two agree only at `r = 1`; at `r = 0` they are `0` and `1`. Neither
   condition implies the other, as two sequences show (`t = s + 2`; Lean, `PointMass.lean`):

   - *Theorem 2's conditions hold, Theorem 4's fails* (`thm2_condition_not_thm4`). There are `t²`
     intervention units under Bernoulli(`1/t`), each connected to its own two outcome units.
     Correlated pairs have `r = t`, so `γ* = t − 1`, `Γ* = t(t − 1)`, and `κ = M = 2t²`. Then
     `κγ*/M² → 0`, while `κΓ*/M² → 1/2`.
   - *Theorem 4's conditions hold, Theorem 2's fails* (`thm4_condition_not_thm2`). There are `2t`
     intervention units in two halves, and one of them, uniformly chosen, is left untreated. There
     is one outcome unit for each intervention unit and one for each half. The halves are never both
     fully treated, so `r = 0` for that pair and `γ* ≥ 1`, with `κ` of order `M²`. Every
     `Γ_{mm'} ≤ 2/(2t − 1)`, and all marginal probabilities are at least `1/2`.

   For a point mass, consistency therefore follows from either set of conditions. An earlier version
   of this note said that the two quantities differ unless `r ∈ {0, 1}` and that the conditions
   coincide up to the factor `r ≤ 1/γ`. Both statements were wrong.

   (b) Remark 3 claims `d_o ≥ N/M` and concludes that `d_o = o(log M)` forces `N = o(M log M)`. Both
   hold when every intervention unit is in some intervention set (`card_le_mul_dO`,
   `card_isLittleO_of_dO`). The bound fails otherwise (Lean, `dO_lt_ratio_counterexample`: one
   outcome unit connected only to the first of two intervention units, with `d_o = 1` and
   `M d_o = 1 < 2 = N`). The rate fails too, by hand: `M` singleton sets and `N = M²` intervention
   units have `d_o = 1` and `N/(M log M) = M/log M → ∞`.

Observations about the prose, not tagged as findings:

- Remark 3 calls `d_o = o(log M)` "required for consistency within our framework". It is a
  sufficient condition, not a necessary one. Hand derivation: with disjoint sets of size `⌊ln M⌋`
  under Bernoulli(1/2), `γ⁻¹ ≤ M^{ln 2} = o(M)` and `κ = 0`, so Theorem 2 gives consistency although
  `d_o/ln M → 1`. "Within our framework" may only mean Corollary 1's hypotheses, so this is not
  counted as an error.
- The prose after Theorem 5 calls the upward-closure condition "necessary". As a general statement
  it is not for `K = 2`. Exact computation: `W ∈ {0011, 1100}` with probability `1/2` each and
  `𝒩 = {0, 1}` has local support `{00, 11}`, which is not upward closed, and the corrected `+2`
  estimator is unbiased for the two outcome vectors checked. By hand it is unbiased for every
  outcome: `ρ(11) = 2`, `ρ(00) = 0`, and both sides equal `Y(11)`.
- Slips of notation: the `+K` estimand sums over "vectors" of distinct controls but divides by
  `C(N^c, K)`, so subsets are meant; the B-SUTVA paragraph has `Y_N(w_{𝒩_N})` for `Y_M(w_{𝒩_M})`; the
  display after Definition 6 has the upper limit `m` for `M` and `h_α(w)` for `g_α(w)`; Theorem 4
  has `Γ*_{s,a}` for `Γ*_{s,α}`.

Checked and correct, though the text gives little detail: Proposition 1's third term (the Young
bound for pairs with `π_∪(a) = 0`), the equality case, and the same-sign remark (Lean); the claim
after Proposition 3 that every term is needed even when outcomes share a sign (Lean,
`vhat_terms_needed`: two outcome units sharing one intervention unit, a fair coin, `Y ≡ 1`,
`Var τ̂ = E V̂ = 4`, and expectation `3` without any one of the four pieces); and Corollary 1's
derivation (when `κ > 0`, `d_κ ≥ 1` forces `M²/κ → ∞`; Lean).

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 4 | positivity, `Pos D S h` | without it the theorem is false: a design that never treats the one unit, `h` the point mass at treatment, and `Y(1) = 1` give `Ŷ = 0`, `Δ = Γ* = 0`, and target 1 (exact computation) | stated elsewhere in the paper (Theorem 3), not repeated in Theorem 4 |
| Theorem 4 | `h ≥ 0` | the repaired step uses `Var(hatY D S h |Y|) ≥ 0` with `h` as weights | implied by the setting (`h` is a distribution) |
| Theorems 2, 4 | `γ_s`, `γ*_s`, `Δ_s`, `Γ*_s` are bounds, not the exact minimum and maxima | covers sequences where no pair is correlated and the maximum is over the empty set | equivalent to the printed form when the maxima exist |
| Theorems 2, 4 | `B` does not depend on `s` | "bounded" outcomes along a sequence | reading of Assumption 2 |
| Theorems 2, 4, Corollary 1 | consistency is convergence in probability of `Ŷ − Ȳ` to 0 | the target moves with `s` | reading of "consistent" |
| Theorem 5 | the average is over `K`-subsets of the controls | the divisor is `C(N^c, K)` | reading of "vectors" |
| Theorem 5 | none on `K ≤ N^c` | for `K > N^c` both sides are zero | the Lean is more general, trivially |
| Special Case 11 | `v` possible, `N^c` controls on the support | the printed formula divides by `π_m(v)` | stated in Theorem 5's setting |
| Remark 1, second sentence | `π_m(0), π_{m'}(1) ≠ 0` | the term divides by them | stated in Theorem 1 |
| Remark 3 | every intervention unit is in some intervention set | the bound fails without it | omitted by the paper (finding 3) |

## Not formalized

- **§3, randomization tests** of the sharp null of no effect: classical Fisher tests on the
  bipartite exposure, nothing new to prove.
- **Special Cases 1–8 and 10**: definitions of estimands and examples (Bernoulli, complete
  randomization, direct and spillover effects, point masses, target exposures, the implementable
  CRD policy). The framework covers them through `hatY`/`barY` with the corresponding `h`.
- **Special Case 12** (complete-randomization `K = 1` weight): a closed form for
  `rhoP` at `K = 1`; checked exactly in Python.
- **§6, the high-speed-rail application** and Appendix B (results under the second-degree graph).

## Modules

- `ExperimentLib/Core/Model/InterventionSets.lean` and `InterventionSetsBernoulli.lean` (shared):
  local assignments, `pi1`, `pi2`, `hatY`, `barY`, `pt`, B-SUTVA, Theorem 3(a), Definition 6, and the
  Bernoulli design.
- `Unbiased.lean`: Theorem 1(a), Remark 2, and the example printed just before Definition 6.
- `Variance.lean`: `covK`, Theorems 1(b)–(c) and 3(b)–(c), Remark 1.
- `VarianceEst.lean`: the Proposition 3 estimator for any weights, its exact bias, Propositions
  1–3, the same-sign remark, the trimmed variants.
- `TermsNeeded.lean`: the experiment in which every term of Proposition 3's estimator is needed.
- `Consistency.lean`: Theorems 2 and 4 (finite bounds and sequences), the Theorem 4 step
  counterexample, `deltaM_pt`, `gamma_pt`.
- `Bernoulli.lean`: Special Case 9, Remark 1 under a Bernoulli design, Corollary 1, Remark 3.
- `PointMass.lean`: the two sequences of finding 3(a), and the applied witnesses for Corollary 1 and
  Remark 3.
- `PlusK.lean`: the `+K` estimand, printed and corrected weights, Theorem 5 corrected, Special
  Case 11, the `K = 2` counterexample, the overlapping witness `crd32_unbiased`.
- `Witness.lean`: the overlapping-sets witness. `WitnessApplied.lean`: applied witnesses for
  Theorems 1(b), 2, 3(b), and 4, and Remark 1.
- `Paper.lean`: aliases by paper numbering.

## Upstream search

Logs in `~/data/experiment-lib/logs/upstream-search/`: `2026-12-21-psim-rederivation.txt` (the
reviewer's terms) and `2026-12-21-papadogeorgou-fixes.txt`. No result is left out for lack of an
upstream tool.

- **Finite designs, expectation, variance, and Chebyshev: present.** Causalean's `FiniteDesign` and
  `vendor/Causalean/Stat/FiniteDesign/Chebyshev.lean`; the limit step goes through
  `tendsto_pr_of_var`.
- **Bernoulli design and independence over disjoint blocks: present.** `indepFun_prodDesign_blocks`
  in `vendor/Causalean/Stat/FiniteDesign/ProductMeasure.lean` states independence of functions under
  the design's measure. `pi2_bern_of_disjoint` is the same fact as an identity between the point
  probabilities `pi2` and `pi1`, proved in a few lines from the product formula `Pr_all`, so that
  the measure layer is not needed.
- **Conservative variance estimation with zero joint probabilities: partial.**
  `vendor/Causalean/Experimentation/ExposureMappingInterference/Variance/Conservative.lean`
  (`E_htVarEst_add_htA2_ge`, `E_htEffectVarEstA_ge`) has the Aronow–Samii estimators with the Young
  correction, for exposure arms. It covers the point-mass case of Proposition 1. It has neither
  arbitrary real weights over local assignments nor the within-unit term that Propositions 2 and 3
  need. All three propositions are proved here from one contrast identity, `E_vhat`.
- **Horvitz–Thompson variance: partial.** PaperLib
  `Statistics/SurveySampling/HorvitzThompson.lean` treats inclusion indicators in a finite
  population, not weights over local treatment vectors.

## Statement grades

The entries come from a fresh-context reviewer who read only the Lean. That review found six
aliases weaker than their label or drifting from it, and the Lean was changed in response. The
entries for `special_case_9_law`, `remark_1_indep`, `remark_1_indep_bernoulli`, `prop_1_remark`,
`prop_2_remark`, `remark_3_rate`, `thm_3_c`, `prop_3_terms_needed`, `thm_4_remark_positivity`,
`thm_4_remark_counterexample`, `thm_4_remark_counterexample_converse`, `special_case_11`, and
`special_case_11_agree` were written by the author of those changes. A second reader then graded
them from the Lean and agreed (`~/data/experiment-lib/logs/jrn-714/batch-2/new-statement-grades.md`).
The regrading of `remark_1`, `prop_3_noB`, and `prop_3_noD` is the author's.

```yaml
# Common setting of the back-translations:
# - N: finite set of intervention units; M: finite set of outcome units (either may be empty). m, m' range over M.
# - S_m: an arbitrary subset of N for each m (may be empty; no bipartite graph or covering assumed).
# - A "design" D is a probability mass function on treatment vectors z in {0,1}^N. E, Var, Cov, Pr are under D.
# - A local assignment for m is w in {0,1}^{S_m}. W_m(z) is z restricted to S_m. "a" also denotes the constant local vector.
# - Potential outcomes: Y_m : {0,1}^{S_m} → R (dependence only through W_m is built into the type).
# - pi_m(w) = Pr(W_m = w). pi_{mm'}(w,w') = Pr(W_m = w, W_{m'} = w').
# - Positivity of weights g_m(w) (any reals): g_m(w) ≠ 0 implies pi_m(w) ≠ 0, all m, w.
# - Weighting estimator: Ŷ_g(z) = |M|^{-1} sum_m g_m(W_m) Y_m(W_m) / pi_m(W_m).  Target: Ȳ_g = |M|^{-1} sum_m sum_w g_m(w) Y_m(w).
# - Point mass delta_a: g_m(w) = 1{w = a}. Ŷ(a) = Ŷ_{delta_a}; Ȳ(a) = |M|^{-1} sum_m Y_m(a). Ȳ(W) = |M|^{-1} sum_m Y_m(W_m).
# - Division by zero is 0 (so for |M| = 0 every estimator and target is 0).
# - I_m(a) = 1{W_m = a}.
- alias: def_1
  label: Definition 1
  grade: matched
  back_translation: |
    Definition. Given sets S_m, the map sending (m, z) to the restriction of z to S_m.
    The sets S_m themselves are a free parameter; nothing defines them.
- alias: assumption_1
  label: Assumption 1
  grade: matched
  back_translation: |
    Property of outcomes Yf_m(z) on full treatment vectors: for every m and z, z', if z_n = z'_n
    for all n in S_m, then Yf_m(z) = Yf_m(z').
- alias: assumption_1_factor
  label: Assumption 1
  grade: matched
  back_translation: |
    If Yf satisfies the property above, then for all m, z: Yf_m(z) = Yf_m(z~), where z~ equals z on
    S_m and is 0 (control) off S_m.
- alias: definition5
  label: Definition 5
  grade: matched
  back_translation: |
    Definition. pi_m(w) = sum of D(z) over z whose restriction to S_m is w.
- alias: definition6
  label: Definition 6
  grade: matched
  back_translation: |
    Definition. A family h_m on {0,1}^{S_m} (real valued) is implementable if there is a design G on
    {0,1}^N (any design, unrelated to D) with h_m(w) = Pr_G(W_m = w) for all m and w.
- alias: def_6_display
  label: Definition 6
  grade: matched
  back_translation: |
    For any design G, h and Y with h_m(w) = Pr_G(W_m = w) for all m, w:
    |M|^{-1} sum_m sum_w h_m(w) Y_m(w) = E_G[ |M|^{-1} sum_m Y_m(W_m) ].
- alias: def_6_example
  label: Example after Definition 6
  grade: matched
  back_translation: |
    Let h be any family, m, m' outcome units and n a unit in both S_m and S_m'. If h_m is the point
    mass at all-treated and h_m' the point mass at all-control, then h is not implementable.
- alias: special_case_9
  label: Special Case 9
  grade: matched
  back_translation: |
    For every q in [0,1], the family h_m(w) = prod_{n in S_m} q^{w_n} (1-q)^{1-w_n} is implementable.
- alias: special_case_9_law
  label: Special Case 9
  grade: matched
  back_translation: |
    Under independent Bernoulli(q) treatment of all units in N, 0 ≤ q ≤ 1, for every m and w:
    pi_m(w) = prod_{n in S_m} q^{w_n} (1-q)^{1-w_n}.
- alias: thm_1_a
  label: Theorem 1(a)
  grade: matched
  back_translation: |
    For any design, Y and arm a: if pi_m(a) > 0 for all m, then E[Ŷ(a)] = Ȳ(a).
- alias: thm_1_a_aon
  label: Theorem 1(a)
  grade: matched
  back_translation: |
    If pi_m(0) > 0 and pi_m(1) > 0 for all m, then E[Ŷ(1) - Ŷ(0)] = Ȳ(1) - Ȳ(0).
- alias: thm_1_a_sq1
  label: Theorem 1(a)
  grade: matched
  back_translation: |
    If pi_m(0) > 0 for all m: E[ (Ȳ(W) - Ŷ(0)) - (Ȳ(W) - Ȳ(0)) ] = 0.
- alias: thm_1_a_sq0
  label: Theorem 1(a)
  grade: matched
  back_translation: |
    If pi_m(1) > 0 for all m: E[ (Ŷ(1) - Ȳ(W)) - (Ȳ(1) - Ȳ(W)) ] = 0.
- alias: thm_1_b
  label: Theorem 1(b)
  grade: matched
  back_translation: |
    If pi_m(a) > 0 for all m:
    Var Ŷ(a) = |M|^{-2} sum_{m,m'} (pi_{mm'}(a,a) - pi_m(a) pi_m'(a))
                  * Y_m(a) Y_m'(a) / (pi_m(a) pi_m'(a)),
    the sum over all ordered pairs including m = m'.
- alias: thm_1_b_diag
  label: Theorem 1(b)
  grade: matched
  back_translation: |
    For every design, m and a: pi_{mm}(a,a) - pi_m(a)^2 = pi_m(a) (1 - pi_m(a)).
- alias: thm_1_c
  label: Theorem 1(c)
  grade: matched
  back_translation: |
    If pi_m(0), pi_m(1) > 0 for all m, then both:
    (i) Cov(Ŷ(0), Ŷ(1)) = |M|^{-2} sum_{m,m'} c_{mm'}, where, when pi_{mm'}(0,1) ≠ 0,
        c = (pi_{mm'}(0,1) - pi_m(0) pi_m'(1)) Y_m(0) Y_m'(1) / (pi_m(0) pi_m'(1)),
        and otherwise c = -Y_m(0) Y_m'(1);
    (ii) Var(Ŷ(1) - Ŷ(0)) = Var Ŷ(0) + Var Ŷ(1) - 2 Cov(Ŷ(0), Ŷ(1)).
- alias: remark_1
  label: Remark 1
  grade: matched
  back_translation: |
    For any design: if some unit n lies in both S_m and S_m', then Pr(W_m = all 0, W_m' = all 1) = 0.
- alias: remark_1_indep
  label: Remark 1
  grade: matched
  back_translation: |
    For any design, Y, m, m': if pi_m(0) ≠ 0, pi_m'(1) ≠ 0, and pi_{mm'}(w,w') = pi_m(w) pi_m'(w')
    for all w, w' (the two local assignments are independent), then the summand c_{mm'} of thm_1_c(i)
    is 0.
- alias: remark_1_indep_bernoulli
  label: Remark 1
  grade: matched
  back_translation: |
    Under independent Bernoulli(p) treatment with 0 < p < 1, if S_m and S_m' are disjoint, then the
    summand c_{mm'} of thm_1_c(i) is 0.
- alias: remark_1_bernoulli
  label: Remark 1
  grade: side result
  back_translation: |
    Under independent Bernoulli(p) treatment with 0 < p < 1, for all m, m' and a:
    pi_{mm'}(a,a) ≠ pi_m(a) pi_m'(a)  if and only if  S_m and S_m' intersect.
- alias: prop_1_a
  label: Proposition 1
  grade: matched
  back_translation: |
    Define |M|^2 V_a(z) = sum_m I_m(a) (1 - pi_m(a)) Y_m(W_m)^2 / pi_m(a)^2
      + sum_{m ≠ m'} T_{mm'}, where, if pi_{mm'}(a,a) ≠ 0,
      T = I_m I_m' / (pi_m(a) pi_m'(a)) * (1 - pi_m(a) pi_m'(a) / pi_{mm'}(a,a)) Y_m(W_m) Y_m'(W_m'),
      else T = ( I_m Y_m(W_m)^2 / pi_m(a) + I_m' Y_m'(W_m')^2 / pi_m'(a) ) / 2.
    If pi_m(a) > 0 for all m: Var Ŷ(a) ≤ E[V_a].
- alias: prop_1_eq
  label: Proposition 1
  grade: matched
  back_translation: |
    If pi_m(a) > 0 for all m and pi_{mm'}(a,a) > 0 for all m ≠ m', then E[V_a] = Var Ŷ(a)
    (V_a as in prop_1_a).
- alias: prop_1_cov
  label: Proposition 1
  grade: side result
  back_translation: |
    Define |M|^2 C(z) = sum_{m,m'} (all ordered pairs, including m = m') T_{mm'}, where, if
    pi_{mm'}(0,1) ≠ 0,
      T = I_m(0) I_m'(1) / (pi_m(0) pi_m'(1)) * (1 - pi_m(0) pi_m'(1) / pi_{mm'}(0,1))
          * Y_m(W_m) Y_m'(W_m'),
    else T = -( I_m(0) Y_m(W_m)^2 / pi_m(0) + I_m'(1) Y_m'(W_m')^2 / pi_m'(1) ) / 2.
    If pi_m(0), pi_m(1) > 0 for all m: E[C] ≤ Cov(Ŷ(0), Ŷ(1)).
- alias: prop_1_b
  label: Proposition 1
  grade: matched
  back_translation: |
    With V_0, V_1 as in prop_1_a and C as in prop_1_cov, and pi_m(0), pi_m(1) > 0 for all m:
    Var(Ŷ(1) - Ŷ(0)) ≤ E[V_0 + V_1 - 2 C].
- alias: prop_1_remark
  label: Remark after Propositions 1 and 2
  grade: matched
  back_translation: |
    Let pi_m(a) > 0 for all m and Y_m(w) Y_m'(w') ≥ 0 for all m, w, m', w'. Let T be, at realized W,
    |M|^2 T(z) = sum_m (1 - pi_m)(Y_m g_m/pi_m)^2
      + sum_{m ≠ m'} g_m g_m'/pi_{mm'} * (pi_{mm'}/(pi_m pi_m') - 1) Y_m Y_m'   with g = delta_a,
    which is V_a of prop_1_a without its third (pi_{mm'}(a,a) = 0) term.
    Then Var Ŷ(a) ≤ E[T] and E[T] ≤ E[V_a].
- alias: prop_2_remark
  label: Remark after Propositions 1 and 2
  grade: matched
  back_translation: |
    Let each h_m be a probability distribution on {0,1}^{S_m} with positivity, and Y_m(w) Y_m'(w') ≥ 0
    for all m, w, m', w'. With T as in prop_1_remark at g = h, which is V of prop_2 without the term
    (h_m/pi_m)(1 - h_m) Y_m^2 and without the two lambda terms:
    Var Ŷ_h ≤ E[T] and E[T] ≤ E[V].
- alias: remark_2_sq1
  label: Remark 2
  grade: matched
  back_translation: |
    For any design and Y (no positivity):
    Var( (Ȳ(W) - Ŷ(0)) - (Ȳ(W) - Ȳ(0)) ) = Var Ŷ(0).
- alias: remark_2_sq0
  label: Remark 2
  grade: matched
  back_translation: |
    For any design and Y (no positivity):
    Var( (Ŷ(1) - Ȳ(W)) - (Ȳ(1) - Ȳ(W)) ) = Var Ŷ(1).
- alias: thm_2_finite
  label: Theorem 2
  grade: side result
  back_translation: |
    Fix a, reals B, gamma > 0, g*. Suppose |Y_m(a)| ≤ B and pi_m(a) ≥ gamma for all m, and
    |pi_{mm'}(a,a)/(pi_m(a) pi_m'(a)) - 1| ≤ g* for every m ≠ m' with
    pi_{mm'}(a,a) ≠ pi_m(a) pi_m'(a). Let kappa be the number of such ordered pairs. Then
    Var Ŷ(a) ≤ B^2 (|M| (1/gamma - 1) + kappa g*) / |M|^2.
- alias: thm_2
  label: Theorem 2
  grade: matched
  back_translation: |
    Take a sequence s = 0,1,... of experiments (N_s, M_s, S_s, D_s, Y_s), a fixed arm a, a constant B
    and sequences gamma_s > 0, g*_s with: |Y_{s,m}(a)| ≤ B; pi_{s,m}(a) ≥ gamma_s; the ratio bound
    |r - 1| ≤ g*_s on correlated pairs m ≠ m'; (1/gamma_s)/|M_s| → 0; and
    kappa_s g*_s / |M_s|^2 → 0 (kappa_s as in thm_2_finite). Then for every eps > 0,
    Pr_s( |Ŷ_s(a) - Ȳ_s(a)| ≥ eps ) → 0.
- alias: cor_1_kappa
  label: Corollary 1
  grade: matched
  back_translation: |
    Under Bernoulli(p), 0 < p < 1, the number of ordered pairs m ≠ m' whose all-a events are
    correlated equals the number of ordered pairs m ≠ m' with S_m and S_m' intersecting.
- alias: cor_1
  label: Corollary 1
  grade: matched
  back_translation: |
    Sequence of experiments with every D_s Bernoulli(p), the same fixed p in (0,1); fixed arm a;
    |Y_{s,m}(a)| ≤ B; naturals dO_s ≥ |S_{s,m}| for all m and dK_s ≥ |S_{s,m} n S_{s,m'}| for all
    m ≠ m'. Let k_s be the number of ordered overlapping pairs m ≠ m'. Suppose |M_s| → infinity,
    dO_s / log|M_s| → 0, and dK_s / log(|M_s|^2 / k_s) → 0. Then for every eps > 0,
    Pr_s( |Ŷ_s(a) - Ȳ_s(a)| ≥ eps ) → 0.
- alias: remark_3
  label: Remark 3
  grade: repair
  back_translation: |
    If |S_m| ≤ d for all m and every n in N belongs to some S_m, then |N| ≤ |M| d.
- alias: remark_3_rate
  label: Remark 3
  grade: repair
  back_translation: |
    Sequence of experiments and naturals d_s with |S_{s,m}| ≤ d_s for all m, every n in N_s in some
    S_{s,m}, and d_s / log|M_s| → 0. Then |N_s| / (|M_s| log|M_s|) → 0.
- alias: remark_3_counterexample
  label: Remark 3
  grade: counterexample
  back_translation: |
    With one outcome unit, two intervention units {0,1} and S = {0}: |S| ≤ 1; it is false that every
    intervention unit is in some S_m; and |M| * 1 = 1 < 2 = |N|.
- alias: thm_3_a
  label: Theorem 3(a)
  grade: matched
  back_translation: |
    For any real weights h with positivity: E[Ŷ_h] = Ȳ_h.
- alias: thm_3_a_contrast
  label: Theorem 3(a)
  grade: matched
  back_translation: |
    For h, h' both with positivity: E[Ŷ_h' - Ŷ_h] = Ȳ_h' - Ȳ_h.
- alias: thm_3_b
  label: Theorem 3(b)
  grade: matched
  back_translation: |
    For real weights h with positivity (need not be probabilities):
    Var Ŷ_h = |M|^{-2} [ sum_m ( sum_w pi_m(w)(1 - pi_m(w)) (Y_m(w) h_m(w)/pi_m(w))^2
                               - sum_{w ≠ w'} Y_m(w) Y_m(w') h_m(w) h_m(w') )
      + sum_{m ≠ m'} sum_{w,w'} (pi_{mm'}(w,w')/(pi_m(w) pi_m'(w')) - 1)
                       Y_m(w) Y_m'(w') h_m(w) h_m'(w') ].
- alias: thm_3_c
  label: Theorem 3(c)
  grade: matched
  back_translation: |
    For real weights h, h' both with positivity, with g = h' - h:
    Var(Ŷ_h' - Ŷ_h) = |M|^{-2} [ sum_m ( sum_w pi_m(w)(1 - pi_m(w)) (Y_m(w) g_m(w)/pi_m(w))^2
                               - sum_{w ≠ w'} Y_m(w) Y_m(w') g_m(w) g_m(w') )
      + sum_{m ≠ m'} sum_{w,w'} (pi_{mm'}(w,w')/(pi_m(w) pi_m'(w')) - 1)
                       Y_m(w) Y_m'(w') g_m(w) g_m'(w') ].
- alias: prop_2
  label: Proposition 2
  grade: matched
  back_translation: |
    Let each h_m be a probability distribution on {0,1}^{S_m}, with positivity. Let
    lambda_{mm'}(w) = sum of h_m'(w') over w' with pi_{mm'}(w,w') = 0, and (all at realized W)
    |M|^2 V = sum_m [ (1 - pi_m) (h_m Y_m / pi_m)^2 + (h_m/pi_m)(1 - h_m) Y_m^2 ]
      + sum_{m ≠ m'} [ h_m h_m' / pi_{mm'} * (pi_{mm'}/(pi_m pi_m') - 1) Y_m Y_m'
                        + h_m lambda_{mm'} Y_m^2 / (2 pi_m) + h_m' lambda_{m'm} Y_m'^2 / (2 pi_m') ].
    Then Var Ŷ_h ≤ E[V].
- alias: prop_3
  label: Proposition 3
  grade: matched
  back_translation: |
    For h, h' with positivity (not required to be distributions), g = h' - h,
    l_{mm'}(w) = sum of |g_m'(w')| over w' with pi_{mm'}(w,w') = 0, and (at realized W)
    |M|^2 V_g = sum_m [ (1 - pi_m)(Y_m g_m/pi_m)^2 + Y_m^2 |g_m|/pi_m * sum_{w' ≠ W_m} |g_m(w')| ]
      + sum_{m ≠ m'} [ g_m g_m'/pi_{mm'} * (pi_{mm'}/(pi_m pi_m') - 1) Y_m Y_m'
                        + |g_m| l_{mm'} Y_m^2/(2 pi_m) + |g_m'| l_{m'm} Y_m'^2/(2 pi_m') ]:
    Var(Ŷ_h' - Ŷ_h) ≤ E[V_g].
- alias: prop_3_bias
  label: Proposition 3
  grade: side result
  back_translation: |
    For any weights g with positivity, V_g as in prop_3:
    E[V_g] = Var Ŷ_g + |M|^{-2} ( sum_m B_m + sum_{m ≠ m'} P_{mm'} ), where
    B_m = sum_{w ≠ w'} ( |g_m(w)||g_m(w')| Y_m(w)^2 + Y_m(w) Y_m(w') g_m(w) g_m(w') ),
    P_{mm'} = sum over (w,w') with pi_{mm'}(w,w') = 0 of
      ( g_m Y_m g_m' Y_m' + |g_m g_m'| Y_m^2/2 + |g_m g_m'| Y_m'^2/2 ).
- alias: prop_3_terms_needed
  label: Proposition 3
  grade: matched
  back_translation: |
    One experiment: N has one unit, treated with probability 1/2; two outcome units, both with S_m = N;
    Y = 1 everywhere; h' = delta_1, h = delta_0. Then Var(Ŷ_h' - Ŷ_h) = 4 and E[V_g] = 4 (V_g as in
    prop_3). Removing from V_g any one of: the term (1 - pi_m)(Y_m g_m/pi_m)^2; the second within-unit
    term; the product term over pairs; the two l-terms, gives expectation 3.
- alias: prop_3_noB
  label: Proposition 3
  grade: side result
  back_translation: |
    Let V' be V_g without the term Y_m^2 |g_m|/pi_m * sum_{w' ≠ W_m} |g_m(w')|. With positivity:
    E[V'] = Var Ŷ_g + |M|^{-2} ( sum_m sum_{w ≠ w'} Y_m(w) Y_m(w') g_m(w) g_m(w')
                                     + sum_{m ≠ m'} P_{mm'} ).
- alias: prop_3_noD
  label: Proposition 3
  grade: side result
  back_translation: |
    Let V'' be V_g without the two l-terms. With positivity:
    E[V''] = Var Ŷ_g + |M|^{-2} ( sum_m B_m
        + sum_{m ≠ m'} sum_{pi_{mm'}(w,w') = 0} g_m(w) Y_m(w) g_m'(w') Y_m'(w') ).
- alias: thm_4_finite
  label: Theorem 4
  grade: side result
  back_translation: |
    Let h ≥ 0 with positivity, |Y_m(w)| ≤ B for all m, w. Suppose for all m
    sum_w pi_m(w) (h_m(w)/pi_m(w))^2 ≤ Delta, and for all m ≠ m' whose local vectors are dependent
    (some w,w' with pi_{mm'} ≠ pi_m pi_m')
    Gamma_{mm'} = sum_{w,w'} pi_{mm'} |pi_{mm'}/(pi_m pi_m') - 1| h_m h_m' / (pi_m pi_m') ≤ G*.
    With kappa the number of ordered dependent pairs:
    Var Ŷ_h ≤ 2 B^2 (|M| Delta + kappa G*) / |M|^2.
- alias: thm_4
  label: Theorem 4
  grade: matched
  back_translation: |
    Sequence of experiments with weights h_s ≥ 0 satisfying positivity, |Y| ≤ B (all local vectors),
    Delta_s and G*_s bounding the two quantities of thm_4_finite, Delta_s/|M_s| → 0 and
    kappa_s G*_s/|M_s|^2 → 0. Then for every eps > 0, Pr_s(|Ŷ_{h_s} - Ȳ_{h_s}| ≥ eps) → 0.
- alias: thm_4_step_counterexample
  label: Theorem 4
  grade: side result
  back_translation: |
    For any design, m, m' sharing a unit, and h with h_m = point mass at all-1, h_m' = point mass at
    all-0: Gamma_{mm'} = 0;  sum_{w,w'} |pi_{mm'}/(pi_m pi_m') - 1| h_m(w) h_m'(w') = 1;  and
    sum_{w,w'} (pi_{mm'}/(pi_m pi_m') - 1) h_m(w) h_m'(w') = -1 (the covariance kernel with Y = 1).
- alias: thm_4_remark_positivity
  label: Remark after Theorem 4
  grade: matched
  back_translation: |
    For any design, a, m, with h the point mass at a:
    sum_w pi_m(w) (h_m(w)/pi_m(w))^2 = 1/pi_m(a) (both 0 if pi_m(a) = 0).
- alias: thm_4_remark
  label: Remark after Theorem 4
  grade: repair
  back_translation: |
    For any design, a, m, m': with h the point mass at a,
    Gamma_{mm'} = r |r - 1|, where r = pi_{mm'}(a,a) / (pi_m(a) pi_m'(a)).
- alias: thm_4_remark_counterexample
  label: Remark after Theorem 4
  grade: counterexample
  back_translation: |
    With t = s + 2: t^2 intervention units, independently treated with probability 1/t; two outcome units
    for each intervention unit i, both with S_m = {i}; arm a = 1. Then, for all s:
    pi_m(1) ≥ 1/t; |r - 1| ≤ t - 1 on the all-1-correlated pairs m ≠ m'; t/|M| → 0;
    kappa_s (t - 1)/|M|^2 → 0 (kappa_s as in thm_2_finite). And for every sequence G_s with
    Gamma_{mm'} ≤ G_s for all dependent pairs m ≠ m' (Gamma of thm_4_finite at h = delta_1),
    kappa'_s G_s/|M|^2 does not tend to 0, kappa'_s being the number of ordered dependent pairs.
- alias: thm_4_remark_counterexample_converse
  label: Remark after Theorem 4
  grade: counterexample
  back_translation: |
    With t = s + 2: 2t intervention units split into two halves, exactly one left untreated, uniformly at
    random; one outcome unit with S = {i} for each unit i and one with S = half b for each half; a = 1.
    Then pi_m(1) ≥ 1/2 and sum_w pi_m (h_m/pi_m)^2 ≤ 2 for h = delta_1; Gamma_{mm'} ≤ 2/(2s + 3) for
    all m ≠ m'; 2/|M| → 0; kappa'_s (2/(2s + 3))/|M|^2 → 0. And for every sequence g_s with
    |r - 1| ≤ g_s on the all-1-correlated pairs, kappa_s g_s/|M|^2 does not tend to 0.
- alias: thm_5_corrected
  label: Theorem 5
  grade: repair
  back_translation: |
    Let C(z) = {n : z_n = 0} (controls among all of N), and for a natural K define the random estimand
    Ȳ+K(z) = |M|^{-1} sum_m  binom(|C(z)|,K)^{-1} sum_{T subset C(z), |T| = K} Y_m(W_m(z with T treated)).
    For u, v local vectors let d(u,v) = number of coordinates where they differ, c(u) = number of
    zeros of u, and
    rho_m(v) = sum_{u ≤ v, d(u,v) ≤ K} binom(Nc - c(u), K - d(u,v)) pi_m(u)
               / ( binom(Nc,K) pi_m(v) ).
    Suppose (i) every z with D(z) > 0 has exactly Nc controls, and (ii) for all m and u ≤ v,
    pi_m(u) > 0 implies pi_m(v) > 0. Then
    E[ |M|^{-1} sum_m rho_m(W_m) Y_m(W_m) ] = E[ Ȳ+K ].
- alias: thm_5_counterexample
  label: Theorem 5
  grade: counterexample
  back_translation: |
    Design: exactly one of three units treated, uniformly. One outcome unit with S = {unit 0}; any Y.
    Let rho' be rho_m above with binom(Nc - c(v), K - d(u,v)) (controls counted in the argument v)
    in place of binom(Nc - c(u), ...). With Nc = K = 2: hypotheses (i), (ii) of thm_5_corrected hold;
    E[Ȳ+2] = Y(1); the rho-estimator has mean Y(1); the rho'-estimator has mean (5/3) Y(1).
- alias: special_case_11
  label: Special Case 11
  grade: matched
  back_translation: |
    Suppose every z with D(z) > 0 has exactly Nc controls, and pi_m(v) > 0. With rho' as in
    thm_5_counterexample and c(v) the number of zeros of v:
    rho'_m(v) at K = 1 equals (1/Nc) [ Nc - c(v) + ( sum of pi_m(u) over u ≤ v differing from v in exactly
    one coordinate ) / pi_m(v) ].
- alias: special_case_11_agree
  label: Special Case 11
  grade: side result
  back_translation: |
    For every design, Nc, m, and local vector v: rho'_m(v) with K = 1 equals rho_m(v) with K = 1
    (rho as in thm_5_corrected, rho' as in thm_5_counterexample). No hypotheses.
```

## Proof sketches

```yaml
- label: "Definition 1"
  sketch: |
    This is a definition, with nothing to prove. The intervention sets are a free parameter
    `S : M → Finset N`, which stands for the bipartite graph, and the alias `res` is the restriction
    `w_{𝒩_m}` of an assignment to `S m`.
- label: "Assumption 1"
  sketch: |
    `BSUTVA` states that two full assignments agreeing on `S m` give unit `m` the same outcome.
    `bsutva_factor` applies it to `z` and to the extension by control of `res S m z`, which agree
    on `S m`. All later results take `Y_m` as a function of the local assignment.
- label: "Definition 5"
  sketch: |
    This is a definition, with nothing to prove. `pi1` is the pushforward of the design under the
    restriction `res`; `pi1_eq_Pr` identifies it with `Pr(W_{𝒩_m} = v)`.
- label: "Definition 6"
  sketch: |
    For the display after the definition, `barY_of_implied` expands the design average of the
    realized mean outcome unit by unit. `E_res` turns each unit's expectation into a sum against
    `pi1`, which equals `h_m` by implementability. The weight is the implying design `g`, where the
    paper's display prints `h_α`.
- label: "Example after Definition 6"
  sketch: |
    Suppose a design `G` implied "treat all" on `𝒩_m` and "treat none" on `𝒩_{m'}`, two sets that
    share a unit. Then `π_{m'}` vanishes away from the all-control vector, so summing the joint law
    over `m'` puts `π_m(1) = 1` on the pair (all treated, all control). `pi2_conflict` says that
    pair has probability zero, a contradiction.
- label: "Special Case 9"
  sketch: |
    The witness design is Bernoulli(`q`) on all intervention units. `pi1_bern` shows its law on
    each intervention set is the product of the same Bernoulli factors `h_{m,α}`.
- label: "Theorem 1(a)"
  sketch: |
    `E_hatYa` is `E_hatY` at the point-mass weights: each unit's term has expectation
    `∑_v g_m(v) Y_m(v)` because `π_m` cancels wherever `g_m ≠ 0`, and `barY_pt` identifies the
    target. The all-or-none claim is linearity. In the status-quo claims the random `Ȳ(W)` cancels
    between estimator and estimand, so only one arm needs positivity.
- label: "Theorem 1(b)"
  sketch: |
    `Cov_hatY` writes the covariance of two weighting estimators as a double sum over units of a
    kernel `covK`, using `Cov_wt` and linearity. `covK_pt` reduces the kernel at point masses to
    `(π_{mm'}/(π_m π_{m'}) − 1) Y_m Y_{m'}`, which gives `var_hatYa_eq`. The diagonal
    `c_mm = π_m(1 − π_m)` follows from `pi2_self`.
- label: "Theorem 1(c)"
  sketch: |
    `Cov_hatY` and `covK_pt` give the covariance of the two arms as a double sum. Splitting on
    whether the joint probability is zero gives the printed two-part form, the zero-probability
    terms reducing to `−Y_m(0) Y_{m'}(1)`. The variance of the difference is the usual two-variable
    identity.
- label: "Remark 1"
  sketch: |
    If the two sets share a unit, the two local assignments disagree on it, so `pi2_conflict` gives
    joint probability zero. If the two local assignments are independent, the joint probability is the
    product, which is nonzero, so the first branch of the covariance term applies and its factor
    `π_{mm'} − π_m π_{m'}` is zero (`cov_term_eq_zero_of_indep`). `pi2_bern_of_disjoint` factors the
    Bernoulli product over two disjoint sets, which gives the paper's example. `corr_iff_overlap`,
    tagged beside the remark, compares `c^{|S_m ∪ S_m'|}` with `c^{|S_m| + |S_m'|}`.
- label: "Proposition 1"
  sketch: |
    `vhatA_eq` shows the printed estimator is the general contrast estimator `vhat` at a point
    mass, so `E_vhat` gives its expectation as the variance plus two bias terms. The within-unit
    bias vanishes for a point mass and the pair bias is nonnegative by Young's inequality
    (`young_pair`), with every pair term zero when all joint probabilities are positive. The
    covariance lower bound `E_covLB_le` is proved term by term, using `(a − b)² ≥ 0` on the pairs
    that are never jointly observed, and the all-or-none bound adds the three.
- label: "Remark after Propositions 1 and 2"
  sketch: |
    `E_vhatTrim` computes the expectation of the estimator without the Young correction terms: the
    variance plus the within-unit cross products and the products over never-jointly-observed pairs.
    With non-negative weights and outcomes of one sign both sums are nonnegative, so the trimmed
    estimator is conservative. The dropped terms are squares times nonnegative factors, so the trimmed
    estimator is at most the full one for every assignment (`vhatTrim_le_vhat`), and so in expectation.
    `vhatA_eq` and `vhatStoch_eq` identify the full one with the printed estimators.
- label: "Remark 2"
  sketch: |
    Estimator minus random estimand equals `Ȳ(0) − Ŷ(0)` (or `Ŷ(1) − Ȳ(1)`), because `Ȳ(W)`
    cancels. A constant shift and a sign change leave the variance unchanged.
- label: "Theorem 2"
  sketch: |
    `var_hatYa_le` splits the variance double sum into diagonal terms, bounded by
    `B²(γ⁻¹ − 1)`, and off-diagonal terms, which vanish on uncorrelated pairs and are bounded by
    `B² γ*` on the `κ` correlated ones. `hatYa_consistent` divides by `M²` and applies Chebyshev
    (`tendsto_pr_of_var`) to the unbiased estimator. `M_s → ∞` is not a separate
    hypothesis.
- label: "Corollary 1"
  sketch: |
    `kappa_bern` identifies the correlated pairs with the overlapping ones by `corr_iff_overlap`.
    `hatYa_consistent_bern` then applies `hatYa_consistent` with `γ = c^{d_o}` and
    `γ* = c^{−d_κ}`, where `c` is `p` or `1 − p`. The two rate conditions follow from an
    exponential-against-logarithm bound (`decay_of_log`, `decay_of_log'`); when there are
    overlaps, `d_κ ≥ 1` and `κ < M²` make `log(M²/κ)` positive.
- label: "Remark 3"
  sketch: |
    If every intervention unit lies in some set, `N` is at most the size of the union of the sets,
    which is at most `M d_o` (`card_le_mul_dO`). Dividing by `M log M` bounds `N/(M log M)` by
    `d_o/log M`, which tends to zero (`card_isLittleO_of_dO`). Without covering the bound fails: one
    outcome unit connected to one of two intervention units has `d_o = 1` and `M d_o < N`
    (`dO_lt_ratio_counterexample`).
- label: "Theorem 3(a)"
  sketch: |
    `E_hatY` takes expectations unit by unit: `E_res` sums against `pi1`, and positivity cancels
    `π_m(v)` wherever `h_m(v) ≠ 0`. `E_hatTau` is the difference of two such identities.
- label: "Theorem 3(b)"
  sketch: |
    `var_hatY_eq` sets both weights equal in the covariance identity `Cov_hatY` and separates the
    diagonal pairs. `covK_self` uses `pi2_self` to write each diagonal kernel as the
    `π(1 − π)` terms minus the products over distinct local assignments.
- label: "Theorem 3(c)"
  sketch: |
    The estimator is linear in the weights (`hatY_sub`), so `Var τ̂(α, α')` is the variance of the
    weighting estimator with weights `h_{α'} − h_α`. Those weights satisfy positivity by `pos_sub`, and
    Theorem 3(b), which holds for any real weights, gives the printed display.
- label: "Proposition 2"
  sketch: |
    For probability weights, `vhatStoch_eq` rewrites the printed estimator as the general
    estimator `vhat`, using `|h| = h` and `∑_{v' ≠ v} h(v') = 1 − h(v)`. `E_vhat_ge` then gives
    conservativeness.
- label: "Proposition 3"
  sketch: |
    The estimator is split into four pieces, each with an expectation computed by `E_res` or `E_res2`
    (`E_pA` to `E_pD`), giving the exact bias identity `E_vhat`. The within-unit bias is nonnegative
    after symmetrizing the two local assignments, and the bias over never-jointly observed pairs is
    nonnegative term by term, both by `young_pair`. That all terms are needed is one experiment
    (`vhat_terms_needed`): two outcome units share one fairly randomized unit and `Y ≡ 1`. Each piece
    contributes 1 to `E V̂ = 4`, which equals the variance, so dropping any one gives 3.
- label: "Theorem 4"
  sketch: |
    The paper's step bounding `∑ |r − 1| h h'` by `Γ` fails: two units sharing an intervention
    unit with "treat all" and "treat none" give `Γ = 0` and left side 1
    (`gammaMM_bound_counterexample`). `var_hatY_le_stoch` instead writes
    `|r − 1| = 2(r − 1)⁺ − (r − 1)`, bounds `(r − 1)⁺` by `r|r − 1|`, and controls the signed sum
    by the nonnegativity of the variance of the estimator with outcomes `|Y|`. This gives
    `Var Ŷ_h ≤ 2B²(MΔ + κΓ*)/M²`, and `hatY_consistent` follows by Chebyshev.
- label: "Remark after Theorem 4"
  sketch: |
    For a point mass at `a` one term of each sum survives, so `Δ_m = 1/π_m(a)` (`deltaM_pt`) and
    `Γ_{mm'} = r|r − 1|` (`gamma_pt`), where Theorem 2 uses `|r − 1|`. Large `r` separates the two in one
    direction: `t²` pairs of outcome units, each sharing a unit treated with probability `1/t`, have
    `r = t` and `κ = M = 2t²`, so `κγ*/M² ≤ 1/(s + 1)` while `κΓ*/M² ≥ 1/4`, with `t = s + 2`. The value
    `r = 0` separates them in the other: with one untreated unit, the two halves are never both fully
    treated, which forces `γ* ≥ 1` with at least `2t(2t − 1)` correlated pairs, while a case analysis
    bounds every `Γ_{mm'}` by `2/(2s + 3)`.
- label: "Theorem 5"
  sketch: |
    `card_fiber` counts the `K`-subsets of controls that move the realized local vector `u` to `v`:
    it is the number of ways to place the other `K − |v − u|` units outside `𝒩_m`, which depends on
    the control count of the source `u`. `plusK_unbiased` swaps the two sums and so gets unbiasedness
    for the weight with that count. The printed weight uses the count of the target `v`;
    `plusK_counterexample` (one of three units treated, `K = 2`) gives it mean `(5/3) Y(1)` against
    a truth of `Y(1)`.
- label: "Special Case 11"
  sketch: |
    For `K = 1` the sum over `u ≤ v` within distance 1 splits into `u = v`, with coefficient
    `C(N^c − N^c_m, 1) = N^c − N^c_m`, and `u` one treated unit short of `v`, with coefficient
    `C(·, 0) = 1`. Dividing by `C(N^c, 1) π_m(v)` gives the closed form (`rhoP_one_eq`); the fixed control
    count ensures `N^c_m ≤ N^c`, so the natural-number subtraction is exact. The same split shows that
    the printed and corrected weights agree at `K = 1` (`rhoP_eq_rhoC_one`).
```

## Verification

Run on 2026-12-21 in the backfill worktree:

- `scripts/lake-locked.sh build ExperimentLib.Papers.PapadogeorgouSongImbensMealli.Paper` succeeds.
- `scripts/axcheck.sh PapadogeorgouSongImbensMealli`: 71 of 71 aliases pass, none vacuous, no
  missing witness.
- `tests/test_exact_papadogeorgou.py`: 42 passed. The tests use exact `Fraction` arithmetic, except
  the growth check for Remark 3's rate, which is a floating-point illustration.

## Licence

CC BY-NC-ND 4.0. The paper is not eligible for formal-papers: the licence is non-commercial and
no-derivatives (NC-ND).
