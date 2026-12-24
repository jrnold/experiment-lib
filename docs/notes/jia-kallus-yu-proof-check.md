# Proof check: Jia, Kallus & Yu, "Clustered Switchback Designs for Experimentation Under Spatio-temporal Interference" (arXiv:2312.15574v6)

Linear: JRN-620. Lean: `ExperimentLib/Papers/JiaKallusYu/` (namespace `JiaKallusYu`), sorry-free,
standard axioms only. `Paper.lean` imports every module of the folder.

Read from: LaTeX source (the arXiv v6 e-print, `~/data/experiment-lib/papers/2312.15574/eprint`,
read for the outline and the review of 2026-12-24; how the original check read the paper is
unrecorded).

## Summary

The main results hold as printed, and the printed proof of the variance bound does not. Theorem 1
(MSE), Proposition 2 (bias), and Proposition 3 (variance) are proved in Lean with the paper's
constants, for the paper's own model: any measurable state space, Markov states that are independent
across units, and noise with conditional mean zero, no cross-correlation, and bounded second moment.

- **Lemmas 6 and 7 are false**, and the proof of Proposition 3 uses both. It also counts `r + ℓ`
  rounds near a given round where there can be `2(r + ℓ) + 1`. The printed constant 8 is large enough
  to absorb the repairs, because Lemma 4's constant can be halved.
- **Proposition 1's second display is false.** The effect of the initial law on the GATE has no
  factor `1/N`: with one round and copy chains it is exactly `ρ` for every `N`.
- **Independence across units is needed.** The paper assumes it (`intro.tex:43`, `model.tex:28-33`,
  `main_results.tex:175`, `xp.tex:106`), but Definition 2 allows any joint initial law. With a shared
  initial state, which the assumption excludes, the bounds of Proposition 3 and Theorem 1 fail.
- **The simulation's competition term is constant as printed** (`min{0.25, max(0.75, x)} = 0.25`).

An earlier version of this note called Theorem 1 and Proposition 3 false because it treated the
independence across units as an unstated assumption. That was wrong.

## Labels

The labels are those printed in v6, which numbers its statements without sections. Until 2026-12-24
this note and `Paper.lean` used numbers that match no arXiv version:

| v6 | Old label | v6 | Old label |
|---|---|---|---|
| Assumptions 1 to 4 | Assumptions 2.1 to 2.4 | Corollary 5 | Corollary 3.5 |
| Proposition 1 | Proposition 2.2 | Corollary 6 | Corollary 3.8 |
| Lemma 1 | Lemma 2.8 | Corollary 7 | Corollary 3.9 |
| Theorem 1 | Theorem 3.1 | Lemma 2 | Lemma 6.1 |
| Proposition 2 | Proposition 3.2 | Lemma 3 | Lemma 6.2 |
| Proposition 3 | Proposition 3.3 | Lemma 4 | Lemma 7.1 |
| Corollary 1 | Corollary 3.4 | Lemma 5 | none |
| Corollaries 2 and 3 | Corollary 3.7 (one of them, unclear which) | Lemma 6 | Lemma 7.3 |
| Corollary 4 | Corollary 3.6 | Lemma 7 | Lemma 7.4 |

The old label "Theorem 3.10" (a lower bound) refers to nothing in v6 and was removed. Some Lean
names keep the old numbers (`Ex73`, `Ex74`, `Ex28`).

## Paper outline

Added on 2026-12-24, after formalization, and relabelled to the numbers of v6 the same day. Statements are quoted from the v6 LaTeX with leading
indentation removed; paper macros are left unexpanded.

```yaml
estimand: "GATE Delta = (1/NT) sum over (i,t) of E[Y_it | W = 1] - E[Y_it | W = 0], for a fixed initial state law"
settings:
  clustered-switchback:
    random: "the cluster-by-block assignments, the initial states, the state transitions, and the outcome noise"
    fixed: "the interference graph, the clustering, the block length, the outcome functions, and the transition kernels"
    law: "independent Ber(1/2) assignment per cluster and block; unit state paths independent given W; mean-zero noise"
    results: ["Proposition 1 (part 1)", "Proposition 1 (part 2)", "Lemma 1", "Equation (p_min)", "Theorem 1", "Proposition 2", "Proposition 3", "Corollary 1", "Corollary 2", "Corollary 3", "Corollary 4", "Corollary 5", "Corollary 6", "Corollary 7", "Extensions and simulations", "Lemma 2", "Lemma 3", "Lemma 4", "Lemma 6", "Lemma 7"]
  random-variables:
    random: "a pair (U, V) of random variables"
    fixed: "the functions g and h"
    law: "any joint law whose conditional law of U given V exists"
    results: ["Lemma 5"]
results:
  - label: "Definition (GATE)"
    kind: definition
    source: "own"
    statement: |
      \begin{definition}[Global Average Treatment Effect] Let ${\cal D}$ be any initial state distribution over ${\cal S}^N$, and denote by $\ho{E}_{\cal D}[\cdot] = \ho{E}[\cdot \mid {\bf S_0}\sim {\cal D}]$.
      The {\em global average treatment effect} (GATE) is \[\Delta= \Delta_{\cal D} := \frac 1{NT} \sum_{(i,t)\in U\times [T]}\Delta_{it} \quad {\rm where}\quad \Delta_{it} = \ho{E}_{\cal D}[Y_{it}\mid W = {\bf 1}]- \ho{E}_{\cal D}[Y_{it}\mid W= {\bf 0}].\]
      \end{definition}
      Our results still hold if ``${\bf 1}$'' and ``${\bf 0}$'' are replaced with an arbitrary pair of {\bf fixed} treatment sequences.
    inherits: []
    depends_on: []
    readings:
      - choice: "the initial law D"
        reading: "D is any law on S^N, but the cross-unit independence stated elsewhere (see Assumption 3) needs a product law"
        evidence: "This definition says any distribution over S^N; the remark on Leung (2022) asserts Y_it independent of Y_i't' given W for i != i'."
  - label: "Definition (design)"
    kind: definition
    source: "own"
    statement: |
      \begin{definition}[Bernoulli Clustered Switchback Design] \label{def:block_sb}
      Let $\Pi$ be a clustering for $U$.
      Uniformly partition $[T]$ into {\em timeblocks} of length $\ell>0$ (except the last one).
      For each block $B\subseteq [T]$ and $C\in \Pi$, draw $A_{CB} \sim{\rm Ber}(1/2)$ independently.
      Set $W_{it} = A_{CB}$ for $(i,t)\in C\times B$.
      \end{definition}
    inherits: []
    depends_on: []
    readings:
      - choice: "block length"
        reading: "ell is a positive integer and block B is a run of ell consecutive rounds, the last possibly shorter"
        evidence: "The definition says ell > 0; later statements say ell >= 0, where the design is undefined at ell = 0."
  - label: "Definition (HT estimator)"
    kind: definition
    source: "own"
    statement: |
      \bdefn[Radius-$r$ Truncated Horvitz-Thompson Estimator]
      For any {\em radius} $r\ge 0$, define the {\em radius-$r$ truncated} exposure as
      \begin{align}
      \label{eq:def_X}
      X_{ita}^r(W) := \prod_{t'= t-r}^t \mathbbm{1}
      \lb(W_{\N(i),t'} = {\bf a}\rb)
      \end{align}
      for any $i,t, a$ and $W\in \{0,1\}^{N\times T}$ where ${\bf a}=(a,a,a, \dots a)$.
      Define the {\em exposure probability} as
      \begin{align}
      \label{eq:def_p}
      p_{ita}^r = \ho{P}[X_{ita}^r = 1].
      \end{align}
      Denote
      \begin{align}  \label{eq:def_Y_Delta}
      \wh Y_{ita}^r = \frac {X_{ita}^r} {p_{ita}^r} Y_{it} \quad {\rm and}\quad  \wh \Delta_{it}^r=\wh Y_{it1}^r -\wh Y_{it0}^r
      \end{align}
      for $i\in U$, $t\in [T]$ and $a\in \{0,1\}$.
      The {\em Radius-$r$ Truncated Horvitz-Thompson} estimator is given by
      \begin{align}
      \wh \Delta^r = \frac 1{NT} \sum_{(i,t)\in U\times [T]}\wh \Delta_{it}^r.
      \end{align}
      \edefn
    inherits: ["Definition (design)"]
    depends_on: []
    readings:
      - choice: "window before round 1"
        reading: "the product runs over the rounds of [t - r, t] that exist"
        evidence: "The text does not say; with this reading Equation (p_min) is only a lower bound near the start."
  - label: "Definition (dependence graph)"
    kind: definition
    source: "own"
    statement: |
      \bdefn[Dependence Graph]
      Given a partition $\Pi$ of $U$, the {\em dependence graph} is $G_\Pi:= (U,E_\Pi)$ where for any $i,i'\in U$ (possibly identical), we include an edge $(i,i')$ in $E_\Pi$ (and denote $i\not\ind i'$) if there is a cluster $C\in \Pi$ s.t. $C\cap \N(i)\neq \emptyset$ and $C \cap \N(i')\neq \emptyset.$
      \edefn
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition (cluster degree)"
    kind: definition
    source: "own"
    statement: |
      \bdefn[Cluster Degree]
      Given a clustering $\Pi$ of $U$, for each $i\in U$ we define \[d_\Pi(i) := |\{C\in \Pi: C\cap \N(i)\neq \emptyset\}|.\]
      \edefn
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 1"
    kind: assumption
    source: "own"
    statement: |
      \begin{assumption}[Outcome Function]
      \label{assump:outcome_fn}
      Given an interference graph $G$,
      the {\em outcome} $Y_{it}$ of individual $i$ at time $t$ satisfies $Y_{it} = \mu_{it} (S_{it}, W_{\N(i),t}) + \epsilon_{it},$
      where $\N(i)$ denotes the interference neighborhood and $\epsilon_{it}$ has mean zero.
      We refer to $\mu_{it}:\S\times\{0,1\}^{\N(i)} \to [0,1]$ as the {\em outcome function}.
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 2"
    kind: assumption
    source: "own"
    statement: |
      We assume that $\epsilon_{it}$ have zero cross-correlation and bounded variance:

      \begin{assumption}[Uncorrelated Noise]
      There is a constant $\sigma$ s.t. for all $i,i',t,t'$, we have
      \[
      \mathbb E[\epsilon_{it}\mid S,W]=0 \quad {\rm and} \quad \mathbb E[\epsilon_{it} \cdot\epsilon_{i't'}\mid  S,W]\leq\sigma^2 \cdot \mathbbm{1}(i=i' \ {\rm and} \ t'=t).
      \]
      \end{assumption}
    inherits: []
    depends_on: []
    readings:
      - choice: "off-diagonal noise moments"
        reading: "as printed, E[eps eps' | S, W] <= 0 off the diagonal; the proof of Lemma 6 uses = 0"
        evidence: "The display has <=, the sentence above it says zero cross-correlation, and the appendix drops the cross terms as zero."
  - label: "Assumption 3"
    kind: assumption
    source: "own"
    statement: |
      We assume that the temporal interference arises from independent Markovian state dynamics, where the transition probabilities are a function of the treatments of the interference neighborhood.

      \begin{assumption}
      [Independent Transitions Conditioned on Assignment]
      \label{assump:markov_transitions}
      The states across different individuals evolve independently according to Markovian transition kernels that are a function of the treatments of the interference neighborhood of $i$ at the current time $t$,
      \[
      \mathbb{P}(\{S_{it}\}_{i\in U} ~|~ \{S_{it'}\}_{i\in U, t' < t}, W)
      = \prod_{i \in U} \mathbb{P}(S_{it} ~|~ S_{i,t-1}, W_{\N(i),t}).
      \]
      We denote $P_{it}^w$ the transition kernel, i.e., $P_{it}^w(S_{i,t+1}\mid S_{i,t}) := \mathbb{P}(S_{i,t+1} ~|~ S_{i,t}, W_{\N(i),t} = w)$.
      \end{assumption}
    inherits: []
    depends_on: []
    readings:
      - choice: "independence across units, including the initial states"
        reading: "the unit state paths are independent across units given W, so the initial law is a product law"
        evidence: "The assumption text says states evolve independently across individuals; the introduction says state evolutions are independent across individuals conditioned on the treatments; the remark on Leung (2022) in Section 3 states Y_it independent of Y_i't' given W for all t, t' and i != i'."
      - choice: "which treatment drives a transition"
        reading: "W_t acts on the transition into S_t"
        evidence: "The display uses W_{N(i),t} for S_{i,t-1} to S_{it}; the definition of P^w_{it} on the next line uses it for S_{it} to S_{i,t+1}."
  - label: "Assumption 4"
    kind: assumption
    source: "own"
    statement: |
      \begin{assumption}[Rapid Mixing]\label{assu:mixing}
      There exists a constant $t_{\rm mix}>0$ such that for any individual $i\in U$, time $t\in [T]$, interference neighborhood treatment vector $w$ and distributions $f,f'$ over $\S$, we have
      \[
      d_{\rm TV}(f P^w_{it}, f' P^w_{it}) \le e^{- 1/ t_{\rm mix}} \cdot d_{\rm TV}(f,f').
      \]
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []
  - label: "Proposition 1 (part 1)"
    kind: result
    source: "own"
    statement: |
      \label{prop:initial_state}
      For any distributions ${\cal D,D'}$ over ${\cal S}^N$, we have
      \begin{align}\label{eqn:032225}
      |\ho{E}_{\cal D}[Y_{it}] - \ho{E}_{\cal D'}[Y_{it}]| = O\lb(e^{-t/ t_{\rm mix}}\rb), \quad \forall i,t.
      \end{align}
    inherits: ["Assumption 3", "Assumption 4"]
    depends_on: []
    readings: []
  - label: "Proposition 1 (part 2)"
    kind: result
    source: "own"
    statement: |
      Consequently,
      \[
      |\Delta_{\cal D} - \Delta_{\cal D'}| = O\lb(\frac{t_{\rm mix} \log (NT)}{NT}\rb).
      \]
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Proposition 1 (part 1)", "Definition (GATE)"]
    readings:
      - choice: "the limit in the O"
        reading: "uniform as N and T grow"
        evidence: "No regime is stated; the bound is used against the MSE rate in N and T."
  - label: "Lemma 1"
    kind: result
    source: "own"
    statement: |
      \begin{lemma}[Independence for Far-apart Individuals]
      \label{prop:indep_far_apart}
      Fix a partition $\Pi$ and $r\ge 0$.
      Suppose $i,i'\in U$ and $(i,i')\notin E_\Pi$.
      Then, for any $t,t'$, if the treatments are assigned according to a Bernoulli clustered switchback design with clustering $\Pi$, we have $\wh\Delta^r_{it} \ind \wh\Delta_{i't'}^r$.
      \end{lemma}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Definition (design)", "Definition (HT estimator)"]
    depends_on: ["Definition (dependence graph)"]
    readings:
      - choice: "what independence across units is available"
        reading: "unit paths and noise are independent across units given W"
        evidence: "See the readings of Assumption 3; Assumption 2 alone only bounds noise correlations."
  - label: "Equation (p_min)"
    kind: result
    source: "own"
    statement: |
      \begin{align}
      \label{eq:p_min}
      p^{\rm min}_i = 2^{-d_\Pi(i) (1+\lceil r/\ell\rceil)}.
      \end{align}
    inherits: ["Definition (design)", "Definition (HT estimator)"]
    depends_on: ["Definition (cluster degree)"]
    readings:
      - choice: "the horizon"
        reading: "T >= r + l; for shorter horizons the formula is only a lower bound"
        evidence: "The equation carries no condition on T, and p_i^min is a minimum over t. At T = 2, l = 2, r = 1 it gives 1/4 and the minimum is 1/2."
  - label: "Theorem 1"
    kind: result
    source: "own"
    statement: |
      Fix a clustering $\Pi$ of $U$, $r\ge t_{\rm mix}$, and $\ell\ge 0$. Denote $p^{\rm min}_i = \min_{t,a} \{p_{ita}^r\}.$
      Under the Bernoulli clustered switchback randomization induced by $\Pi,\ell$, we have
      \begin{align}
      \label{eqn:251129}
      {\rm MSE}\lb(\wh\Delta^r\rb) \le
      4 e^{-2r /t_{\rm mix}} + 8(1+\sigma^2)\lb(\frac{r+ \ell} T\rb) \lb( \frac{1}{N^2} \sum_{(i,i'): i\not \ind i'} \frac{1}{ \sqrt{p_i^{\rm min} p_{i'}^{\rm min}}}\rb).
      \end{align}
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Definition (design)", "Definition (HT estimator)"]
    depends_on: ["Proposition 2", "Proposition 3", "Definition (dependence graph)"]
    readings:
      - choice: "pairs in the sum"
        reading: "ordered pairs, including i = i'"
        evidence: "The dependence graph definition says i, i' possibly identical, and the proof sums over each i and each dependent i'."
      - choice: "r and l"
        reading: "r is an integer with r >= t_mix, and l >= 1"
        evidence: "r indexes rounds in Definition 5, and Definition 4 has l > 0 where the statement prints l >= 0."
  - label: "Proposition 2"
    kind: result
    source: "own"
    statement: |
      \begin{proposition}
      [Bias of the HT estimator]
      \label{prop:bias}
      For any $r\ge 0$, we have
      \[
      \lb|\ho{E}\lb[\wh \Delta^r\rb] - \Delta\rb| \le 2 e^{-r /t_{\rm mix}}.
      \]
      \end{proposition}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Definition (design)", "Definition (HT estimator)"]
    depends_on: []
    readings: []
  - label: "Proposition 3"
    kind: result
    source: "own"
    statement: |
      \begin{proposition}
      [Variance of the HT estimator]
      \label{prop:var}
      Fix a clustering $\Pi$ of $U$, $r \geq t_{\rm mix}$, and $\ell\ge 0$.
      Denote $p^{\rm min}_i = \min_{t,a} \{p_{ita}^r\}.$
      Under the Bernoulli cluster switchback randomization induced by $\Pi,\ell$, we have
      \begin{align*}
      {\rm Var}\lb(\wh \Delta^r\rb) & \le 8(1+\sigma^2)\lb(\frac{r+ \ell}{T} \rb) \lb( \frac{1}{N^2} \sum_{(i,i'): i\not \ind i'} \frac{1}{ \sqrt{p_i^{\rm min} p_{i'}^{\rm min}}}\rb).
      \end{align*}
      \end{proposition}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Definition (design)", "Definition (HT estimator)"]
    depends_on: ["Lemma 1", "Lemma 4", "Lemma 7"]
    readings:
      - choice: "r and l"
        reading: "r is an integer with r >= t_mix, and l >= 1"
        evidence: "r indexes rounds in Definition 5, and Definition 4 has l > 0 where the statement prints l >= 0."
  - label: "Corollary 1"
    kind: result
    source: "own"
    statement: |
      \begin{align}
      \label{eq:opt_r}
      r^* = \frac{t_{\rm mix}}{2} \cdot \log\lb(\frac{1}{2(1+\sigma^2)} \lb(\frac{T}{t_{\rm mix}}\rb)\lb(\frac{2^{-2d_\Pi^{\rm max}} N^2}{|\{(i,i'): i\not \ind i'\}|}\rb)\rb) = \widetilde{\Theta}(t_{\rm mix}/2),
      \end{align}
      where the ``$\widetilde\Theta$'' ignores logarithmic terms. Note that the expression still grows logarithmically in $T$ and $N^2$. This expression comes from equalizing the bias and variance terms, which would give
      \begin{align}
      r^* = \frac{t_{\rm mix}}{2} \cdot \log\lb(\frac{1}{2(1+\sigma^2)} \lb(\frac{T}{r^* + \ell}\rb)\lb(\frac{N^2}{\sum_{(i,i'): i\not \ind i'} (p_i^{\rm min} p_{i'}^{\rm min})^{-1/2}}\rb)\rb).
      \end{align}
      \begin{corollary}
      \label{coro:simplified_MSE}
      For the choice of $\ell = r = r^*$ as given by \cref{eq:opt_r}, the MSE is bounded by
      \begin{align*}
      {\rm MSE}\lb(\wh\Delta^r\rb) &\leq 8(1+\sigma^2)\lb(\frac{t_{\rm mix}}{T}\rb) \lb( \frac{|\{(i,i'): i\not \ind i'\}|}{2^{-2d_\Pi^{\rm max}} N^2}\rb) \cdot \log\lb(\frac{e}{2(1+\sigma^2)} \lb(\frac{T}{t_{\rm mix}}\rb)\lb(\frac{2^{-2d_\Pi^{\rm max}} N^2}{|\{(i,i'): i\not \ind i'\}|}\rb)\rb), \\
      &=\widetilde{O}\lb(\frac{t_{\rm mix}}{T} \cdot \frac{|\{(i,i'): i\not \ind i'\}|}{2^{-2d_\Pi^{\rm max}} N^2}\rb).
      \end{align*}
      \end{corollary}
    inherits: ["Theorem 1"]
    depends_on: ["Theorem 1"]
    readings: []
  - label: "Corollary 2"
    kind: result
    source: "own"
    statement: |
      \bcoro[No Interference]
      \label{coro:no_interference}
      Suppose the interference graph has no edges. For the clustering $\Pi_{\rm sgtn}$, where each cluster is a singleton, and for the choice of $\ell = r = r^*$ as given by \eqref{eq:opt_r}, the MSE is bounded by
      \begin{align}
      {\rm MSE}\lb(\wh\Delta^r\rb) = O \lb(\frac{t_{\rm mix}}{TN} \cdot \log \lb(\frac{TN}{t_{\rm mix}}\rb)\rb).
      \end{align}
      \ecoro
    inherits: ["Theorem 1"]
    depends_on: ["Corollary 1"]
    readings: []
  - label: "Corollary 3"
    kind: result
    source: "own"
    statement: |
      \bcoro[Pure Switchback]
      \label{coro:pure_sb}
      Consider the clustering $\Pi_{\rm whole}$ where all individuals are in one cluster.
      For the choice of $\ell = r = r^*$ as given by \eqref{eq:opt_r}, we have
      \[
      {\rm MSE}(\wh\Delta^r)=O\lb( \frac{t_{\rm mix} }{T} \cdot \log\lb(\frac{T}{t_{\rm mix} }\rb)\rb).
      \]
      \ecoro
    inherits: ["Theorem 1"]
    depends_on: ["Corollary 1"]
    readings: []
  - label: "Corollary 4"
    kind: result
    source: "own"
    statement: |
      \begin{corollary}[Bounded-degree Graphs]
      \label{coro:bdd_deg}
      Let $D$ be the maximum degree of $G$, let $d_\Pi^{\rm max}$ be the maximum cluster degree associated to clustering $\Pi$, and let $N_c$ denote the maximum size of a cluster. For the choice of $\ell = r = r^*$ as given by \eqref{eq:opt_r}, the MSE is bounded by
      \[
      {\rm MSE}\lb(\wh\Delta^r\rb)
      = \widetilde{O}\lb(\left(\frac{t_{\rm mix}}{T}\right) \left(\frac{D  d_\Pi^{\rm max} N_c 2^{2d_\Pi^{\rm max}}}{N}\right)\rb).
      \]
      \end{corollary}

      \begin{proof}
      Note that $|\{(i,i'): i\not \ind i'\}|\le N Dd_\Pi^{\rm max} N_c$. In fact, for each $i$, there are $d_\Pi^{\rm max}$ neighboring clusters, each of which can have $N_c$ nodes, each of which can have $D$ neighbors. We plug this into \cref{coro:simplified_MSE} to obtain the bound.
      \end{proof}
    inherits: ["Theorem 1"]
    depends_on: ["Corollary 1"]
    readings: []
  - label: "Corollary 5"
    kind: result
    source: "own"
    statement: |
      \begin{corollary}
      [$\kappa$-Restricted Growth Graphs]
      \label{coro:kappa_restricted_growth}
      Let $G$ be a $\kappa$-restricted growth graph with maximum degree $D$.
      Let the clusters be generated by a greedy 3-net clustering algorithm.
      For the choice of $\ell = r = r^*$ as given by \cref{eq:opt_r}, we have
      \begin{align}
      \label{eq:MSE_rGG}
      {\rm MSE}\lb(\wh\Delta^r\rb) = \widetilde{O} \lb(\left(\frac{t_{\rm mix}}{T}\right)\left(\frac{D \kappa^5 2^{2\kappa^3}}{N} \right)\rb).
      \end{align}
      \end{corollary}
    inherits: ["Theorem 1"]
    depends_on: ["Corollary 1"]
    readings: []
  - label: "Corollary 6"
    kind: result
    source: "own"
    statement: |
      \bcoro[$h$-neighborhood Interference]
      \label{coro:spatial}
      Consider the interference graph over a $\sqrt N \times \sqrt N$ 2D lattice, where two nodes have an edge if $d_{\rm hop}(i,j) \le h$. For $\Pi =\Pi_{2h}$ and $\ell = r = r^*$ as given by \eqref{eq:opt_r}, the MSE is bounded by
      \[{\rm MSE}(\wh\Delta^r) = \widetilde{O}\lb(\frac{t_{\rm mix} h^2}{T N} \rb)\]
      \ecoro
    inherits: ["Theorem 1"]
    depends_on: ["Corollary 1"]
    readings: []
  - label: "Corollary 7"
    kind: result
    source: "own"
    statement: |
      \bcoro[Restricted-Growth Graphs]
      \label{coro:more_gen_than_ugander}
      Suppose $G$ satisfies the $\kappa$-restricted growth property and has maximum degree $D$. If we assign treatments independently across timeblocks according to the 1-hop-max RGCR design in \citet{ugander2023randomized}, then
      \begin{align}\label{eq:MSE_RGCR}
      {\rm MSE}\lb(\wh\Delta^r\rb)
      \leq  4 e^{-2r /t_{\rm mix}} + 8(1+\sigma^2)\lb(\frac{r+ \ell}{T} \rb) \lb( \frac{(1+D)\kappa^3}{N} \rb) \lb(2(D+1) \kappa \rb)^{(1+ \lceil r/\ell \rceil)}.
      \end{align}
      For an appropriate choice of $\ell = r$, the MSE simplifies to
      \begin{align} \label{eq:simp_MSE_RGCR}
      {\rm MSE}\lb(\wh\Delta^r\rb)
      =\widetilde{O}\left( \lb(\frac{t_{\rm mix}}{T} \rb) \lb( \frac{D^3\kappa^5}{N} \rb)\right).
      \end{align}
      \ecoro
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Definition (design)", "Definition (HT estimator)"]
    depends_on: ["Theorem 1"]
    readings: []
  - label: "Extensions and simulations"
    kind: result
    source: "own"
    statement: |
      Our current theorem is stated specifically for Bernoulli clustered switchback designs, where the clustering $\Pi$ is fixed in advance, and the treatments are assigned independently across cluster-timeblocks. This excludes randomized graph cluster randomization (RGCR) \cite{ugander2023randomized}, which samples a random clustering from a distribution, and the conflict graph design \cite{kandiros2024conflict}, which assigns treatments to nodes in the order of their magnitude in the leading eigenvector of the adjacency matrix of the graph.
    inherits: []
    depends_on: []
    readings:
      - choice: "scope of an unnumbered label"
        reading: "the extensions subsection, the Hajek estimator, and the simulation study; the opening of the extensions subsection is quoted"
        evidence: "The label is not a numbered result."
  - label: "Lemma 2"
    kind: result
    source: "own"
    statement: |
      Consider any $t,m\in [T]$ with $1\le m<t\le T$ and $i\in U$.
      Suppose $w, w'\in \{0,1\}^{N\times T}$ are identical on $\N(i) \times [t-m, t]$. Then,
      \[
      d_{\rm TV} \lb(\mathbb P[Y_{it}\in\cdot\mid W=w], \ \mathbb P[Y_{it}\in\cdot\mid W=w']\rb)
      \le e^{-m/t_{\rm mix}}.
      \]
    inherits: ["Assumption 3", "Assumption 4"]
    depends_on: []
    readings:
      - choice: "the law of the noise"
        reading: "the law of Y_it given the state and the current treatments depends on the treatments only through N(i)"
        evidence: "intro.tex:43 says the outcome of each individual depends solely on the treatments of the immediate neighborhood; Assumption 1 only fixes the mean."
  - label: "Lemma 3"
    kind: result
    source: "own"
    statement: |
      \begin{lemma}[Per-unit Bias]\label{lem:bias_per_round} For any $a\in \{0,1\}$, $r>0$, $i\in U$ and $t\in [T]$, we have \[\lb|\ho{E}\lb[\wh Y_{ita}^r\rb] - \ho{E}\lb[Y_{it}\mid  W = a \cdot {\bf 1}\rb] \rb| \le e^{-r /t_{\rm mix}}.\]
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Definition (design)", "Definition (HT estimator)"]
    depends_on: ["Lemma 2"]
    readings: []
  - label: "Lemma 4"
    kind: result
    source: "own"
    statement: |
      Note that $p_{it0}^r = p_{it1}^r$ for any $i,t,r$, since treatment and control are assigned with equal probabilities. We will thus suppress $a$.
      \begin{lemma}[Covariance Bound]
      \label{lem:close-by}
      For any $r,\ell\ge 0$, $i,i'\in U$ and $t,t'\in [T]$, we have
      \[
      {\rm Cov}\lb(\wh\Delta_{it}^r, \wh\Delta_{i't'}^r\rb) \le \frac {4(1+\sigma^2)}{ \sqrt{p_{it}^r\cdot p_{i't'}^r}}.
      \]
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Definition (design)", "Definition (HT estimator)"]
    depends_on: []
    readings:
      - choice: "the design"
        reading: "fair assignment, q = 1/2"
        evidence: "The text before the lemma says treatment and control are assigned with equal probabilities."
  - label: "Lemma 5"
    kind: result
    source: "own"
    statement: |
      \begin{lemma}[Low Interference in Conditional Distribution Implies Low Covariance]\label{lem:low_cov}
      Let $U,V$ be two random variables and $g,h$ be real-valued functions defined on their respective realization spaces.
      If for some $\delta>0$, we have \[d_{\rm TV}(\mathbb P[U\in\cdot\mid V],\ \mathbb P[U\in\cdot])\le \delta \quad V\text{-almost surely },\]
      then,
      \[
      |{\rm Cov}(g(U),h(V))| \le 2 \delta \cdot \|h(V)\|_1 \cdot  \|g(U)\|_\infty
      \]
      \end{lemma}
    inherits: []
    depends_on: []
    readings:
      - choice: "the conditional law and the sup norm"
        reading: "a regular conditional law (U takes values in a standard Borel space) and a uniform bound on g"
        evidence: "The proof integrates against the conditional law and pulls out the norm of g; d_TV is half the L1 distance, which the factor 2 needs."
  - label: "Lemma 6"
    kind: result
    source: "own"
    statement: |
      For any $A \sse \{0,1\}^{N\times T}$, $i,i'\in U$ and $t,t'\in [T]$, we have
      \[
      |{\rm Cov} (Y_{it}, Y_{i't'}\mid W\in A)| \le e^{-{|t-t'|/{t_{{\rm mix}}}}}.
      \]
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Definition (design)", "Definition (HT estimator)"]
    depends_on: ["Lemma 2", "Lemma 5"]
    readings:
      - choice: "the conditioning event"
        reading: "any set A of assignment matrices, as printed"
        evidence: "The lemma quantifies over every subset A."
  - label: "Lemma 7"
    kind: result
    source: "own"
    statement: |
      Suppose $i,i'\in U$ and $t,t'\in [T]$ satisfy $\lceil t'/\ell\rceil > \lceil t/\ell\rceil$ and $t+\ell < t'-r$,
      then
      \[
      {\rm Cov}\lb(\wh\Delta_{it}^r, \wh\Delta_{i't'}^r\rb) \le 8e^{-|t'-t|/t_{\rm mix}}.
      \]
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Definition (design)", "Definition (HT estimator)"]
    depends_on: ["Lemma 6", "Lemma 2"]
    readings: []
symbols:
  - name: "i not-independent i'"
    meaning: "adjacent in the dependence graph, including i = i'"
  - name: "p^min_i"
    meaning: "min over rounds t and arms a of the exposure probability p^r_ita"
  - name: "[T]"
    meaning: "rounds 1 to T; the initial state S_0 precedes round 1"
  - name: "labels"
    meaning: "the labels are the numbers printed in arXiv v6; the note has a table of the numbers used before"
```

## Setting as formalized

- **Units and clusters** (`Setting.lean`). There are `N` units `U` and clusters `K`, with
  `clus : U → K` and a neighbourhood `nb i ∋ i`. Rounds are `Fin T` (0-indexed), and blocks have
  length `ℓ ≥ 1`, so `blk t = ⌊t/ℓ⌋`.
- **Design.** Each cell `(k, b)` is treated independently with probability `q` (`Setup.design`). The
  paper's design is `q = 1/2`.
- **Exposure and estimator.** `X r a i t` says that every cell `(clus j, blk s)` with `j ∈ nb i`
  and `t − r ≤ s ≤ t` has arm `a`. `Setup.pmin r i` is the minimum over rounds and arms of the
  exposure probability. `Model.est` and `OutcomeModel.est` are the truncated HT estimator.
- **The paper's model** (`StateModel.lean`, `General.lean`). `StateModel` holds the initial laws, the
  transition kernels, and the outcome functions, on any measurable state space.
  `StateModel.Contraction ρ` is rapid mixing for the distance `sup_B |μ(B) − ν(B)|`.
  `Realization Q σ²` is a probability space for each treatment matrix with states and noise that
  satisfy Assumptions 1 to 3. The treatments are drawn first, then the environment
  (`OutcomeModel.joint`).
- **Finite models** (`Model.lean`, `Markov.lean`, `FullModel.lean`). The pairwise covariance bounds
  are proved for finite environments, on the conditional means `m` and covariances `cc`. The moments
  of the HT estimator depend on the outcomes only through these, so each `OutcomeModel` has a finite
  surrogate with the same bias, variance, and MSE (`OutcomeModel.surrogate`), and the bounds carry
  over. The counterexamples are finite models.

## Findings

Each finding says what it rests on: Lean, exact computation
(`tests/test_exact_jia_kallus_yu.py`), or a hand derivation.

### Theorem 1 and Proposition 3: true, with a proof that fails (moderate)

1. **The printed bounds hold.** Lean: `Realization.var_le` and `Realization.mse_le`, for the fair
   design, an integer `r ≥ t_mix`, and `ℓ ≥ 1`. The exact test also checks both bounds on small
   instances with independent starts. The printed proof fails in three places:
   - **Lemmas 6 and 7 are false** (findings 2 and 3), so the decay used for far rounds is wrong.
   - **Round count** (Lean `card_gap_le`; exact computation shows it is attained). Up to
     `2(r + ℓ) + 1` rounds lie within `r + ℓ` of `t`. The proof counts `r + ℓ`.
   - **Integral** (hand). The tail pairs Lemma 7's constant 8 with a 4: `2∫8e^{−z/τ}dz` from
     `r + ℓ` is `16τe^{−(r+ℓ)/τ}`, not `8τe^{−(r+ℓ)/τ}`.

   The proof that works (`Printed.lean`): halve Lemma 4's constant, count `2(r + ℓ) + 1` near
   rounds, and use the repaired Lemma 7 for the rest, whose sum is at most `24ρ^{r+1}/(1−ρ)`. If
   `T ≤ r + ℓ + 1` no rounds are far apart. Otherwise a window meets two blocks, so
   `p_i^min ≤ 1/4`, and the spare part of the near term exceeds the tail because `r ≥ t_mix`.
   `Model.var_le` and `Model.mse_le` keep the two terms separate and need no condition on `r`.

### Lemma 6 is false as printed (moderate)

2. The lemma claims `|Cov(Y_{it}, Y_{i't'} | W ∈ A)| ≤ e^{−|t−t'|/t_mix}` for every set `A` of
   assignments.
   - **A shared block** (Lean `Ex73.cov_exceeds_mixing_bound`; exact). One unit, one state,
     `T = ℓ = 2`, `Y_t = W_t`, `A` everything. The chain mixes at every rate, and
     `Cov(Y_0, Y_1) = 1/4`, against `1/8` for `ρ = 1/8`. The event leaves the block's treatment
     random, and both outcomes depend on it.
   - **The diagonal** (Lean `Ex73.var_exceeds_diagonal_bound`; exact). At `(i, t) = (i', t')` the
     bound is 1, but the variance includes the noise. Noise `±2` gives variance 4, for a single
     assignment. The proof sets `Cov(ε_{i't'}, ε_{it})` to zero, which needs distinct unit-rounds.
   - **Repair** (Lean `Realization.abs_cc_le`). For a single assignment and distinct unit-rounds the
     bound holds within a unit, and the covariance is zero across units. This is not the form in
     which the paper uses the lemma: the proof of Lemma 7 conditions on both exposure events.

### Lemma 7 is false as printed (moderate)

3. The lemma claims `Cov(Δ̂_{it}, Δ̂_{i't'}) ≤ 8e^{−|t'−t|/t_mix}` once `t + ℓ < t' − r` and the blocks
   differ. The later outcome depends on the treatment of `t`'s whole block, whose influence decays
   only from the end of the block.
   - **Counterexample** (Lean `Ex74.cov_hD_exceeds_block_bound`; exact). The copy chain (stay with
     probability `ρ`, else copy the current treatment) with `ρ = 1/2`, start 0, `T = 9`, `ℓ = 7`,
     `r = 0`, rounds 0 and 8: the covariance is `129/2048`, against `64/2048`. The conditional means
     contribute `127/2048` (`Ex74.meanModel_cov_hD_eq`).
   - **It also fails with `r ≥ t_mix`** (exact computation). With `r = 2`, `ℓ = 10`, and rounds 0 and
     13 the covariance is `1025/65536`, against `64/65536`.
   - **Repair** (Lean `Realization.abs_cov_hD_le_far`). For `t + ℓ + r ≤ t'`,
     `|Cov| ≤ 4ρ^{t'−t}[i = i'] + 8ρ^{t'−t−ℓ}`.

### Proposition 1, second display, is false (moderate)

4. The claim is `|Δ_𝒟 − Δ_𝒟'| = O(t_mix log(NT)/(NT))`.
   - **Counterexample** (Lean `Ex22.abs_sub_gate_eq`). Copy chains with `T = 1`, all started in state
     0 or all in state 1: the difference is exactly `ρ` for every `N`.
   - **General `T`** (exact computation for `T ≤ 8`, and a hand derivation). The difference is
     `ρ(1 − ρ^T)/((1 − ρ)T)`. Summing the first display over rounds gives an upper bound of order
     `t_mix/T`, with no `1/N`.
   - **The text after the proposition** (`model.tex:118`) says that the initial law adds
     `Õ(1/(NT)²)` to the MSE, a lower-order term. The squared difference is of order `(t_mix/T)²`,
     which exceeds the rate `t_mix/(NT)` when `N > T/t_mix` (hand; one instance checked exactly).
     Theorem 1 is not affected, since its GATE uses the initial law of the experiment.

### The simulation's competition term (minor)

5. `xp.tex` defines `C_{it} = min{0.25, max(0.75, x)}`, where `x` is the treated share of
   neighbours. This is `0.25` for every `x` (exact computation; `max(0.75, x) ≥ 0.75`), so the model
   as printed has no interference. The text ("projects it to be within 0.25 and 0.75") describes
   `max{0.25, min(0.75, x)}`. Whether the authors' code has the slip is not known.

### Slips and readings (nit)

6. **Independence across units and the initial law** (Lemma 1). The remark on Leung (2022) assumes
   that `Y_{it}` and `Y_{i't'}` are independent given `W` for `i ≠ i'`. Definition 2 and Proposition 1
   allow any joint initial law, and the display in Assumption 3 says nothing about `S_0`. The
   examples below show that the assumption is needed. They violate it, so they are not
   counterexamples to the paper. In them `N` copy chains with `ρ = 1/2` start in one shared state
   `θ ~ Ber(1/2)`, with singleton clusters, `T = ℓ = 1`, and no noise.
   - Units with no common cluster have `Cov(Δ̂_i, Δ̂_{i'}) = 1/16` (Lean `ExShared.cov_hD_ne`), and
     the variance and the MSE are both `1/16 + (14/16)/N` (Lean `ExShared.var_est`, `mse_est`).
   - The bound of Proposition 3 fails for `r = 2` and `N ≥ 755`, and that of Theorem 1 for `r = 5`
     and `N ≥ 1624` (Lean). At `r = 4`, 6, and 10 Theorem 1's bound fails from `N = 1689`, 1807, and
     2803 (exact computation).
7. **Assumption 2.** The display bounds `E[ε_{it} ε_{i't'} | S, W]` by 0 off the diagonal, which
   allows negative correlation. The sentence before it says zero cross-correlation, and the proofs
   use that.
8. **Assumption 3.** The display has `W_{N(i),t}` driving the step from `S_{i,t−1}` to `S_{it}`. The
   next line uses it for the step from `S_{it}` to `S_{i,t+1}`. The formalization uses the first.
9. **The count in the proof of Corollary 4** (Lean `card_dep_bound_counterexample`). The proof bounds
   the number of dependent pairs by `N D d_Π^max N_c`. With no interference (`D = 0`) this is 0, but
   every unit depends on itself. The factor `D + 1` is right (Lean `Setup.card_dep_le`). For `D ≥ 1`
   the rate is unaffected, and Corollary 2 covers `D = 0` separately.
10. **Smaller slips, read by hand.** None affects a stated result.
    - The proof of Lemma 6 drops the factor 2 of Lemma 5.
    - The proof of Lemma 7 writes the expansion as `ε + ε' + εε'`. It should weight `ε` and `ε'` by
      conditional means.
    - Equation 121723 has `X_{it1}` for `X_{i't'1}`.
    - The remark after Definition 5 (`model.tex:186`) says that the full exposure probability is
      exponentially small in `r/ℓ`; for the untruncated window it is `t/ℓ`.
    - `xp.tex` gives the radius of the hotel network as 0.035 in one place and 0.1 in others.

### A missing condition (minor)

11. **Equation (p_min)** has no condition on `T`. It holds for `T ≥ r + ℓ` (Lean `Setup.pmin_eq`),
    and `≥` always holds (Lean `Setup.pmin_ge`), which is what the MSE bounds need. It fails for
    `T = ℓ = r = 1`, where the window is longer than the horizon and the minimum is `1/2` (Lean
    `ExPmin.pmin_ne`). It can also fail when the window fits: `T = ℓ = 2`, `r = 1` gives `1/2`,
    against `1/4` (exact computation).

### Remark

12. **Lemma 4** holds with half its constant (Lean `Realization.abs_cov_hD_le`), because a unit cannot
    be exposed to both arms at once.

## Severities

| Result | Verdict | Severity | Reason |
|---|---|---|---|
| Theorem 1 | asStated | `moderate` | True; the printed proof rests on false Lemmas 6 and 7 and a wrong round count (finding 1). |
| Proposition 3 | asStated | `moderate` | The same. |
| Lemma 6 | corrected | `moderate` | False for sets of assignments and on the diagonal (finding 2). |
| Lemma 7 | corrected | `moderate` | False; the decay starts at the end of the block (finding 3). |
| Proposition 1 (part 2) | falseCounterexample | `moderate` | The rate has no factor `1/N` (finding 4). |
| Extensions and simulations | notFormalized | `minor` | The printed competition term is constant (finding 5). |
| Lemma 1 | asStated | `nit` | Definition 2 allows initial laws that the paper's independence excludes (finding 6). |
| Assumption 2 | asStated | `nit` | `≤ 0` printed for zero cross-correlation (finding 7). |
| Assumption 3 | asStated | `nit` | Two displays disagree on the round that `W_t` drives (finding 8). |
| Corollary 4 | notFormalized | `nit` | `D` for `D + 1` in the proof's count (finding 9). |
| Equation (p_min) | conditional | `minor` | Needs `T ≥ r + ℓ` (finding 11). |
| Lemma 4 | asStated | `remark` | The constant can be halved (finding 12). |

Other results have no finding.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Everything on `Realization` | paths of distinct units independent given `W` (`X_indep`) | covariances across units vanish | stated by the paper (finding 6) |
| Everything on `Realization` | each unit's path is Markov given `W` (`X_markov`) | decay of covariance within a unit | follows from Assumption 3 and independent initial states (hand) |
| Everything on `Realization` | noise cross-moments given the states are 0 | the noise leaves the covariances | the reading of Assumption 2 (finding 7) |
| Everything on `Realization` | measurable states and outcome functions, square-integrable noise | the moments must exist | regularity |
| Theorem 1, Proposition 3 | `q = 1/2`, `r` an integer, `r ≥ t_mix > 0` | the printed constants | stated by the paper |
| Every result on the design | `ℓ ≥ 1` | blocks must have positive length | Definition 4; the statements print `ℓ ≥ 0` |
| Lemmas 1 and 2 | the law of `Y_{it}` given the state and the current treatments depends on the treatments only through `N(i)` | noise whose law depended on far-away treatments would break both lemmas | `intro.tex:43` ("depends solely on the treatments of their immediate neighborhood"); Assumption 1 fixes only the mean |
| Lemma 1 | outcomes of distinct units independent given `W` | independence, not only zero covariance | stated by the paper (`main_results.tex:175`) |
| Lemma 5 | `U` in a nonempty standard Borel space, `g` and `h` measurable, `g` bounded everywhere, `h(V)` integrable | a conditional law must exist | regularity |
| Equation (p_min) | `T ≥ r + ℓ` | the equality can fail otherwise | not stated by the paper (finding 11) |

Theorem 1 and Propositions 2 and 3 do not use the local law of the noise.

## Non-vacuity

- `GeneralWitness.lean` applies Theorem 1, Proposition 2, and Proposition 3 to a `Realization`: two
  units in one cluster, `T = 4`, `ℓ = 2`, states that copy the current treatment, and noise `±1` at
  one unit-round. The global effect is 1 (`GW.gate_eq`).
- `Witness.lean` applies the explicit bounds to a finite copy chain with `ρ = 1/2` and noise `±1/2`.
  There the states are serially correlated (`W.cc_ne_zero`, covariance `1/8`), the units are
  dependent (`W.dep`), and the effect is at least `1/2` (`W.gate_ge`).

## Modules

| Module | Contents |
|---|---|
| `Setting` | Design, exposure, cells, dependence graph, exposure probabilities |
| `Model`, `Bias`, `Variance` | Finite models: HT terms, Lemmas 3 and 4, the repaired Lemma 7, explicit variance and MSE bounds |
| `Printed` | Equation (p_min) and the bounds with the printed constants, for finite models |
| `Markov`, `CopyChain`, `FullModel` | Finite Markov chains, state paths, noise |
| `StateModel` | The paper's state model on a measurable space: Lemma 2, Proposition 1 (part 1) |
| `MeasureModel` | General outcome models, the finite surrogate, Lemma 1 |
| `General` | `Realization`, Lemmas 3, 4, and 6, the repaired Lemma 7, Propositions 2 and 3, Theorem 1 |
| `Counterexamples` | Lemmas 6 and 7, Proposition 1 (part 2), the shared-start examples, short horizons, the count at `D = 0` |
| `Witness`, `GeneralWitness` | Non-vacuity |

## Not formalized

- **Corollary 1 and the choice `r*`:** calculus on top of Theorem 1. By hand, `r*` minimizes the bound
  at `ℓ = r`. The display needs `r* ≥ t_mix`, and rounding `r*` to an integer can cost a constant.
- **Corollaries 2 to 6:** rates that follow from Corollary 1 by counting dependent pairs. Only the
  count behind Corollary 4 is formalized. Corollary 5 uses counts cited from Ugander et al. (2013),
  not checked here.
- **Corollary 7** (a clustering redrawn for each block): it needs the 1-hop-max exposure
  probabilities and the independence of far-apart units. The `UganderYin` folder has both for one
  period (`expProb_rgcr_unit_ge`, `jointProb_rgcr_eq_mul_of_far`); the switchback version is not
  formalized. An earlier version of this note said that the corollary relies on a false lemma. That
  was wrong: Ugander and Yin's Lemma B.6 fails only for complete randomization, and this design
  assigns clusters independently (`ugander-yin-proof-check.md`).
- **The Hájek estimator, the extensions, and the simulations.**
- **The shared-start examples for `T > 1`:** Lean has only `T = 1`.

## Upstream search

Log: `~/data/experiment-lib/logs/upstream-search/2026-12-24-jia-kallus-yu.txt`, and the reviewer's
`2026-12-24-jky-rederiv.txt`.

- **Lemma 5 (total variation bound on a covariance):** present. PaperLib
  `ProbabilityTheory.abs_covariance_comp_le_of_ae_probTvDist_le`
  (`Probability/Moments/TvCovariance.lean`), tagged directly.
- **Integrals and total variation, data processing:** present. PaperLib
  `abs_integral_sub_le_half_diam_mul_tvDist` (same file) and Statlib
  `Divergence/TotalVariation.lean`. `StateModel.lean` proves `abs_integral_sub_le_dTV` and
  `dTV_comp_le` for the paper's `sup_B |μ(B) − ν(B)|`, half of `tvDist`. TauCeti's
  `etvDist_eq_two_mul_iSup_sub` (`MeasureTheory/Measure/TotalVariation/Basic.lean`) links the two.
  The local proofs are short and avoid the conversion, so they duplicate known facts.
- **Contraction along a time-inhomogeneous chain:** present. PaperLib
  `tvDist_inhomogCompKernel_comp_le` (`Probability/Moments/TvCovariance.lean`), and for finite chains
  `inhomogTransition` (`Probability/MarkovChain/InhomogeneousMixing.lean`). Not used: the kernels here
  are indexed by unit and treatment column, and the induction is a few lines. These were found after
  the local versions were written.
- **Covariance decay for two states of a chain:** partial. PaperLib's
  `abs_covariance_comp_le_of_forall_tvDist_condDistrib_condDistrib_le` bounds it by the distance
  between conditional laws. It needs a standard Borel state space, which the paper does not assume;
  `Realization.abs_cov_state_le` does not. `Statistics/TimeSeries/MixingMoments.lean` has Davydov's
  inequality for mixing coefficients.
- **Law of total covariance:** present. PaperLib `integral_condCov_add_covariance_condExp`
  (`Probability/Moments/ConditionalCovariance.lean`). `cov_mixDesign` is the finite form for this
  repository's `mixDesign`.
- **Variance and MSE bounds for switchback designs:** absent outside this repository (`switchback`, no
  file in any library). In this repository the `BojinovSimchiLeviZhao` folder covers a single unit
  with carryover of fixed order, not Markov states or a graph.
- **Horvitz-Thompson moments:** present for fixed potential outcomes (Causalean
  `Experimentation/DesignBased/HT/Variance.lean`, PaperLib
  `Statistics/SurveySampling/HorvitzThompson.lean`; titles read, statements not). Outcomes here are
  random given the assignment, so `Variance.lean` works with conditional covariances.

## Statement grades

The back-translations and grades of 2026-12-24 covered the statements tagged before the review. Most
tags now point to new theorems, so the agent that applied the review rewrote every entry below from
the final Lean. An independent reader then checked every
new or changed entry against the Lean and the paper. It agreed with all but `assumption_3`, which
now points to the structure that holds the Markov and independence clauses.

```yaml
- alias: assumption_1
  label: "Assumption 1"
  grade: matched
  back_translation: |
    Paper's model (Realization): a measurable state space; per-unit initial laws and Markov
    kernels that depend on the round's treatments only through nb(i); mean functions in [0,1],
    also local; for each w a probability space on which each unit's state path is Markov with
    these kernels, paths of distinct units are independent, and the square-integrable noise has,
    given all states, mean 0, cross-moments 0 and second moment at most s2; Y = mu(S, W) +
    noise. Definition: the outcome model with Y_it = mu_it(S_it, W) + eps_it, for the
    realization's law of states and noise.

- alias: assumption_2
  label: "Assumption 2"
  grade: matched
  back_translation: |
    Paper's model (Realization): a measurable state space; per-unit initial laws and Markov
    kernels that depend on the round's treatments only through nb(i); mean functions in [0,1],
    also local; for each w a probability space on which each unit's state path is Markov with
    these kernels, paths of distinct units are independent, and the square-integrable noise has,
    given all states, mean 0, cross-moments 0 and second moment at most s2; Y = mu(S, W) +
    noise. Definition: the structure itself. The noise clauses are Assumption 2 with zero
    cross-moments, which is what the paper's text says; its display prints at most 0.

- alias: assumption_3
  label: "Assumption 3"
  grade: matched
  back_translation: |
    Definition: for each treatment matrix there is a probability law under which each unit's state
    path starts from its initial law and is Markov given its own past, with the kernel P_in(v) for
    the step into round n, and the paths of any two different units are independent (pairwise; the
    paper's product form is mutual independence, which implies it). The same structure carries the
    noise conditions of Assumption 2.

- alias: assumption_3_kernels
  label: "Assumption 3"
  grade: side result
  back_translation: |
    Definition: per-unit initial probability laws, Markov kernels P_in(v) that depend on the
    treatments v of round n only through nb(i), and measurable mean functions in [0,1], also
    local. The kernel P_in drives the step into the state of the 0-indexed round n. It says nothing
    about the law of the paths.

- alias: assumption_4
  label: "Assumption 4"
  grade: matched
  back_translation: |
    Definition: Contraction(rho) says that for all i, n, v and all probability measures f, g on
    the state space, sup_B |fP_in(v)(B) - gP_in(v)(B)| <= rho sup_B |f(B) - g(B)|. The paper has
    rho = exp(-1/tmix).

- alias: prop_1_part_1
  label: "Proposition 1 (part 1)"
  grade: matched
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. Contraction(rho): each kernel contracts sup_B |f(B) - g(B)| between
    probability measures by rho. Claim: if rho >= 0 and Contraction(rho), then for any two
    families of initial laws D, D', |E_D[Y_it] - E_D'[Y_it]| <= rho^(t+1) at the 0-indexed round
    t, where the means average over the design. A joint initial law enters only through the
    marginal of unit i.

- alias: prop_1_part_1_state_laws
  label: "Proposition 1 (part 1)"
  grade: side result
  back_translation: |
    Contraction(rho): each kernel contracts sup_B |f(B) - g(B)| between probability measures by
    rho. Claim: given any w, the laws of unit i's state after n transitions from D_i and D'_i
    are within rho^n sup_B |D_i(B) - D'_i(B)|.

- alias: prop_1_part_2_counterexample
  label: "Proposition 1 (part 2)"
  grade: counterexample
  back_translation: |
    Copy chain: binary state, kept with probability rho, else set to the unit's own treatment;
    outcome S W. Claim: for every N >= 1 and rho in [0,1], with nb(i) = {i} and T = l = 1, the
    GATE when all units start in state 0 and the GATE when all start in state 1 differ by
    exactly rho.

- alias: lemma_1
  label: "Lemma 1"
  grade: matched
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. Paper's model (Realization): a
    measurable state space; per-unit initial laws and Markov kernels that depend on the round's
    treatments only through nb(i); mean functions in [0,1], also local; for each w a probability
    space on which each unit's state path is Markov with these kernels, paths of distinct units
    are independent, and the square-integrable noise has, given all states, mean 0,
    cross-moments 0 and second moment at most s2; Y = mu(S, W) + noise. i, i' are dependent when
    some cluster meets both neighbourhoods; d(i) is the number of clusters meeting nb(i); pmin_i
    is the minimum of p^r_ita over t and a. Claim: suppose the law of Y_it given the state and
    the round's treatments is a kernel that depends on the treatments only through nb(i), and
    Y_it, Y_i't' are independent given W = w for i != i'. If i, i' are not dependent, then
    Dhat_it and Dhat_i't' are independent, for all r, t, t'. The paper states both conditions in
    its text.

- alias: lemma_1_needs_independent_starts
  label: "Lemma 1"
  grade: side result
  back_translation: |
    Shared-start instance: N units, singleton clusters, nb(i) = {i}, T = l = 1, q = 1/2, copy
    chain with rho = 1/2, every unit starting in one common state drawn Bernoulli(1/2), no
    noise. Claim (N = 2): Contraction(1/2) holds, units 0 and 1 are not dependent, and
    Cov(Dhat_0, Dhat_1) = 1/16.

- alias: eq_p_min
  label: "Equation (p_min)"
  grade: extra hypothesis
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. i, i' are dependent when some
    cluster meets both neighbourhoods; d(i) is the number of clusters meeting nb(i); pmin_i is
    the minimum of p^r_ita over t and a. Claim: if q = 1/2 and r + l <= T then pmin_i =
    (1/2)^(d(i)(ceil(r/l) + 1)). The paper states no condition on T.

- alias: eq_p_min_ge
  label: "Equation (p_min)"
  grade: side result
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. i, i' are dependent when some
    cluster meets both neighbourhoods; d(i) is the number of clusters meeting nb(i); pmin_i is
    the minimum of p^r_ita over t and a. Claim: if q = 1/2 and T > 0 then (1/2)^(d(i)(ceil(r/l)
    + 1)) <= pmin_i.

- alias: eq_p_min_cells
  label: "Equation (p_min)"
  grade: side result
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. Claim: p^r_ita = q_a^M, where M
    counts the distinct (cluster, block) cells read by the window.

- alias: eq_p_min_short_horizon
  label: "Equation (p_min)"
  grade: side result
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. Claim: with one unit and T = l = r
    = 1, q = 1/2, p^1_ita = 1/2 for both arms, d(i) = 1, ceil(r/l) + 1 = 2, and (1/2)^2 = 1/4.

- alias: thm_1
  label: "Theorem 1"
  grade: matched
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. Paper's model (Realization): a
    measurable state space; per-unit initial laws and Markov kernels that depend on the round's
    treatments only through nb(i); mean functions in [0,1], also local; for each w a probability
    space on which each unit's state path is Markov with these kernels, paths of distinct units
    are independent, and the square-integrable noise has, given all states, mean 0,
    cross-moments 0 and second moment at most s2; Y = mu(S, W) + noise. Contraction(rho): each
    kernel contracts sup_B |f(B) - g(B)| between probability measures by rho. i, i' are
    dependent when some cluster meets both neighbourhoods; d(i) is the number of clusters
    meeting nb(i); pmin_i is the minimum of p^r_ita over t and a. Claim: if tmix > 0,
    Contraction(exp(-1/tmix)), q = 1/2 and r >= tmix is an integer, then E[(Dhat - Delta)^2] <=
    4 exp(-2r/tmix) + 8 (1 + s2) ((r + l)/T) N^-2 sum over dependent ordered pairs of
    1/sqrt(pmin_i pmin_i').

- alias: thm_1_explicit
  label: "Theorem 1"
  grade: side result
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. Finite model: for each w a finite
    probability space and outcomes, with conditional means in [0,1] that depend only on past
    treatments of nb(i) and move by at most rho^n when the last n rounds agree, conditional
    covariances at most rho^|t-t'| within a unit and 0 across units, and conditional second
    moments at most M2; 0 <= rho < 1. i, i' are dependent when some cluster meets both
    neighbourhoods; d(i) is the number of clusters meeting nb(i); pmin_i is the minimum of
    p^r_ita over t and a. Claim: for any q, r and V with 1/p_it1 + 1/p_it0 <= V_i, E[(Dhat -
    Delta)^2] <= 4 rho^(2r) + ((2(r+l)+1)/T) M2 N^-2 sum over dependent pairs of sqrt(V_i V_i')
    + (24 rho^(r+1)/((1-rho) T)) N^-2 #{dependent pairs}.

- alias: thm_1_explicit_pmin
  label: "Theorem 1"
  grade: side result
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. Finite model: for each w a finite
    probability space and outcomes, with conditional means in [0,1] that depend only on past
    treatments of nb(i) and move by at most rho^n when the last n rounds agree, conditional
    covariances at most rho^|t-t'| within a unit and 0 across units, and conditional second
    moments at most M2; 0 <= rho < 1. i, i' are dependent when some cluster meets both
    neighbourhoods; d(i) is the number of clusters meeting nb(i); pmin_i is the minimum of
    p^r_ita over t and a. Claim: the bound of thm_1_explicit with V_i = q^(-k_i) + (1-q)^(-k_i),
    k_i = d(i)(ceil(r/l) + 1).

- alias: thm_1_needs_independent_starts
  label: "Theorem 1"
  grade: side result
  back_translation: |
    Shared-start instance: N units, singleton clusters, nb(i) = {i}, T = l = 1, q = 1/2, copy
    chain with rho = 1/2, every unit starting in one common state drawn Bernoulli(1/2), no
    noise. Claim: for N >= 1624 and r = 5, 4 (1/2)^10 + 8 ((5 + l)/T) N^-2 sum over dependent
    pairs of 1/sqrt(pmin_i pmin_i') < E[(Dhat - Delta)^2].

- alias: prop_2
  label: "Proposition 2"
  grade: matched
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. Paper's model (Realization): a
    measurable state space; per-unit initial laws and Markov kernels that depend on the round's
    treatments only through nb(i); mean functions in [0,1], also local; for each w a probability
    space on which each unit's state path is Markov with these kernels, paths of distinct units
    are independent, and the square-integrable noise has, given all states, mean 0,
    cross-moments 0 and second moment at most s2; Y = mu(S, W) + noise. Contraction(rho): each
    kernel contracts sup_B |f(B) - g(B)| between probability measures by rho. Claim: if
    Contraction(exp(-1/tmix)) then |E[Dhat] - Delta| <= 2 exp(-r/tmix) for every q in (0,1) and
    every radius r (a natural number).

- alias: prop_3
  label: "Proposition 3"
  grade: matched
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. Paper's model (Realization): a
    measurable state space; per-unit initial laws and Markov kernels that depend on the round's
    treatments only through nb(i); mean functions in [0,1], also local; for each w a probability
    space on which each unit's state path is Markov with these kernels, paths of distinct units
    are independent, and the square-integrable noise has, given all states, mean 0,
    cross-moments 0 and second moment at most s2; Y = mu(S, W) + noise. Contraction(rho): each
    kernel contracts sup_B |f(B) - g(B)| between probability measures by rho. i, i' are
    dependent when some cluster meets both neighbourhoods; d(i) is the number of clusters
    meeting nb(i); pmin_i is the minimum of p^r_ita over t and a. Claim: if tmix > 0,
    Contraction(exp(-1/tmix)), q = 1/2 and r >= tmix is an integer, then Var(Dhat) <= 8 (1 + s2)
    ((r + l)/T) N^-2 sum over dependent ordered pairs of 1/sqrt(pmin_i pmin_i').

- alias: prop_3_explicit
  label: "Proposition 3"
  grade: side result
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. Finite model: for each w a finite
    probability space and outcomes, with conditional means in [0,1] that depend only on past
    treatments of nb(i) and move by at most rho^n when the last n rounds agree, conditional
    covariances at most rho^|t-t'| within a unit and 0 across units, and conditional second
    moments at most M2; 0 <= rho < 1. i, i' are dependent when some cluster meets both
    neighbourhoods; d(i) is the number of clusters meeting nb(i); pmin_i is the minimum of
    p^r_ita over t and a. Claim: for any q, r and V with 1/p_it1 + 1/p_it0 <= V_i, Var(Dhat) <=
    ((2(r+l)+1)/T) M2 N^-2 sum over dependent pairs of sqrt(V_i V_i') + (24 rho^(r+1)/((1-rho)
    T)) N^-2 #{dependent pairs}.

- alias: prop_3_round_count
  label: "Proposition 3"
  grade: side result
  back_translation: |
    Claim: for a round t of 0..T-1 and c >= 0, at most 2c + 1 rounds t' satisfy |t - t'| <= c.

- alias: prop_3_needs_independent_starts
  label: "Proposition 3"
  grade: side result
  back_translation: |
    Shared-start instance: N units, singleton clusters, nb(i) = {i}, T = l = 1, q = 1/2, copy
    chain with rho = 1/2, every unit starting in one common state drawn Bernoulli(1/2), no
    noise. Claim: for N >= 755 and r = 2, 8 ((2 + l)/T) N^-2 sum over dependent pairs of
    1/sqrt(pmin_i pmin_i') < Var(Dhat).

- alias: cor_4_count
  label: "Corollary 4"
  grade: substitute
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. i, i' are dependent when some cluster meets both neighbourhoods; d(i)
    is the number of clusters meeting nb(i); pmin_i is the minimum of p^r_ita over t and a.
    Claim: if neighbourhoods are symmetric with at most D + 1 members and clusters have at most
    Nc units, then at most d(i) Nc (D + 1) units are dependent with i.

- alias: cor_4_count_counterexample
  label: "Corollary 4"
  grade: side result
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. i, i' are dependent when some cluster meets both neighbourhoods; d(i)
    is the number of clusters meeting nb(i); pmin_i is the minimum of p^r_ita over t and a.
    Claim: if nb(i) = {i} for all i, then neighbourhoods are symmetric with at most 0 + 1
    members, and it is false that at most 0 d(i) Nc units are dependent with i.

- alias: lemma_2
  label: "Lemma 2"
  grade: matched
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. Contraction(rho): each kernel contracts sup_B |f(B) - g(B)| between
    probability measures by rho. Claim: let the law of Y_it given the state and the round's
    treatments be a Markov kernel that depends on the treatments only through nb(i). If rho >=
    0, Contraction(rho), and w, w' agree on nb(i) x [t-m, t], then the laws of Y_it given w and
    w' differ by at most rho^m in sup_B |.|. The paper states locality of outcomes in its
    introduction.

- alias: lemma_3
  label: "Lemma 3"
  grade: matched
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. Paper's model (Realization): a
    measurable state space; per-unit initial laws and Markov kernels that depend on the round's
    treatments only through nb(i); mean functions in [0,1], also local; for each w a probability
    space on which each unit's state path is Markov with these kernels, paths of distinct units
    are independent, and the square-integrable noise has, given all states, mean 0,
    cross-moments 0 and second moment at most s2; Y = mu(S, W) + noise. Contraction(rho): each
    kernel contracts sup_B |f(B) - g(B)| between probability measures by rho. Claim: if rho >= 0
    and Contraction(rho), then |E[X^r_ita Y_it / p^r_ita] - E[Y_it | W = a everywhere]| <=
    rho^r.

- alias: lemma_4
  label: "Lemma 4"
  grade: matched
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. Paper's model (Realization): a
    measurable state space; per-unit initial laws and Markov kernels that depend on the round's
    treatments only through nb(i); mean functions in [0,1], also local; for each w a probability
    space on which each unit's state path is Markov with these kernels, paths of distinct units
    are independent, and the square-integrable noise has, given all states, mean 0,
    cross-moments 0 and second moment at most s2; Y = mu(S, W) + noise. Claim: for every q and
    r, |Cov(Dhat_it, Dhat_i't')| <= 2 (1 + s2)/sqrt(p_it p_i't'), with p_it = min over a of
    p^r_ita. This is half the paper's constant, and it bounds the absolute value.

- alias: lemma_5
  label: "Lemma 5"
  grade: regularity
  back_translation: |
    Claim: for random variables U (values in a nonempty standard Borel space) and V, g
    measurable with |g| <= M, h measurable with h(V) integrable: if half of tvDist between the
    conditional law of U given V and the law of U is at most d almost surely, then |Cov(g(U),
    h(V))| <= 2 M d E|h(V)|. tvDist is twice sup_B |.|.

- alias: lemma_6_counterexample
  label: "Lemma 6"
  grade: counterexample
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. Instance: one unit, T = l = 2, q = 1/2, one state, Y_t = W_t. Claim:
    Contraction(1/8) holds, Cov(Y_0, Y_1) = 1/4 under the design, and (1/8)^1 < 1/4.

- alias: lemma_6_diagonal_counterexample
  label: "Lemma 6"
  grade: counterexample
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. Instance: one unit, T = l = 2, one state, Y_t = W_t + noise, with
    independent noise equal to 2 or -2 with probability 1/2 each. Claim: Contraction(1/8) holds,
    the noise has mean 0, and Var(Y_t | W = w) = 4 for every t and w.

- alias: lemma_6_repaired
  label: "Lemma 6"
  grade: repair
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. Paper's model (Realization): a measurable state space; per-unit
    initial laws and Markov kernels that depend on the round's treatments only through nb(i);
    mean functions in [0,1], also local; for each w a probability space on which each unit's
    state path is Markov with these kernels, paths of distinct units are independent, and the
    square-integrable noise has, given all states, mean 0, cross-moments 0 and second moment at
    most s2; Y = mu(S, W) + noise. Contraction(rho): each kernel contracts sup_B |f(B) - g(B)|
    between probability measures by rho. Claim: if rho >= 0 and Contraction(rho), then for every
    single w and (i,t) != (i',t'), |Cov(Y_it, Y_i't' | W = w)| is at most rho^|t-t'| if i = i'
    and is 0 otherwise.

- alias: lemma_7_counterexample
  label: "Lemma 7"
  grade: counterexample
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. Copy chain: binary state, kept with
    probability rho, else set to the unit's own treatment; outcome S W. Instance: one unit, T =
    9, l = 7, q = 1/2, rho = 1/2, start 0, r = 0, rounds 0 and 8. Claim: Contraction(1/2), the
    rounds are in different blocks, 0 + 7 < 8 - 0, Cov(Dhat_0, Dhat_8) = 129/2048, and 8 (1/2)^8
    < 129/2048.

- alias: lemma_7_mean_model
  label: "Lemma 7"
  grade: side result
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. Copy chain: binary state, kept with
    probability rho, else set to the unit's own treatment; outcome S W. Claim: in the instance
    of lemma_7_counterexample, with outcomes replaced by their conditional means given W,
    Cov(Dhat_0, Dhat_8) = 127/2048.

- alias: lemma_7_repaired
  label: "Lemma 7"
  grade: repair
  back_translation: |
    Setting: finite units (each with a neighbourhood nb(i) containing i), clusters, T rounds t =
    0..T-1, blocks of length l >= 1; one independent Bernoulli(q) coin per cluster and block
    sets the treatments W. The exposure X^r_ita says that all of nb(i) has arm a at every
    existing round of [t-r, t]; p^r_ita is its probability; Dhat_it = (X_it1/p_it1 -
    X_it0/p_it0) Y_it; Dhat is the average over unit-rounds. Paper's model (Realization): a
    measurable state space; per-unit initial laws and Markov kernels that depend on the round's
    treatments only through nb(i); mean functions in [0,1], also local; for each w a probability
    space on which each unit's state path is Markov with these kernels, paths of distinct units
    are independent, and the square-integrable noise has, given all states, mean 0,
    cross-moments 0 and second moment at most s2; Y = mu(S, W) + noise. Contraction(rho): each
    kernel contracts sup_B |f(B) - g(B)| between probability measures by rho. Claim: if rho >=
    0, Contraction(rho) and t + l + r <= t', then |Cov(Dhat_it, Dhat_i't')| <= 4 rho^(t'-t) [i =
    i'] + 8 rho^(t'-t-l).
```

## Proof sketches

```yaml
- label: "Assumption 1"
  sketch: |
    A definition, with nothing to prove. `Realization.model` sets the outcome to the mean
    function at the current state and treatments plus the noise, and `StateModel` requires the
    mean function to be measurable, local, and valued in `[0, 1]`.
- label: "Assumption 2"
  sketch: |
    A definition, with nothing to prove. `Realization` asks that, given all states, the noise
    has mean zero, zero cross-moments between distinct unit-rounds, and second moment at most
    `sigma^2`. The witness `GW.R` satisfies it with nonzero noise.
- label: "Assumption 3"
  sketch: |
    A definition, with nothing to prove. `StateModel` holds the initial laws and the local
    transition kernels; `Realization` adds that each unit's path is a Markov chain with these
    kernels and that paths of distinct units are independent given the treatments.
- label: "Assumption 4"
  sketch: |
    A definition, with nothing to prove. `StateModel.Contraction` says that one transition
    contracts the distance `sup_B |f(B) - g(B)|` by the factor `rho`, for every unit, round, and
    treatment vector.
- label: "Proposition 1 (part 1)"
  sketch: |
    By induction on rounds, each transition multiplies the distance between the two state laws
    by at most `rho` (`dTV_law_init_le`). A mean function in `[0, 1]` moves its average by at
    most that distance (`abs_integral_sub_le_dTV`, by the layer-cake formula), and the initial
    distance is at most 1. Averaging over the design keeps the bound.
- label: "Proposition 1 (part 2)"
  sketch: |
    Take copy chains, one round, and no interference. Starting every unit in state 0 rather than
    state 1 changes the global effect by exactly `rho` for every number of units
    (`Ex22.gate_eq`), so no bound that vanishes as `N` grows can hold. The printed step from
    part 1 sums a geometric series over rounds; that gives order `t_mix/T`, and the factor `1/N`
    has no source, because the initial law affects every unit.
- label: "Lemma 1"
  sketch: |
    The HT term of unit `i` reads only the coins of clusters that meet its neighbourhood, and
    the law of its outcome given the treatments also depends only on those coins. Units with no
    common cluster read disjoint sets of coins. Given the treatments the two outcomes are
    independent by assumption, so the joint probability of two events is the design mean of a
    product of functions of disjoint coins, which factors (`OutcomeModel.indepFun_hD`).
    `Realization.indepFun_hD` checks the locality hypothesis for the paper's model.
- label: "Equation (p_min)"
  sketch: |
    The exposure probability is the arm probability raised to the number of cluster-by-block
    cells that the window reads (`expProb_eq`), which is the cluster degree times the number of
    blocks met (`cells_eq`). A window of radius `r` meets at most `1 + ceil(r/l)` blocks, which
    gives the lower bound (`pmin_ge`). If `T >= r + l`, the window ending at round `r + l - 1`
    (0-indexed) starts at the last round of the first block and meets exactly that many
    (`numBlocks_eq`), so the minimum attains it.
- label: "Theorem 1"
  sketch: |
    The mean squared error is the variance plus the squared bias, so the bound follows from
    Propositions 2 and 3. The bias and the variance of the general model equal those of a finite
    model with the same conditional means and covariances given the treatments
    (`OutcomeModel.surrogate`), and the finite bound is `Model.mse_le_printed`. The printed
    proof takes the same first step but relies on a proof of Proposition 3 that fails.
- label: "Proposition 2"
  sketch: |
    For each arm the error is the mean of the inverse-probability weight times the difference
    between the conditional mean under the realized treatments and under the constant arm (Lemma
    3). Summing two arms and averaging over unit-rounds gives `2 rho^r` with `rho =
    e^(-1/t_mix)`. The bound is proved for finite models (`Model.bias_le`) and carried over by
    the surrogate.
- label: "Proposition 3"
  sketch: |
    Split the variance into covariances of pairs of HT terms, which vanish for units that are
    not dependent. For rounds within `r + l` use the halved Lemma 4 and at most `2(r + l) + 1`
    rounds (`card_gap_le`); beyond, use the repaired Lemma 7, whose sum is at most `24
    rho^(r+1)/(1 - rho)`. If `T <= r + l + 1` there are no far rounds. Otherwise some window
    meets two blocks, so `p_min <= 1/4` (`pmin_le_quarter`), and with `r >= t_mix` the spare
    part of the near term exceeds the tail (`geom_tail_le`). The printed proof fails because
    Lemmas 6 and 7 are false and it counts only `r + l` near rounds; the constant 8 absorbs both
    repairs. `Realization.var_le` carries the finite bound to the paper's model.
- label: "Lemma 2"
  sketch: |
    While the two treatment paths agree, both state laws pass through the same kernel, and each
    step contracts their distance by `rho`; before that the distance is at most 1
    (`dTV_law_le`). The outcome's law is the image of the state law under a kernel that is the
    same for both paths at round `t`, and a kernel does not increase the distance
    (`dTV_comp_le`).
- label: "Lemma 3"
  sketch: |
    The weight has mean one, so the error is the mean of the weight times a difference of
    conditional means. On the exposure event the realized treatments agree with the constant arm
    over the window, so the difference is at most `rho^r` (`Model.perUnit_bias`, carried over by
    the surrogate).
- label: "Lemma 4"
  sketch: |
    Cauchy-Schwarz bounds the covariance by the product of standard deviations. A unit cannot be
    exposed to both arms at once, so the squared weight has mean `1/p_1 + 1/p_0` (`E_gHT_sq`),
    and the second moment of the outcome given the treatments is at most `1 + sigma^2`. This
    gives half the printed constant, because the paper bounds the four arm pairs separately.
- label: "Lemma 5"
  sketch: |
    The covariance is the mean of `h(V)` times the difference between the conditional and the
    marginal mean of `g(U)`, and that difference is at most `2 delta` times the bound on `g`.
    This is PaperLib's `abs_covariance_comp_le_of_ae_probTvDist_le`, tagged directly. Its proof
    uses the regular conditional law `condDistrib`.
- label: "Lemma 6"
  sketch: |
    Counterexample: one state, two rounds in one block, and an outcome equal to the treatment.
    The two outcomes are the same coin, so their covariance is `1/4`, above the bound `1/8`;
    conditioning on a set of assignments does not remove the coin. On the diagonal, noise of
    size 2 gives variance 4 against 1. The printed proof bounds the distance between conditional
    laws as if the treatments were fixed. The repair fixes one assignment and distinct
    unit-rounds: the noise drops out (`cc_eq`), distinct units are independent, and within a
    unit the Markov property and the contraction give `rho^|t - t'|` (`abs_cov_state_le`).
- label: "Lemma 7"
  sketch: |
    Counterexample: a copy chain with rate `1/2`, block length 7, and rounds 0 and 8. The
    covariance is `129/2048` against `64/2048`, because the first block's coin acts on the chain
    until the block ends. The printed proof applies Lemma 2 as if only round `t` differed
    between the two conditional laws. The repair uses the law of total covariance, sets the
    treatments up to the end of the first term's block to control in the second conditional
    mean, and notes that this truncated term is independent of the first
    (`Model.abs_cov_hD_le_far`). The decay then starts at the end of the block: `rho^(t' - t -
    l)`.
```

## Verification

Run on 2026-12-24 with Lean v4.37.0:

- `scripts/lake-locked.sh build ExperimentLib.Papers.JiaKallusYu.Paper`: succeeds.
- `scripts/axcheck.sh JiaKallusYu`: every alias uses only `propext`, `Classical.choice`, and
  `Quot.sound`; none is vacuous, and no witness is missing.
- `tests/test_exact_jia_kallus_yu.py`: 21 tests pass, in exact arithmetic.
