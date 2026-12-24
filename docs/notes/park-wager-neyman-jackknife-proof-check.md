# Proof check: Park & Wager, "Neyman Jackknife: Design-Based Variance Estimation for Causal Inference under Interference" (arXiv:2604.24017)

Lean: `ExperimentLib/Papers/NeymanJackknife/` (namespace `ExperimentLib.NeymanJackknife`), with the
shared finite-design layer in `ExperimentLib/Core/Probability/FibreExpectation.lean` (conditional
expectation, Dirichlet forms, the variational spectral gap) and `Hoeffding.lean` (Hoeffding
decomposition and subset Efron–Stein on finite product designs). The results of §5 are proved for
independent entries in arbitrary measurable spaces: `Projections.lean` (the abstract Hoeffding
decomposition), `General.lean` (Theorem 11), `BiasGeneral.lean` (Lemma 12, Corollary 13,
Proposition 15), `IPWGeneral.lean` (the IPW estimator, Proposition 16), and `Coverage.lean`
(Proposition 14). `Paper.lean` indexes the results by the paper's numbering. It has 74 aliases (61
`paper_result`, 13 `paper_witness`); `scripts/axcheck.sh NeymanJackknife` on 2026-12-23 found only
`propext`, `Classical.choice` and `Quot.sound` behind them, none vacuous, and no missing witness.

Witnesses. `Witness.lean`: two fair coins and two IPW units run through Theorems 1 and 5 with
`s_eff = 1` (`witness_joint`); Lemma 6 (`witness_seff_pos`); Prop 10 on the 6-cycle; Prop S4 on the
edgeless two-vertex graph. `WitnessApplied.lean`: Lemma S5 on `m + 1` fair coins, `m → ∞`.
`WitnessGeneral.lean`: `n` uniform draws on `[0, 1]`, with unit `i` treated iff `Wᵢ ≤ 1/2`, for
Theorem 11, eq. (two_stage_NJ), Lemma 12, Corollary 13, and Props 14, 15 and 16. Props 7–9 and S3,
the remarks, and Prop S7 have no witness. Python mirror: `tests/test_exact_neyman_jackknife.py`.

Source: arXiv v2 (v1 submitted 2026-04-27; the v2 source is dated 2026-11-30), LaTeX source saved
under `~/data/experiment-lib/papers/2604.24017/`. Licence: arXiv non-exclusive
distribution licence (`arxiv.org/licenses/nonexclusive-distrib/1.0/`), not CC BY or CC0, so the
paper is not eligible for formal-papers. Numbering is v2's: theorems, lemmas, corollaries and
propositions share one counter in the main text (Thm 1, Lemmas 2–4, Thm 5, Lemma 6, Props 7–10,
Thm 11, Lemma 12, Cor 13, Props 14–16); definitions and assumptions have their own counters; the
appendix restarts at S1. This replaces the earlier setup-only file `NeymanJackknife.lean`, which
used v1 numbering (its Theorem 2 is v2's Theorem 11, its Lemma 4 is v2's Lemma 6).

Read from: LaTeX source (`src/arxiv__v2_.tex`). This backfill read it on 2026-12-23 to write the
paper outline. The original check's "Source" paragraph above records that it used the v2 LaTeX
source; it does not record which passages were read.

## Summary

The review found no error in the paper beyond degenerate cases. Every result checked holds as
printed, or with a condition that its expressions presuppose. Two kinds of claim are only partly
proved in Lean: the lower bounds on the spectral gap in §4, and the time-series model of
Proposition S7.

- **Theorems 1, 5 and 11 presuppose `s_eff > 0`**, since the estimator is `(m/s_eff) ∑ …`. Lean
  states it as a hypothesis. Under `m/0 = 0` the excluded case has `V̂ = 0 < Var f = 1/4`
  (`nj_seff_zero_counterexample`). This is a zero denominator, recorded as a remark.
- **Theorem 11 and the results of §5 are proved in the paper's generality**: independent entries in
  arbitrary measurable spaces, which covers the `U[0, 1]` draws of Example 1.
- **Proposition 14 (coverage) is proved**, for sequences of IPW estimators with constants free of
  `n`. As in the paper, the proof needs `V̂/E V̂ → 1` in probability from below and
  `E V̂ ≥ Var τ̂`. It does not need `V̂/Var τ̂ → 1`, which is false in general.
- **Lemma 12 and Proposition 15** hold as printed for the IPW estimator, where `Nᵢ ≠ ∅` follows
  from positive propensities and `TᵢCᵢ = 0`. For general bounded local statistics their bias bounds
  need `Nᵢ ≠ ∅`, or `(νᵢ − 1)⁺` in place of `νᵢ − 1` (Lean counterexamples).
- **Proposition 10** needs some bandwidth condition. The identity holds exactly when `2L ≤ n + 1`
  (for `L = s + 2M < n`), slightly weaker than the paper's `s + 2M ≤ n/2`. Lean proves sufficiency
  and one failing case; the converse is by hand, and exact for `n ≤ 9` in Python.
- **Proposition 7's equality `s_eff = closed form` is proved only as an upper bound.** Prop 9 and
  the remark after Prop S3 are about that closed form and do not depend on it. The conservativeness
  of the CRD Neyman Jackknife does.

Lemma 6 holds for any product design over finite alphabets, not only Bernoulli, and the paper's
spectral gap (Definition 4) coincides with the variational gap used in the proofs
(`poincareGap_eq_of_eigen`).

Not formalized: the gap lower bounds in Prop 7, Prop 8, Lemma S1 and Lemma S2, the time-series
model of Prop S7, and Examples 1–3.

## Paper outline

<!-- Backfilled on 2026-12-23, after the Lean. Statements are copied from src/arxiv__v2_.tex by line range. -->

```yaml
estimand: 'Var_{W ~ pi}(f(W)), the design variance of the treatment-effect estimator hat tau = f(W); the goal is an estimator hat V with E[hat V] >= Var(f(W)).'
settings:
  general:
    random: 'the randomization W in X^m, X finite, and S drawn from mu(W, .)'
    fixed: 'the function f, the proxies, and the potential outcomes behind them'
    law: 'W ~ pi arbitrary and known; Pr(S = A | W = w) = mu(w, A)'
    results: ["Theorem 1", "Theorem 5", "Lemma 2", "Lemma 3", "Lemma 4", "Equation (decomp)", "Lemma S5", "Lemma S6", "Definition 1", "Definition 3", "Definition 4", "Definition 5", "Definition 6", "Assumption 1", "Assumption 2", "Definition 2"]
  independent:
    random: 'W with independent entries in a measurable space, and S independent of W'
    fixed: 'f and the proxies'
    law: 'product law for W; S with an arbitrary law not depending on W'
    results: ["Theorem 11", "Equation (two_stage_NJ)", "Examples 1–3"]
  bernoulli:
    random: 'the treatment vector W, and S independent of W'
    fixed: 'potential outcomes'
    law: 'independent W_j ~ Ber(pi_j) with pi_j in (0,1)'
    results: ["Lemma 6", "Equation (NW_start)", "Proposition 10", "Proposition S4", "Remark after Proposition S4", "Proposition S7"]
  crd:
    random: 'the treatment vector W, and S drawn given W'
    fixed: 'potential outcomes'
    law: 'complete or stratified complete randomization; S a uniform set of treated and control units'
    results: ["Proposition 7", "Proposition 8", "Proposition 9", "Lemma S1", "Lemma S2", "Proposition S3", "Remark after Proposition S3"]
  network:
    random: 'the first-stage randomization W in X^n with independent entries'
    fixed: 'the graph, the partition, potential outcomes, and deterministic imputations'
    law: 'product law for W; S a uniform part of a fixed partition V_1, ..., V_K'
    results: ["Section 5.2 IPW estimator", "Lemma 12", "Corollary 13", "Proposition 14", "Equation (CE_form)", "Equation (proxy_form)", "Proposition 15", "Proposition 16"]
results:
  - label: "Assumption 1"
    kind: "assumption"
    source: 'own'
    statement: |
      \begin{assumption}[Randomized experiment]
      \normalfont
      \label{assu:rand}
      Treatment is randomized, i.e., $\W \sim \pi$ for some known distribution $\pi$ on $\{0,1\}^m$. We refer to $\pi$ as the design.
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 2"
    kind: "assumption"
    source: 'own'
    statement: |
      \begin{assumption}[Bipartite interference]
      \normalfont
      \label{assu:PO}
      We posit deterministic potential outcomes $$\{Y_i(w): i\in [n], w\in\{0,1\}^m\}$$ and assume
      $Y_i = Y_i(\W)$. Each outcome unit $i\in[n]$ has a known exposure set
      $\N_i \subseteq [m]$ such that $Y_i$ is only responsive to treatments in $\N_i$. In other words, $Y_i(w) = Y_i(w')$ whenever $w_{\N_i} =w'_{\N_i}$ where we write $\mathbf{v}_E = (v_j)_{j\in E}$ for a vector $\mathbf{v}$ and subset $E $.
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition 1"
    kind: "definition"
    source: 'own'
    statement: |
      \begin{definition}[Neyman Jackknife]\label{NJ_def}
      \normalfont
      The Neyman Jackknife takes two user-specified inputs:
      \begin{enumerate}
      \item A subset-sampling rule $\mu$ that draws a random subset $S\subseteq [m]$ given $\W\sim\pi$, i.e.,
      $$\Pr(S=A \mid \W = w) = \mu(w, A)$$
      for each $w\in\{0,1\}^m$ in the support of $\W$ and $A\subseteq [m].$
      \item For each $A\subseteq [m]$, any proxy $f^{(-A)}(\W_{-A})$ that is computable from $\W_{-A}$ alone. For instance, $f^{(-A)}$ can use $Y_i$ such that $\N_i \cap A = \emptyset$.
      \end{enumerate}
      The Neyman Jackknife variance estimator is then
      \begin{align}
      \widehat V
      &=\frac{m}{\s} \sum_{A\subseteq [m]} \mu(\W,A)\cdot{\left(f(\W) - f^{(-A)}(\W_{-A})\right)^2}\label{eq:NJ_main}
      \end{align}
      where $\s = \s(\pi,\mu)\in [0,m]$ is the effective subset size of the subset-sampling rule $\mu$ under $\pi$ (Definition~\ref{ess_def}).
      \end{definition}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Definition 6"]
    readings: []
  - label: "Definition 2"
    kind: "definition"
    source: 'own'
    statement: |
      \begin{definition}[Drop-and-recompute proxy]\label{drop_and_recompute}
      \normalfont
          Given exposure sets $\{\N_i\}_{i=1}^n,$ define the halo of $A\subseteq [m]$ as
          \begin{align*}
              \mathcal{H}_A = \{i\in [n]: \N_i\cap A\neq\emptyset\}.
          \end{align*}
          The drop-and-recompute proxy $f^{(-A)}$ recomputes $f$ after dropping treatments in $A$ and outcomes in $\mathcal{H}_A.$
      \end{definition}
    inherits: ["Assumption 2"]
    depends_on: []
    readings: []
  - label: "Definition 3"
    kind: "definition"
    source: 'own'
    statement: |
      \begin{definition}[Reversibility]\label{reversible}\normalfont
          We say that $P$ is reversible with respect to $\pi$ if the detailed balance equation
          $$\pi(w)P(w,w') = \pi(w')P(w',w)$$
          is satisfied
          for all $w,w'\in\Omega.$
      \end{definition}
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition 4"
    kind: "definition"
    source: 'own'
    statement: |
      \begin{definition}[Spectral gap]\label{spectral_gap}\normalfont
          If $P$ is reversible with respect to $\pi,$ then all eigenvalues are real. We let $\lambda$ denote the spectral gap of $P,$ which is one minus the second largest eigenvalue of $P.$ We also say $\lambda$ is the spectral gap of the transition corresponding to $P.$
      \end{definition}
    inherits: []
    depends_on: ["Definition 3"]
    readings:
      - choice: 'Whether the second largest eigenvalue is counted with multiplicity.'
        reading: 'With multiplicity, so that a chain with a repeated eigenvalue 1 has lambda = 0.'
        evidence: 'The proof of Lemma 6 takes the second eigenvalue as the maximum over nonempty A, which counts it with multiplicity, and Lemma 2 would be false for a reducible chain otherwise.'
  - label: "Definition 5"
    kind: "definition"
    source: 'own'
    statement: |
      \begin{definition}[Gibbs rerandomization]\label{Gibbs_def}
      \normalfont
      Let $\W\in\mathcal{X}^m$ with $\mathcal{X}$ finite. The Gibbs rerandomization for $\W\sim\pi$ with update set $S$ is the following two-part transition from $\W$ to $\W'$:
      \begin{part_label}\label{part_one}\normalfont
          Given $\W$ and the subset-sampling rule $\mu,$ draw $S\sim \mu(\W,\cdot).$
      \end{part_label}

      \begin{part_label}\label{part_two}\normalfont
      Define
      $\W' = (\mathbf{W}'_S, \mathbf{W}_{-S})$ where
      \begin{align*}
      \mathbf{W}'_S\sim \mathcal{L}(\mathbf{W}_S\mid S,\mathbf{W}_{-S})\qquad\text{and}\qquad
      \mathbf{W}'_S \indep \mathbf{W}_S \mid S, \mathbf{W}_{-S}.
      \end{align*}
      In other words, $\W_S$ and $\W'_{S}$ are i.i.d. given $(S,\W_{-S}).$
      \end{part_label}
      \end{definition}
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "Definition 6"
    kind: "definition"
    source: 'own'
    statement: |
      \begin{definition}
          \label{ess_def}
      \normalfont
      Given any distribution $\pi$ on $\mathcal{X}^m$ where $\mathcal{X}$ is finite, the effective subset size $\s=\s(\pi, \, \mu)$ of the subset-sampling rule $\mu$ under $\pi$ (as in Definition \ref{NJ_def}) is $m \lambda$ where $\lambda$ is the spectral gap of the Gibbs rerandomization process (Definition \ref{Gibbs_def}) induced by $\pi$ and $\mu$.
      \end{definition}
    inherits: []
    depends_on: ["Definition 4", "Definition 5", "Definition 1"]
    readings: []
  - label: "Lemma 2"
    kind: "result"
    source: 'cited: levin2017markov Lemma 13.7'
    statement: |
      \begin{lemma}[Poincar\'{e} inequality for finite state space]\label{original}
          Let $\S$ be finite and $\W\sim \pi$ be an $\S$-valued random variable supported on $\Omega.$ Let $P$ denote a transition matrix on $\Omega$ that is reversible with respect to $\pi.$ Let $\lambda$ denote the spectral gap of $P.$ Finally, let $\W'$ denote the one-step transition of $\W$ according to $P,$ meaning
          \begin{align*}
              \Pr(\W'=w'\mid \W=w) = P(w,w')
          \end{align*}
          for all $w,w'\in\Omega.$ Then, we have
          \begin{align}
              \Var(f(\W))\leq \frac{1}{2\lambda}\E\left[\left(f(\W)-f(\W')\right)^2\right]\label{eq:Poincare_inequality}
          \end{align}
          for any measurable $f:\Omega\to\mathbb{R}$ such that $f(\W)$ has finite variance.
      \end{lemma}
    inherits: []
    depends_on: ["Definition 3", "Definition 4"]
    readings:
      - choice: 'Whether lambda > 0 is assumed.'
        reading: 'lambda > 0, so that 1/(2 lambda) is finite.'
        evidence: 'The statement divides by lambda and does not say what it means at lambda = 0.'
  - label: "Lemma 3"
    kind: "result"
    source: 'own'
    statement: |
      \begin{lemma}\label{ed}
          Let $\W'$ be obtained from $\W$ by Gibbs rerandomization with update set $S$. Then,
          $$(S,\W,\W')\ed (S,\W',\W).$$
      \end{lemma}
    inherits: []
    depends_on: ["Definition 5"]
    readings: []
  - label: "Lemma 4"
    kind: "result"
    source: 'own'
    statement: |
      \begin{lemma}\label{Poincare_mod}
           Let $\W\sim\pi$ and $\lambda$ denote the spectral gap of Gibbs rerandomization for $\W$ with update set $S$. Then, we have
          \begin{align}
              \Var(f(\W))\leq \frac{1}{\lambda}\E\left[(f(\W)-\E[f(\W)\mid S,\mathbf{W}_{-S}])^2\right]\label{eq:oracle_Poincare}
          \end{align}
          for any measurable $f:\Omega\to\mathbb{R}$ such that $f(\W)$ has finite variance.
      \end{lemma}
    inherits: []
    depends_on: ["Definition 5", "Definition 4", "Lemma 2", "Lemma 3"]
    readings:
      - choice: 'Whether lambda > 0 is assumed.'
        reading: 'lambda > 0.'
        evidence: 'The bound divides by lambda.'
  - label: "Equation (decomp)"
    kind: "result"
    source: 'own'
    statement: |
      \begin{proof}
          Write $\lambda = \s/m$. By orthogonality, we have the decomposition
           \begin{align}
              \E[\widehat V] = \frac{1}{\lambda}\E\left[(f(\W)-\E[f(\W)\mid S,\mathbf{W}_{-S}])^2\right] + \frac{1}{\lambda}\E\left[(g(S,\W_{-S})-\E[f(\W)\mid S,\mathbf{W}_{-S}])^2\right]. \label{eq:decomp}
          \end{align}
    inherits: []
    depends_on: ["Theorem 5", "Definition 6"]
    readings: []
  - label: "Theorem 1"
    kind: "result"
    source: 'own'
    statement: |
      \begin{theorem}
      \label{main_NJ}
      Under Assumptions \ref{assu:rand} and \ref{assu:PO}, the Neyman Jackknife variance estimator~\eqref{eq:NJ_main} satisfies
      $$\E_{\W\sim\pi}[\widehat V]\geq \Var_{\W\sim \pi}(f(\W)).$$
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Definition 1", "Definition 6"]
    readings:
      - choice: 'The meaning of the estimator when s_eff = 0, which Definition 1 allows.'
        reading: 's_eff > 0.'
        evidence: 'Not settled by Theorem 1. The proof of Theorem 11 calls lambda = 0 trivial. The choice changes whether the result is true, so it is Finding 1.'
  - label: "Theorem 5"
    kind: "result"
    source: 'own'
    statement: |
      \begin{theorem}\label{Main}
          Let $\W\sim\pi$ be any random vector in $\mathcal{X}^m$ where $\mathcal{X}$ is finite.
          Let $S \sim \mu$ be any subset-sampling rule with effective subset size $\s$ as in Definition \ref{ess_def}. Finally, let $f^{(-S)}=g(S,\W_{-S})$ denote any computable proxy. Then, the variance estimate
          \begin{align}
              \widehat V&= \frac{m}{\s}\cdot\E\left[(f(\W)-g(S,\mathbf{W}_{-S}))^2\mid \mathbf{W}\right]\nonumber\\
              &=\frac{m}{\s}\sum_{A\subseteq [m]}\mu(\W,A)\cdot \left(f(\W)-g(A,\mathbf{W}_{-A})\right)^2\label{eq:main}
          \end{align}
          is conservative in expectation, i.e., $\E[\widehat V]\geq \Var(f(\W))$.
      \end{theorem}
    inherits: []
    depends_on: ["Definition 6", "Lemma 4"]
    readings:
      - choice: 'The meaning of the estimator when s_eff = 0.'
        reading: 's_eff > 0.'
        evidence: 'As for Theorem 1 (Finding 1).'
  - label: "Lemma 6"
    kind: "result"
    source: 'own'
    statement: |
      We begin with the Bernoulli design where each intervention unit $j\in [m]$ independently receives treatment $W_j\sim\text{Ber}(\pi_j)$ with $\pi_j\in(0,1)$. In this case, we can characterize $\s$ whenever the subset-sampling rule draws $S$ independent of $\W.$

      \begin{lemma}\label{spectral_ber}
          Let $\W$ follow the Bernoulli design on $\{0,1\}^m$. Assume the subset-sampling rule $\mu$ is independent of $\W$ so that $S\indep \W.$ Then,
          \begin{align*}
              \s = m\cdot \min_{j\in [m]}\Pr(j\in S).
          \end{align*}
      \end{lemma}
    inherits: []
    depends_on: ["Definition 6"]
    readings: []
  - label: "Proposition 7"
    kind: "result"
    source: 'own'
    statement: |
      Next, consider the completely randomized design on $\{0,1\}^m$ with $n_1$ treated units and $n_0$ control units so that $n_1 + n_0 = m.$ Let $\T,\mathcal{C}$ respectively denote the set of treated and control units. Our next result considers a natural subset-sampling rule under the completely randomized design. For more general subset-sampling rules, see the \hyperref[app]{Appendix} (Lemma~\ref{spectral_CRT}).
      \begin{proposition}\label{spectral_CRT_k}
          Let $\W$ follow the completely randomized design on $\{0,1\}^m$ so that $n_1+n_0=m$. Fix integers $1\leq s_1\leq n_1$ and $1\leq s_0\leq n_0.$ Let $\mu(\W,\cdot)$ draw $S$ as a uniformly random set of $s_1$ treated and $s_0$ control units. Then,
          \begin{align*}
              \text{s}_{\mathrm{eff}} = m\cdot \frac{1/n_1 + 1/n_0}{1/s_1 + 1/s_0}.
          \end{align*}
          The resulting Neyman Jackknife variance estimator is
          \begin{align}
              \widehat{V}
              &=\frac{s_1+s_0}{m}\cdot \frac{1}{\binom{n_1-1}{s_1-1}\binom{n_0-1}{s_0-1}}\sum_{A\subseteq \T: |A|=s_1} \sum_{B\subseteq \mathcal{C}: |B|=s_0}\left(f(\W) - f^{(-A\sqcup B)}(\W_{-A\sqcup B})\right)^2.\label{eq:crd_est}
          \end{align}
          Moreover, the Monte Carlo version with $B$ iterations is
          \begin{align}
              \widehat{V}_{\normalfont\text{MC}} = \frac{1/s_1+1/s_0}{1/n_1+1/n_0}\cdot \frac{1}{B}\sum_{b=1}^B\left(f(\W)-f^{(-S_b)}(\mathbf{W}_{-{S_b}})\right)^2\label{eq:CRD_est_MC}
          \end{align}
          where the $S_b$'s are drawn i.i.d. from $\mu(\W,\cdot).$

      \end{proposition}

      If $s_1:s_0 = n_1:n_0,$ note that $\s = s_1 + s_0$ in Proposition~\ref{spectral_CRT_k}.
    inherits: []
    depends_on: ["Definition 1", "Definition 6", "Theorem 1"]
    readings: []
  - label: "Proposition 8"
    kind: "result"
    source: 'own'
    statement: |
      Finally, we consider the stratified completely randomized design on $\{0,1\}^m$. Here, we have strata $I_1,\dots, I_H$ that partition $[m].$ Independently across strata, $\W_{I_h}$ follows the completely randomized design with $n_{1h}$ treated and $n_{0h}$ control units so that $n_{1h}+n_{0h} = |I_h| = n_h.$ Let $\T_h, \C_h$ denote the set of treated and control units in $I_h.$ We provide a subset-sampling rule that selects $s_{1h}$ treated and $s_{0h}$ control units within a randomly selected stratum. Again, more general subset-sampling rules are given in the \hyperref[app]{Appendix} (Lemma~\ref{spectral_stratified_k}).

      \begin{proposition}\label{strat_spec_main}
          Let $\W$ follow the stratified completely randomized design on $\{0,1\}^m$. For each $h\in[H],$ fix integers $1\leq s_{1h}\leq n_{1h}$, $1\leq s_{0h}\leq n_{0h}$ and let $$c_h = \frac{1/n_{1h}+1/n_{0h}}{1/s_{1h}+1/s_{0h}},\qquad c = \sum_{h=1}^H c_h^{-1}.$$
          Let $\mu(\W,\cdot)$ draw $S$ by picking a stratum $I_h$ with probability $c_h^{-1}/c,$ then selecting a uniformly random set of $s_{1h}$ treated and $s_{0h}$ control units in $I_h.$ Then, $\s = m/c$ and the Neyman Jackknife variance estimator is
          \begin{align}
              \widehat{V} = \sum_{h=1}^H \Bigg[\frac{s_{1h}+s_{0h}}{n_{h}}\cdot \frac{1}{\binom{n_{1h}-1}{s_{1h}-1}\binom{n_{0h}-1}{s_{0h}-1}}\sum_{A\subseteq \T_h: |A|=s_{1h}}\sum_{ B\subseteq \C_h: |B|=s_{0h}}\left(f(\W) - f^{(-A\sqcup B)}(\W_{-A\sqcup B})\right)^2\Bigg].\label{eq:stratified_est}
          \end{align}
          Moreover, the Monte Carlo version with $B$ iterations is
          \begin{align}
              \widehat{V}_{\normalfont\text{MC}} =  c\cdot \frac{1}{B}\sum_{b=1}^B\left(f(\W)-f^{(-S_b)}(\mathbf{W}_{-{S_b}})\right)^2\label{eq:stratified_est_MC}
          \end{align}
          where the $S_b$'s are drawn i.i.d. from $\mu(\W,\cdot).$
      \end{proposition}
    inherits: []
    depends_on: ["Definition 1", "Definition 6", "Proposition 7"]
    readings: []
  - label: "Proposition 9"
    kind: "result"
    source: 'own'
    statement: |
      Consider Neyman's classical setting under SUTVA. There are $n$ units, each $i\in [n]$ receives treatment $W_i,$ and we observe outcome $Y_i.$ In particular, $\N_i = \{i\}$ for each $i\in [n].$ We use the completely randomized design with $n_1$ treated units and $n_0$ control units so that $n_1 + n_0 = n$. The treatment-effect estimator $\hat\tau = f(\W)$ is difference-in-means, i.e.,
      \begin{align*}
          \hat\tau
          &= \frac{1}{n_1}\sum_{i\in \T} Y_i - \frac{1}{n_0}\sum_{i\in \C} Y_i.
      \end{align*}
      The Neyman Jackknife variance estimator in \eqref{eq:crd_est} is directly applicable. Recall that the subset-sampling rule for \eqref{eq:crd_est} draws $S = A\sqcup B$ where $A,B$ are uniformly random subsets of $s_1$ treated and $s_0$ control units, respectively. We choose the drop-and-recompute proxy
      \begin{align}
          f^{(-A\sqcup B)}(\W_{-A\sqcup B}) = \frac{1}{n_1 -s _1}\sum_{i\in \T\setminus A}Y_i - \frac{1}{n_0-s_0}\sum_{i\in \C\setminus B}Y_i\label{proxy_SUTVA}
      \end{align}
      where we note that $\mathcal{H}_{A\sqcup B} = A\sqcup B$. The following result relates the Neyman Jackknife variance estimator to Neyman's classical variance estimator.

      \begin{proposition}\label{Neyman_connection}
      Let $(s_1,s_0)$ be integer parameters satisfying $1\leq s_1< n_1$ and $1\leq s_0< n_0$. Let $\widehat{V}$ denote the Neyman Jackknife variance estimator in \eqref{eq:crd_est} with the drop-and-recompute proxy in \eqref{proxy_SUTVA}. Let $\widehat V_{\normalfont\text{Neyman}}$ denote Neyman's classical variance estimator. Then,
      \begin{align*}
          &\widehat V = \alpha\cdot\frac{\hat S_\T^2}{n_1} + \beta\cdot\frac{\hat S_\C^2}{n_0},\qquad
          \widehat V_{\normalfont\text{Neyman}} = \frac{\hat S_\T^2 }{n_1} + \frac{ \hat S_\C^2}{n_0},
      \end{align*}
      where $\hat S^2_\T$ and $\hat S^2_\C$ are the within-arm sample variances and
      \begin{align*}
          \alpha &= \frac{s_1+s_0}{s_0}\cdot \frac{n_0}{n}\cdot \frac{n_1}{n_1-s_1},\qquad \beta = \frac{s_1+s_0}{s_1}\cdot \frac{n_1}{n}\cdot \frac{n_0}{n_0-s_0}.
      \end{align*}
      If $s_1:s_0 = n_1:n_0,$ we further have
      $$\widehat{V} = \frac{n}{n-s_1-s_0}\cdot \widehat{V}_{\normalfont\text{Neyman}}.$$
      \end{proposition}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Definition 1", "Definition 2", "Proposition 7"]
    readings:
      - choice: 'The divisor of the within-arm sample variances.'
        reading: 'n_1 - 1 and n_0 - 1.'
        evidence: 'The last display of the proof replaces the sum of squares over n_1 - 1 by the sample variance.'
  - label: "Equation (NW_start)"
    kind: "result"
    source: 'own'
    statement: |
      Consider a setting where $n$ units are placed on a simple, undirected graph $G_0$. Each $i\in [n]$ receives treatment $W_i\in\{0,1\}$ and we observe outcome $Y_i.$ Assume that $Y_i$ only depends on the treatments of units within graph-distance $M\geq 0.$ In other words, we have $\N_i = B_M(i) = \{j\in [n]: d_{G_0}(i,j)\leq M\}.$ We target the average direct effect~\eqref{eq:ade} using the Bernoulli design, where unit $i\in [n]$ is independently treated with probability $\pi_i\in(0,1).$ The treatment-effect estimator $\hat\tau=f(\W)$ is the Horvitz--Thompson estimator
      \begin{align*}
          \hat\tau &= \frac{1}{n}\sum_{i=1}^n \psi_i=\frac{1}{n}\sum_{i=1}^n \left(\frac{W_i}{\pi_i}- \frac{1-W_i}{1-\pi_i}\right)Y_i.
      \end{align*}
      For simplicity, we consider the case where $G_0$ is the cycle graph on $[n]$ (see Section~\ref{M_hop_sec_appendix} of the \hyperref[app]{Appendix} for general $G_0$). Then, $\{Y_i\}_{i=1}^n$ can be viewed as a circular $2M$-dependent time series.

      We apply the Neyman Jackknife to this setting. Consider the subset-sampling rule $\mu(\W,\cdot)$ that draws $S$ as a uniformly random block of size $s\geq 1$ on the cycle graph. Formally, $S=\{\ell,\ell+1,\dots, \ell+s-1\}$ where $\ell\sim \text{Unif}\{1,\dots, n\}$ is independent of $\W$ and elements of $S$ wrap around from $n$ to 1. Since $\Pr(j\in S) = s/n$ for each $j\in [n],$ Lemma~\ref{spectral_ber} gives $\s = s$. Finally, we choose the drop-and-recompute proxy
      \begin{align*}
          f^{(-S)}(\W_{-S}) = \frac{1}{n - |\H_S|}\sum_{i\notin \H_S} \psi_i
      \end{align*}
      where $\H_S$ is the block of size $s+2M$ that pads $S$ on both sides, each with $M$ additional units. The resulting Neyman Jackknife variance estimator is
      \begin{align}
          \widehat V &= \frac{1}{s}\sum_{i=1}^n \left(f(\W) - f^{(-S_i)}(\W_{-S_i})\right)^2\label{eq:NW_start}
      \end{align}
      where $S_i$ is the block of size $s$ that begins at unit $i$ and runs clockwise. The following result relates the Neyman Jackknife variance estimator to the Newey--West estimator.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Definition 1", "Definition 2", "Lemma 6"]
    readings: []
  - label: "Proposition 10"
    kind: "result"
    source: 'own'
    statement: |
      \begin{proposition}\label{NW_connection}
      Fix an integer parameter $s\geq 1$ such that $s + 2M\leq n/2$. Let $\widehat V$ be the corresponding Neyman Jackknife variance estimator in \eqref{eq:NW_start} and let $\widehat{V}_{\normalfont\text{NW}}$ be the sample-centered Newey--West estimator with bandwidth $s+2M$ and circular Bartlett weights. Then,
      \begin{align}
      \widehat V = \frac{s+2M}{s}\cdot \left(\frac{n}{n-s-2M}\right)^2\cdot \widehat V_{\normalfont\text{NW}}.\label{eq:NW_relation}
      \end{align}
      \end{proposition}

      In particular, $\widehat V$ is asymptotically equivalent to $\widehat V_{\normalfont\text{NW}}$ if $M \ll s \ll n.$ In the \hyperref[app]{Appendix} (Proposition~\ref{Mhop}), we discuss a similar connection with network HAC estimators \citep{kojevnikov2021bootstrap} for general $G_0$.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Equation (NW_start)", "Definition 2"]
    readings:
      - choice: 'The definition of circular Bartlett weights with bandwidth L = s + 2M, which the paper does not give.'
        reading: 'B_jk = max(0, 1 - d(j,k)/L), with d the distance on the cycle.'
        evidence: 'The proof states that the counts L - d(j,k) are L times the Bartlett entries.'
      - choice: 'The mode of the asymptotic equivalence when M << s << n.'
        reading: 'The factor multiplying the Newey-West estimator tends to 1 when M/s and s/n tend to 0.'
        evidence: 'The sentence follows from the identity, whose only other term is that factor.'
  - label: "Theorem 11"
    kind: "result"
    source: 'own'
    statement: |
      \begin{theorem}\label{main_indep}
      Let $\mathcal{X}$ be a (possibly infinite) measurable space and let $\W\in\mathcal{X}^m$ be a random vector with independent
      entries. Let $\mu$ denote any subset-sampling rule that draws $S \subseteq [m]$ independent of $\mathbf{W}$ and let
      \begin{align}
          \s &=m\cdot \min_{j\in [m]}\Pr(j\in S). \label{eq:explicit_eff}
      \end{align}
      For any proxies
      $f^{(-A)}(\W_{-A})$, define the Neyman Jackknife variance estimator
      \begin{align}
        \widehat{V}
        &= \frac{m}{\s} \sum_{A \subseteq [m]} \Pr(S = A) \cdot \big(f(\W) - f^{(-A)}(\W_{-A})\big)^2. \label{eq:estimator_general}
      \end{align}
      Then, we have $\mathbb{E}[\widehat{V}] \geq \operatorname{Var}(f(\mathbf{W}))$ assuming $f(\W)$ has finite variance.
      \end{theorem}
    inherits: []
    depends_on: ["Definition 1"]
    readings:
      - choice: 'The case s_eff = 0.'
        reading: 's_eff > 0.'
        evidence: 'The proof says to assume lambda > 0 "as otherwise the statement is trivial" (Finding 1).'
  - label: "Equation (two_stage_NJ)"
    kind: "result"
    source: 'own'
    statement: |
      Thus, when $\mathcal{X}$ is infinite and $\W\in\mathcal{X}^m$ has independent entries, we require the subset-sampling rule to be independent of $\W$ and define $\s$ explicitly via \eqref{eq:explicit_eff}. In the remaining section, we describe randomized graph cluster randomization (RGCR) \citep{ugander2023}, the conflict graph design (CGD) \citep{conflict2026}, and a variant of the CGD which we term the requester design. For each design, we consider versions where the first-stage randomization $\W\in\mathcal{X}^n$ has $n$ independent entries. Let $V_1,\dots, V_K$ denote a fixed partition of $[n]$ and choose $S$ as a uniformly random part independent of $\W$. Then, $\s = n/K$ for each design by \eqref{eq:explicit_eff}, and we obtain the Neyman Jackknife variance estimator
      \begin{align}
          \widehat{V} = \sum_{k=1}^K \left(f(\W) - f^{(-V_k)}(\W_{-V_k})\right)^2 \label{eq:two_stage_NJ}
      \end{align}
      by Theorem~\ref{main_indep}.
    inherits: []
    depends_on: ["Theorem 11"]
    readings: []
  - label: "Examples 1–3"
    kind: "definition"
    source: 'own'
    statement: |
      \begin{example}[RGCR with 1-hop-max clustering and independent randomization]\label{RGCR_ex}
      \normalfont
          The first-stage randomization is $\W=((A_j,B_j))_{j=1}^n$ where $(A_j,B_j)$ are i.i.d., $A_j\sim U[0,1],$ and independently $B_j\sim \text{Ber}(p)$ with $p\in (0,1).$ In the second stage, for each $i\in [n]$ we assign its cluster label $c_i$ as $\text{argmax}_{j\in B_1(i)}\{A_j\}$.\footnote{One can fix a tie-breaking rule, but a tie occurs with probability zero.} Then, we assign the treatment $Z_i = B_{c_i}.$ For the exposure indicators, we use $T_i = \mathbbm{1}\{\Z_{B_1(i)} = \mathbf{1}_{B_1(i)}\}$ and $C_i = \mathbbm{1}\{\Z_{B_1(i)} = \mathbf{0}_{B_1(i)}\}$. Finally, we have $\N_{i,1} = \N_{i,0} = B_2(i).$
      \end{example}

      \begin{example}[CGD for estimating GATE]
      \normalfont
          We are given a fixed importance ordering $\sigma:[n]\to [n]$ (a bijection where $\sigma(i)<\sigma(j)$ indicates that $i$ is more important than $j$). The first-stage randomization is $\W = (W_j)_{j=1}^n$ where each $W_j$ independently draws from the symbol set $\{e_1,e_0,*\}$ with fixed probabilities (see \citet{conflict2026} for more details). In the second stage, initialize $\Z=\mathbf{0}_n.$ For each $i\in [n]$ such that $W_i = e_1$ and $W_j = *$ for all $j\in B_2(i)\setminus \{i\}$ more important than $i,$ we update $\Z_{B_1(i)} = \mathbf{1}_{B_1(i)}$. For the exposure indicators, we use
      \begin{align*}
          T_i &= \mathbbm{1}\{W_i = e_1, W_j = * \text{ for all } j\in B_2(i)\setminus\{i\}\text{ with }\sigma(j)<\sigma(i)\},\\
          C_i &= \mathbbm{1}\{W_i = e_0, W_j = * \text{ for all } j\in B_2(i)\setminus\{i\}\text{ with }\sigma(j)<\sigma(i)\}.
      \end{align*}
      Finally, we see that $\N_{i,1} = \N_{i,0} = \{j\in B_2(i): \sigma(j)\leq \sigma(i)\}.$
      \end{example}

      \begin{example}[Requester design with independent randomization]\label{requester_ex}
      \normalfont
      We describe a variant of the CGD, which we term the ``requester design." Here, each $i\in [n]$ requests $\Z_{B_1(i)}$ to be treated, and we grant the requests of randomly chosen units. Unlike the CGD, requests never conflict and no importance ordering is needed. Formally, the first-stage randomization is $\W=(W_j)_{j=1}^n$ where each $W_j$ independently draws from $\{e_1,*\}$. In the second stage, we initialize $\Z=\mathbf{0}_n$ and set $\Z_{B_1(i)} = \mathbf{1}_{B_1(i)}$ whenever $W_i = e_1.$ For the exposure indicators, we use
      \begin{align*}
          T_i &= \mathbbm{1}\{W_i = e_1\},\\
          C_i &= \mathbbm{1}\{W_j = *\text{ for all }j\in B_2(i)\}.
      \end{align*}
      In contrast with the previous two designs, we see that $\N_{i,1}=\{i\}$ while $\N_{i,0} = B_2(i)$. In Section \ref{panel_exp}, we exploit this asymmetry of the requester design and apply it to the synthetic difference in differences (SDID) estimator in a setting with pre-treatment outcomes.
      \end{example}
    inherits: []
    depends_on: ["Equation (two_stage_NJ)"]
    readings: []
  - label: "Section 5.2 IPW estimator"
    kind: "definition"
    source: 'own'
    statement: |
      When targeting the GATE under each design, the analyst typically chooses exposure indicators $T_i$ and $C_i$ such that $T_i Y_i = T_i Y_i(\Z=\mathbf{1}_n)$ and $C_i Y_i = C_i Y_i(\Z=\mathbf{0}_n).$ For instance, one can take $T_i = \mathbbm{1}\{\Z_{B_1(i)} = \mathbf{1}_{B_1(i)}\}$ and $C_i = \mathbbm{1}\{\Z_{B_1(i)} = \mathbf{0}_{B_1(i)}\}$. The analyst uses $(T_i, T_i Y_i)$ for all $i$ with $T_i=1$ and similarly $(C_i,C_iY_i)$ for all $i$ with $C_i = 1.$ We assume $T_i C_i = 0.$ Let $T_i$ only depend on randomizations (entries of $\W$) in $\N_{i,1}$ and $C_i$ only depend on randomizations in $\N_{i,0}.$ Given $S=A\subseteq [n],$ we can define the halos
      \begin{align*}
          \H_{A,w} = \{i\in [n]: \N_{i,w}\cap A\neq\emptyset\}
      \end{align*}
      for $w\in\{0,1\}.$ When computing the proxy $f^{(-A)},$ one can delete $(T_i,T_iY_i)$ for all $i\in\H_{A,1},$ delete $(C_i,C_iY_i)$ for all $i\in \H_{A,0},$ then recompute the original treatment-effect estimator. For each design below, we describe its mechanism for generating $(\W,\Z),$ the indicators $(T_i,C_i),$ and the exposure sets $(\N_{i,1},\N_{i,0}).$

      As in Examples \ref{RGCR_ex}--\ref{requester_ex}, let the first-stage randomization $\W\in\mathcal{X}^n$ have $n$ independent entries. For the purpose of our bias-variance analysis, we focus on the IPW estimator $\hat\tau = f(\W)$ given by
      \begin{align*}
          \hat\tau &= \frac{1}{n}\sum_{i=1}^n \psi_i= \frac{1}{n}\sum_{i=1}^n\left(\frac{T_i}{p_i} - \frac{C_i}{q_i}\right)Y_i
      \end{align*}
      where $p_i = \Pr(T_i=1)$ and $q_i = \Pr(C_i=1).$ Let $\N_i = \N_{i,1}\cup \N_{i,0}$ so that $\psi_i$ is measurable with respect to $\W_{\N_i}.$ We choose the drop-and-recompute proxy
      \begin{align*}
          f^{(-A)}(\W_{-A}) = \frac{1}{n - |\H_A|}\sum_{i\notin \H_A}\psi_i
      \end{align*}
      where $\H_A = \{i\in [n]: \N_i\cap A\neq\emptyset\}$ is the halo of $A.$\footnote{Instead of dropping units in $\H_{A,1}$ and $\H_{A,0}$ separately as in Section~\ref{network_designs}, we drop $\H_A$ for a simpler analysis.}

      Finally, we define some notation. Write $D_k = \H_{V_k}$ for each $k\in [K]$ and let
      \begin{align*}
           \tau_i = Y_i(\Z=\mathbf{1}_n) - Y_i(\Z=\mathbf{0}_n),\qquad \overline{\tau}_{-k}=\frac{1}{n-|D_k|}\sum_{j\notin D_k}\tau_j,
      \end{align*}
      and $\tau = \tau_{\normalfont\text{GATE}}.$ The following result characterizes the bias and variance of $\widehat{V}$.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Definition 2"]
    readings:
      - choice: 'Which passage defines the estimator: the statement joins one of Section 5.1 and one of Section 5.2.'
        reading: 'Both, taken as one definition.'
        evidence: 'Section 5.1 introduces T_i, C_i and the exposure sets; Section 5.2 the IPW estimator.'
      - choice: 'Whether E psi_i = tau_i and N_i nonempty are part of the text.'
        reading: 'They are consequences, which the paper uses without stating.'
        evidence: 'The passages state neither; the proof of Lemma 12 uses the first.'
      - choice: 'Whether the propensities p_i and q_i are positive, which is not stated.'
        reading: 'p_i > 0 and q_i > 0.'
        evidence: 'The estimator divides by both.'
      - choice: 'Whether T_i C_i = 0, stated in Section 5.1, carries into Section 5.2.'
        reading: 'It does.'
        evidence: 'Section 5.2 keeps the designs of Examples 1 to 3, introduced under that assumption.'
  - label: "Lemma 12"
    kind: "result"
    source: 'own'
    statement: |
      \begin{lemma}\label{bias_var_delete}
           Let $\nu_i = |\{k\in[K]: \N_i\cap V_k\neq\emptyset\}|$ denote the number of parts overlapping with $\N_i.$ Let $h_\star = \max_{i\in [n]}|\H_{\{i\}}|$ and assume $|\psi_i|\leq C$. Then,
          \begin{align*}
              0\leq \E[\widehat{V}] - \Var(\hat\tau) - H_\mathcal{P}\leq \frac{C^2 h_\star}{n^2}\left(\sum_{i=1}^n (\nu_i - 1) + \sum_{k=1}^K \frac{|D_k|^2}{n-|D_k|}\right)
          \end{align*}
          where
          \begin{align*}
              H_{\mathcal{P}} = \sum_{k=1}^K \left(\overline{\tau}_{-k}-\tau\right)^2=  \frac{1}{n^2}\sum_{k=1}^K \left(\sum_{i\in D_k}(\tau_i - \overline{\tau}_{-k})\right)^2.
          \end{align*}
          Also write $\N_\star = \max_{i\in [n]}|\N_i|,$ $\nu_{\star} = \max_{i\in [n]}\nu_i,$ and $d_{\star} = \max_{k\in [K]}|D_k|.$ Then, we have
          \begin{align*}
              \Var(\widehat{V})\leq 8C^2 h_\star \cdot\frac{\N_\star\nu_{\star} d_{\star}}{(n-d_{\star})^2}\cdot \E[\widehat{V}].
          \end{align*}
      \end{lemma}
    inherits: []
    depends_on: ["Section 5.2 IPW estimator", "Theorem 11"]
    readings:
      - choice: 'Whether |D_k| < n is assumed.'
        reading: 'd_star < n.'
        evidence: 'The statement divides by n - |D_k| and n - d_star.'
  - label: "Corollary 13"
    kind: "result"
    source: 'own'
    statement: |
      \begin{corollary}\label{bounded_deg_bv}
          Assume that $\N_i\subseteq B_2(i)$, the maximum degree of $G_0$ is $O(1)$, and $|\psi_i|\leq C = O(1)$. Also assume $d_{\star} = O(n/K)$ and $n-d_{\star} = \Omega(n).$ Then,
          \begin{align*}
              0\leq \E[\widehat{V}] - \Var(\hat\tau) - H_{\mathcal{P}}&\lesssim \frac{|\partial_{\mathcal{P}}|}{n^2} + \frac{1}{nK},\\
              \Var(\widehat{V})&\lesssim \frac{\E[\widehat{V}]}{nK}
          \end{align*}
          where $\partial_{\mathcal{P}} = \{i\in [n]: \nu_i\geq 2\}.$
      \end{corollary}
    inherits: []
    depends_on: ["Lemma 12", "Section 5.2 IPW estimator"]
    readings: []
  - label: "Proposition 14"
    kind: "result"
    source: 'own'
    statement: |
      \begin{proposition}\label{coverage}
          Consider the setting of Corollary~\ref{bounded_deg_bv} and assume $\Var(\hat\tau)\gtrsim 1/n.$ If $K\to\infty,$ then for any $\alpha\in(0,1),$ we have
          $$\liminf_{n\to\infty}\Pr\Big(\tau \in \big[\hat\tau - z_{1-\alpha/2}\sqrt{\widehat V},\ \hat\tau + z_{1-\alpha/2}\sqrt{\widehat V}\big]\Big) \ge 1-\alpha.$$
      \end{proposition}
    inherits: []
    depends_on: ["Corollary 13"]
    readings:
      - choice: 'What the constants in Corollary 13 and in Var(tau_hat) >~ 1/n may depend on.'
        reading: 'A sequence of experiments with C, b, c1, c2 and the variance constant fixed.'
        evidence: 'The text before the proposition writes the variance of V_hat over (E V_hat)^2 as O(1/K).'
  - label: "Equation (CE_form)"
    kind: "result"
    source: 'own'
    statement: |
      Thus, we see that the oracle bias is controlled by the boundary term that also appears in Lemma~\ref{bias_var_delete}, regardless of the choice of proxy. We now study the proxy error. Given $S=A,$ we want $f^{(-A)}(\W_{-A})$ to target $\E[f(\W)\mid\W_{-A}].$ A simple calculation gives
      \begin{align}
          \E[f(\W)\mid\W_{-A}] = \frac{1}{n}\sum_{i\notin \H_A}\psi_i + \frac{1}{n}\sum_{i\in \H_A} \left(\frac{\tilde{p}_i}{p_i}\cdot Y_i(\Z=\mathbf{1}_n) - \frac{\tilde{q}_i}{q_i}\cdot Y_i(\Z=\mathbf{0}_n)\right) \label{eq:CE_form}
      \end{align}
    inherits: []
    depends_on: ["Section 5.2 IPW estimator"]
    readings: []
  - label: "Equation (proxy_form)"
    kind: "result"
    source: 'own'
    statement: |
      where $\tilde{p}_i = \E[T_i\mid \W_{-A}]$ and $\tilde{q}_i = \E[C_i\mid \W_{-A}]$. As both $\tilde{p}_i$ and $\tilde{q}_i$ are computable from $\W_{-A}$, \eqref{eq:CE_form} suggests proxies of the form
      \begin{align}\label{eq:proxy_form}
          f^{(-A)}(\W_{-A}) = \frac{1}{n}\sum_{i\notin \H_A}\psi_i + \frac{1}{n}\sum_{i\in \H_A} \left(\frac{\tilde{p}_i}{p_i}\cdot \hat\mu_{i,1}^{(-A)} - \frac{\tilde{q}_i}{q_i}\cdot \hat\mu_{i,0}^{(-A)}\right)
      \end{align}
      where $\hat\mu_{i,1}^{(-A)},\hat\mu_{i,0}^{(-A)}$ are functions of $\W_{-A}.$

      For instance, $\hat\mu_{i,1}^{(-A)}$ may be obtained by regressing $Y_j$ on deterministic covariates $X_j$ for $j\notin \H_A$ with $T_j = 1.$ The drop-and-recompute proxy from Section \ref{bias_variance_sec} can also be written similar to \eqref{eq:proxy_form}, i.e.,
      $$\frac{1}{n - |\H_A|}\sum_{i\notin \H_A}\psi_i = \frac{1}{n}\sum_{i\notin \H_A}\psi_i + \frac{1}{n}\sum_{i\in \H_A} \left(\hat\mu_1^{(-A)} - \hat\mu_0^{(-A)}\right)$$
      with
      \begin{align}
          \hat\mu_1^{(-A)} = \frac{1}{n-|\H_A|}\sum_{j\notin \H_A}\frac{T_j}{p_j}\cdot Y_j,\qquad \hat\mu_0^{(-A)} = \frac{1}{n-|\H_A|}\sum_{j\notin \H_A}\frac{C_j}{q_j}\cdot Y_j.\label{drop_recompute_mu_hat}
      \end{align}
      Note that the drop-and-recompute proxy replaces $\tilde{p}_i/p_i$ and $\tilde{q}_i/q_i$ in \eqref{eq:proxy_form} with one.
    inherits: []
    depends_on: ["Equation (CE_form)"]
    readings: []
  - label: "Proposition 15"
    kind: "result"
    source: 'own'
    statement: |
      We adopt the exact setting of Section \ref{bias_variance_sec}, except we now allow a general proxy when computing $\widehat{V}$ in \eqref{eq:two_stage_NJ}. Applying the orthogonal decomposition as in \eqref{eq:decomp} to $\widehat{V},$ we get
      $$\E[\widehat{V}] = \UB + \PE$$ where
      \begin{align*}
          \UB &= \sum_{k=1}^K\E\left[ \Big(f(\W) - \E[f(\W)\mid \W_{-V_k}]\Big)^2\right],\\
          \PE &= \sum_{k=1}^K\E\left[ \Big(f^{(-V_k)}(\W_{-V_k}) - \E[f(\W)\mid \W_{-V_k}]\Big)^2\right].
      \end{align*}
      The first term $\UB$ is the oracle upper bound for the variance, where $\UB\geq \Var(\hat\tau)$ is the Poincar\'{e} inequality. The second term $\PE$ is the proxy error. We first bound $\UB - \Var(\hat\tau),$ which does not depend on the choice of proxy.

      \begin{proposition}\label{oracle_bias_prop}

          Let $\nu_i = |\{k\in[K]: \N_i\cap V_k\neq\emptyset\}|$ denote the number of parts overlapping with $\N_i.$ Let $h_\star = \max_{i\in [n]}|\H_{\{i\}}|$ and assume $|\psi_i|\leq C$. Then, we have
          \begin{align*}
              0\leq \UB - \Var(\hat\tau)\leq \frac{C^2h_\star}{n^2}\sum_{i=1}^n (\nu_i-1).
          \end{align*}
      \end{proposition}
    inherits: []
    depends_on: ["Section 5.2 IPW estimator", "Theorem 11"]
    readings: []
  - label: "Proposition 16"
    kind: "result"
    source: 'own'
    statement: |
      Assuming deterministic $\hat\mu_{i,w}^{(-A)}$, the following result shows that the heterogeneity term comes from $\PE.$
      \begin{proposition}\label{proxy_error_prop}
          Let $\nu_i = |\{k\in[K]: \N_i\cap V_k\neq\emptyset\}|$ denote the number of parts overlapping with $\N_i$ and let $h_\star = \max_{i\in [n]}|\H_{\{i\}}|$. For deterministic imputations $\hat\mu_{i,w}^{(-A)}$, write $$\hat{\psi}_{i,k} = \frac{T_i}{p_i}\left(Y_i(\Z=\mathbf{1}_n) - \hat\mu_{i,1}^{(-V_k)}\right) - \frac{C_i}{q_i}\left(Y_i(\Z=\mathbf{0}_n) - \hat\mu_{i,0}^{(-V_k)}\right)$$ and assume $|\hat{\psi}_{i,k}|\leq C'.$ Choosing proxies $f^{(-A)}$ according to \eqref{eq:proxy_form}, we have
          \begin{align*}
              0\leq \PE - H_{\mathcal{P},\hat\mu}\leq \frac{(C')^2h_\star}{n^2}\sum_{i=1}^n (\nu_i-1)
          \end{align*}
          where
          $$H_{\mathcal{P},\hat\mu} = \frac{1}{n^2}\sum_{k=1}^K \left(\sum_{i\in D_k}\left(\tau_i - \hat\tau_{i,-k}\right)\right)^2$$
          and $\hat\tau_{i,-k} = \hat\mu_{i,1}^{(-V_k)} - \hat\mu_{i,0}^{(-V_k)}.$
      \end{proposition}
    inherits: []
    depends_on: ["Proposition 15", "Equation (proxy_form)", "Equation (CE_form)"]
    readings: []
  - label: "Lemma S1"
    kind: "result"
    source: 'own'
    statement: |
      \begin{lemma}\label{spectral_CRT}
          Let $\W$ follow the completely randomized design with $n_1$ treated units and $n_0$ control units so that $n_1+n_0=m$. Let $\mathcal{T},\mathcal{C}$ respectively denote the set of treated and control units. Assume the subset-sampling rule $\mu$ is permutation-invariant, meaning
          $$\Pr(S=A\mid \W=w) = \Pr(S=\sigma A\mid \W=\sigma w)$$
          for every permutation $\sigma$ of $[m].$ Then we have
          \begin{align*}
              \lambda = \frac{n_1+n_0}{n_1n_0}\cdot \E\left[\frac{|S\cap \T|\cdot |S\cap \C|}{|S|}\right]
          \end{align*}
          where $|S\cap \T|\cdot |S\cap \C|/|S| = 0$ if $S=\emptyset.$
      \end{lemma}
    inherits: []
    depends_on: ["Definition 4", "Definition 5"]
    readings: []
  - label: "Lemma S2"
    kind: "result"
    source: 'own'
    statement: |
      \begin{lemma}
          \label{spectral_stratified_k}
          Let $I_1,\dots, I_H$ partition $[m]$ and let $\W$ follow the stratified completely randomized design on $\{0,1\}^m$. Independently across strata, $\W_{I_h}$ follows the completely randomized design with $n_{1h}$ treated and $n_{0h}$ control units so that $n_{1h}+n_{0h} = |I_h|=n_h$. Let $\T_h, \C_h$ denote the treated and control units in $I_h.$ Fix integers $1\leq s_{1h}\leq n_{1h}$ and $1\leq s_{0h}\leq n_{0h}$. Next, let $\mathbf{R}\in\{0,1\}^H$ be a random vector independent of $\W$ and write $q_h = \Pr(R_h=1).$ Let $\mu$ be the subset-sampling rule that, for each stratum $I_h$ with $R_h=1$, selects a uniformly random set of $s_{1h}$ treated units and an independent uniformly random set of $s_{0h}$ control units. The subset selections across strata are independent given $(\W,\R).$ Then,
          \begin{align*}
              \lambda = \min_{h\in [H]}q_h\cdot \frac{1/n_{1h}+1/n_{0h}}{1/s_{1h}+1/s_{0h}}.
          \end{align*}
      \end{lemma}
    inherits: []
    depends_on: ["Definition 4", "Definition 5", "Proposition 7"]
    readings: []
  - label: "Proposition S3"
    kind: "result"
    source: 'own'
    statement: |
      \begin{proposition}\label{linear}
          Assume SUTVA and the completely randomized design with $n_1,n_0\geq 2.$ For real $a,b>0,$ consider
          \begin{align*}
              \widehat{V}(a,b) = a\cdot \frac{\hat S_\T^2}{n_1} + b\cdot \frac{\hat S_\C^2}{n_0}.
          \end{align*}
          Then, we have
          \begin{align*}
              \E[\widehat{V}(a,b)]\geq \Var(\hat\tau)
          \end{align*}
          for any table of potential outcomes if and only if $p_0/a + p_1/b\leq 1,$ where $p_0 = n_0/n$ and $p_1 = n_1/n.$ Moreover, such conservative $\widehat V(a,b)$ is admissible if and only if $p_0/a + p_1/b = 1$.
      \end{proposition}

      Admissibility is in the following sense. We say $\widehat{V}(a',b')$ dominates $\widehat{V}(a,b)$ if $\E[\widehat{V}(a',b')]\leq \E[\widehat{V}(a,b)]$ for all tables of potential outcomes, with strict inequality for at least one. A conservative $\widehat{V}(a,b)$ is admissible if no conservative $\widehat{V}(a',b')$ dominates it.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Proposition 9"]
    readings:
      - choice: 'The divisor of S_1^2, S_0^2, and S_10, which the proof calls population moments.'
        reading: 'n - 1.'
        evidence: 'The variance identity in the proof holds with divisor n - 1.'
  - label: "Remark after Proposition S3"
    kind: "result"
    source: 'own'
    statement: |
      Now consider $\widehat{V}=\widehat{V}(\alpha,\beta)$ from Proposition \ref{Neyman_connection}. A simple calculation gives

      \begin{align*}
          \frac{p_0}{\alpha} + \frac{p_1}{\beta} =  1-\frac{\s}{n} < 1
      \end{align*}
      where $\s$ is given in Proposition~\ref{spectral_CRT_k}. Thus, with the correction factor $(1-\s/n),$ we see that
      $$(1-\s/n)\widehat{V} = \widehat{V}((1-\s/n)\alpha, (1-\s/n)\beta)$$ is in fact admissible. In the proportional case $s_1:s_0 = n_1:n_0,$ we exactly have $(1-\s/n)\widehat{V} = \widehat{V}_{\text{Neyman}}.$
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Proposition S3", "Proposition 9", "Proposition 7"]
    readings: []
  - label: "Proposition S4"
    kind: "result"
    source: 'own'
    statement: |
      \begin{proposition}\label{Mhop}
          Let $G_0$ denote the underlying undirected graph for $M$-hop interference and let $r\geq 0$ denote an integer parameter. Let the subset-sampling rule draw $S=B_r(\ell)$ where $\ell$ is uniformly sampled from $[n],$ independent of $\W.$ Given $S=B_r(\ell)$ take the drop-and-recompute proxy $f^{(-S)}$ that re-averages $\psi_i$ over $i\notin B_{r+M}(\ell).$ Then, the resulting Neyman Jackknife variance estimator is
          \begin{align}
              \widehat{V} = \frac{1}{\min_{\ell\in [n]} |B_r(\ell)|}\sum_{i=1}^n\sum_{j=1}^n K_{ij}(\psi_i-\overline{\psi}_n)(\psi_j - \overline{\psi}_n), \quad K_{ij} = \sum_{\ell=1}^n \frac{\mathbbm{1}\{i,j\in B_{r+M}(\ell)\}}{(n - |B_{r+M}(\ell)|)^2} \label{NJ_network_weights}.
          \end{align}
      \end{proposition}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Definition 1", "Definition 2", "Lemma 6"]
    readings:
      - choice: 'The design and the neighborhood structure, not restated in the proposition.'
        reading: 'Independent Bernoulli treatments and N_i = B_M(i), as in Section 4.3.'
        evidence: 'The proposition extends Proposition 10 to general graphs and its proof applies Lemma 6.'
      - choice: 'Whether |B_{r+M}(l)| < n is assumed.'
        reading: 'It is.'
        evidence: 'The weights divide by n - |B_{r+M}(l)|.'
  - label: "Remark after Proposition S4"
    kind: "result"
    source: 'own'
    statement: |
      If the $B_{r+M}(\ell)$ have common size $b$ for all $\ell,$ then we have $K_{ij} = (n-b)^{-2}|B_{r+M}(i)\cap B_{r+M}(j)|.$ These weights are exactly proportional to the overlap weights given by \citet[Equation 4.2]{kojevnikov2021bootstrap}.
    inherits: []
    depends_on: ["Proposition S4"]
    readings: []
  - label: "Lemma S5"
    kind: "result"
    source: 'own'
    statement: |
      \begin{lemma}\label{robust}
          Let $\W\sim\pi$ be any random vector in $\mathcal{X}^m$ where $\mathcal{X}$ is finite. Let $f:\mathcal{X}^m\to\mathbb{R}$ be measurable such that $f(\W)$  has finite variance. Let $\lambda$ denote the spectral gap of Gibbs rerandomization with update set $S.$ Let $f^{(-S)}$ be any square-integrable function of $(S,\W).$ If
          $$\E\left[(f^{(-S)} - \E[f^{(-S)}\mid S,\W_{-S}])^2\right] = o(\lambda \Var(f(\W)))$$
          as $m\to\infty,$ then we have
          \begin{align*}
              \frac{1}{\lambda}\E\left[\left(f - f^{(-S)}\right)^2\right]\geq (1 - o(1))\Var(f(\W)).
          \end{align*}
      \end{lemma}
    inherits: []
    depends_on: ["Definition 5", "Theorem 5"]
    readings:
      - choice: 'What varies with m in the o(1) terms.'
        reading: 'A sequence of problems indexed by m, each with its own design, rule, f, and proxy.'
        evidence: 'The condition and the conclusion are stated as m tends to infinity and nothing is held fixed across m.'
  - label: "Lemma S6"
    kind: "result"
    source: 'own'
    statement: |
      \begin{lemma}\label{robust_identity}
      Let $f^{(-S)}=g(S,\W)$ and $\W'$ be obtained from $\W$ by Gibbs rerandomization with update set $S$. Then, we have
      \begin{align*}
           \E\left[(f^{(-S)} - \E[f^{(-S)}\mid S,\W_{-S}])^2\right] = \frac{1}{2}\E\left[(g(S,\W) - g(S,\W'))^2\right].
      \end{align*}
      \end{lemma}
    inherits: []
    depends_on: ["Definition 5"]
    readings: []
  - label: "Proposition S7"
    kind: "result"
    source: 'own'
    statement: |
      \subsection{Time Series with Decaying Dependence}\label{time_series} Here, we give an application of Lemma \ref{robust} for time series under the Bernoulli design. Say we have $T$ many units labeled $1,\dots, T$ and let each $t\in [T]$ independently receive treatment $W_t\in\{0,1\}$ with probability $\pi\in(0,1).$ Further assume
      \begin{align*}
          Y_t(\W)=Y_t(W_1,\dots, W_t)
      \end{align*}
      for each $t\in [T]$ and consider the IPW estimator
      \begin{align*}
          \hat\tau = \frac{1}{T}\sum_{t=1}^T\psi_t= \frac{1}{T}\sum_{t=1}^T \left(\frac{W_t}{\pi}-\frac{1-W_t}{1-\pi}\right)Y_t
      \end{align*}
      for the average direct effect.

      Let $\{V_1,\dots, V_K\}$ denote the partition of $[T]$ into consecutive blocks of length $T/K$ (we assume $T$ is a multiple of $K$). Let $S=V_\ell$ where $\ell\sim \text{Unif}\{1,2,\dots, K\},$ independent of $\W.$ This gives $\s =T/K$ by Lemma \ref{spectral_ber}. Next, for any $j<K,$ let $D_j\supseteq V_j$ denote the block that adds $r$ units to the right of $V_j$. We assume that $0\leq r\leq T/K.$ Then, for any $j\in [K],$ we define the proxy
      \begin{align*}
          f^{(-V_j)}=\frac{1}{T-|D_j|}\sum_{t\notin D_j}\psi_t
      \end{align*}
      where $D_K=V_K.$ Note that $f^{(-V_j)}$ is not necessarily measurable on $\W_{-V_j},$ since all units to the right of $V_j$ may depend on $\W_{V_j}.$ However, as shown below, we still obtain asymptotic conservativeness as long as potential outcomes weakly depend on treatments from the distant past and $r$ is large enough. We write $w_{t_1:t_2}=(w_t)_{t=t_1}^{t_2}.$
      \begin{proposition}\label{time}
          For each $d\geq 0,$ let $\Delta_{T,d}$ be a deterministic quantity satisfying
          \begin{align*}
              |Y_t(w)-Y_t(w')|\leq \Delta_{T,d}
          \end{align*}
          for any $w,w'\in\{0,1\}^T$ and $d\leq t\leq T$ such that $w_{t-d+1:t} = w'_{t-d+1:t}.$ Choose $S$ and $f^{(-S)}$ as described above and let
          \begin{align*}
              \widehat{V} = K\cdot \E\left[\left(f - f^{(-S)}\right)^2\mid \W\right] =  \sum_{j=1}^K \left(f - f^{(-V_j)}\right)^2.
          \end{align*}
          If $K\to\infty$, $\Var(\hat\tau) \asymp T^{-1},$ and
          \begin{align}
              \sum_{d\geq r+1}\Delta_{T,d}^2 = o\left(\frac{1}{K}\right),\label{eq:asymptotics}
          \end{align}
          then we have
          \begin{align*}
              \E[\widehat{V}]\geq (1 - o(1))\Var(\hat\tau).
          \end{align*}
      \end{proposition}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Lemma S5", "Lemma S6", "Lemma 6"]
    readings: []
symbols:
  - name: 's_eff'
    meaning: 'm times the spectral gap lambda of Gibbs rerandomization (Definition 6); in Theorem 11 it is defined as m min_j Pr(j in S). The macro \s prints it.'
  - name: 'lambda'
    meaning: 'The spectral gap, s_eff/m.'
  - name: 'm and n'
    meaning: 'm intervention (randomization) units and n outcome units; Sections 5.1 to 5.3 use m = n for W.'
  - name: 'S'
    meaning: 'The random update or deletion set; in Lemma 2 the calligraphic S is instead a finite state space.'
  - name: 'K'
    meaning: 'The number of parts of the partition; in Lemma 12 it is unrelated to the weight matrix K of Proposition S4.'
  - name: 'N_i'
    meaning: 'The exposure set of outcome unit i, a set of randomization units; its largest size is N_star.'
  - name: 'h_star'
    meaning: 'The largest number of outcome units whose exposure set contains a given randomization unit.'
  - name: 'UB_oracle and Err_proxy'
    meaning: 'Sums over the K parts of expected squared errors (Section 5.3), not variances.'
  - name: 'pi'
    meaning: 'The design (Assumption 1); the unit treatment probability pi_j in the Bernoulli results; a common scalar probability in Proposition S7.'
```

## Setting as formalized

- **Designs.** Causalean's `FiniteDesign Ω`: a probability vector on a finite type. Assignments
  are `∀ i : ι, α i` over finite alphabets; `prodDesign D` is the product (independent-entries)
  design. The completely randomized design is Causalean's `crd K hK` on `Fin n → Bool`.
- **Subset-sampling rules.** `SubsetRule D`: `μ(w, A) ≥ 0` with `∑_A μ(w, A) = 1` on the support.
  `jointDesign R` is the law of `(S, W)`; `maskOut (A, w) = (A, w_{−A})`.
- **Proxies.** `Computable g`: `g A` depends only on `w_{−A}`.
- **Estimator.** `njSum R f g w = ∑_A μ(w, A)(f(w) − g(A, w))²`;
  `njVar R s f g w = (m/s) njSum` (Definition 1).
- **Spectral gap.** `gibbsKernel R` (Definition 5): draw `S ~ μ(W, ·)`, redraw `W` from its law
  given `(S, W_{−S})` under the joint. `poincareGap D P` is the variational gap, the supremum of
  `λ` with `λ Var f ≤ ½ E(f(W) − f(W'))²` for all `f`. `sEff R = m · poincareGap` (Definition 6).
- **Networks (§5).** `Local.lean`: exposure sets `N : U → Finset ι`, `DependsOn (N i) (ψ i)`,
  parts `part pt k = V_k`, halos `halo N A = {i : Nᵢ ∩ A ≠ ∅}`, and `νᵢ`, `h_⋆`, `N_⋆`, `ν_⋆`,
  `d_⋆` as in the paper. The IPW structures (`IPWM` in `IPWGeneral.lean`; `IPW` in `Covariates.lean`
  for finite designs) have `Tᵢ, Cᵢ ∈ {0, 1}`,
  `TᵢCᵢ = 0`, local dependence and positive propensities.
- **Independent entries (§5).** `Measure.pi μ` for probability measures `μᵢ` on arbitrary measurable
  spaces. `intOutM μ A f` integrates out `W_A`; `condExp_ae_eq_intOutM` shows it is Mathlib's
  conditional expectation given `W_{−A}`. Theorem 11 states `E V̂` in `[0, ∞]`. The finite versions
  (`prodDesign D`, `IPW`) are kept for Prop S7 and the counterexamples.
- **Asymptotics.** Sequences of problems, each with its own index sets, design, and estimator
  (`robust_asymptotic`, `wald_coverage`). `nwFactor_tendsto_one` is about real sequences.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Def 4 | spectral gap `1 − θ₂` | Agrees with the variational gap given an orthonormal eigenbasis | `poincareGap_eq_of_eigen`, `dirichlet_eigen` |
| Thm 1 | `E V̂ ≥ Var f` (binary `W`) | As stated, with `s_eff > 0` | `var_le_E_njVar_bool`; degenerate case `nj_seff_zero_counterexample` |
| Lemma 2 | Poincaré inequality from the spectrum | As stated (finite reversible kernels) | `poincare_of_eigen` |
| Lemma 3 | `(S, W, W') =d (S, W', W)` | As stated | `gibbs_exchangeable`, `gibbsKernel_reversible` |
| Lemma 4 | `λ Var f ≤ E(f − E[f | S, W_{−S}])²` | As stated | `var_le_fibre_residual`, `dirichlet_gibbsKernel` |
| eq. (decomp) | `E V̂ = (m/s_eff)(oracle + proxy error)` | As stated | `E_njVar_decomp`, `nj_decomp` |
| Thm 5 | `E V̂ ≥ Var f`, finite `𝒳` | As stated, with `s_eff > 0` | `nj_conservative`, `nj_conservative_of_poincare` |
| Lemma 6 | `s_eff = m min_j Pr(j ∈ S)` under independent Bernoulli `W` | As stated, and for any product design with nondegenerate coordinates | `sEff_indepRule`, `poincareGap_gibbs_prod`, `isPoincareConst_gibbs_prod` |
| Prop 7 | CRD: `s_eff = m(1/n₁+1/n₀)/(1/s₁+1/s₀)`; eqs. (crd_est), (CRD_est_MC) | Partial: formulas as stated given `s_eff`; gap upper bound only | `njVar_crdRule`, `mc_factor_crd`, `sEffCRD_of_prop`, `poincareGap_crdRule_le`; equality checked numerically |
| Prop 8 | stratified CRD: `s_eff = m/c`; eqs. (stratified_est), (stratified_est_MC) | Partial: coefficient algebra as stated; gap not formalized | `strat_coef`; gap checked numerically |
| Prop 9 | `V̂ = α Ŝ²_T/n₁ + β Ŝ²_C/n₀`; proportional case `n/(n−s₁−s₀) V̂_Neyman` | As stated (`V̂` of eq. (crd_est), which `njVar_crdRule` identifies) | `neyman_connection`, `neyman_connection_prop`, `proxySUTVA_computable` |
| Prop 10 | `V̂ = (L/s)(n/(n−L))² V̂_NW`, `L = s + 2M ≤ n/2` | As stated, with `V̂_NW = n⁻² x'Bx`, `B_jk = max(0, 1 − d(j,k)/L)` (the weights the proof uses); holds under `2L ≤ n + 1`, `L < n`; fails without a bandwidth condition | `nw_relation`, `nw_relation_of_two_mul_le`, `nw_relation_counterexample`, `nw_start`, `halo_blk`, `sEff_blk`, `nwFactor_tendsto_one` |
| Thm 11 | `E V̂ ≥ Var f`, independent entries on a general measurable space | As stated, with `s_eff > 0` | `nj_conservative_meas_min`, `nj_conservative_meas` |
| eq. (two_stage_NJ) | NJ with a uniformly random part, `s_eff = m/K` | As stated | `njSum_qParts_gen`, `nj_conservative_parts_meas`, `sEffIndep_qParts` |
| Lemma 12 (bias) | `0 ≤ E V̂ − Var − H_P ≤ (C²h_⋆/n²)(∑(νᵢ−1) + ∑|D_k|²/(n−|D_k|))` | As stated for IPW (`Nᵢ ≠ ∅` by `IPWM.N_nonempty`); for general `ψᵢ` needs `Nᵢ ≠ ∅` or `(νᵢ−1)⁺` | `bias_var_delete_bias_paper_meas`, `bias_var_delete_bias_meas`, `bias_bound_counterexample`, `heteroM_eq` |
| Lemma 12 (variance) | `Var V̂ ≤ 8C²h_⋆ N_⋆ν_⋆d_⋆/(n−d_⋆)² E V̂` | As stated, with the implicit `|D_k| < n` | `bias_var_delete_var_meas` |
| Cor 13 | bounded degree: bias `O(|∂_P|/n² + 1/(nK))`, `Var V̂ = O(E V̂/(nK))` | As stated, explicit constants | `bounded_deg_bv_meas`, `NStar_hStar_le_ball2` |
| Prop 14 | coverage of the Wald interval | As stated | `IPWM.wald_coverage`, `wald_coverage` |
| eq. (CE_form) | `E[f | W_{−A}]` for IPW | As stated | `IPWM.CE_form`, `IPWM.integral_psi` |
| Prop 15 | `0 ≤ UB − Var ≤ (C²h_⋆/n²)∑(νᵢ−1)` | As stated for IPW; for general bounded local `ψᵢ` needs `Nᵢ ≠ ∅` | `IPWM.oracle_bias_prop`, `oracle_bias_meas`, `oracle_bias_trunc_meas`, `oracle_bias_literal_false` |
| Prop 16 | `0 ≤ PE − H_{P,μ̂} ≤ ((C')²h_⋆/n²)∑(νᵢ−1)` | As stated (deterministic imputations) | `IPWM.proxy_error_prop`, `IPWM.dropProxy_eq_proxyForm_one` |
| Lemma S1 | gap of permutation-invariant rules on the CRD | Not formalized | |
| Lemma S2 | gap of stratified rules | Not formalized | |
| Prop S3 | conservative iff `p₀/a + p₁/b ≤ 1`; admissible iff `= 1` | As stated | `linear_conservative_iff`, `linear_admissible_iff` |
| Remark after S3 | `p₀/α + p₁/β = 1 − s_eff/n`; `(1 − s_eff/n)V̂` admissible | As stated (closed-form `s_eff`, as in the paper) | `remark_factor`, `sEffCRD_lt`, `corrected_nj_admissible`, `neyman_prop_corrected` |
| Prop S4 | M-hop: halo `B_{r+M}(ℓ)`, `s_eff = min |B_r|`, `V̂ = x'Kx / min |B_r|` | As stated, with the implicit `|B_{r+M}(ℓ)| < n` | `mhop_njVar`, `halo_ball`, `sEff_ball`, `mhop_kernel_const` |
| Lemma S5 | robustness to approximately computable proxies | As stated, for a sequence of problems; also a finite form for any Poincaré constant | `robust_asymptotic`, `robust_finite`, `robust_finite_sq` |
| Lemma S6 | `E(G − E[G | S, W_{−S}])² = ½ E(G(S,W) − G(S,W'))²` | As stated | `robust_identity` |
| Prop S7 | time series with decaying dependence | Partial: finite core for any product design and partition, with per-unit sensitivities | `robust_parts`, `gibbsE_le_of_local` |

## Findings

Each finding says what it rests on.

1. **Remark: Theorems 1, 5 and 11 presuppose `s_eff > 0`.** Definition 1 gives the range
   `s_eff ∈ [0, m]`, and `s_eff = 0` occurs, for example for a rule that never samples some
   coordinate; there `(m/s_eff) ∑ …` divides by zero. With one fair coin, `S = ∅`, and the computable
   proxy `g(∅, W) = f(W)`, every summand is `0`, so under Lean's `m/0 = 0`, `V̂ = 0` while
   `Var f = 1/4` (Lean: `nj_seff_zero_counterexample`; exact: `test_seff_zero_counterexample`). The
   proof of Theorem 11 sets this case aside as trivial. It is a degenerate zero-denominator case,
   not an error. Lean states all three theorems with `0 < s_eff`.
2. **Remark: the bias bounds of Lemma 12 and Prop 15 need `Nᵢ ≠ ∅` for general `ψᵢ`.** Both are
   stated for the IPW estimator, where they hold; their proofs use only boundedness and locality,
   and so suggest a general statement. A unit with `Nᵢ = ∅` has `νᵢ = 0` and contributes `−1` to
   `∑ᵢ (νᵢ − 1)`. Lemma 12: with three units, two fair coins, `ψ₂ = 0` and `N₂ = ∅`, the gap is
   `1/18` and the printed bound `0` (Lean: `bias_bound_counterexample`). Prop 15: the printed bound
   is `−1/4 < 0 ≤ UB − Var` (Lean: `oracle_bias_literal_false`; exact:
   `test_prop15_empty_exposure_counterexample`). Under IPW with `pᵢ, qᵢ > 0` and `TᵢCᵢ = 0`, an
   empty `N_{i,1}` makes `Tᵢ ≡ 1`, hence `Cᵢ ≡ 0`, which contradicts `qᵢ > 0` (Lean:
   `IPWM.N_nonempty`).
3. **Remark: `|D_k| < n` is implicit.** The drop-and-recompute proxies of §4.3, §5 and Prop S4
   divide by `n − |D_k|`. Lemma 12's variance bound and Prop S4 carry `|D_k| < n` as a hypothesis in
   Lean. Lemma 12's bias bound does not: at `|D_k| = n` it holds with Lean's `1/0 = 0` in both the
   proxy and the bound.
4. **Remark: conservativeness of the CRD Neyman Jackknife rests on Prop 7's lower bound.** Lean
   proves only `sEff ≤ sEffCRD` (`poincareGap_crdRule_le`). If the true gap were smaller, `sEffCRD`
   would overstate it and Theorem 5 would not apply. The equality holds by hand (the paper's proof
   was re-derived), exactly on every level of the Johnson scheme for every CRD with `n ≤ 8`
   (`test_prop7_gap_every_level`), and numerically (`test_prop7_crd_gap`). Prop 9 and the remark
   after Prop S3 are statements about the estimator of eq. (crd_est) and the closed form.
   `njVar_crdRule` identifies that estimator with `njVar` at `sEffCRD`, so both hold as stated.
5. **Remark: Prop 10 needs a bandwidth condition.** The paper assumes `s + 2M ≤ n/2`. The count
   `#{i : j, k ∈ Dᵢ} = max(0, L − d(j, k))` holds whenever `2L ≤ n + 1` and `L < n` (Lean:
   `count_pad`, `nw_relation_of_two_mul_le`). At `n = 4`, `s = M = 1` the two sides are `2` and `4`
   (Lean: `nw_relation_counterexample`). For every larger `L < n` the identity fails: the count
   exceeds the Bartlett weight by `max(0, L − n + d)`, which is not constant in `d` (by hand; exact
   for `n ≤ 9`, `test_prop10_exact_bandwidth_range`). The paper does not define "circular Bartlett
   weights"; Lean uses `max(0, 1 − d/L)`, the weights its proof produces.
6. **Remark: Lemma 6 holds for any product design.** The proof (subset Efron–Stein,
   `efronStein_subset`) never uses the binary alphabet, and a function of one coordinate attains the
   bound, so `s_eff = m min_j Pr(j ∈ S)` whenever every coordinate is nondegenerate (Lean:
   `sEff_indepRule`).
7. **Remark: Lemma S1's step from `χ_d` to `χ_1` holds.** On the event `E'` used there,
   `χ_1 ∈ {0, 1}` and `χ_d ≤ χ_1` pointwise (by hand).

Checked by hand, with no tag:

- The appendix's spatial formula for `f^{(−S)}` has a stray index `i` on the imputations.
- Section 6.1 refers the switchback design to the approximate-measurability appendix. Prop S7
  covers the IPW estimator with Bernoulli time units, not the block-design Hájek estimator, and
  Lemma S5's condition is not verified for that estimator.
- `V̂/Var τ̂ → 1` fails in general, though the paper does not claim it. With `n = K²` units in `K`
  consecutive parts and effects `+1` on the first half and `−1` on the second,
  `H_P/Var τ̂ = K n²/(n − K)²` (exact: `test_prop14_ratio_to_variance_diverges`).

## Severities

| Result | Severity | Reason |
|---|---|---|
| Thms 1, 5, 11 | remark | `s_eff > 0` presupposed by the estimator (finding 1) |
| Lemma 12, Prop 15 | remark | `Nᵢ ≠ ∅` needed only when read for general `ψᵢ`; automatic under IPW (finding 2) |
| Lemma 12, Prop S4 | remark | `\|D_k\| < n` implicit (finding 3) |
| Prop 7 | remark | the gap is proved only from above (finding 4) |
| Prop 10 | remark | exact bandwidth range; Bartlett convention undefined in the paper (finding 5) |
| Lemma 6 | remark | holds for any product design (finding 6) |
| Lemma S1 | remark | step checked by hand (finding 7) |
| all others | none | |

## Assumption ledger

Hypotheses in Lean that the paper does not state.

| Result | Hypothesis | Why |
|---|---|---|
| Thms 1, 5, 11 | `0 < s_eff` | nonzero denominator (finding 1) |
| Def 4, Lemma 2 | an orthonormal eigenbasis of the kernel | exists for every finite reversible kernel, by the spectral theorem |
| Lemma 6, Prop S4 (`s_eff`) | nondegenerate coordinates | the paper's Bernoulli designs have `π_j ∈ (0, 1)`; a constant coordinate would not constrain the gap |
| Thm 11, eq. (two_stage_NJ) | `f` square-integrable, `f` and proxies measurable | needed for `Var f` and `E V̂`; `E V̂` may be infinite |
| Lemma 12 (bias), Prop 15, for general `ψᵢ` | `Nᵢ ≠ ∅` (or use `(νᵢ − 1)⁺`) | finding 2; automatic under IPW |
| Lemma 12 (variance), Prop S4, Prop S7 | `\|D_k\| < n` | nonzero denominator (finding 3) |
| Lemma 12, Cor 13, Props 14, 15, for general `ψᵢ` | `ψᵢ` measurable | automatic under IPW with measurable `Tᵢ`, `Cᵢ` |
| Section 5.2 IPW and its results | `pᵢ, qᵢ > 0`, `Tᵢ`, `Cᵢ` measurable | the estimator divides by `pᵢ`, `qᵢ` |
| Prop 14 | the constants do not depend on `n` | the meaning of the order symbols |
| Lemma S5 | `λ > 0` along the sequence | nonzero denominator |
| Prop 16 | deterministic imputations | as in the paper, which says that random ones are not covered |

## Not formalized

- **Lower bounds on the gap in Prop 7, Prop 8, Lemma S1 and Lemma S2.** The paper takes the spectrum
  of Gibbs rerandomization under the CRD from the Johnson scheme (Filmus 2016, Lemma 18). A test
  function only bounds the gap from above; the lower bound is a Poincaré inequality for every `f`
  and needs every level. PaperLib has the Johnson scheme's spectral decomposition ("Upstream
  search"), so this looks feasible; it was not attempted. For Prop 8, Lean has only the coefficient
  algebra. The Python mirror checks the gaps (`test_prop7_gap_every_level`, exact;
  `test_prop7_crd_gap` and `test_prop8_stratified_gap`, numerical).
- **Proposition S7's time-series model.** `robust_parts` is its finite core: for any product design
  over finite alphabets and any partition, `√E V̂ ≥ √Var τ̂ − √(½ ∑_k b_k)`, with `b_k` built from
  per-unit sensitivities. The decay assumption on `Δ_{T,d}`, its summation, and the limit are not
  formalized.
- **Examples 1–3 (RGCR, CGD, requester designs).** Each asserts exposure sets for a design. The sets
  are correct by hand, and for Examples 2 and 3 on every graph with 3 or 4 vertices (5 for Example
  3), by exhaustive enumeration (`test_example2_cgd_exposure_sets`,
  `test_example3_requester_exposure_sets`).

Not checked at all: the experiments, tables and code, and the cited sources against their originals.

## Upstream search

Logs in `~/data/experiment-lib/logs/upstream-search/`: `2026-12-23-jk-rederive-poincare.txt`,
`2026-12-23-jk-rederive-es-clt.txt`, `2026-12-23-jk-prop14.txt`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Gap lower bound (Props 7, 8, Lemmas S1, S2) | partial | PaperLib `Combinatorics/AssociationScheme/JohnsonScheme.lean` (`firstEigenmatrix_johnsonScheme`) and `Combinatorics/SetFamily/JohnsonSpace.lean` (`exists_decomp_space`) give the spectral decomposition of the Johnson scheme; they lack the eigenvalues of the Gibbs kernel, a combination of its operators, and the product over strata |
| Efron–Stein over random subsets, arbitrary product measures (Theorem 11) | partial | TauCeti `Probability/Concentration/EfronStein.lean` (`variance_pi_le_sum_integral_variance`) covers single coordinates only; `Core/Probability/Hoeffding.lean` covers finite alphabets only. Proved here in `Projections.lean` and `General.lean` |
| Dependency-graph CLT (Prop 14) | present | `ExperimentLib/Probability/CentralLimitTheorem/DependencyGraph.lean` (`wassersteinEDist_one_div_le`, `tendsto_of_tendsto_wassersteinEDist_one`), used here |
| Independence of blocks of coordinates (Prop 14) | present | PaperLib `Probability/Independence/DependencyGraph.lean` (`isStrongDependencyGraph_blockFactor`), used here |
| Conservative Wald coverage (Prop 14) | partial | Causalean `DesignBased/WaldCoverage.lean` and `Papers/AronowSamii/WaldInterval.lean` are for finite designs, and the second is another paper's folder. Proved here for arbitrary probability spaces (`liminf_coverage`) |
| Normal quantile and CDF (Prop 14) | present | TauCeti `Probability/Quantile.lean`, `Probability/Distributions/Gaussian/Cdf.lean`, used here |

`Projections.lean` and `liminf_coverage` are general results, and could move to subject folders if a
second paper needs them. The finite versions of Theorem 11, Lemma 12, Cor 13 and Props 15 and 16
overlap with the general ones; Prop S7 and the counterexamples still use the finite layer.

## Python mirror

`uv run -q --with pytest --with pytest-xdist --with scipy --with numpy --with mpmath pytest
tests/test_exact_neyman_jackknife.py -q -n 2` (52 tests). Exact: Prop 7's gap level by level, Prop 8
(coefficients), Props 9 and 10 (with the exact bandwidth range), S3 (bias formula, boundary, the
remark), S4 and its remark, Lemma 12 (bias and the two forms of `H_P`), Prop 15, IPW unbiasedness,
Examples 2 and 3, the counterexamples, and the `V̂/Var τ̂` example. Numerical eigenvalues: Lemma 6,
Prop 7, Prop 8, Theorem 5 on random rules, and Lemma S5 on a non-computable `G`.

## Review

On 2026-12-23 one agent re-derived the results from the LaTeX and another graded the Lean statements
against the paper (`~/data/experiment-lib/logs/jrn-714/batch-4/`,
`park-wager-neyman-jackknife-rederivation.md` and `-grades-report.md`). A third agent applied the
findings, and then proved the general versions of §5, Prop 14 and the sequence form of Lemma S5.
The grades and sketches of those new statements were written by the agent that proved them. They are
marked below. A separate reader (2026-12-23) checked the grades and agreed with each; the sketches
have not had a second reader.

## Statement grades

Entries for these aliases were written by the agent that proved the statements: `eq_decomp`, `thm_11`, `thm_11_lam`, `eq_two_stage_NJ`, `eq_two_stage_NJ_conservative`, `lemma_12_bias`, `lemma_12_bias_corrected`, `lemma_12_heteroP`, `lemma_12_var`, `cor_13`, `prop_14`, `prop_14_general`, `ipw_psi`, `ipw_unbiased`, `ipw_N_nonempty`, `eq_CE_form`, `prop_15`, `prop_15_general`, `prop_15_corrected`, `prop_16`, `eq_proxy_form_drop`, `remark_prop_S3_neyman`, `lemma_S5_asymptotic`. All others are the independent grader's.

```yaml
- alias: "def_4"
  label: "Definition 4"
  grade: "regularity"
  back_translation: |
    Let π be a design on a finite set Ω and P: Ω×Ω → R with π(w)P(w,w') = π(w')P(w',w),
    Σ_w' P(w,w') = 1 whenever π(w) > 0, and π(w)P(w,w') ≥ 0. Let (φ_k, θ_k), k in a finite K,
    satisfy: P φ_k = θ_k φ_k on the support; every f: Ω → R equals Σ_k E[f φ_k] φ_k on the
    support; E[φ_k φ_l] = 1{k=l}; and φ_{k0} ≡ 1. Let k1 ≠ k0 with θ_k ≤ θ_{k1} for all k ≠ k0.
    Then λ* (the supremum of λ with λ Var f ≤ ½ Σ π(w)P(w,w')(f(w)−f(w'))² for all f) equals
    1 − θ_{k1}.
- alias: "definition6"
  label: "Definition 6"
  grade: "matched"
  back_translation: |
    Definition, not a theorem: for a subset rule μ under π, s_eff := m · λ*, where λ* is the
    supremum of the Poincaré constants of the Gibbs rerandomization kernel.
    Notation: A subset rule gives, for each w in the support, a law mu(w,.) on subsets of
    coordinates. A Poincaré constant lambda satisfies lambda Var f <= (1/2) E(f(W)-f(W'))^2 for
    all f, W' the Gibbs redraw (draw S, then redraw W given (S, W_{-S})); lambda* is the supremum
    of these, and the spectral s_eff is m lambda*.
- alias: "thm_1"
  label: "Theorem 1"
  grade: "regularity"
  back_translation: |
    Binary coordinates. For any design π on {0,1}^ι and subset rule μ with s_eff = mλ* > 0, any
    f: {0,1}^ι → R and any computable proxy g:
    Var_π f ≤ E_π[(m/s_eff) Σ_A μ(W,A)(f(W) − g(A,W))²].
    Notation: A design is a probability mass function on a finite set; assignments W lie in a
    product of finite alphabets over a finite coordinate set of size m, and a product design has
    independent coordinates. A subset rule gives, for each w in the support, a law mu(w,.) on
    subsets of coordinates. A proxy g(A,w) is computable if it does not depend on the coordinates
    of w in A. A Poincaré constant lambda satisfies lambda Var f <= (1/2) E(f(W)-f(W'))^2 for all
    f, W' the Gibbs redraw (draw S, then redraw W given (S, W_{-S})); lambda* is the supremum of
    these, and the spectral s_eff is m lambda*.
- alias: "thm_1_counterexample"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    Take one coordinate, a fair coin, and the rule S = ∅ always. Let f(w) = 1{w=1}, and
    g(∅,w) = f(w), g(A,w) = 0 for A ≠ ∅. Then: s_eff = 0; g is computable; njSum(w) = 0 for
    every w; E[(m/s_eff) njSum] = 0; and Var f = 1/4.
    Notation: A proxy g(A,w) is computable if it does not depend on the coordinates of w in A.
    njSum(w) = sum_A mu(w,A) (f(w) - g(A,w))^2. A Poincaré constant lambda satisfies lambda Var f
    <= (1/2) E(f(W)-f(W'))^2 for all f, W' the Gibbs redraw (draw S, then redraw W given (S,
    W_{-S})); lambda* is the supremum of these, and the spectral s_eff is m lambda*.
- alias: "lemma_2"
  label: "Lemma 2"
  grade: "regularity"
  back_translation: |
    Let P be reversible for π with rows summing to 1 on the support. Let (φ_k, θ_k), k finite,
    satisfy P φ_k = θ_k φ_k on the support, f = Σ_k E[f φ_k] φ_k on the support for every f, and
    φ_{k0} ≡ 1. Let λ be real with θ_k ≤ 1 − λ for all k ≠ k0. Then λ Var f ≤
    ½ Σ π(w)P(w,w')(f(w)−f(w'))² for every f.
- alias: "lemma_3"
  label: "Lemma 3"
  grade: "matched"
  back_translation: |
    For every design π, subset rule μ and every function F(A,w,w'), with (S,W) from the joint
    law and W' an independent redraw from the law of W given (S, W_{−S}):
    E F(S,W,W') = E F(S,W',W).
    Notation: A design is a probability mass function on a finite set; assignments W lie in a
    product of finite alphabets over a finite coordinate set of size m, and a product design has
    independent coordinates. A subset rule gives, for each w in the support, a law mu(w,.) on
    subsets of coordinates.
- alias: "lemma_4"
  label: "Lemma 4"
  grade: "matched"
  back_translation: |
    For every π, μ, every Poincaré constant λ of the Gibbs kernel (any real) and every f:
    λ Var_π f ≤ E[(f(W) − E[f(W) | S, W_{−S}])²], the expectation over the joint law of (S,W).
    Notation: A Poincaré constant lambda satisfies lambda Var f <= (1/2) E(f(W)-f(W'))^2 for all
    f, W' the Gibbs redraw (draw S, then redraw W given (S, W_{-S})); lambda* is the supremum of
    these, and the spectral s_eff is m lambda*.
- alias: "lemma_4_dirichlet"
  label: "Lemma 4"
  grade: "side result"
  back_translation: |
    For every π, μ, f: ½ Σ_{w,w'} π(w) P_Gibbs(w,w') (f(w)−f(w'))² =
    E[(f(W) − E[f(W) | S, W_{−S}])²].
- alias: "eq_decomp"
  label: "Equation (decomp)"
  grade: "matched"
  back_translation: |
    For every design π on a finite product space, subset rule μ, f, computable g, and real s, with
    c(S,W) = E[f(W) | S, W off S] and V̂ = (m/s) Σ_A μ(W,A)(f(W) − g(A,W))²: E V̂ = (m/s) E(f(W) −
    c)² + (m/s) E(g(S,W) − c)². At s = s_eff = mλ the factor is 1/λ.
- alias: "thm_5"
  label: "Theorem 5"
  grade: "regularity"
  back_translation: |
    Finite alphabets, any design π (dependence allowed), any subset rule μ with s_eff = mλ* > 0,
    any f and computable g: Var f ≤ E[(m/s_eff) Σ_A μ(W,A)(f(W)−g(A,W))²].
    Notation: A design is a probability mass function on a finite set; assignments W lie in a
    product of finite alphabets over a finite coordinate set of size m, and a product design has
    independent coordinates. A subset rule gives, for each w in the support, a law mu(w,.) on
    subsets of coordinates. A proxy g(A,w) is computable if it does not depend on the coordinates
    of w in A. A Poincaré constant lambda satisfies lambda Var f <= (1/2) E(f(W)-f(W'))^2 for all
    f, W' the Gibbs redraw (draw S, then redraw W given (S, W_{-S})); lambda* is the supremum of
    these, and the spectral s_eff is m lambda*.
- alias: "thm_5_counterexample"
  label: "Theorem 5"
  grade: "side result"
  back_translation: |
    Same statement as thm_1_counterexample (one fair coin, S = ∅, exact proxy): s_eff = 0,
    g computable, njSum ≡ 0, E V̂ = 0, Var f = 1/4.
    Notation: A proxy g(A,w) is computable if it does not depend on the coordinates of w in A.
    njSum(w) = sum_A mu(w,A) (f(w) - g(A,w))^2. A Poincaré constant lambda satisfies lambda Var f
    <= (1/2) E(f(W)-f(W'))^2 for all f, W' the Gibbs redraw (draw S, then redraw W given (S,
    W_{-S})); lambda* is the supremum of these, and the spectral s_eff is m lambda*.
- alias: "lemma_6"
  label: "Lemma 6"
  grade: "matched"
  back_translation: |
    m ≥ 1. Product design; each coordinate has some φ_j with Var_{D_j} φ_j > 0; S independent of
    W with law q (q ≥ 0, Σq = 1). Then the spectral s_eff = m · min_j Σ_{A∋j} q_A.
    Notation: A design is a probability mass function on a finite set; assignments W lie in a
    product of finite alphabets over a finite coordinate set of size m, and a product design has
    independent coordinates. A Poincaré constant lambda satisfies lambda Var f <= (1/2)
    E(f(W)-f(W'))^2 for all f, W' the Gibbs redraw (draw S, then redraw W given (S, W_{-S}));
    lambda* is the supremum of these, and the spectral s_eff is m lambda*.
- alias: "lemma_6_gap"
  label: "Lemma 6"
  grade: "matched"
  back_translation: |
    Under the same hypotheses as lemma_6, the best Poincaré constant of Gibbs rerandomization is
    λ* = min_j Pr(j ∈ S).
    Notation: A Poincaré constant lambda satisfies lambda Var f <= (1/2) E(f(W)-f(W'))^2 for all
    f, W' the Gibbs redraw (draw S, then redraw W given (S, W_{-S})); lambda* is the supremum of
    these, and the spectral s_eff is m lambda*.
- alias: "prop_7"
  label: "Proposition 7"
  grade: "weaker"
  back_translation: |
    CRD with 1 ≤ s1 ≤ n1, 1 ≤ s0 ≤ n0; μ(w,A) = 1/(C(n1,s1) C(n0,s0)) if A has exactly s1 units
    in T(w) and s0 in C(w), else 0. Set s := n·(1/n1 + 1/n0)/(1/s1 + 1/s0). Then for any f, any g
    (computability not required) and every w:
    (n/s) Σ_A μ(w,A)(f(w)−g(A,w))² =
    ((s1+s0)/n) · [C(n1−1,s1−1) C(n0−1,s0−1)]⁻¹ ·
    Σ_{A⊆T(w),|A|=s1} Σ_{B⊆C(w),|B|=s0} (f(w) − g(A∪B,w))².
    Notation: CRD: uniform assignments of n units with exactly n1 treated, n0 = n - n1.
- alias: "prop_7_mc"
  label: "Proposition 7"
  grade: "weaker"
  back_translation: |
    For real m ≠ 0 and any reals n1, n0, s1, s0:
    m / [m (1/n1+1/n0)/(1/s1+1/s0)] = (1/s1+1/s0)/(1/n1+1/n0).
- alias: "prop_7_prop"
  label: "Proposition 7"
  grade: "weaker"
  back_translation: |
    Reals with m = n1+n0, n1, n0, s1, s0 > 0 and s1 n0 = s0 n1. Then
    m (1/n1+1/n0)/(1/s1+1/s0) = s1 + s0.
- alias: "prop_7_gap_le"
  label: "Proposition 7"
  grade: "weaker"
  back_translation: |
    CRD with the rule of prop_7, 1 ≤ s1 ≤ n1, 1 ≤ s0 ≤ n0. Then
    λ* ≤ (1/n1 + 1/n0)/(1/s1 + 1/s0).
    Notation: A Poincaré constant lambda satisfies lambda Var f <= (1/2) E(f(W)-f(W'))^2 for all
    f, W' the Gibbs redraw (draw S, then redraw W given (S, W_{-S})); lambda* is the supremum of
    these, and the spectral s_eff is m lambda*. CRD: uniform assignments of n units with exactly
    n1 treated, n0 = n - n1.
- alias: "prop_8"
  label: "Proposition 8"
  grade: "weaker"
  back_translation: |
    Finite set of strata H; naturals n1h, n0h, s1h, s0h with 1 ≤ s1h ≤ n1h, 1 ≤ s0h ≤ n0h; any
    real m > 0; a fixed stratum h. Define c_h = (1/n1h+1/n0h)/(1/s1h+1/s0h), c = Σ_h 1/c_h,
    q_h = (1/c_h)/c, s = m/c. Then
    (m/s) q_h / (C(n1h,s1h) C(n0h,s0h)) =
    ((s1h+s0h)/(n1h+n0h)) / (C(n1h−1,s1h−1) C(n0h−1,s0h−1)), and m/s = c.
- alias: "prop_9"
  label: "Proposition 9"
  grade: "matched"
  back_translation: |
    CRD on n units, 1 ≤ s1 < n1, 1 ≤ s0 < n0, tables a (treated), b (control), Y_i = a_i if
    treated else b_i, and any w in the support. Let V̂ be the jackknife of the prop_7 rule with
    s = closed-form s_eff, f = difference in means, and proxy
    g(S,w) = (n1−s1)⁻¹ Σ_{T∖S} Y_i − (n0−s0)⁻¹ Σ_{C∖S} Y_i. Then
    V̂ = α Ŝ²_T/n1 + β Ŝ²_C/n0, with α = ((s1+s0)/s0)(n0/n)(n1/(n1−s1)),
    β = ((s1+s0)/s1)(n1/n)(n0/(n0−s0)), and Ŝ² the within-arm sample variances (divisor
    arm size − 1). The left side equals the explicit display of eq. (crd_est) for every f and g
    (alias prop_7), so it assumes nothing about the spectral gap.
    Notation: A Poincaré constant lambda satisfies lambda Var f <= (1/2) E(f(W)-f(W'))^2 for all
    f, W' the Gibbs redraw (draw S, then redraw W given (S, W_{-S})); lambda* is the supremum of
    these, and the spectral s_eff is m lambda*. CRD: uniform assignments of n units with exactly
    n1 treated, n0 = n - n1.
- alias: "prop_9_prop"
  label: "Proposition 9"
  grade: "matched"
  back_translation: |
    Hypotheses of prop_9 plus s1·n0 = s0·n1. Then
    V̂ = (n/(n − s1 − s0)) (Ŝ²_T/n1 + Ŝ²_C/n0).
- alias: "prop_10"
  label: "Proposition 10"
  grade: "matched"
  back_translation: |
    Units = coordinates = Z/n (n ≥ 1) on a cycle, any finite alphabets, product design. s ≥ 1,
    2(s+2M) ≤ n. S = {ℓ,…,ℓ+s−1} with ℓ uniform, independent of W. N_i = {k : cycle distance
    d(i,k) ≤ M}. ψ_i any functions of W; f = τ̂; g = drop proxy over the halo of S. s_eff taken
    as m·min_j Pr(j∈S) (= s). Then at every w, with L = s+2M:
    (n/s_eff) Σ_A q_A (τ̂ − f^(−A))² = (L/s)(n/(n−L))² V̂_NW,
    V̂_NW = n⁻² Σ_{j,k} max(0, 1 − d(j,k)/L)(ψ_j−ψ̄)(ψ_k−ψ̄).
    Notation: A design is a probability mass function on a finite set; assignments W lie in a
    product of finite alphabets over a finite coordinate set of size m, and a product design has
    independent coordinates. A Poincaré constant lambda satisfies lambda Var f <= (1/2)
    E(f(W)-f(W'))^2 for all f, W' the Gibbs redraw (draw S, then redraw W given (S, W_{-S}));
    lambda* is the supremum of these, and the spectral s_eff is m lambda*. tau_hat = n^-1 sum_i
    psi_i over n outcome units with exposure sets N_i; psi_i is local if it depends only on
    W_{N_i}; H_A = {i : N_i meets A}; f^(-A) = (n-|H_A|)^-1 sum_{i not in H_A} psi_i.
- alias: "prop_10_counterexample"
  label: "Proposition 10"
  grade: "side result"
  back_translation: |
    n = 4, s = M = 1 (L = 3), ψ = (1,0,−1,0) constant in W, any product design on 4 coordinates
    and any w: the jackknife of prop_10 is not equal to (L/s)(n/(n−L))² V̂_NW.
    Notation: A design is a probability mass function on a finite set; assignments W lie in a
    product of finite alphabets over a finite coordinate set of size m, and a product design has
    independent coordinates. tau_hat = n^-1 sum_i psi_i over n outcome units with exposure sets
    N_i; psi_i is local if it depends only on W_{N_i}; H_A = {i : N_i meets A}; f^(-A) =
    (n-|H_A|)^-1 sum_{i not in H_A} psi_i.
- alias: "prop_10_asymptotic"
  label: "Proposition 10"
  grade: "matched"
  back_translation: |
    Real sequences s_k, M_k, n_k with s_k ≠ 0, n_k ≠ 0, M_k/s_k → 0 and s_k/n_k → 0. Then
    ((s_k+2M_k)/s_k)·(n_k/(n_k − s_k − 2M_k))² → 1.
- alias: "eq_NW_start"
  label: "Equation (NW_start)"
  grade: "matched"
  back_translation: |
    Setting of prop_10 with s ≤ n (no other condition): the jackknife with independent-rule
    s_eff equals (1/s) Σ_{i=1}^n (τ̂ − f^(−S_i))², S_i the block of length s at i.
    Notation: A Poincaré constant lambda satisfies lambda Var f <= (1/2) E(f(W)-f(W'))^2 for all
    f, W' the Gibbs redraw (draw S, then redraw W given (S, W_{-S})); lambda* is the supremum of
    these, and the spectral s_eff is m lambda*.
- alias: "thm_11"
  label: "Theorem 11"
  grade: "regularity"
  back_translation: |
    W has independent entries in arbitrary measurable spaces (product probability measure). m ≥ 1;
    weights q_A ≥ 0 (their sum need not be 1); s = m·min_j Σ_{A∋j} q_A > 0. For measurable square-
    integrable f and measurable proxies g_A that do not depend on W on A: Var f ≤ E[(m/s) Σ_A q_A
    (f(W) − g_A(W))²], the right side in [0, ∞].
- alias: "thm_11_lam"
  label: "Theorem 11"
  grade: "regularity"
  back_translation: |
    W has independent entries in arbitrary measurable spaces (product probability measure).
    Weights q_A ≥ 0 and any λ > 0 with λ ≤ Σ_{A∋j} q_A for every j. For measurable square-
    integrable f and measurable computable proxies: Var f ≤ E[(1/λ) Σ_A q_A (f(W) − g_A(W))²], the
    right side in [0, ∞].
- alias: "thm_11_counterexample"
  label: "Theorem 11"
  grade: "side result"
  back_translation: |
    Same statement as thm_1_counterexample: with one fair coin and S = ∅, the spectral
    s_eff = 0, the exact proxy is computable, V̂ = 0 and Var f = 1/4.
    Notation: A proxy g(A,w) is computable if it does not depend on the coordinates of w in A. A
    Poincaré constant lambda satisfies lambda Var f <= (1/2) E(f(W)-f(W'))^2 for all f, W' the
    Gibbs redraw (draw S, then redraw W given (S, W_{-S})); lambda* is the supremum of these, and
    the spectral s_eff is m lambda*.
- alias: "eq_two_stage_NJ"
  label: "Equation (two_stage_NJ)"
  grade: "matched"
  back_translation: |
    m ≥ 1, a partition map pt from coordinates to K labels, q_A = #{k : V_k = A}/K, s = m·min_j
    Pr(j∈S), any function f, any proxies g_A, every w: (m/s) Σ_A q_A (f − g_A)² = Σ_k (f −
    g_{V_k})².
- alias: "eq_two_stage_NJ_conservative"
  label: "Equation (two_stage_NJ)"
  grade: "regularity"
  back_translation: |
    W has independent entries in arbitrary measurable spaces (product probability measure). m ≥ 1,
    any partition, f measurable and square-integrable, measurable computable proxies: Var f ≤ E
    Σ_k (f − g_{V_k})², the right side in [0, ∞].
- alias: "lemma_12_bias"
  label: "Lemma 12"
  grade: "regularity"
  back_translation: |
    W has independent entries in arbitrary measurable spaces (product probability measure).
    Measurable local ψ_i with |ψ_i| ≤ C and every N_i nonempty: 0 ≤ E V̂ − Var τ̂ − H_P ≤ (C²
    h*/n²)(Σ_i (ν_i − 1) + Σ_k |D_k|²/(n − |D_k|)). The paper's IPW setting entails N_i nonempty
    (ipw_N_nonempty). Notation: τ̂ = n⁻¹ Σ ψ_i; ψ_i is local if it depends only on W on N_i; V_k
    are the parts, D_k the units whose N_i meets V_k, ν_i the number of parts meeting N_i, h* the
    largest number of units whose N_i contains one coordinate; N*, ν*, d* the maxima of |N_i|,
    ν_i, |D_k|; f^(−A) = mean of ψ_i over units with N_i disjoint from A; V̂ = Σ_k (τ̂ −
    f^(−V_k))²; H_P = Σ_k (mean of E ψ_i off D_k − mean of E ψ_i)²; UB = Σ_k E(τ̂ − E[τ̂ | W off
    V_k])².
- alias: "lemma_12_bias_corrected"
  label: "Lemma 12"
  grade: "matched"
  back_translation: |
    W has independent entries in arbitrary measurable spaces (product probability measure).
    Measurable local ψ_i with |ψ_i| ≤ C, N_i possibly empty: the bound of lemma_12_bias with
    max(ν_i − 1, 0) in place of ν_i − 1. The two agree when every N_i is nonempty. Notation: τ̂ =
    n⁻¹ Σ ψ_i; ψ_i is local if it depends only on W on N_i; V_k are the parts, D_k the units whose
    N_i meets V_k, ν_i the number of parts meeting N_i, h* the largest number of units whose N_i
    contains one coordinate; N*, ν*, d* the maxima of |N_i|, ν_i, |D_k|; f^(−A) = mean of ψ_i over
    units with N_i disjoint from A; V̂ = Σ_k (τ̂ − f^(−V_k))²; H_P = Σ_k (mean of E ψ_i off D_k −
    mean of E ψ_i)²; UB = Σ_k E(τ̂ − E[τ̂ | W off V_k])².
- alias: "lemma_12_counterexample"
  label: "Lemma 12"
  grade: "side result"
  back_translation: |
    Two fair coins ε0, ε1 as ±1, parts {0},{1}, three units with N = {0}, {1}, ∅ and
    ψ = ε0, ε1, 0. Then ψ is local, |ψ_i| ≤ 1, E V̂_parts − Var τ̂ − H_P = 1/18, and
    (h*/9)(Σ_i (ν_i − 1) + Σ_k |D_k|²/(3 − |D_k|)) = 0 (real subtraction).
    Notation: tau_hat = n^-1 sum_i psi_i over n outcome units with exposure sets N_i; psi_i is
    local if it depends only on W_{N_i}; H_A = {i : N_i meets A}; f^(-A) = (n-|H_A|)^-1 sum_{i not
    in H_A} psi_i. For a partition with parts V_k: D_k = H_{V_k}; nu_i counts the parts meeting
    N_i; h* = max_j |H_{j}|; N*, nu*, d* are the maxima of |N_i|, nu_i, |D_k|; V_hat_parts = sum_k
    (tau_hat - f^(-V_k))^2; tau_i = E psi_i; tau = mean of tau_i; H_P = sum_k (mean of tau_i off
    D_k - tau)^2.
- alias: "lemma_12_heteroP"
  label: "Lemma 12"
  grade: "matched"
  back_translation: |
    W has independent entries in arbitrary measurable spaces (product probability measure). Any N,
    partition and ψ: Σ_k (τ̄_{−k} − τ)² = n⁻² Σ_k (Σ_{i∈D_k} (τ_i − τ̄_{−k}))², with τ_i = E ψ_i,
    τ their mean, τ̄_{−k} their mean off D_k. Notation: τ̂ = n⁻¹ Σ ψ_i; ψ_i is local if it depends
    only on W on N_i; V_k are the parts, D_k the units whose N_i meets V_k, ν_i the number of
    parts meeting N_i, h* the largest number of units whose N_i contains one coordinate; N*, ν*,
    d* the maxima of |N_i|, ν_i, |D_k|; f^(−A) = mean of ψ_i over units with N_i disjoint from A;
    V̂ = Σ_k (τ̂ − f^(−V_k))²; H_P = Σ_k (mean of E ψ_i off D_k − mean of E ψ_i)²; UB = Σ_k E(τ̂ −
    E[τ̂ | W off V_k])².
- alias: "lemma_12_var"
  label: "Lemma 12"
  grade: "regularity"
  back_translation: |
    W has independent entries in arbitrary measurable spaces (product probability measure).
    Measurable local ψ_i with |ψ_i| ≤ C, |D_k| < n for every k: Var V̂ ≤ 8 C² h* · [N* ν* d*/(n −
    d*)²] · E V̂. Notation: τ̂ = n⁻¹ Σ ψ_i; ψ_i is local if it depends only on W on N_i; V_k are
    the parts, D_k the units whose N_i meets V_k, ν_i the number of parts meeting N_i, h* the
    largest number of units whose N_i contains one coordinate; N*, ν*, d* the maxima of |N_i|,
    ν_i, |D_k|; f^(−A) = mean of ψ_i over units with N_i disjoint from A; V̂ = Σ_k (τ̂ −
    f^(−V_k))²; H_P = Σ_k (mean of E ψ_i off D_k − mean of E ψ_i)²; UB = Σ_k E(τ̂ − E[τ̂ | W off
    V_k])².
- alias: "cor_13"
  label: "Corollary 13"
  grade: "matched"
  back_translation: |
    W has independent entries in arbitrary measurable spaces (product probability measure). n ≥ 1,
    measurable local ψ_i with |ψ_i| ≤ C; reals b, c1, c2 with c2 > 0, N* ≤ b, h* ≤ b, d* ≤ c1 n/K,
    n − d* ≥ c2 n; ∂ = {i : ν_i ≥ 2}. Then 0 ≤ E V̂ − Var τ̂ − H_P ≤ C² b² |∂|/n² + (C² b
    c1²/c2)/(nK), and Var V̂ ≤ (8 C² b³ c1/c2²) E V̂/(nK). Notation: τ̂ = n⁻¹ Σ ψ_i; ψ_i is local
    if it depends only on W on N_i; V_k are the parts, D_k the units whose N_i meets V_k, ν_i the
    number of parts meeting N_i, h* the largest number of units whose N_i contains one coordinate;
    N*, ν*, d* the maxima of |N_i|, ν_i, |D_k|; f^(−A) = mean of ψ_i over units with N_i disjoint
    from A; V̂ = Σ_k (τ̂ − f^(−V_k))²; H_P = Σ_k (mean of E ψ_i off D_k − mean of E ψ_i)²; UB =
    Σ_k E(τ̂ − E[τ̂ | W off V_k])².
- alias: "cor_13_graph"
  label: "Corollary 13"
  grade: "side result"
  back_translation: |
    Units = coordinates = vertices of a finite graph with all degrees ≤ Δ, and N_i ⊆ B_2(i)
    (radius-2 ball). Then N* ≤ 1+Δ+Δ² and h* ≤ 1+Δ+Δ².
    Notation: For a partition with parts V_k: D_k = H_{V_k}; nu_i counts the parts meeting N_i; h*
    = max_j |H_{j}|; N*, nu*, d* are the maxima of |N_i|, nu_i, |D_k|; V_hat_parts = sum_k
    (tau_hat - f^(-V_k))^2; tau_i = E psi_i; tau = mean of tau_i; H_P = sum_k (mean of tau_i off
    D_k - tau)^2.
- alias: "prop_14"
  label: "Proposition 14"
  grade: "matched"
  back_translation: |
    A sequence of experiments r = 0, 1, ..., each an IPW structure over independent entries in
    arbitrary measurable spaces: measurable T_i, C_i ∈ {0,1}, T_i C_i = 0, T_i a function of W on
    N1_i and C_i of W on N0_i, p_i = E T_i > 0, q_i = E C_i > 0, fixed outcomes Y1_i, Y0_i; ψ_i =
    (T_i/p_i) Y1_i − (C_i/q_i) Y0_i, N_i = N1_i ∪ N0_i. and a partition of its coordinates into
    K_r parts. Constants C, b, c1, c2 > 0, c > 0 free of r with |ψ_i| ≤ C, N* ≤ b, h* ≤ b, d* ≤ c1
    n/K, n − d* ≥ c2 n, Var τ̂ ≥ c/n; n → ∞ and K → ∞. For α in (0,1), with z the 1 − α/2 quantile
    of N(0,1) and τ = n⁻¹ Σ (Y1_i − Y0_i): liminf Pr(τ ∈ [τ̂ − z √V̂, τ̂ + z √V̂]) ≥ 1 − α.
    Notation: τ̂ = n⁻¹ Σ ψ_i; ψ_i is local if it depends only on W on N_i; V_k are the parts, D_k
    the units whose N_i meets V_k, ν_i the number of parts meeting N_i, h* the largest number of
    units whose N_i contains one coordinate; N*, ν*, d* the maxima of |N_i|, ν_i, |D_k|; f^(−A) =
    mean of ψ_i over units with N_i disjoint from A; V̂ = Σ_k (τ̂ − f^(−V_k))²; H_P = Σ_k (mean of
    E ψ_i off D_k − mean of E ψ_i)²; UB = Σ_k E(τ̂ − E[τ̂ | W off V_k])².
- alias: "prop_14_general"
  label: "Proposition 14"
  grade: "regularity"
  back_translation: |
    As prop_14, for any measurable local ψ_i with |ψ_i| ≤ C under independent entries in arbitrary
    measurable spaces: liminf Pr(|τ̂ − E τ̂| ≤ z √V̂) ≥ 1 − α. Notation: τ̂ = n⁻¹ Σ ψ_i; ψ_i is
    local if it depends only on W on N_i; V_k are the parts, D_k the units whose N_i meets V_k,
    ν_i the number of parts meeting N_i, h* the largest number of units whose N_i contains one
    coordinate; N*, ν*, d* the maxima of |N_i|, ν_i, |D_k|; f^(−A) = mean of ψ_i over units with
    N_i disjoint from A; V̂ = Σ_k (τ̂ − f^(−V_k))²; H_P = Σ_k (mean of E ψ_i off D_k − mean of E
    ψ_i)²; UB = Σ_k E(τ̂ − E[τ̂ | W off V_k])².
- alias: "ipw_psi"
  label: "Section 5.2 IPW estimator"
  grade: "matched"
  back_translation: |
    Definition, not a theorem. IPW structure over independent entries in arbitrary measurable
    spaces: measurable T_i, C_i ∈ {0,1}, T_i C_i = 0, T_i a function of W on N1_i and C_i of W on
    N0_i, p_i = E T_i > 0, q_i = E C_i > 0, fixed outcomes Y1_i, Y0_i; ψ_i = (T_i/p_i) Y1_i −
    (C_i/q_i) Y0_i, N_i = N1_i ∪ N0_i.
- alias: "ipw_unbiased"
  label: "Section 5.2 IPW estimator"
  grade: "side result"
  back_translation: |
    IPW structure over independent entries in arbitrary measurable spaces: measurable T_i, C_i ∈
    {0,1}, T_i C_i = 0, T_i a function of W on N1_i and C_i of W on N0_i, p_i = E T_i > 0, q_i = E
    C_i > 0, fixed outcomes Y1_i, Y0_i; ψ_i = (T_i/p_i) Y1_i − (C_i/q_i) Y0_i, N_i = N1_i ∪ N0_i.
    Then E ψ_i = Y1_i − Y0_i.
- alias: "ipw_N_nonempty"
  label: "Section 5.2 IPW estimator"
  grade: "side result"
  back_translation: |
    IPW structure over independent entries in arbitrary measurable spaces: measurable T_i, C_i ∈
    {0,1}, T_i C_i = 0, T_i a function of W on N1_i and C_i of W on N0_i, p_i = E T_i > 0, q_i = E
    C_i > 0, fixed outcomes Y1_i, Y0_i; ψ_i = (T_i/p_i) Y1_i − (C_i/q_i) Y0_i, N_i = N1_i ∪ N0_i.
    Then N_i is nonempty for every unit.
- alias: "eq_CE_form"
  label: "Equation (CE_form)"
  grade: "matched"
  back_translation: |
    IPW structure over independent entries in arbitrary measurable spaces: measurable T_i, C_i ∈
    {0,1}, T_i C_i = 0, T_i a function of W on N1_i and C_i of W on N0_i, p_i = E T_i > 0, q_i = E
    C_i > 0, fixed outcomes Y1_i, Y0_i; ψ_i = (T_i/p_i) Y1_i − (C_i/q_i) Y0_i, N_i = N1_i ∪ N0_i.
    For any set A of coordinates and any w, with p̃_i = E[T_i | W off A] and q̃_i = E[C_i | W off
    A] (fresh independent draws on A): E[τ̂ | W off A](w) = n⁻¹ Σ_{i∉H_A} ψ_i(w) + n⁻¹ Σ_{i∈H_A}
    ((p̃_i/p_i) Y1_i − (q̃_i/q_i) Y0_i), H_A the units whose N_i meets A.
- alias: "prop_15"
  label: "Proposition 15"
  grade: "matched"
  back_translation: |
    IPW structure over independent entries in arbitrary measurable spaces: measurable T_i, C_i ∈
    {0,1}, T_i C_i = 0, T_i a function of W on N1_i and C_i of W on N0_i, p_i = E T_i > 0, q_i = E
    C_i > 0, fixed outcomes Y1_i, Y0_i; ψ_i = (T_i/p_i) Y1_i − (C_i/q_i) Y0_i, N_i = N1_i ∪ N0_i.
    Any partition, |ψ_i| ≤ C: 0 ≤ UB − Var τ̂ ≤ (C² h*/n²) Σ_i (ν_i − 1). Notation: τ̂ = n⁻¹ Σ
    ψ_i; ψ_i is local if it depends only on W on N_i; V_k are the parts, D_k the units whose N_i
    meets V_k, ν_i the number of parts meeting N_i, h* the largest number of units whose N_i
    contains one coordinate; N*, ν*, d* the maxima of |N_i|, ν_i, |D_k|; f^(−A) = mean of ψ_i over
    units with N_i disjoint from A; V̂ = Σ_k (τ̂ − f^(−V_k))²; H_P = Σ_k (mean of E ψ_i off D_k −
    mean of E ψ_i)²; UB = Σ_k E(τ̂ − E[τ̂ | W off V_k])².
- alias: "prop_15_general"
  label: "Proposition 15"
  grade: "regularity"
  back_translation: |
    W has independent entries in arbitrary measurable spaces (product probability measure).
    Measurable local ψ_i with |ψ_i| ≤ C and every N_i nonempty: 0 ≤ UB − Var τ̂ ≤ (C² h*/n²) Σ_i
    (ν_i − 1). Notation: τ̂ = n⁻¹ Σ ψ_i; ψ_i is local if it depends only on W on N_i; V_k are the
    parts, D_k the units whose N_i meets V_k, ν_i the number of parts meeting N_i, h* the largest
    number of units whose N_i contains one coordinate; N*, ν*, d* the maxima of |N_i|, ν_i, |D_k|;
    f^(−A) = mean of ψ_i over units with N_i disjoint from A; V̂ = Σ_k (τ̂ − f^(−V_k))²; H_P = Σ_k
    (mean of E ψ_i off D_k − mean of E ψ_i)²; UB = Σ_k E(τ̂ − E[τ̂ | W off V_k])².
- alias: "prop_15_corrected"
  label: "Proposition 15"
  grade: "matched"
  back_translation: |
    W has independent entries in arbitrary measurable spaces (product probability measure).
    Measurable local ψ_i with |ψ_i| ≤ C: 0 ≤ UB − Var τ̂ ≤ (C² h*/n²) Σ_i max(ν_i − 1, 0).
    Notation: τ̂ = n⁻¹ Σ ψ_i; ψ_i is local if it depends only on W on N_i; V_k are the parts, D_k
    the units whose N_i meets V_k, ν_i the number of parts meeting N_i, h* the largest number of
    units whose N_i contains one coordinate; N*, ν*, d* the maxima of |N_i|, ν_i, |D_k|; f^(−A) =
    mean of ψ_i over units with N_i disjoint from A; V̂ = Σ_k (τ̂ − f^(−V_k))²; H_P = Σ_k (mean of
    E ψ_i off D_k − mean of E ψ_i)²; UB = Σ_k E(τ̂ − E[τ̂ | W off V_k])².
- alias: "prop_15_counterexample"
  label: "Proposition 15"
  grade: "side result"
  back_translation: |
    One coordinate with a one-letter alphabet, two units with N = {j}, ∅, constants ψ = 0, 1,
    one part. Then ψ is local, |ψ_i| ≤ 1, and (h*/4) Σ_i (ν_i − 1) < UB − Var τ̂ (left side −1/4).
    Notation: tau_hat = n^-1 sum_i psi_i over n outcome units with exposure sets N_i; psi_i is
    local if it depends only on W_{N_i}; H_A = {i : N_i meets A}; f^(-A) = (n-|H_A|)^-1 sum_{i not
    in H_A} psi_i. For a partition with parts V_k: D_k = H_{V_k}; nu_i counts the parts meeting
    N_i; h* = max_j |H_{j}|; N*, nu*, d* are the maxima of |N_i|, nu_i, |D_k|; V_hat_parts = sum_k
    (tau_hat - f^(-V_k))^2; tau_i = E psi_i; tau = mean of tau_i; H_P = sum_k (mean of tau_i off
    D_k - tau)^2. UB = sum_k E(tau_hat - E[tau_hat | W_{-V_k}])^2.
- alias: "prop_16"
  label: "Proposition 16"
  grade: "matched"
  back_translation: |
    IPW structure over independent entries in arbitrary measurable spaces: measurable T_i, C_i ∈
    {0,1}, T_i C_i = 0, T_i a function of W on N1_i and C_i of W on N0_i, p_i = E T_i > 0, q_i = E
    C_i > 0, fixed outcomes Y1_i, Y0_i; ψ_i = (T_i/p_i) Y1_i − (C_i/q_i) Y0_i, N_i = N1_i ∪ N0_i.
    Any partition, deterministic imputations μ1_{ki}, μ0_{ki}; ψ̂_{ik} = (T_i/p_i)(Y1_i − μ1_{ki})
    − (C_i/q_i)(Y0_i − μ0_{ki}) with |ψ̂_{ik}| ≤ C'; proxy g_k = n⁻¹ Σ_{i∉D_k} ψ_i + n⁻¹ Σ_{i∈D_k}
    ((p̃_i/p_i) μ1_{ki} − (q̃_i/q_i) μ0_{ki}); PE = Σ_k E(g_k − E[τ̂ | W off V_k])²; H = n⁻² Σ_k
    (Σ_{i∈D_k} ((Y1_i − Y0_i) − (μ1_{ki} − μ0_{ki})))². Then 0 ≤ PE − H ≤ (C'² h*/n²) Σ_i (ν_i −
    1). Notation: τ̂ = n⁻¹ Σ ψ_i; ψ_i is local if it depends only on W on N_i; V_k are the parts,
    D_k the units whose N_i meets V_k, ν_i the number of parts meeting N_i, h* the largest number
    of units whose N_i contains one coordinate; N*, ν*, d* the maxima of |N_i|, ν_i, |D_k|; f^(−A)
    = mean of ψ_i over units with N_i disjoint from A; V̂ = Σ_k (τ̂ − f^(−V_k))²; H_P = Σ_k (mean
    of E ψ_i off D_k − mean of E ψ_i)²; UB = Σ_k E(τ̂ − E[τ̂ | W off V_k])².
- alias: "eq_proxy_form_drop"
  label: "Equation (proxy_form)"
  grade: "matched"
  back_translation: |
    IPW structure over independent entries in arbitrary measurable spaces: measurable T_i, C_i ∈
    {0,1}, T_i C_i = 0, T_i a function of W on N1_i and C_i of W on N0_i, p_i = E T_i > 0, q_i = E
    C_i > 0, fixed outcomes Y1_i, Y0_i; ψ_i = (T_i/p_i) Y1_i − (C_i/q_i) Y0_i, N_i = N1_i ∪ N0_i.
    For any set A and any w, with m1 = (n − |H_A|)⁻¹ Σ_{j∉H_A} (T_j/p_j) Y1_j and m0 likewise from
    C_j, q_j, Y0_j: f^(−A) = n⁻¹ Σ_{i∉H_A} ψ_i + n⁻¹ Σ_{i∈H_A} (m1 − m0).
- alias: "prop_S3"
  label: "Proposition S3"
  grade: "matched"
  back_translation: |
    CRD with n1, n0 ≥ 2, reals a, b > 0, V̂(a,b) = a Ŝ²_T/n1 + b Ŝ²_C/n0, τ̂ = difference in
    means. Then [for all tables Y(1), Y(0): Var τ̂ ≤ E V̂(a,b)] iff (n0/n)/a + (n1/n)/b ≤ 1.
    Notation: CRD: uniform assignments of n units with exactly n1 treated, n0 = n - n1.
- alias: "prop_S3_admissible"
  label: "Proposition S3"
  grade: "matched"
  back_translation: |
    Hypotheses of prop_S3 and V̂(a,b) conservative. Call V̂(a,b) admissible if it is conservative
    and no conservative V̂(a',b') with a', b' > 0 has E V̂(a',b') ≤ E V̂(a,b) for all tables with
    strict inequality for some table. Then admissible iff (n0/n)/a + (n1/n)/b = 1.
- alias: "remark_prop_S3"
  label: "Remark after Proposition S3"
  grade: "matched"
  back_translation: |
    Reals m = n1+n0, 0 < s1 < n1, 0 < s0 < n0, α, β as in prop_9, s = m(1/n1+1/n0)/(1/s1+1/s0):
    (n0/m)/α + (n1/m)/β = 1 − s/m.
- alias: "prop_S3_corollary"
  label: "Remark after Proposition S3"
  grade: "matched"
  back_translation: |
    CRD, 1 ≤ s1 < n1, 1 ≤ s0 < n0, c = 1 − s/n with s the closed-form s_eff. (i) For all tables
    and every w in the support, c·V̂ (the jackknife of prop_9) = V̂(cα, cβ). (ii) V̂(cα, cβ) is
    admissible in the sense of prop_S3_admissible.
    Notation: A Poincaré constant lambda satisfies lambda Var f <= (1/2) E(f(W)-f(W'))^2 for all
    f, W' the Gibbs redraw (draw S, then redraw W given (S, W_{-S})); lambda* is the supremum of
    these, and the spectral s_eff is m lambda*. CRD: uniform assignments of n units with exactly
    n1 treated, n0 = n - n1.
- alias: "remark_prop_S3_neyman"
  label: "Remark after Proposition S3"
  grade: "matched"
  back_translation: |
    CRD with 1 ≤ s1 < n1, 1 ≤ s0 < n0, s1 n0 = s0 n1, tables a, b, any w in the support, s the
    closed form n(1/n1+1/n0)/(1/s1+1/s0): (1 − s/n) V̂ = Ŝ²_T/n1 + Ŝ²_C/n0, V̂ the jackknife of
    prop_9.
- alias: "prop_S4"
  label: "Proposition S4"
  grade: "regularity"
  back_translation: |
    Finite nonempty vertex set (units = coordinates), graph G, radii M, r, product design,
    B_t(v) = ball of graph distance ≤ t (∞ across components). N_i = B_M(i); S = B_r(ℓ) with ℓ
    uniform, independent of W; any ψ_i; |B_{r+M}(ℓ)| < n for all ℓ. With s = n·min_j Pr(j∈S),
    at every w:
    (n/s) Σ_A q_A (τ̂ − f^(−A))² = (1/min_ℓ |B_r(ℓ)|) Σ_{i,j} K_ij (ψ_i−ψ̄)(ψ_j−ψ̄),
    K_ij = Σ_ℓ 1{i,j ∈ B_{r+M}(ℓ)}/(n − |B_{r+M}(ℓ)|)².
    Notation: A design is a probability mass function on a finite set; assignments W lie in a
    product of finite alphabets over a finite coordinate set of size m, and a product design has
    independent coordinates. tau_hat = n^-1 sum_i psi_i over n outcome units with exposure sets
    N_i; psi_i is local if it depends only on W_{N_i}; H_A = {i : N_i meets A}; f^(-A) =
    (n-|H_A|)^-1 sum_{i not in H_A} psi_i.
- alias: "prop_S4_halo"
  label: "Proposition S4"
  grade: "side result"
  back_translation: |
    For every graph, M, r, ℓ: {i : B_M(i) ∩ B_r(ℓ) ≠ ∅} = B_{r+M}(ℓ).
- alias: "prop_S4_seff"
  label: "Proposition S4"
  grade: "side result"
  back_translation: |
    Nonempty finite graph, product design with nondegenerate coordinates, S = B_r(ℓ) with ℓ
    uniform and independent of W: the spectral s_eff = min_ℓ |B_r(ℓ)|.
    Notation: A design is a probability mass function on a finite set; assignments W lie in a
    product of finite alphabets over a finite coordinate set of size m, and a product design has
    independent coordinates. A Poincaré constant lambda satisfies lambda Var f <= (1/2)
    E(f(W)-f(W'))^2 for all f, W' the Gibbs redraw (draw S, then redraw W given (S, W_{-S}));
    lambda* is the supremum of these, and the spectral s_eff is m lambda*.
- alias: "prop_S4_remark"
  label: "Remark after Proposition S4"
  grade: "matched"
  back_translation: |
    If |B_{r+M}(ℓ)| = b for every ℓ, then for all i, j:
    K_ij = |B_{r+M}(i) ∩ B_{r+M}(j)| / (n − b)².
- alias: "lemma_S5"
  label: "Lemma S5"
  grade: "matched"
  back_translation: |
    Any π, μ, Poincaré constant λ (any real), f, and any G(S,W) (need not be computable). With
    c = E[G | S, W_{−S}]:
    √(λ Var f) − √E(G−c)² ≤ √E(f(W) − G(S,W))².
    Notation: A proxy g(A,w) is computable if it does not depend on the coordinates of w in A. A
    Poincaré constant lambda satisfies lambda Var f <= (1/2) E(f(W)-f(W'))^2 for all f, W' the
    Gibbs redraw (draw S, then redraw W given (S, W_{-S})); lambda* is the supremum of these, and
    the spectral s_eff is m lambda*.
- alias: "lemma_S5_asymptotic"
  label: "Lemma S5"
  grade: "regularity"
  back_translation: |
    For each m: finite product space, any design π_m, subset rule μ_m whose Gibbs kernel has
    spectral gap λ_m > 0, a function f_m of W and any function G_m(S,W). If E(G_m − E[G_m | S, W
    off S])² = o(λ_m Var f_m), then for every δ > 0, eventually in m, λ_m⁻¹ E(f_m(W) − G_m(S,W))²
    ≥ (1 − δ) Var f_m.
- alias: "lemma_S6"
  label: "Lemma S6"
  grade: "matched"
  back_translation: |
    Any π, μ, G(S,W): E(G(S,W) − E[G | S,W_{−S}])² = ½ E(G(S,W) − G(S,W'))², W' the Gibbs redraw.
- alias: "prop_S7"
  label: "Proposition S7"
  grade: "weaker"
  back_translation: |
    Product design, finite ι, U; pt: ι → κ surjective, K ≥ 1. Sets Dset_k ⊆ U with |Dset_k| < n;
    functions ψ_t; numbers δ_{k,t} with |ψ_t(w) − ψ_t(w')| ≤ δ_{k,t} for every t ∉ Dset_k and w,
    w'
    agreeing off V_k. For ANY f, with g_k = (n−|Dset_k|)⁻¹ Σ_{t∉Dset_k} ψ_t and
    b_k = (n−|Dset_k|)⁻¹ Σ_{t∉Dset_k} δ_{k,t}²:
    √Var f − √(½ Σ_k b_k) ≤ √E Σ_k (f − g_k)².
    Notation: A design is a probability mass function on a finite set; assignments W lie in a
    product of finite alphabets over a finite coordinate set of size m, and a product design has
    independent coordinates. tau_hat = n^-1 sum_i psi_i over n outcome units with exposure sets
    N_i; psi_i is local if it depends only on W_{N_i}; H_A = {i : N_i meets A}; f^(-A) =
    (n-|H_A|)^-1 sum_{i not in H_A} psi_i.
```

## Proof sketches

The sketches of Theorem 11, eq. (two_stage_NJ), Lemma 12, Corollary 13, the §5.2 and §5.3 results,
Proposition 14 and Lemma S5 were rewritten for the new proofs by the agent that wrote them.

```yaml
- label: "Definition 4"
  sketch: |
    Lean assumes an orthonormal eigenbasis of the reversible kernel and shows that the variational
    gap (the supremum of Poincaré constants) equals 1 minus the second eigenvalue.
    `poincare_of_eigen` shows that this value is a Poincaré constant. The second eigenfunction has
    mean 0 and second moment 1, and `dirichlet_eigen` gives its Dirichlet form, so no larger
    constant holds. The paper takes the eigenvalue as the definition.
- label: "Definition 6"
  sketch: |
    A definition: `sEff` is the number of coordinates times `poincareGap` of the Gibbs
    rerandomization kernel.
- label: "Theorem 1"
  sketch: |
    This is Theorem 5 with two levels per coordinate. From 0 < s_eff one gets m > 0 and a positive
    gap; `nj_decomp` writes E V̂ as (m/s_eff) times the oracle term plus a nonnegative proxy
    error, and `var_le_fibre_residual` bounds the oracle term below by the gap times Var f. The
    case s_eff = 0 is excluded because the estimator divides by it: with one fair coin and S
    empty, V̂ = 0 under the convention m/0 = 0 while Var f = 1/4.
- label: "Lemma 2"
  sketch: |
    Expand f in the eigenbasis with coefficients c_k. Reversibility and stochasticity give the
    Dirichlet form as the sum of (1 − θ_k) c_k² over non-constant eigenfunctions (`dirichlet_eq`),
    and the variance is the sum of c_k². A termwise comparison with λ ≤ 1 − θ_k finishes. Points
    of zero probability are handled separately.
- label: "Lemma 3"
  sketch: |
    Gibbs rerandomization draws W' from the fibre of (S, W outside S). `pairE_comm` shows that two
    conditionally independent draws from one fibre are exchangeable. Reversibility of the kernel
    follows.
- label: "Lemma 4"
  sketch: |
    `dirichlet_gibbsKernel` identifies the Dirichlet form of f with the expected squared residual
    of f from its conditional expectation given (S, W outside S), using the marginal of the kernel
    and the two-draw identity `pairE_sq_sub`. The Poincaré inequality then gives the bound.
- label: "Equation (decomp)"
  sketch: |
    Each summand is split with `E_sq_sub_eq_add`: the proxy is constant on the fibres, so f minus
    the proxy is the orthogonal sum of f minus its conditional expectation and the conditional
    expectation minus the proxy. `E_njSum` turns the weighted sum over subsets into an expectation
    over (S, W). `E_njVar_decomp` multiplies by m/s_eff.
- label: "Theorem 5"
  sketch: |
    From 0 < s_eff one gets m > 0 and a positive gap. `nj_conservative_of_poincare` combines
    `nj_decomp`, the bound `var_le_fibre_residual`, and nonnegativity of the proxy error; the
    factor m/s_eff cancels the gap. The assumption 0 < s_eff only excludes the case where the
    estimator is undefined.
- label: "Lemma 6"
  sketch: |
    For a product design with S independent of W, `dirichlet_gibbs_prod` writes the Dirichlet form
    as the average over subsets A of the expected squared residual of f after integrating out A.
    `efronStein_subset` (Hoeffding decomposition) shows that the smallest inclusion probability is
    a Poincaré constant. A function of the least-sampled coordinate alone, chosen with positive
    variance, attains it (`intOut_coord`), so the gap equals that probability. The proof never
    uses a binary alphabet.
- label: "Proposition 7"
  sketch: |
    Given s_eff at the printed value, the estimator formula is a reindexing of the sum over
    treated and control subsets (`sum_crdMu_mul`) and binomial coefficient identities
    (`crd_coef`); the Monte Carlo factor and the proportional case are algebra. For the gap Lean
    proves only an upper bound, with the test function f = indicator of one unit being treated and
    its conditional mean given (S, W outside S). The paper's lower bound, from the Johnson scheme
    spectrum, is not proved.
- label: "Proposition 8"
  sketch: |
    Only the coefficient algebra is proved: given s_eff = m/c, the general estimator's weights
    reduce to the stratified formula and its Monte Carlo form. The value of the gap is not
    formalized.
- label: "Proposition 9"
  sketch: |
    Start from the CRD formula with coefficient (s1+s0) over the two binomials (`njVar_crdRule`).
    The estimate minus the proxy is a difference of centred subset sums
    (`dimSUTVA_sub_proxySUTVA`); squaring and summing over the two subsets, the cross term
    vanishes and `sum_powersetCard_sq` gives each arm's sum of squares. Binomial identities yield
    α and β. In the proportional case α = β = n/(n − s1 − s0). The statement is about the explicit
    formula, so it does not need the spectral gap.
- label: "Proposition 10"
  sketch: |
    Count the padded blocks containing two units: for 2L ≤ n + 1 the count is max(0, L − d) with d
    the circular distance (`count_pad`), so the sum of outer products of block indicators is L
    times the Bartlett matrix. `sum_sq_meanVal_sub_dropMean` writes the delete-a-block sum as a
    quadratic form in the centred values, which gives the relation with V̂_NW. A 4-cycle example
    with s = M = 1 (2 against 4) shows that some bandwidth condition is needed. The remark's
    factor tends to 1 by a direct limit.
- label: "Equation (NW_start)"
  sketch: |
    Push the uniform law on starting points forward to blocks (`njVar_pushLaw`) and evaluate the
    independent-design value of s_eff on blocks (`sEffIndep_blk`).
- label: "Theorem 11"
  sketch: |
    For bounded f and proxies, the conditional expectations given W off A form commuting self-
    adjoint projections (`projFam`), so f splits into orthogonal Hoeffding components indexed by
    subsets of coordinates (`ProjFamily.sum_comp`, `ProjFamily.form_comp`). Integrating out S
    removes the components that miss S, and a nonempty component meets S with probability at least
    the smallest inclusion probability λ, which gives λ Var f ≤ E of the averaged squared residual
    (`ProjFamily.efronStein_subset`). Replacing the conditional expectation by a computable proxy
    only adds a nonnegative term. Square-integrable f and unbounded proxies follow by clipping
    both at level n and letting n grow (`nj_conservative_meas`); if E V̂ is infinite there is
    nothing to prove. Taking λ = min_j Pr(j ∈ S) gives the theorem.
- label: "Equation (two_stage_NJ)"
  sketch: |
    For a uniformly random part, every coordinate is sampled with probability 1/K, so s_eff = m/K
    (`sEffIndep_qParts`) and the general estimator reduces to the sum over parts, for any f and
    any proxies (`njSum_qParts_gen`). Conservativeness is Theorem 11 (`nj_conservative_meas_min`).
- label: "Lemma 12"
  sketch: |
    The bias proof differs from the paper's martingale differences. Lean writes E V̂ − Var − H_P
    as a sum over nonempty Hoeffding components, bounds each between 0 and h_⋆ times a sum of unit
    coefficients (`ProjFamily.perB`), and sums using |ψ| ≤ C (`ProjFamily.bias_bounds`). The
    variance bound follows the paper: Efron–Stein over single coordinates (`efronStein_meas`), a
    bound on the change in V̂ when one coordinate is redrawn, and `sum_xi_sq_le`. The printed bias
    bound uses nonempty exposure sets, which hold under IPW (`IPWM.N_nonempty`); with two coins,
    three units and one empty set the gap is 1/18 and the printed bound is 0.
- label: "Corollary 13"
  sketch: |
    Apply Lemma 12 with the bounded-degree sizes (`bounded_deg_arith`): the sum of (ν_i − 1)⁺ is
    at most ν_⋆ times the number of boundary units (`sum_nu_sub_one_le`), and each part
    contributes at most (c1 n/K)²/(c2 n). The graph case bounds N_⋆ and h_⋆ by the size of a
    radius-2 ball and symmetry (`NStar_hStar_le_ball2`).
- label: "Proposition 14"
  sketch: |
    Units whose exposure sets share a coordinate form a dependency graph with neighborhoods of
    size at most b² + 1 (`isDependencyGraph_shareGraph`, `card_neighborhood_le`), so the Stein
    bound `wassersteinEDist_one_div_le` puts the standardized τ̂ within a constant times n^(−1/2)
    of the standard normal in Wasserstein distance (`w1_tauHat_le`), which gives the CLT.
    Corollary 13 gives E V̂ ≥ Var τ̂ and, with Var τ̂ ≥ c/n and Chebyshev, Pr(V̂ < (1 − δ) E V̂) =
    O(1/K) (`measureReal_vHat_lt_le`). Off that event the interval contains the one with half-
    width z √((1 − δ) Var τ̂); the portmanteau theorem bounds its limiting coverage below, and δ →
    0 finishes (`liminf_coverage`). The paper uses the same two ingredients with Slutsky's lemma
    in place of the last step.
- label: "Section 5.2 IPW estimator"
  sketch: |
    The estimator is a definition (`IPWM.psi`). Unbiasedness is linearity of expectation with p_i
    and q_i positive. An empty treated exposure set would make T_i constant, hence identically 1
    because p_i > 0, which forces C_i = 0 and contradicts q_i > 0; the control side is symmetric.
    So every exposure set is nonempty.
- label: "Equation (CE_form)"
  sketch: |
    Integrate out W on A term by term. Units whose exposure set misses A are unchanged
    (`intOutM_of_dependsOn`); for the others the expectation passes through the linear IPW formula
    (`IPWM.intOutM_lin`). `condExp_ae_eq_intOutM` identifies the integral with the conditional
    expectation.
- label: "Proposition 15"
  sketch: |
    By the Hoeffding decomposition, the oracle bound minus Var equals the sum over nonempty
    components B of (number of parts meeting B minus 1) times the squared norm of the component
    (`ProjFamily.oracle_sub_var`). For each component the Cauchy–Schwarz factor is at most h_⋆,
    and the number of parts is at most ν_i for every unit that carries it, which gives the bound
    (`ProjFamily.oracle_bounds`). The printed form needs nonempty exposure sets (automatic under
    IPW); with (ν_i − 1) truncated at 0 no condition is needed, and a one-point design with an
    empty set shows the printed bound −1/4 failing.
- label: "Proposition 16"
  sketch: |
    The proxy minus the conditional expectation is, by eq. (CE_form), a sum over D_k of linear
    functions of the integrated-out indicators. Its squared mean gives H and its variance the
    rest. The variance of a sum of local statistics is at most h_⋆ times the sum of variances
    (`ProjFamily.var_sum_le`), and for each unit the sum over parts of the variance of the
    integrated-out statistic is at most (ν_i − 1) times its variance (`ProjFamily.sum_var_P_le`).
    Imputations are deterministic, as in the paper.
- label: "Equation (proxy_form)"
  sketch: |
    Algebra (`dropProxy_sub_eq`): the IPW means over the units outside the halo differ by the mean
    of ψ over those units, so the display equals the drop-and-recompute proxy. The case where the
    halo is every unit is checked separately.
- label: "Proposition S3"
  sketch: |
    The bias of the linear estimator is a quadratic form in two sample quantities of the potential
    outcomes (`conservative_iff_quad`, necessity from tables built on one indicator), and the form
    is nonnegative exactly when p0/a + p1/b ≤ 1 (`quad_nonneg_iff`). On the boundary no other
    coefficients are uniformly smaller and conservative; inside it, shrinking both gives a
    dominating estimator.
- label: "Remark after Proposition S3"
  sketch: |
    With s_eff at the closed form of Proposition 7, `remark_factor` checks p0/α + p1/β = 1 −
    s_eff/n. The corrected estimator then lies on the boundary of Proposition S3, so
    `linear_admissible_iff` and the identity of Proposition 9 give admissibility. In the
    proportional case `neyman_prop_corrected` reads off the Neyman estimator from Proposition 9.
- label: "Proposition S4"
  sketch: |
    The halo of a ball B_r is B_{r+M}, by splitting a walk (`halo_ball`); each vertex is covered
    with probability |B_r|/n, so s_eff is the smallest ball size (`sEff_ball`, for coordinates
    with positive variance). The estimator formula pushes the centre law forward (`njVar_pushLaw`)
    and applies the delete-a-set quadratic form `sum_sq_meanVal_sub_dropMean`, which needs each
    halo smaller than the vertex set.
- label: "Remark after Proposition S4"
  sketch: |
    With a common halo size b the kernel weights are constant, so K_ij counts the balls containing
    both i and j, which by symmetry of graph distance is the size of the intersection of the two
    balls, over (n − b)².
- label: "Lemma S5"
  sketch: |
    The conditional expectation of G given (S, W outside S) is computable, so Lemma 4 bounds its
    error below by λ Var f; Minkowski's inequality (`sqrt_E_sq_add_le`) then subtracts the root
    measurability error (`robust_finite`). The printed form applies this to each problem of a
    sequence, with λ the spectral gap: once the error is at most η² λ Var f, the root is at least
    (1 − η) √(λ Var f), and squaring gives the factor 1 − δ (`one_sub_mul_le_of_sqrt_sub_le`,
    `robust_asymptotic`).
- label: "Lemma S6"
  sketch: |
    The two-draw identity `pairE_sq_sub`: the conditional variance equals half the expected
    squared difference of two conditionally independent draws from the fibre.
- label: "Proposition S7"
  sketch: |
    Only a finite core is proved, for a product design and a uniformly random part.
    `dropMeanAt_sub_sq_le` bounds the change in the proxy by per-unit sensitivities,
    `gibbsE_le_of_local` and `robust_identity` turn this into a bound on the measurability error,
    and `robust_finite` with the Poincaré constant 1/K (Lemma 6) gives the inequality after
    multiplying by the square root of K. The time-series model and its decay rates are not
    formalized.
```
