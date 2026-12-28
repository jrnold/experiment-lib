# Proof check: Wang & Jetsupphasuk, "Causal Inference in Longitudinal Data under Unknown Interference" (arXiv:2106.15074)

Lean: `ExperimentLib/Papers/WangJetsupphasuk/` (namespace `ExperimentLib`; the index
is `ExperimentLib.WangJetsupphasuk.Paper`). It has no `sorry`. `scripts/axcheck.sh` on all 66
`Paper.lean` aliases and witnesses shows only `propext`, `Classical.choice`, and `Quot.sound`. The
`ExperimentLib.Papers.WangJetsupphasuk.+` glob in `lakefile.toml` builds it. Python mirror:
`tests/test_exact_wang_jetsupphasuk.py` (exact `Fraction` enumeration of small designs, and the full
law of the estimators in the hub design in floating point).

Source: arXiv v5 (submitted 2025-08-25), LaTeX source (`interference.tex` and the supplement
`SM_combined.tex`), arXiv non-exclusive distribution licence 1.0, so the paper is ineligible for
formal-papers. A copy and `SOURCE.md` are in `~/data/experiment-lib/papers/2106.15074/`.
The main text numbers Assumptions 1–6, Proposition 1, Theorems 1–2, Table 1 and equations
(1)–(10); the supplement numbers Assumptions A.1–A.3 and B.4, Lemmas B.1–B.2 (`lemma:ind-A`,
`lemma:cov`), Table C.1 and equation (11). "Eq. (A.1)" is our label for
the unnumbered structural equations of Appendix A.1. The WIP Lean and the triage note called
Lemma B.1 "Lemma 1".

Read from: LaTeX source (this backfill read `interference.tex` and `SM_combined.tex` on 2026-12-24;
the original check also read the LaTeX source, as the "Source" paragraph records).

## Summary

Theorem 1, Theorem 2, and Lemma B.2 are false under the assumptions as displayed. All three
refutations are proved in Lean.

- **Theorems 1 and 2 (major).** Let one unit's period-1 treatment be the period-2 confounder of every
  other unit. The display of Assumption 1 holds (with the realized `A_{-j}`), as do Assumptions 2 to
  6 and the rate conditions of both theorems. The estimator then depends on a single coin at every
  `N`: a fitted AMR converges to `1/4` or `3/4` when the truth is `1/2`, so it is neither consistent
  nor asymptotically normal, and the HAC estimate falls below the true variance with probability
  tending to one. **This rests on a reading.** The paper says that Assumption 1 is "violated if the
  treatment assignment of unit j depends on the history of another unit, thereby excluding any form
  of diffusion or dependence in treatment across units". If that sentence is part of the assumption,
  the example does not apply. The display does not imply the sentence, and other passages allow the
  dependence (finding 1).
- **Lemma B.2 (moderate).** The law of large numbers fails with independent coins and no confounders:
  on a star the statistic is `±1/2` for every `N`. This does not depend on any reading.

Proposition 1 holds as displayed. Assumption 1, read with the realized `A_{-j}`, is what the
fifth equality of its proof uses, and Lean proves the proposition for `T` periods. An earlier version
of this note called that step a gap; that was wrong. The estimand `μ_{i;j}(a)` admits three
readings, and under one of them (an independent draw of `A_{-j}`) the identity fails (minor).

The correction `Σ_adj` for an estimated propensity score is wrong in four ways (moderate, by hand).
Smaller findings: Eq. (8)'s numerator is ambiguous, Lemma B.1 does not follow from the display of
Assumption 1, and several rates, signs, and subscripts are misprinted.

Lean also proves Lemma B.1 for sequential designs, the saturated MSM and its WLS fit, the centering of
Theorem 1 with unstabilized weights, the corrected covariance step of Lemma B.2, a finite inequality
behind Theorem 2, and the welfare identity of Appendix A.2 for `T = 1`. No repaired version of
Theorem 1, Theorem 2, or Lemma B.2 is proved.

## Paper outline

Written on 2026-12-24 as a backfill, after the Lean, from the LaTeX of v5. Statements are copied by
line range (the comment above each); labels follow `Paper.lean`. Eqs. (1)-(3), (6), and (7) are
untagged definitions that the tagged entries inherit.

```yaml
estimand: "mu(a^(1:T); d) = (1/N) sum_j |Omega_j(d)|^(-1) sum_(i in Omega_j(d)) mu_(i;j)(a^(1:T)), and the MSM coefficients beta(d) with mu(a; d) = m(a)' beta(d)"
settings:
  design:
    random: "the treatment histories A_N^(1:T), and through them the confounders L and outcomes Y"
    fixed: "the units, the proximity metric, and the potential outcome and confounder functions, conditional on the non-treatment factors F"
    law: "sequential assignment with unit j's period-t propensity a function of V_j^(t); positivity"
    results: ["Eq. (4)", "Eq. (5)", "Table 1", "Proposition 1", "Lemma B.1", "Appendix A.2"]
  asymptotic:
    random: "as in design"
    fixed: "a sequence of networks or spaces G_N with N units and T fixed"
    law: "N to infinity under Assumptions 1-6 and the rate conditions of each theorem"
    results: ["Theorem 1", "Theorem 2", "Lemma B.2"]
  marginal:
    random: "the treatment histories and the stochastic factors F"
    fixed: "the network and proximity metric"
    law: "expectation over F as well, with alpha-mixing factors (Assumption B.4)"
    results: ["Eq. (11)", "Assumption B.4"]
results:
  - label: "Eq. (1)"
    kind: "definition"
    source: "own"
    # interference.tex 207-212
    statement: |2
      We adopt the potential outcomes framework and allow for an unknown interference structure. We represent unit $i$'s treatment history between period $1$ and period $T$ by $\mathbf{A}_i^{(1:T)} = \left(A_{i}^{(1)},A_{i}^{(2)},\dots,A_{i}^{(T)}\right)$. For any subset $\mathcal{S} \subseteq \mathcal{N}$, $\mathbf{A}_{\mathcal{S}}^{(1:T)}$ denotes the collection of $\mathbf{A}_i^{(1:T)}$ for $i \in \mathcal{S}$, an $(|\mathcal{S}|\times T)$-dimensional vector. Both the outcome variable $Y_{i}$ and time-varying confounders $\mathbf{L}_{i}^{(t)}$ are functions of the full treatment histories of all the $N$ units, $\mathbf{A}_{\mathcal{N}}^{(1:T)}$:
      \vspace{-1em}
      \begin{equation}
          Y_{i} = Y_{i}\left(\mathbf{A}_{\mathcal{N}}^{(1:T)}\right), \mathbf{L}_{i}^{(t)} = \mathbf{L}_{i}^{(t)}\left(\mathbf{A}_{\mathcal{N}}^{(1:T)}\right),\vspace{-0.5em}
      \end{equation}
      where the functional forms are unknown to the researcher and may vary across units. Since $\mathbf{A}_{\mathcal{N}}^{(1:T)}$ is an $(N\times T)$-dimensional vector, there could be $2^{N\times T}$ different potential values for each $Y_{i}$ or $\mathbf{L}_{i}^{(t)}$, in contrast to $2^{T}$ values in the classic setting without interference. Figure \ref{fig:dag} depicts the relationships across variables in our framework using a directed acyclic graph (DAG) with two units and two time periods. The arrows from $A_{i}^{(T-1)}$ and $A_{i}^{(T)}$ to $Y_{i}$ represent the causal effect of unit $i$'s own treatment history, while the arrows from $A_{j}^{(T-1)}$ and $A_{j}^{(T)}$ to $Y_{i}$ represent spillover effects due to interference.
    inherits: []
    depends_on: []
    readings: []
  - label: "Eq. (2)"
    kind: "definition"
    source: "own"
    # interference.tex 231-236
    statement: |2
      To construct meaningful estimands, we take the expectation of $Y_i\left(\mathbf{a}^{(1:T)}, \mathbf{A}_{\mathcal{N}\setminus \{j\}}^{(1:T)}\right)$ over $\mathbf{A}_{\mathcal{N}\setminus \{j\}}^{(1:T)}$. This yields the \textbf{marginalized potential outcome} for unit $i$ given $j$'s treatment history:
      \vspace{-1em}
      \begin{equation}
          \mu_{i;j}\left(\mathbf{a}^{(1:T)}\right) \coloneqq \E\left[Y_{i}\left(\mathbf{a}^{(1:T)}, \mathbf{A}_{\mathcal{N}\setminus \{j\}}^{(1:T)}\right)\right].\vspace{-0.5em}
      \end{equation}
      This quantity can be defined for every pair of $i$ and $j$, including cases where $i = j$. In what follows, $\E[\cdot]$ always denotes the expectation over treatment histories conditional on other variables that may affect the outcome, such as pre-treatment covariates and measurement error. In Section~\ref{app:inter} of the Supplementary Material, we show that this definition extends to expectations taken over all variables affecting the outcome, with our method still applying.
    inherits: []
    depends_on: ["Eq. (1)"]
    readings:
      - choice: "the joint law of a^(1:T) at unit j and A_{N minus j}: the realized other histories, an independent draw from their observed marginal law, or their histories when j's is set to a"
        reading: "the paper does not settle it; the choice changes whether Proposition 1 holds under confounder spillovers"
        evidence: "'generated independently from the policy' suggests an independent draw; the appendix proof writes the realized Y_i(A) as Y_i(a, A_j, A_{-j}), which needs the realized histories; the footnotes on effects mediated through confounders and on the distribution of contemporaneous treatments suggest the histories that respond to a"
  - label: "Eq. (3)"
    kind: "definition"
    source: "own"
    # interference.tex 238-243, interference.tex 245-245
    statement: |2
      Next, for each unit $j$, we aggregate $\mu_{i;j}\left(\mathbf{a}^{(1:T)}\right)$ over a pre-specified set of $j$'s neighbors denoted as $\Omega_j(d)$, where $d$ is a specific value of the proximity metric. This leads to a linear mapping $\mu \left(\cdot; \Omega_j(d)\right)$ from the non-random vector $\big\{\mu_{i;j}\left(\mathbf{a}^{(1:T)}\right)\big\}_{i \in \mathcal{N}}$ to a real number:
      \vspace{-1em}
      \begin{align}\label{eq:AMRj}
      \mu \left(\big\{\mu_{i;j}\left(\mathbf{a}^{(1:T)}\right)\big\}_{i \in \mathcal{N}}; \Omega_j(d)\right) & \coloneqq \frac{\sum_{i=1}^N \mathbf{1}\{i \in \Omega_j(d)\}\mu_{i;j}\left(\mathbf{a}^{(1:T)}\right)}{|\Omega_j(d)|},\vspace{-0.5em}
      \end{align}
      where $\mathbf{1}\{\cdot\}$ is the indicator function and $|\Omega_j(d)| = \sum_{i=1}^N \mathbf{1}\{i \in \Omega_j(d)\}$ represents the number of units in $\Omega_j(d)$. The form of $\Omega_j(d)$ can be chosen by the researcher based on the type of spillover effects under study. In social networks, a natural choice is the $d$th-degree neighbors of each $j$: $\Omega_j(d) \coloneqq \{i \in \mathcal{N}: d_{ij} = d\}$. In spatial settings, one option is the ``circle average'' introduced by \citet{wang2020design}, where $d$ stands for any distance value and $\Omega_i(d)$ represents a ``doughnut'': $\{i \in \mathcal{N}: d - \kappa < d_{ij} \leq d\}$, with $\kappa$ being a fixed constant. In either case, the quantity defined in (\ref{eq:AMRj}) captures the expected response of unit $j$'s neighbors whose proximity to $i$ is (approximately) $d$ to $i$'s treatment history. With a slight abuse of terminology, we will refer to units belonging to $\Omega_j(d)$ as $j$'s $d$th-degree neighbors henceforth. When $d = 0$, $\Omega_j(d)$ only includes unit $j$ itself, and the quantity reduces to $Y_{j;j}\left(\mathbf{a}^{(1:T)}\right)$, unit $j$'s expected outcome given its own treatment history.
      In the top-left plot of Figure \ref{fig:space}, all the second-degree neighbors ($d=2$) of unit $42$ are marked in red. In the top-right plot, a specific unit $j$ is highlighted in red, while red circles indicate the range of $\Omega_j(d)$ (in the form of doughnuts with $\kappa = 1$) for $d \in \{0, 1, 2, 3\}$. Both $d$ and $\Omega_j(d)$ can be adapted to specific contexts. For example, $d$ may take discrete values indicating whether two units are from the same street or district, or represent traffic accessibility or even cultural proximity between units. $\Omega_j(d)$ may include all units within the proximity range of $d$, or be further restricted to units with specific covariate profiles to capture conditional effects.\footnote{These choices do impact statistical inference. We discuss this issue in Section \ref{large-sample-theory}.}  We discuss potential impacts of measurement error of $d$ in Section~\ref{extensions} and summarize choices of $d$ and $\Omega_j(d)$ in Section~\ref{app:exp} of the Supplementary Material. When the context is clear, we represent the value of $\mu(\cdot; \Omega_j(d))$ with $\mu_j(\cdot; d)$.
    inherits: []
    depends_on: ["Eq. (2)"]
    readings: []
  - label: "Eq. (4)"
    kind: "definition"
    source: "own"
    # interference.tex 249-253
    statement: |2
      Finally, by taking the average of $\mu_j \left(\big\{\mu_{i;j}\left(\mathbf{a}^{(1:T)}\right)\big\}_{i \in \mathcal{N}}; d\right)$ across all units in the sample, we obtain the \textbf{average marginalized response (AMR)}:
      \vspace{-1em}
      \begin{align}\label{eq:AMR}
      \mu\left(\mathbf{a}^{(1:T)};d\right) \coloneqq \frac{1}{N}\sum_{j=1}^N \mu_j \left(\Big\{\mu_{i;j}\left(\mathbf{a}^{(1:T)}\right)\Big\}_{i \in \mathcal{N}}; d\right).\vspace{-0.5em}
      \end{align}
    inherits: []
    depends_on: ["Eq. (3)"]
    readings: []
  - label: "Eq. (5)"
    kind: "result"
    source: "own"
    # interference.tex 254-259
    statement: |2
      Given a pre-specified range $\mathcal{D}$, the AMR can be defined for each $d \in \mathcal{D}$ and enables researchers to assess how spillover effects vary with proximity without making assumptions about their magnitude. For instance, we could set $\mathcal{D} = \{0, 1, 2, 3, 4\}$ if the goal is to test whether spillover effects only extend to one's third-degree neighbors. Moreover, the AMR at any $d$ depends only on the treatment history $\mathbf{a}^{(1:T)}$ and can therefore be represented by a saturated marginal structural model (MSM) when $T$ is not too large:
      \vspace{-1em}
      \begin{align}\label{eq3}
      \mu\left(\mathbf{a}^{(1:T)};d\right) = \mathbf{m}\left(\mathbf{a}^{(1:T)}\right)'\boldsymbol{\beta}(d).\vspace{-1em}
      \end{align}
      Here, $\mathbf{m}\left(\mathbf{a}^{(1:T)}\right)$ consists of indicators for the treatment status in each period and their interactions, and $\boldsymbol{\beta}(d)$ is a vector of parameters specific to $d$. When $d = 0$, Equation~(\ref{eq3}) resembles a classic MSM, where the parameters describe the direct effects of a unit's treatment histories on its own expected outcome. When $d > 0$, $\boldsymbol{\beta}(d)$ captures spillover effects generated by treatment histories on the expected outcome of the unit's $d$th-degree neighbors.\footnote{As in a conventional MSM, these quantities include the effects mediated through the time-varying confounders, represented by gray arrows in Figure \ref{fig:dag}.} $\{\boldsymbol{\beta}(d)\}_{d \in \mathcal{D}}$ thus provides a comprehensive view of both direct and spillover effects in the sample.
    inherits: []
    depends_on: ["Eq. (4)"]
    readings: []
  - label: "Table 1"
    kind: "result"
    source: "own"
    # interference.tex 264-275
    statement: |2
      \begin{table}[!t]
      \caption{Examples of AMR} \label{tab_ame}
        \begin{longtable}[]{@{}lcccc@{}}
        \toprule
        $\mathbf{a}^{1:2}$ & $(0, 0)$ & $(0, 1)$ & $(1, 0)$ & $(1, 1)$ \tabularnewline
        \midrule
        \endhead
        $AMR$ & $\mu\left((0, 0); d\right)$ & $\mu\left((0, 1); d\right)$ & $\mu\left((1, 0); d\right)$ & $\mu\left((1, 1); d\right)$ \tabularnewline
        Associated $\boldsymbol{\beta}(d)$ & $\beta_{0}(d)$ & $\beta_{0}(d) + \beta_{2}(d)$ & $\beta_{0}(d) + \beta_{1}(d)$ & $\beta_{0}(d) + \beta_{1}(d) + \beta_{2}(d) + \beta_{3}(d)$ \tabularnewline
        \bottomrule
        \end{longtable}
      \end{table}
    inherits: []
    depends_on: ["Eq. (4)", "Eq. (5)"]
    readings: []
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    # interference.tex 290-298
    statement: |2
      \begin{assumption}[Sequential exchangeability]\label{assum:si}
      \vspace{-1em}
      \[
        \Big\{Y_{i}\left(\mathbf{a}^{(1:T)}, \mathbf{A}_{\mathcal{N}\setminus \{j\}}^{(1:T)}\right), \mathbf{L}_{i}^{(t+1)}\left(\mathbf{a}^{(1:T)}, \mathbf{A}_{\mathcal{N}\setminus \{j\}}^{(1:T)}\right)\Big\} \perp A_{j}^{(t)} \mid \left(\mathbf{A}_{j}^{(1:(t-1))}, \mathbf{L}_{j}^{(1:t)}\right).\vspace{-1em}
      \]
      for any $i$, $j$, $t$, and $\mathbf{a}^{(1:T)}$.
      \end{assumption}

      Assumption~\ref{assum:si} states that for any unit $j$, its treatment status in period $t$, $A_{j}^{(t)}$, is independent to the distribution of any unit's potential outcomes or the potential values of time-varying confounders in period $t+1$---rather than just its own---conditional on its history of treatment assignment and time-varying confounders.\footnote{Our identification result only requires Assumption~\ref{assum:si} to hold for the potential outcomes. However, the broader formulation allows for the possibility of evaluating the assumption's validity through placebo tests, as discussed in Section~\ref{extensions}.} The assumption reduces to the familiar version in the absence of interference, where $Y_{i}\left(\mathbf{a}^{(1:T)}, \mathbf{A}_{\mathcal{N}\setminus \{j\}}^{(1:T)}\right) = Y_{i}\left(\mathbf{a}^{(1:T)}\right)$, $\mathbf{L}_{i}^{(t+1)}\left(\mathbf{a}^{(1:T)}, \mathbf{A}_{\mathcal{N}\setminus \{j\}}^{(1:T)}\right) = \mathbf{L}_{i}^{(t+1)}\left(\mathbf{a}^{(1:T)}\right)$, and units are independent from each other. Assumption~\ref{assum:si} is violated if the treatment assignment of unit $j$ depends on the history of another unit, thereby excluding any form of diffusion or dependence in treatment across units \citep{vanderweele2013social, savje-etal2018-unknown-interference}. This requirement is naturally satisfied in experiments and observational studies where a unit's treatment status is determined independently and commonly adopted in the literature \citep[e.g.,][]{liu2016inverse}. In such cases, Assumption~\ref{assum:si} holds even in the presence of ``contextual factors,'' where the confounders are correlated across units \citep{vanderweele2013social, egami2024identification},\footnote{A common example is sources of ``spatial confounding'' discussed in \citet{papadogeorgou2019adjusting} and \citet{reich2021review}.} or when contagion exists and the confounders affect another unit's outcome \citep{ogburn2017vaccines}. In Section~\ref{extensions}, we explore ways to extend the method to settings where treatment diffusion exists or treatment assignment is correlated across units.
    inherits: []
    depends_on: ["Eq. (1)", "Eq. (2)"]
    readings:
      - choice: "whether A_{N minus j} inside the potential outcome is the random vector the units realize"
        reading: "if it is, the display is exactly the independence the proof of Proposition 1 uses; if it is an independent draw, the display says nothing about dependence between treatments"
        evidence: "the display names Y_i(a, A_{N minus j}); the simulation, where propensities depend on lagged outcomes that include spillovers, says 'Sequential exchangeability is clearly satisfied in this setting', which fails under the realized reading"
      - choice: "whether the assumption excludes dependence of treatments across units"
        reading: "the prose says it does; the formal display does not (constant outcomes and confounders satisfy it under any design)"
        evidence: "'Assumption 1 is violated if the treatment assignment of unit j depends on the history of another unit', and in Extensions 'Assumption 1 implies A_i^(t) independent of A_j^(t) given V_N^(t)'"
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    # interference.tex 300-307
    statement: |2
      We assume that positivity always holds. Denoting $\left(\mathbf{A}_{j}^{(1:(t-1))}, \mathbf{L}_{j}^{(1:t)}\right)$ as $\mathbf{V}_{j}^{(t)}$, the assumption can be stated as:
      \begin{assumption}[Positivity]\label{assum:po}
      For any $j$ and $t$, there exists some $\eta > 0$ such that
      \vspace{-0.5em}
      $$
      1 - \eta < P\left(A_{j}^{(t)} = 1 \mid \mathbf{V}_{j}^{(t)}\right) < \eta.\vspace{-1em}
      $$
      \end{assumption}
    inherits: []
    depends_on: []
    readings:
      - choice: "the printed bounds 1 - eta < P < eta"
        reading: "eta < P < 1 - eta for one eta in (0, 1/2)"
        evidence: "the printed interval is empty for eta below 1/2; the text calls it positivity"
  - label: "Assumption 3"
    kind: "assumption"
    source: "own"
    # interference.tex 312-318
    statement: |2
      \begin{assumption}[No anticipation]\label{assum:na}
      For any treatment history $\mathbf{a}^{(1:T)}$ and $\tilde{\mathbf{a}}^{(1:T)}$ and any period $t$,
      \vspace{-1em}
      $$
      \mathbf{L}_{i}^{(t+1)}\left(\mathbf{a}^{(1:T)}\right) = \mathbf{L}_{i}^{(t+1)}\left(\tilde{\mathbf{a}}^{(1:T)}\right) \text{ if } \mathbf{a}^{(1:t)} = \tilde{\mathbf{a}}^{(1:t)}.
      $$
      \end{assumption}
    inherits: []
    depends_on: ["Eq. (1)"]
    readings: []
  - label: "Eq. (6)"
    kind: "definition"
    source: "own"
    # interference.tex 323-326
    statement: |2
      \vspace{-1em}
      \begin{align}\label{eq:to}
          \mu_j(d) = \mu\left(\big\{Y_{i}\big\}_{i \in \mathcal{N}};\Omega_j(d)\right) = \frac{\sum_{i=1}^N \mathbf{1}\{i \in \Omega_j(d)\}Y_{i}}{|\Omega_j(d)|},\vspace{-1em}
      \end{align}
    inherits: []
    depends_on: ["Eq. (3)"]
    readings: []
  - label: "Proposition 1"
    kind: "result"
    source: "own"
    # interference.tex 328-334
    statement: |2
      \begin{proposition}\label{thm:id}
      Under Assumptions~\ref{assum:si}-\ref{assum:na},
      \vspace{-1em}
      \begin{align}\label{eq:id}
          \mu\left(\mathbf{a}^{(1:T)};d\right) = \frac{1}{N} \sum_{j=1}^N \E\left[\frac{\mathbf{1}\{\mathbf{A}_j^{(1:T)} = \mathbf{a}^{(1:T)}\}\mu_j(d)}{e\left(\mathbf{A}_j^{(1:T)} = \mathbf{a}^{(1:T)}; \mathbf{V}_{j}^{(1:T)}\right)}\right]. \vspace{-1em}
      \end{align}
      \end{proposition}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Eq. (2)", "Eq. (4)", "Eq. (6)"]
    readings:
      - choice: "A_{N minus j} in the estimand mu_(i;j)(a)"
        reading: "the treatments the other units realize; the proposition then holds"
        evidence: "it makes Assumption 1 the step the proof takes. The alternatives are an independent draw ('generated independently from the policy'), under which the identity fails with confounder spillovers, and treatments that respond to a (the footnotes to Table 1), under which it holds in every sequential design"
  - label: "Eq. (7)"
    kind: "definition"
    source: "own"
    # interference.tex 331-333
    statement: |2
      \begin{align}\label{eq:id}
          \mu\left(\mathbf{a}^{(1:T)};d\right) = \frac{1}{N} \sum_{j=1}^N \E\left[\frac{\mathbf{1}\{\mathbf{A}_j^{(1:T)} = \mathbf{a}^{(1:T)}\}\mu_j(d)}{e\left(\mathbf{A}_j^{(1:T)} = \mathbf{a}^{(1:T)}; \mathbf{V}_{j}^{(1:T)}\right)}\right]. \vspace{-1em}
      \end{align}
    inherits: []
    depends_on: ["Proposition 1"]
    readings: []
  - label: "Eq. (8)"
    kind: "definition"
    source: "own"
    # interference.tex 336-342
    statement: |2
      As in the classic case, these identification results suggest that $\boldsymbol{\beta}(d)$ can be estimated using IPW. Specifically, we rely on the weighted least squares (WLS) algorithm to obtain:
      \vspace{-1em}
      \begin{align}\label{eq:estr}
          \hat{\boldsymbol{\beta}}(d) = \arg \min_{\boldsymbol{\beta}(d)} \sum_{j = 1}^N w_j \left(\mu_j(d) - \mathbf{m}\left(\mathbf{A}_j^{(1:T)}\right)'\boldsymbol{\beta}(d)\right)^2,\vspace{-1em}
      \end{align}
      where $w_j = \frac{\prod_{s=1}^T P\left(A_{j}^{(s)} \mid \mathbf{A}_{j}^{(1:(s-1))}\right)}{e\left(\mathbf{A}_{j}^{(1:T)}; \mathbf{V}_{j}^{(1:T)}\right)}$ is the stabilized weight \citep{cole2008constructing}. If $e\left(\mathbf{A}_{j}^{(1:T)}; \mathbf{V}_{j}^{(1:T)}\right)$ is unknown, as in observational studies, then we replace it with an estimate in $w_j$. In the following section, we show that this estimator possesses desirable large-sample properties, such as consistency and asymptotic normality, under mild restrictions on the dependence across units caused by interference. When $d = 0$, $\mu_j(d) = Y_j$, and Equation~(\ref{eq:estr}) becomes the classic estimator in the absence of interference. Therefore, results from the classic estimator can be seen as estimated effects for the AMR defined at $0$.
    inherits: []
    depends_on: ["Eq. (5)", "Eq. (6)"]
    readings:
      - choice: "whether the stabilizing numerator P(A_j^(s) | A_j^(1:(s-1))) is the same function for all units"
        reading: "pooled over units (the usual Cole-Hernan numerator)"
        evidence: "the text cites Cole and Hernan's stabilized weight; the subscript j would also allow a unit-specific function"
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    # interference.tex 382-389
    statement: |2
      We restrict the dependence in $Y_i$ by assuming \textit{approximate neighborhood interference} (ANI) introduced in \citet{leung2022causal}. Let unit $i$'s \(p\)-neighborhood in $\mathcal{G}_N$ be defined as $\mathcal{N}_{\mathcal{G}_N}(i, p) = \{j \in \mathcal{N}: d_{ij} \leq p\}$, the set of units whose proximity to $i$ does not exceed $p$. We denote an independent copy of the treatment history outside \(i\)'s \(p\)-neighborhood as \(\mathbf{A}^{(1:T)}_{i,p} = \left(\mathbf{A}^{(1:T)}_{\mathcal{N}_{\mathcal{G}_N}(i, p)}, \tilde{\mathbf{A}}^{(1:T)}_{\mathcal{N}_N \setminus\mathcal{N}_{\mathcal{G}_N}(i, p)}\right)\). We then impose the following assumption:

      \begin{assumption}[Approximate Neighborhood Interference]\label{assum:ani}
      \vspace{-1em}
      \[
        \max_{i \in \mathcal{N}_N} E\Bigg|Y_{i}\left(\mathbf{A}^{(1:T)}_{\mathcal{N}_N}\right) - Y_{i}\left(\mathbf{A}^{(1:T)}_{i,p}\right) \Bigg| \leq \theta_{N,p},
        \] where \(\sup_N \theta_{N,p} \rightarrow 0\) as \(p \rightarrow \infty\).\vspace{-0.5em}
      \end{assumption}
    inherits: []
    depends_on: ["Eq. (1)"]
    readings: []
  - label: "Assumption 5"
    kind: "assumption"
    source: "own"
    # interference.tex 406-413
    statement: |2
      \begin{assumption}[Bounded potential outcomes]\label{assum:bpo}
      There exists a constant $\tilde y < \infty$ such that
      \vspace{-1em}
      $$
      \bigg|Y_{i}\left(\mathbf{a}^{(1:T)}_{\mathcal{N}_N}\right)\bigg| \leq \tilde y\vspace{-1em}
      $$
      for all units $i$ and any treatment history $\mathbf{a}^{(1:T)}$.
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 6"
    kind: "assumption"
    source: "own"
    # interference.tex 415-421
    statement: |2
      \begin{assumption}[Consistent estimation of the propensity score]\label{assum:nui}
      Either the propensity score is known, or there exists an estimator $\hat e\left(\mathbf{A}_{j}^{(1:T)} = \mathbf{A}^{(1:T)}; \mathbf{V}_{j}^{(1:T)}\right)$ such that
      \vspace{-1em}
      $$
      \sqrt N \left(\hat e\left(\mathbf{A}_{j}^{(1:T)} = \mathbf{A}^{(1:T)}; \mathbf{V}_{j}^{(1:T)}\right) - e\left(\mathbf{A}_{j}^{(1:T)} = \mathbf{A}^{(1:T)}; \mathbf{V}_{j}^{(1:T)}\right)\right) = O_P\left(1\right).
      $$
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    # interference.tex 423-431
    statement: |2
      We denote the normalized variance of $\hat{\boldsymbol{\beta}}(d)$, $N \times \Var\left[\hat{\boldsymbol{\beta}}(d)\right]$, as $\Sigma_N(d)$ and define $\tilde \theta_{N,p}(d) = \theta_{N,\lfloor p /2\rfloor}\mathbf{1}\{p > 2d\} + \mathbf{1}\{p \leq 2d\}$, where $\lfloor \cdot \rfloor$ means rounding down to the nearest integer. $\tilde \theta_{N,p}(d)$ captures the dependence in both $\mathbf{Z}_i(d)$ and $Y_i$. We now present the main result on the large-sample properties of $\hat{\boldsymbol{\beta}}(d)$:
      \begin{theorem}\label{thm:IPTW-asym}
      Under Assumptions \ref{assum:si}-\ref{assum:nui}, if there exist $\epsilon > 0$ and a sequence $\{q_N\}$ that grows with $N$ such that
      \vspace{-1em}
      $$
        \frac{N^{\frac{3}{2}}}{\Sigma_{N}^{\frac{1}{2}}(d)}\tilde \theta_{N, q_N}^{1-\epsilon}(d) \to 0, \frac{1}{\sqrt N\Sigma_{N}^{\frac{3}{2}}(d)}M_{N}(q_N, 2) \to 0, \frac{1}{N^2\Sigma_{N}^2(d)}\sum_{p=0}^N |\mathcal{H}_{N}(p, q_N)|\tilde\theta_{N,p}^{1-\epsilon}(d) \to 0,\vspace{-1em}
      $$
      then $\left(\Sigma_N(d)\right)^{-\frac{1}{2}} \sqrt N \left(\hat{\boldsymbol{\beta}}(d) - \boldsymbol{\beta}(d)\right) \to N\left(0, \mathbf{I}\right)$ as $N \to \infty$.
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6"]
    depends_on: ["Eq. (5)", "Eq. (8)"]
    readings:
      - choice: "Sigma_N^(1/2) in the conditions, for a matrix Sigma_N"
        reading: "the normalized variance of one scalar contrast"
        evidence: "the conditions divide by powers of Sigma_N; the proof applies the Cramer-Wold device to scalar sums"
      - choice: "the set H_N(p, q), printed with j' in N(i, q) and j' in N(j, q)"
        reading: "i' in N(i, q) and j' in N(j, q)"
        evidence: "as printed i' is free, |H_N(0, q)| is at least N^2, and condition 3 cannot hold with Sigma_N bounded; Kojevnikov, Marmer, and Song use the second form. The Lean example meets condition 3 under both"
      - choice: "whether treatments may depend on other units' histories through confounders"
        reading: "yes, as long as the display of Assumption 1 holds"
        evidence: "Section 2: 'Both the outcome variable and time-varying confounders are functions of the full treatment histories of all the N units'; the proof of Theorem 1 says L_i^(T) and L_j^(T) are dependent for that reason. The prose after Assumption 1 says the opposite"
  - label: "Eq. (9)"
    kind: "definition"
    source: "own"
    # interference.tex 451-457
    statement: |2
      Let $\hat{\boldsymbol{\varepsilon}}_{Y}(d) = (\hat{\boldsymbol{\varepsilon}}_{Y1}(d), \hat{\boldsymbol{\varepsilon}}_{Y2}(d), \dots, \hat{\boldsymbol{\varepsilon}}_{YN}(d))'$, and consider the following matrix of weights based on the uniform kernel:\footnote{Both \citet{leung2022causal} and \citet{gao2023causal} find that the uniform kernel performs better than alternatives in practice.} $\mathbf{K}_{\bar d_N} = \big\{\mathbf{1}\{d_{ij} \leq \bar d_N\}\big\}_{N \times N}$. Then, the HAC variance estimator in our setting takes the form:
      \vspace{-1em}
      \begin{align}\label{eq:hac}
          \hat \Sigma(d) = N \left(\mathbf{M}'\mathbf{W}\mathbf{M}\right)^{-1}\left(\hat{\boldsymbol{\varepsilon}}'_{Y}(d)\mathbf{K}_{\bar d_N}\hat{\boldsymbol{\varepsilon}}_{Y}(d)\right)\left(\mathbf{M}'\mathbf{W}\mathbf{M}\right)^{-1}.
      \end{align}

      The second challenge is that the variance estimator may not be conservative for $\Sigma_N(d)$ due to the covariance in treatment effects when interference is present, as demonstrated in both \citet{leung2022causal} and \citet{wang2020design}. We solve this problem by adopting the proposal in \citet{gao2023causal}. Since $\mathbf{K}_{\bar d_N}$ is symmetric, it admits an eigenvalue decomposition of the form $\mathbf{Q}_N\Lambda_N\mathbf{Q}_N$, where $\mathbf{Q}_N$ is the matrix of eigenvectors and $\Lambda_N$ is a diagonal matrix of eigenvalues. \citet{gao2023causal} propose replacing $\mathbf{K}_{\bar d_N}$ in Equation~(\ref{eq:hac}) with $\mathbf{K}_{\bar d_N}^{+} = \mathbf{Q}_N\max\{\Lambda_N, 0\}\mathbf{Q}_N$, with the maximum taken element-wise. The modified HAC variance estimator can be expressed as
    inherits: []
    depends_on: ["Eq. (8)"]
    readings: []
  - label: "Eq. (10)"
    kind: "definition"
    source: "own"
    # interference.tex 457-461
    statement: |2
      The second challenge is that the variance estimator may not be conservative for $\Sigma_N(d)$ due to the covariance in treatment effects when interference is present, as demonstrated in both \citet{leung2022causal} and \citet{wang2020design}. We solve this problem by adopting the proposal in \citet{gao2023causal}. Since $\mathbf{K}_{\bar d_N}$ is symmetric, it admits an eigenvalue decomposition of the form $\mathbf{Q}_N\Lambda_N\mathbf{Q}_N$, where $\mathbf{Q}_N$ is the matrix of eigenvectors and $\Lambda_N$ is a diagonal matrix of eigenvalues. \citet{gao2023causal} propose replacing $\mathbf{K}_{\bar d_N}$ in Equation~(\ref{eq:hac}) with $\mathbf{K}_{\bar d_N}^{+} = \mathbf{Q}_N\max\{\Lambda_N, 0\}\mathbf{Q}_N$, with the maximum taken element-wise. The modified HAC variance estimator can be expressed as
      \vspace{-1em}
      \begin{align}\label{eq:hac-gd}
          \hat \Sigma^{+}(d) = N \left(\mathbf{M}'\mathbf{W}\mathbf{M}\right)^{-1}\left(\hat{\boldsymbol{\varepsilon}}'_{Y}(d)\mathbf{K}_{\bar d_N}^{+}\hat{\boldsymbol{\varepsilon}}_{Y}(d)\right)\left(\mathbf{M}'\mathbf{W}\mathbf{M}\right)^{-1}.\vspace{-1em}
      \end{align}
    inherits: []
    depends_on: ["Eq. (9)"]
    readings: []
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    # interference.tex 463-482
    statement: |2
      To establish the large-sample properties of the variance estimator, we define the following two quantities:
      \vspace{-1em}
      \[
      \mathcal{N}_{\mathcal{G}_{N}}^{\partial}(i, p) = \{j \in \mathcal{N}_N: d_{ij} = p\},\mathcal{J}_{N}\left(p, \bar d_N\right) = \sum_{i=1}^N \sum_{j=1}^N \mathbf{1}\{d_{ij} = p\} \sum_{k=1}^N \left|K_{\bar d_N, ik}\right| \sum_{l=1}^N \left|K_{\bar d_N, jl}\right|.\vspace{-1em}
      \]
      Here, $\mathcal{N}_{\mathcal{G}_{N}}^{\partial}(i, p)$ represents the set of unit $i$'s neighbors whose proximity to $i$ is exactly $p$.\footnote{This set coincides with $\Omega_i(p)$ when the latter is defined as unit $i$'s $p$th-degree neighbors.} $\mathcal{J}_{N}\left(p, \bar d_N\right)$ can also be expressed as $\{(i, j, i', j'): j' \in \mathcal{N}_{\mathcal{G}_N}(i, q), \, j' \in \mathcal{N}_{\mathcal{G}_N}(j, q), \, d_{ij} = p\}$, which generalizes $\mathcal{H}_{N}(p, q)$ defined above.

      We further define $\mathbf{K}_{\bar d_N}^{-} = \mathbf{Q}_N\min|\{\Lambda_N, 0\}|\mathbf{Q}_N$. It follows that $\mathbf{K}_{\bar d_N}^{+} = \mathbf{K}_{\bar d_N} + \mathbf{K}_{\bar d_N}^{-}$ and $\quad M_{N}\left(\bar d_N, k\right) = \frac{1}{N}\sum_{i=1}^N \left|\sum_{j=1}^N K_{\bar d_N, ij}\right|^k$, where $K_{\bar d_N, ij}$ denotes the $(i,j)$th entry of $\mathbf{K}_{\bar d_N}$. Analogously, we define $M_{N}^{-}\left(\bar d_N, k\right)$ and $\mathcal{J}_{N}^{-}\left(p, \bar d_N\right)$ as counterparts to $M_{N}\left(\bar d_N, k\right)$ and $\mathcal{H}_{N}\left(p, \bar d_N\right)$, respectively, using the entries of $\mathbf{K}_{\bar d_N}^{-}$. We then have the following result:
      \begin{theorem}\label{thm:hac}
      Under Assumptions \ref{assum:si}-\ref{assum:nui}, if
      \vspace{-1em}
      $$
      \begin{aligned}
          & \sum_{p = 0}^N \mathcal{N}_{\mathcal{G}_{N}}^{\partial}(i, p)\tilde \theta_{N, \bar d_N}^{1-\varepsilon}(d) = O(1), M_{N}\left(\bar d_N, 1\right) = O(N^{\frac{1}{2}}), M_{N}^{-}\left(\bar d_N, 1\right) = O(N^{\frac{1}{2}}), \\
          & M_{N}\left(\bar d_N, 2\right) = O(N), M_{N}^{-}\left(\bar d_N, 2\right) = O(N), \sum_{p = 0}^N \mathcal{J}_{N}(p, \bar d_N)\tilde \theta_{N, \bar d_N}(d) = O(N^2), \\
          & \text{and } \sum_{p = 0}^N \mathcal{J}^{-}_{N}(p, \bar d_N)\tilde \theta_{N, \bar d_N}(d) = O(N^2),\vspace{-1em}
      \end{aligned}
      $$
      then $\lim_{N \to \infty} \hat \Sigma^{+}(d) \succeq \Sigma(d)$.
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6"]
    depends_on: ["Eq. (9)", "Eq. (10)", "Theorem 1"]
    readings:
      - choice: "the sums over p of terms in theta-tilde with the fixed index d-bar_N"
        reading: "theta-tilde at p"
        evidence: "with the fixed index nothing in the factor depends on p; the matching condition of Theorem 1 uses p. The Lean example meets both, since theta-tilde at d-bar_N is zero"
      - choice: "the limit of Sigma-hat-plus and the ordering with Sigma"
        reading: "for each contrast c, c' Sigma-hat-plus c is at least c' Sigma_N c up to a term that vanishes in probability"
        evidence: "the estimator is random and Sigma_N is a sequence; the text calls the estimator conservative"
  - label: "Eq. (A.1)"
    kind: "assumption"
    source: "own"
    # SM_combined.tex 6-15
    statement: |2
      \subsection{Structural Equations under the Identification Assumptions} \label{app:inter}
      Under Assumptions~\ref{assum:si}-\ref{assum:na} in the main text, the relationships among variables in our framework can be represented by the following structural equations:
      $$
      \begin{aligned}\label{eq:se}
          & \mathbf{L}_{i}^{(t)} = f_{\mathbf{L}}\left(\mathbf{A}_{\mathcal{N}_{\mathcal{G}_N}(i)}^{1:(t-1)}, \mathbf{L}_{\mathcal{N}_{\mathcal{G}_N}(i)}^{1:(t-1)}, \varepsilon_{\mathbf{L}i}^{(t)}\right), \\
          & A_{i}^{(t)} = f_A\left(\mathbf{A}_i^{(1:(t-1))}, \mathbf{L}_{i}^{(1:t)}, \varepsilon_{{A}i}^{(t)}\right), \\
          & Y_{i} = f_{Y}\left(\mathbf{A}_{\mathcal{N}_{\mathcal{G}_N}(i)}^{(1:T)}, \mathbf{L}_{\mathcal{N}_{\mathcal{G}_N}(i)}^{(1:T)}, \varepsilon_{Yi}\right), \\
          & \varepsilon_{Ai}^{(t)} \perp \varepsilon_{Aj}^{(t)}, \text{ and } \left(\varepsilon_{Yi}, \varepsilon_{\mathbf{L}i}^{(t+1)}, \mathbf{A}_i^{(1:T)}, \mathbf{L}_{i}^{(1:T)}\right) \perp \varepsilon_{Aj}^{(t)} \mid \left(\mathbf{A}_j^{(1:(t-1))}, \mathbf{L}_{j}^{(1:t)}\right) \text{ for any } i,j,t.
      \end{aligned}
      $$
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: []
    readings:
      - choice: "the label: the display is unnumbered"
        reading: "'Eq. (A.1)' is this display in Appendix A.1"
        evidence: "its \\label{eq:se} sits in a $$ display, so it takes the subsection number A.1"
  - label: "Eq. (11)"
    kind: "definition"
    source: "own"
    # SM_combined.tex 20-25
    statement: |2
      Let's denote the collection $\left(\varepsilon_{\mathbf{L},\mathcal{i}}^{(1:T)}, \varepsilon_{Y,\mathcal{i}}\right)$ as $\mathbf{F}_{i}^{(1:T)}$ and expectation over $\mathbf{F}_{i}^{(1:T)}$ as $\mathbb{E}[\cdot]$. Analyses in the main text are conditional on $\mathbf{F}_{i}^{(1:T)}$, with the expectation $\E[\cdot] = \E\left[\cdot \mid \mathbf{F}_{i}^{(1:T)}\right]$. It is worth noting that $\E\left[Y_{i;j}\left(\mathbf{a}^{(1:T)}\right) \mid \mathbf{F}_{i}^{(1:T)}, \mathbf{F}_{j}^{(1:T)}\right] = \E\left[Y_{i;j}\left(\mathbf{a}^{(1:T)}\right) \mid \mathbf{F}_{i}^{(1:T)}\right]$ by definition. We can further marginalize $Y_{i;j}\left(\mathbf{a}^{(1:T)}\right)$ each AMR over $\mathbf{F}_{i}^{(1:T)}$ and obtain
      \vspace{-1em}
      \begin{align}\label{eq:PAMR}
      & \mu^{*}\left(\mathbf{a}^{(1:T)};d\right) \coloneqq \frac{1}{N}\sum_{j=1}^N \mu_j \left(\Big\{\mathbb{E}\left[Y_{i;j}\left(\mathbf{a}^{(1:T)}\right)\right]\Big\}_{i \in \mathcal{N}}; d\right), \\
      & \mu^{*}\left(\mathbf{a}^{(1:T)};d\right) = \mathbf{m}\left(\mathbf{a}^{(1:T)}\right)'\boldsymbol{\beta}^{*}(d).\vspace{-1em}
      \end{align}
    inherits: []
    depends_on: ["Eq. (4)"]
    readings: []
  - label: "Appendix A.2"
    kind: "result"
    source: "own"
    # SM_combined.tex 30-68
    statement: |2
      Consider the utilitarian welfare function: $W = \frac{1}{N} \sum_{i = 1}^N \E\left[Y_{i}\left(\mathbf{A}_{\mathcal{N}}^{(1:T)}\right)\right]$,
      and assume that the treatment assignment policy in period $t$ is governed by a parameter $\gamma_t$: $P\left(A_{j}^{(t)} = 1 \mid \mathbf{V}_{j}^{(t)}\right) = g\left(\mathbf{V}_{j}^{(t)};\gamma_t\right)$. Then, we have
      $$
      \begin{aligned}
          & \E\left[Y_{i}\left(\mathbf{A}_{\mathcal{N}}^{(1:T)}\right)\right] = \E\left[\E\left[Y_{i}\left(\mathbf{A}_{\mathcal{N}}^{(1:T)}\right) \mid \mathbf{V}_{j}^{(t)}\right]\right] \\
          = & \E\left[\sum_{a_{j}^{(t)} \in \{0,1\}} \E\left[Y_{i}\left(a_{j}^{(t)}, \mathbf{A}_{j}^{(1:(t-1), (t+1):T)}, \mathbf{A}_{\mathcal{N}\setminus \{j\}}^{(1:T)}\right) \mid \mathbf{V}_{j}^{(t)}, A_{j}^{(t)} = a_{j}^{(t)}\right]P\left(A_{j}^{(t)} = a_{j}^{(t)} \mid \mathbf{V}_{j}^{(t)}\right)\right].
      \end{aligned}
      $$
      Using the fact that $P\left(A_{j}^{(t)} = 0 \mid \mathbf{V}_{j}^{(t)}\right) + P\left(A_{j}^{(t)} = 1 \mid \mathbf{V}_{j}^{(t)}\right) = 1$, we know that
      $$
      \begin{aligned}
         & \frac{\partial \E\left[Y_{i}\left(\mathbf{A}_{\mathcal{N}}^{(1:T)}\right)\right]}{\partial P\left(A_{j}^{(t)} = 1 \mid \mathbf{V}_{j}^{(t)}\right)} = \E\left[Y_{i}\left(1, \mathbf{A}_{j}^{(1:(t-1), (t+1):T)}, \mathbf{A}_{\mathcal{N}\setminus \{j\}}^{(1:T)}\right)\right] - \E\left[Y_{i}\left(0, \mathbf{A}_{j}^{(1:(t-1), (t+1):T)}, \mathbf{A}_{\mathcal{N}\setminus \{j\}}^{(1:T)}\right)\right].
      \end{aligned}
      $$
      Then, for any two period $t' < t$, we can similarly obtain
      $$
      \begin{aligned}
         & \frac{\partial^T \E\left[Y_{i}\left(\mathbf{A}_{\mathcal{N}}^{(1:T)}\right)\right]}{\partial P\left(\mathbf{A}_{j}^{(t')} = 1 \mid \mathbf{V}_{j}^{(t')}\right)\dots\partial P\left(\mathbf{A}_{j}^{(t)} = 1 \mid \mathbf{V}_{j}^{(t)}\right)} \\
         = & \sum_{\mathbf{a}^{(t':t)} \in \mathcal{A}^{(s:t)}} (-1)^{t - \sum_{s=t'}^t a^{(s)}} \E\left[Y_{i}\left(\mathbf{a}^{(t':t)}, \mathbf{A}_{j}^{(1:t',t:T)}, \mathbf{A}_{\mathcal{N} \setminus \{j\}}^{(1:T)}\right)\right].
      \end{aligned}
      $$
      Averaging units in the sample, we can see that
      $$
      \begin{aligned}
         & \sum_{j=1}^N \frac{\partial^T W}{\partial P\left(\mathbf{A}_{j}^{(t')} = 1 \mid \mathbf{V}_{j}^{(t')}\right)\dots\partial P\left(\mathbf{A}_{j}^{(t)} = 1 \mid \mathbf{V}_{j}^{(t)}\right)} \\
         = & \frac{1}{N} \sum_{j=1}^N \sum_{i = 1}^N \sum_{\mathbf{a}^{(t':t)} \in \mathcal{A}^{(t':t)}} (-1)^{t - \sum_{s=t'}^t a^{(s)}} \E\left[Y_{i}\left(\mathbf{a}^{(t':t)}, \mathbf{A}_{j}^{(1:t',t:T)}, \mathbf{A}_{\mathcal{N} \setminus \{j\}}^{(1:T)}\right)\right] \\
         = & \sum_{\mathbf{a}^{(t':t)} \in \mathcal{A}^{(t':t)}} (-1)^{t - \sum_{s=t'}^t a^{(s)}} \sum_{d \in \mathcal{D}}\frac{1}{N} \sum_{j=1}^N  \sum_{i = 1}^N   \mathbf{1}\{d_{ij} \in \Omega_j(d)\}\E\left[Y_{i}\left(\mathbf{a}^{(t':t)}, \mathbf{A}_{j}^{(1:t',t:T)}, \mathbf{A}_{\mathcal{N} \setminus \{j\}}^{(1:T)}\right)\right] \\
         = & \sum_{\mathbf{a}^{(t':t)} \in \mathcal{A}^{(t':t)}} (-1)^{t - \sum_{s=t'}^t a^{(s)}} \sum_{d \in \mathcal{D}} \frac{1}{N} \sum_{j=1}^N \mu_j \left(\Big\{Y_{i;j}\left(\mathbf{a}^{(t':t)}\right)\Big\}_{i \in \mathcal{N}}; d\right)|\Omega_j(d)| \\
         \to & \sum_{\mathbf{a}^{(t':t)} \in \mathcal{A}^{(t':t)}} (-1)^{t - \sum_{s=t'}^t a^{(s)}} \sum_{d \in \mathcal{D}} \mu\left(\mathbf{a}^{(t':t)};d\right)| \Omega(d) |.
      \end{aligned}
      $$
      Finally, consider the policy parameters $(\gamma_1, \dots, \gamma_T)$, we have
      $$
      \begin{aligned}
         & \sum_{j=1}^N \frac{\partial^T W}{\partial \gamma_{t'}\dots\partial \gamma_t} = \sum_{j=1}^N \frac{\partial^T W}{\partial P\left(\mathbf{A}_{j}^{(t')} = 1 \mid \mathbf{V}_{j}^{(t)}\right)\dots\partial P\left(\mathbf{A}_{j}^{(t)} = 1 \mid \mathbf{V}_{j}^{(t)}\right)} \prod_{s=t'}^t \frac{\partial P\left(\mathbf{A}_{j}^{(s)} = 1 \mid \mathbf{V}_{j}^{(s)}\right)}{\partial \gamma_t} \\
         = & \sum_{\mathbf{a}^{(t':t)} \in \mathcal{A}^{(t':t)}} (-1)^{t - \sum_{s=t'}^t a^{(s)}} \sum_{d \in \mathcal{D}} \tilde \mu\left(\mathbf{a}^{(t':t)};d\right),
      \end{aligned}
      $$
      where $\tilde \mu\left(\mathbf{a}^{(t':t)};d\right) = \frac{1}{N} \sum_{j=1}^N \mu_j \left(\Big\{Y_{i;j}\left(\mathbf{a}^{(t':t)}\right)\Big\}_{i \in \mathcal{N}}; d\right)| \Omega_j(d) |\prod_{s=t'}^t \frac{\partial P\left(\mathbf{A}_{j}^{(s)} = 1 \mid \mathbf{V}_{j}^{(s)}\right)}{\partial \gamma_s}$ is a re-weighted AMR conditional on the treatment history from period $t'$ to period $t$. In particular, when $g\left(\mathbf{V}_{j}^{(t)};\gamma_t\right) = \gamma_t$ and $|\Omega_j(d)| = |\Omega(d)| + o(1)$, the expression above can be approximated by $\sum_{\mathbf{a}^{(t':t)} \in \mathcal{A}^{(t':t)}} (-1)^{t - \sum_{s=t'}^t a^{(s)}} \sum_{d \in \mathcal{D}} \mu\left(\mathbf{a}^{(t':t)};d\right)| \Omega(d) |$. This result suggests that any partial derivative of the welfare function with regards to the policy parameters can be approximated by a linear combination of the (reweighted) sums of AMRs across proximity levels. Therefore, even though the AMRs do not identify optimal policies, they are informative about the directions of policy changes that improve welfare \citep{hu2022average, viviano2020policy}.
    inherits: []
    depends_on: ["Eq. (2)", "Eq. (3)", "Eq. (4)"]
    readings:
      - choice: "the step from the sum over all i to the sum over d in D of the sum over Omega_j(d)"
        reading: "the sets Omega_j(d), d in D, partition the units"
        evidence: "the displayed equality is false in general otherwise; no partition condition is stated where D or Omega_j(d) is introduced"
  - label: "Assumption A.1"
    kind: "assumption"
    source: "own"
    # SM_combined.tex 127-133
    statement: |2
      \begin{assumption}[Sequential exchangeability with treatment diffusion]\label{assum:si1}
      \vspace{-1em}
      \[
        \Big\{Y_{i}\left(\mathbf{a}^{(1:T)}, \mathbf{A}_{\mathcal{N}\setminus \{j\}}^{(1:T)}\right), \mathbf{L}_{i}^{(t+1)}\left(\mathbf{a}^{(1:T)}, \mathbf{A}_{\mathcal{N}\setminus \{j\}}^{(1:T)}\right)\Big\} \perp A_{j}^{(t)} \mid \left(\mathbf{A}_{\{j\} \cup \mathcal{N}_{\mathcal{G}_N}(j, p)}^{(1:(t-1))}, \mathbf{L}_{\{j\} \cup \mathcal{N}_{\mathcal{G}_N}(j, p)}^{(1:(t-1))}\right).\vspace{-1em}
      \]
      for any $i$, $j$, $t$, $\mathbf{a}^{(1:T)}$, and known $p$.
      \end{assumption}
    inherits: []
    depends_on: ["Assumption 1"]
    readings: []
  - label: "Assumption A.2"
    kind: "assumption"
    source: "own"
    # SM_combined.tex 142-147
    statement: |2
      \begin{assumption}[Design mixing and design separation]\label{assum:des}
      $$
      \alpha_{INT, t} = o(N), \alpha_{EXT, t} = o(N),
      $$
      for any period $t$.
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []
  - label: "Appendix A.3"
    kind: "definition"
    source: "own"
    # SM_combined.tex 151-166
    statement: |2
      \paragraph*{Marginal Structural Models with a Large $T$}
      When $T$ is large, we can consider summarizing the effects of any treatment history using a statistic $\mathcal{T}\left(\mathbf{a}^{(1:T)}\right)$. A common choice is the number of periods under treatment: $\mathcal{T}\left(\mathbf{a}^{(1:T)}\right) = \sum_{t=1}^T a^{(t)}$. We then define AMRs for each $d$ and each possible value $\mathcal{T}$ of $\mathcal{T}\left(\mathbf{a}^{(1:T)}\right)$:
      $$
      \begin{aligned}
          & Y_{i;j}\left(\mathcal{T}\right) \coloneqq \E\left[Y_{i}\left(\mathcal{T}\left(\mathbf{A}_j^{(1:T)}\right)=\mathcal{T}; \mathbf{A}_{\mathcal{N}\setminus \{j\}}^{(1:T)}\right)\right], \\
          & \mu \left(\big\{Y_{i;j}\left(\mathcal{T}\right)\big\}_{i \in \mathcal{N}}; \Omega_j(d)\right) \coloneqq \frac{\sum_{i=1}^N \mathbf{1}\{i \in \Omega_j(d)\}Y_{i;j}\left(\mathcal{T}\right)}{|\Omega_j(d)|}, \\
          & \mu\left(\mathcal{T};d\right) \coloneqq \frac{1}{N}\sum_{j=1}^N \mu_j \left(\big\{Y_{i;j}\left(\mathcal{T}\right)\big\}_{i \in \mathcal{N}}; d\right).
      \end{aligned}
      $$
      As $\mu\left(\mathcal{T};d\right)$ only depends on $\mathcal{T}$, we can summarize all its possible values using a saturated MSM:
      $$
      \begin{aligned}
      \mu\left(\mathcal{T};d\right) = \mathbf{m}\left(\mathcal{T}\right)'\beta(d).
      \end{aligned}
      $$
      By the same logic, each $\mu\left(\mathcal{T};d\right)$ can be identified under Assumption~\ref{assum:si}, and we can estimate $\beta(d)$ using the WLS estimator.
    inherits: ["Assumption 1"]
    depends_on: ["Eq. (3)", "Eq. (4)"]
    readings: []
  - label: "Assumption A.3"
    kind: "assumption"
    source: "own"
    # SM_combined.tex 169-177
    statement: |2
      \begin{assumption}[Approximate Neighborhood Interference in Two Dimensions]\label{assum:ani1}
      \vspace{-1em}
      \[
      \begin{aligned}
        & \max_{i \in \mathcal{N}_N} E\Bigg|Y_{i}\left(\mathbf{A}^{(1:T)}_{\mathcal{N}_N}\right) - Y_{i}\left(\mathbf{A}^{(1:T),s}_{\mathcal{N}_N}\right) \Bigg| \leq \theta_{T,s}, \\
        & \max_{i \in \mathcal{N}_N} E\Bigg|Y_{i}\left(\mathbf{A}^{((T-s+1):T)}_{\mathcal{N}_N}\right) - Y_{i}\left(\mathbf{A}^{((T-s+1):T)}_{i,p}\right) \Bigg| \leq \theta_{N,p},
      \end{aligned}
        \] where \(\sup_T \theta_{T,s} \rightarrow 0\) as \(s \rightarrow \infty\) and \(\sup_N \theta_{N,p} \rightarrow 0\) as \(p \rightarrow \infty\).\vspace{-1em}
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma B.1"
    kind: "result"
    source: "own"
    # SM_combined.tex 217-226
    statement: |2
      \begin{lemma}\label{lemma:ind-A}
      Under Assumption 1,
      $$
      \begin{aligned}
      & \E\left[\frac{f\left(\mathbf{A}_i^{(1:T)}\right) f\left(\mathbf{A}_j^{(1:T)}\right)}{e\left(\mathbf{A}_{i}^{(1:T)} = \mathbf{A}^{(1:T)}; \mathbf{V}_{j}^{(1:T)}\right)e\left(\mathbf{A}_{j}^{(1:T)} = \mathbf{A}^{(1:T)}; \mathbf{V}_{j}^{(1:T)}\right)} \right] \\
      = & \E\left[\frac{f\left(\mathbf{A}_i^{(1:T)}\right) }{e\left(\mathbf{A}_{i}^{(1:T)} = \mathbf{A}^{(1:T)}; \mathbf{V}_{j}^{(1:T)}\right)} \right]\E\left[\frac{f\left(\mathbf{A}_j^{(1:T)}\right) }{e\left(\mathbf{A}_{j}^{(1:T)} = \mathbf{A}^{(1:T)}; \mathbf{V}_{j}^{(1:T)}\right)} \right]
      \end{aligned}
      $$
      for any function $f(\cdot)$ and units $i, j \in \mathcal{N}_N$ and $i \neq j$.
      \end{lemma}
    inherits: ["Assumption 1"]
    depends_on: []
    readings:
      - choice: "V_j in the denominator of unit i"
        reading: "V_i"
        evidence: "typo: e(A_i; V_i) is unit i's propensity and the proof factors it that way"
  - label: "Appendix B.2 Sigma_adj"
    kind: "definition"
    source: "own"
    # SM_combined.tex 303-318
    statement: |2
      When the propensity score needs to be estimated from data, there is an additional part in the variance, driven by the uncertainty from estimating $e\left(\mathbf{A}_{j}^{(1:T)} = \mathbf{A}^{(1:T)}; \mathbf{V}_{j}^{(1:T)}\right)$. Its expression can be derived using the standard M-estimation theory, as in \citet{lunceford2004stratification}. We present the expression of the additional part when the propensity score is estimated via a logistic regression:
      $$
      P\left(A_{j}^{(t)} = 1 \mid \mathbf{V}_{j}^{(t)}\right) = \frac{\exp\left(\mathbf{V}_{j}^{(t)'}\gamma_t\right)}{1 + \exp\left(\mathbf{V}_{j}^{(t)'}\gamma_t\right)} = g\left(\mathbf{V}_{j}^{(t)};\gamma_t\right).
      $$

      We know that $\frac{}{}$ $\Sigma_{\gamma_t} = \Var\left[\hat \gamma_t\right] = \sum_{j = 1}^N \mathbf{V}_{j}^{(t)'}g\left(\mathbf{V}_{j}^{(t)};\gamma_t\right)\left(1 - g\left(\mathbf{V}_{j}^{(t)};\gamma_t\right)\right)\mathbf{V}_{j}^{(t)}$. Remember that the regression residual for unit $j$ from the WLS is denoted as $\hat \varepsilon_j$, and define $w_j^{SW} = \prod_{s=1}^T P\left(A_{j}^{(s)} = A^{(s)} \mid \mathbf{A}_{j}^{(1:(s-1))} = \mathbf{A}^{(1:(s-1))}\right)$. Further define $\mathbf{H}_t(d)$ as
      $$
       \sum_{j = 1}^N \frac{w_j^{SW}}{\prod_{s\neq t} g\left(\mathbf{V}_{j}^{(s)};\gamma_s\right)}\left(\frac{\left(1 - g\left(\mathbf{V}_{j}^{(t)};\gamma_t\right)\right)A_{j}^{(t)}}{g\left(\mathbf{V}_{j}^{(t)};\gamma_t\right)} + \frac{g\left(\mathbf{V}_{j}^{(t)};\gamma_t\right)\left(1 - A_{j}^{(t)}\right)}{1 - g\left(\mathbf{V}_{j}^{(t)};\gamma_t\right)}\right)\hat \varepsilon_j\mathbf{V}_{j}^{(t)'}\mathbf{m}\left(\mathbf{A}_j^{(1:T)}\right).
      $$
      Then, the additional part in the variance equals
      $$
      \begin{aligned}
          \Sigma_{adj}(d) = - \sum_{t = 1}^T \mathbf{H}_t'(d) \Sigma_{\gamma_t}\mathbf{H}_t(d).
      \end{aligned}
      $$
      The final variance equals $\Sigma_N(d) + \Sigma_{adj}(d)$.
    inherits: ["Assumption 6"]
    depends_on: ["Eq. (8)", "Theorem 1"]
    readings: []
  - label: "Assumption B.4"
    kind: "assumption"
    source: "own"
    # SM_combined.tex 331-337
    statement: |2
      \begin{assumption}[Strong mixing of stochastic factors]\label{assum:wd}
      \vspace{-1em}
      $$
      \sup_N \alpha_{N, p} \rightarrow 0,
      $$
      as \(p \rightarrow \infty\).\vspace{-0.5em}
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma B.2"
    kind: "result"
    source: "own"
    # SM_combined.tex 359-369
    statement: |2
      \begin{lemma}\label{lemma:cov}
      Under Assumptions~\ref{assum:si}-\ref{assum:nui},
      $$
      \begin{aligned}
          & \frac{1}{N}\sum_{i=1}^N\sum_{j:\{d_{ij} \leq \bar d_N\}} \kappa_i \left[\mathbf{Q}_i(d) - \E\left[\mathbf{Q}_i(d)\right]\right] \to 0, \frac{1}{N}\sum_{i=1}^N\sum_{j:\{d_{ij} \leq \bar d_N\}} \kappa_i \left[\mathbf{Z}_i(d)Y_i - \E\left[\mathbf{Z}_i(d)Y_i\right]\right] \to 0,
      \end{aligned}
      $$
      for any uniformly bounded weights $\{\kappa_i\}_{i \in \mathcal{N}_N}$ and units $i, j \in \mathcal{N}_N$.
      \end{lemma}

      \textit{Proof:} See the proof of Theorem 4 in \citet{leung2022causal}. Note that $\Cov\left[\mathbf{Q}_i(d), \mathbf{Q}'_j(d)\right] = 0$ if $d_{ij} \geq 2*d$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5", "Assumption 6"]
    depends_on: ["Theorem 2"]
    readings:
      - choice: "the aside Cov[Q_i, Q'_j] = 0 if d_ij >= 2d"
        reading: "d_ij > 2d"
        evidence: "the main text's footnote on Z_i(d) says 'this is true when d_ij > 2d', and theta-tilde uses 1{p > 2d}"
  - label: "Table C.1"
    kind: "definition"
    source: "own"
    # SM_combined.tex 430-449
    statement: |2
      \begin{table}[H]
      \begin{center}
          \caption{Examples of $d_{ij}$ and $\Omega_j(d)$} \label{tab:proximity}
      \begin{tabular}{|c|c|}
        \hline
        $d_{ij}$ & $\Omega_j(d)$ \\
        \hline
        Euclidean or geodesic distance & Donut: $\{i \in \mathcal{N}: d - \kappa < d_{ij} \leq d\}$  \\
        \hline
        $d_{ij} =  \begin{cases}
          1, & \text{same street/block} \\
          2, & \text{same district/town} \\
          3, & \text{otherwise}
        \end{cases}$ & $\{i \in \mathcal{N}: i \text{ belongs to } j\text{'s block or cluster} \}$ \\
        \hline
        Travel time or accessibility & Disk: $\{i \in \mathcal{N}: d_{ij} \leq d\}$ \\
        \hline
        Shortest path length in a graph & $d$th-degree neighbors: $\{i \in \mathcal{N}: d_{ij} = d\}$ \\
        \hline
        Cultural similarity or social distance & Conditional set: $\{i \in \mathcal{N}: d_{ij} = d, \mathbf{X}_i = \mathbf{x}\}$ \\
    inherits: []
    depends_on: []
    readings: []
symbols:
  - name: "E[.]"
    meaning: "expectation over treatment histories conditional on everything else (main text); the blackboard-bold E is over the stochastic factors F"
  - name: "mu_j(d)"
    meaning: "both the neighbor average of marginalized potential outcomes (Eq. (3)) and the transformed observed outcome (Eq. (6))"
  - name: "Sigma_N(d)"
    meaning: "N times the variance of beta-hat(d) (Theorem 1); Sigma(d) in Theorem 2 is the same target"
  - name: "Q"
    meaning: "Q_i(d) in Appendix B is a sum of weighted m m' matrices; Q_N in Eq. (10) is the eigenvector matrix of the kernel"
```

## Setting as formalized

- **Conditioning.** As in the paper, everything is conditional on the non-treatment factors
  `F` (Appendix A.1), so confounders and outcomes are functions of the treatment histories, and the
  only randomness is the assignment.
- **General designs** (`Assumptions.lean`). A design is any law on the joint histories
  `U → Fin T → Bool`. Assumptions 1 to 5 are predicates on the design, the confounders, the outcomes,
  and the proximity metric. Assumption 1 is conditional independence of
  `(Yᵢ(a, A_{-j}), Lᵢ^{(t+1)}(a, A_{-j}))` and `A_j^{(t)}` given `V_j^{(t)}`, with `A_{-j}` the
  realized treatments. The propensity and the stabilized weight are computed from the design's
  conditional probabilities. The WLS and HAC estimators are eqs. (8) to (10) in matrix form.
- **Sequential designs.** `SeqDesign U T`: in period `t`, each unit draws its treatment from a
  kernel that reads the first `t` periods of the whole history, independently across units given the
  past. Kernels may read other units' histories.
- **One draw per unit.** For product designs and Bernoulli designs (`WangJetsupphasuk.lean`), a
  unit's treatment is a draw from a finite set, which may be a whole history.
- **Estimands.** `proxAvg`, `margPO`, `amrUnit`, and `amr` are eqs. (3) and (4) with
  `μ_{i;j}(a) = E[Yᵢ(a, A_{-j})]`. With `Ω_j = {j}` the AMR contrast is Causalean's `EATE`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (4) | the AMR | As stated | `amr`; bridges `amr_self_sub_eq_EATE`, `amr_univ_sub_eq_aoe` |
| Eq. (5), Table 1 | saturated MSM; `β(d)` in terms of the AMRs | As stated | `msmEval_bijective`, `msm2_values`, `msm2_eq_iff` |
| Assumptions 1 to 5 | | As stated (definitions) | `SeqExchangeable`, `PositivityWith`, `NoAnticipation`, `ANI`, `BoundedPO` |
| Prop 1 (eq. (7)) | `μ(a; d) = (1/N)∑ E[1{A_j = a}μ_j(d)/e_j]` | As stated, ambiguous estimand (finding 3) | `ipwAMR_pscore_eq_amr`; other readings `E_ipw_seq_eq_E_doSet`, `ipw_seq_update_fails_diffusion` |
| Eq. (8) | WLS with stabilized weights | Corrected: notational ambiguity (finding 5) | `stab_ratio_eq_amr_of_const`, `wj_stabilized_counterexample`, `wls_saturated` |
| Thm 1 | `Σ_N^{-1/2}√N(β̂ − β) → N(0, I)` | **False** (finding 1) | `thm1_false`, `hub_not_normal_vector`, `hub_near_prob` |
| Lemma B.1 | `E[f(Aᵢ)f(A_j)/(eᵢe_j)]` factors | Corrected (finding 6) | `E_div_prop_mul_prop_seq`, `ipw_pair_factor_fails_complete` |
| Lemma B.2 | law of large numbers for `Qᵢ` and `ZᵢYᵢ` | **False** (finding 2) | `star_not_tendsto`, `star_stat`, `block_var` |
| Eqs. (9), (10) | HAC estimators | As stated (definitions) | `hacUnif`, `hacUnifPos` |
| Thm 2 | `lim Σ̂⁺ ⪰ Σ` | **False** (finding 1) | `thm2_false`; finite core `hacEst_posPart_conservative` |
| Appendix A.2 | welfare gradient as a sum of AMR contrasts | Partial: `T = 1` (finding 9) | `wj_welfare_partial`, `wj_welfare_T1`, `wj_welfare_T1_const` |
| Appendix B.2, `Σ_adj` | correction for an estimated propensity | Not formalized; wrong (finding 4) | |
| Eq. (A.1), Assumptions 6, A.1 to A.3, B.4, Eq. (11), Appendix A.3, Table C.1 | | Not formalized | |

## Findings

1. **Theorems 1 and 2 are false as displayed (major; Lean).**

   *The example.* `T = 2`, one hub, and `n` pairs, so `N = 2n + 1`; `d = 0` and `Ω_j(0) = {j}`.
   Period-1 treatments and the hub's period-2 treatment are fair coins. For every pair member
   `L^{(2)} = A_hub^{(1)}`, and its period-2 propensity is `3/4` if the hub was treated and `1/4` if
   not. A pair member's outcome is 1 when the two partners' period-2 treatments differ, and the hub's
   outcome is `1/2`. Partners are at proximity 1 and all other pairs of units at proximity `N`.

   *Assumptions* (`hub_assumptions`). Assumption 1 holds with the realized `A_{-j}`: when the hub is
   unit `j`, its period-1 coin does not change the law of any `Yᵢ(a, A_{-j})`, because the XOR of two
   independent coins with a common bias `3/4` or `1/4` has the same law. The propensities lie in
   `[1/4, 3/4]` and are known, there is no anticipation, `θ_{N,p} = 0` for `p ≥ 1`, and outcomes are in
   `[0, 1]`.

   *Theorem 1.* Given the hub's coin, the weighted mean outcome of the cell `(1, 1)` converges to `1/4`
   or `3/4`, while `μ((1,1); 0) = 1/2`. So the fitted AMR is within `1/8` of its target with probability
   at most `10000/n` (`hub_near_prob`), and its variance is at least `1/256` for `n ≥ 20000`. The
   theorem's three conditions hold because `Σ_N` grows like `N` (`hub_thm1_conditions`), the
   standardized contrast is not asymptotically normal (`thm1_false`), and neither is the vector: for any
   `S_N` with `S_N Σ_N S_N' = I`, the ball of radius `1/8` has probability tending to zero
   (`hub_not_normal_vector`). That such `S_N` exist, that is, that `Σ_N` is nonsingular, is shown by
   hand: each cell mean can change while the others stay fixed. The test checks this for `n = 5`, and
   adding pairs preserves it. The conditions are stated with the variance of the contrast
   `m(1, 1)'β̂`. If `Σ_N` in them means its smallest eigenvalue, condition 3 was not checked in Lean.

   *Theorem 2.* For every bandwidth from 2 to `N − 1` the kernel is block diagonal, so
   `K⁻ = 0`, and the theorem's conditions hold. The HAC estimate for the contrast is bounded with
   probability tending to one, while the true normalized variance grows like `N` (`thm2_false`). In the
   test's floating-point computation of the full law, at `n = 300` the fitted AMR is within `1/8` of
   `1/2` with probability `0.009`, and `N Var` is `38.9` against a mean estimate of `1.3`.

   *A version with bounded variance* (hand argument and exact arithmetic, not in Lean). With
   outcomes fixed at `±1` in balance and propensity `1/2` or `1/4`, `√N μ̂(1, 1)` has conditional
   variance 3 or 7, so its limit is an equal mixture of two normals with variance 5 and kurtosis
   `87/25`. The HAC estimate tends to 4 or 8, below 5 with probability `1/2`. In that example `Σ_N` is
   bounded, and condition 3 holds only with `i' ∈ N(i, q)`. As printed, `i'` is free, so
   `|H_N(0, q)| ≥ N²` and the left side is at least `1/Σ_N²`: the condition cannot hold in the
   paper's own leading case, `Σ_N = O_P(1)`.

   *Which step fails.* The text says Assumption 4 makes `Zᵢ(d)Yᵢ` ψ-dependent. Assumption 4 controls
   `Yᵢ`. `Zᵢ(d)` contains the weights, which depend on confounders and so on treatments at any
   distance.

   *The reading.* After Assumption 1 the paper says: "Assumption 1 is violated if the treatment
   assignment of unit j depends on the history of another unit, thereby excluding any form of
   diffusion or dependence in treatment across units". Under that reading the example does not apply,
   and we know no counterexample. The last line of the structural equations of Appendix A.1 would
   also exclude it. On the other side: the display does not imply the sentence; Section 2 says "Both
   the outcome variable and time-varying confounders are functions of the full treatment histories of
   all the N units"; the proof of Theorem 1 says `Lᵢ^{(T)}` and `L_j^{(T)}` "are dependent because both
   are functions of" all units' treatments, and treats the histories as "generally dependent as
   well"; and in the simulation propensities depend on lagged outcomes with spillovers. The weaker
   claim in the Extensions, that Assumption 1 implies `A_i^{(t)} ⊥ A_j^{(t)} | V_N^{(t)}`, holds in the
   example.

   *Repair (not proved).* Assume that each unit's confounders and propensities depend on treatments
   within a bounded proximity, or that they decay with it as in Assumption 4.

2. **Lemma B.2 is false (moderate; Lean).** One period, independent fair coins, `Yᵢ = 1`, no
   confounders, and `Ω_j(0) = {j}`, so Assumptions 1 to 6 hold under every reading
   (`fair_assumptions`). Take the coordinate of the regressor `Aᵢ`.
   - *Star*: bandwidth 1 and `κᵢ` the indicator of the center. The center has `N` neighbors, so the
     statistic is `A_center − 1/2`, which is `±1/2` for every `N` (`star_stat`,
     `star_not_tendsto`). Here `M_N(1, 1) ≤ 3` and `M_N(1, 2) ≤ N + 4`, as Theorem 2 requires.
   - *Blocks*: `n` blocks of `n` units with `κᵢ = 1`. The variance is `1/4` for every `n` and every
     bandwidth from 1 to `N − 1`, with `M_N(d̄, 1) = √N` (`block_var`). This shows that the variance
     does not vanish; the star is the example in which convergence in probability fails.

   The lemma as printed puts no condition on the bandwidth; the examples also meet the neighborhood
   conditions of Theorem 2. A natural repair is `M_N(d̄_N, 2) = o(N)` with bounded `Qᵢ` (not proved).
   The aside in the proof, `Cov[Qᵢ, Q_j] = 0` if `d_ij ≥ 2d`, needs `>`: on the path `0–1–2` with
   `d = 1` the covariance is `1/36` (`wj_covQ_counterexample`; `wj_cov_Q_zero` for the strict form).
   The main text's footnote already has "this is true when `d_ij > 2d`".

3. **Proposition 1 holds; its estimand has three readings (minor; Lean).** The paper defines
   `μ_{i;j}(a)` with the other units' histories "generated independently from the policy".
   - *Realized*: `E[Yᵢ(a, A_{-j})]` with the `A_{-j}` that occur. Assumption 1 as displayed says
     `Yᵢ(a, A_{-j}) ⊥ A_j^{(t)} | V_j^{(t)}`, which is the paper's fifth equality, and iterating over
     `t` proves the proposition (`ipwAMR_pscore_eq_amr`, any `T`). Lean needs only that the
     conditional probabilities of `a` are nonzero on the support.
   - *Independent draw*: the same formula, with `A_{-j}` independent of everything. The
     identity can then fail. With `L_1^{(2)} = A_0^{(1)}`, the IPW term is `3/4` and the
     target `1/2` (`ipw_seq_update_fails_diffusion`). The step that breaks is the fourth line of the
     proof, which swaps the realized histories for the draw. This design violates Assumption 1 under
     the realized reading. Without such feedback the identity holds
     (`E_ipw_seq_eq_E_update_of_noFeedback`).
   - *Nested*: the other units respond to `a` through their confounders, as the footnotes to
     Table 1 describe. The identity holds in every sequential design (`E_ipw_seq_eq_E_doSet`).

   The simulation says "Sequential exchangeability is clearly satisfied in this setting", although
   there propensities depend on lagged outcomes with spillovers; under the realized reading that
   needs an argument (by reasoning; not computed).

4. **`Σ_adj` is wrong (moderate; by hand, with exact checks of (b)).** Appendix B.2 says that
   with an estimated logit propensity the variance is `Σ_N + Σ_adj`,
   `Σ_adj = −∑_t H_t' Σ_{γ_t} H_t`.
   (a) `Σ_{γ_t} = Var[γ̂_t]` is set to `∑ V'g(1−g)V`, which is the information; the variance is its
   inverse.
   (b) `H_t` contains `(1−g)A/g + g(1−A)/(1−g)`. The derivative of `−1/P(A)` in the
   logit index is `(1−g)/g` for `A = 1` and `−g/(1−g)` for `A = 0`, so the second sign should be
   minus.
   (c) The product over `s ≠ t` divides by `g(V^{(s)})`, the probability of treatment, where
   the probability of the treatment received is needed.
   (d) `V_j'm(A_j)` does not conform when `V_j` and `m` are column vectors of different lengths, and
   the bread matrices `(M'WM)^{-1}` are missing. A reader cannot use the formula as printed.

5. **Eq. (8)'s numerator is ambiguous, and the proof of Theorem 1 uses unstabilized weights (minor;
   Lean).** The usual Cole and Hernán numerator is pooled over units, and then the WLS cell ratio
   targets the AMR (`stab_ratio_eq_amr_of_const`, a ratio of expectations under a product design). The
   subscript `j` also allows a unit-specific numerator, and then the target is a weighted mean: with
   `P(A = 1) = 9/10` and `1/10` and outcomes 1 and 0 it is `9/10` against `1/2`
   (`wj_stabilized_counterexample`). The proof of Theorem 1 uses `E[w m m'] = ∑_h m(h)m(h)'`, which
   holds only for `w = 1/e` (`E_gram_seq`). It also writes `Σ_A` as a variance where the
   expectation of `w m m'` is needed (nit; for a fair coin the `(0,0)` variance is 0 and the
   expectation 2).

6. **Lemma B.1 does not follow from the display of Assumption 1 (minor; Lean).** The proof says that
   Assumption 1 implies `A_i^{(T)} ⊥ A_j^{(T)} | (V_i, V_j)` "by the rule of weak union". With constant
   outcomes and confounders the display holds for every design, and under complete randomization of
   two units with `f = 1{a = 1}` the left side is 0 and the right side 1
   (`ipw_pair_factor_fails_complete`). The prose after Assumption 1 and the Extensions ("Assumption 1
   implies that `A_i^{(t)} ⊥ A_j^{(t)} | V_N^{(t)}`") assert the missing independence. The lemma holds when
   units draw independently within a period given the past (`E_div_prop_mul_prop_seq`). The printed
   denominators condition both propensities on `V_j` (typo).

7. **Smaller problems in the proofs of Theorems 1 and 2 (by hand).**
   - "As `Yᵢ` is uniformly bounded, so is `Uᵢ`" is false: `Zᵢ(d)` sums over every unit whose
     proximity set contains `i`, which on a star with `d = 1` gives a hub term of order `N` (minor).
   - The text says condition 2 holds if `q_N = o(N^{1/2})`. With `M_N(q, 2) = O(q⁴)` and `Σ_N`
     bounded it needs `q_N = o(N^{1/8})` (minor).
   - The proof of Theorem 2 concludes from `C M_N(d̄, 1)/√N → 0`, but the theorem assumes only
     `M_N(d̄, 1) = O(N^{1/2})` (minor).
   - The proof writes `Σ_Y` as a sum over `d_ij ≤ d̄_N`, which drops covariances beyond the bandwidth.
     In the hub design those covariances dominate.
   - The coupling behind `θ̃_{N,p} = θ_{N,⌊p/2⌋}` uses balls of radius `⌊p/2⌋` around units `p` apart,
     which share a midpoint for even `p`; the radius should be `⌈p/2⌉ − 1` (nit).
   - The displayed `β(d)` swaps `β₁` and `β₂` (`appendix_beta_swapped`); `K = QΛQ` and `K⁻` lack a
     transpose (nit).
   - Estimating the propensity by maximum likelihood is known to lower the variance of IPW estimators
     with independent units, so omitting that term may be harmless; not checked under interference.

8. **Assumptions 2 and A.1 (nit).** Assumption 2 prints `1 − η < P < η`, the ends swapped, and lets `η`
   depend on `j` and `t`. Assumption A.1 conditions on `L^{(1:(t−1))}` and drops the current
   `L_j^{(t)}`, which Assumption 1 keeps.

9. **Appendix A.2 (minor).** The step from a sum over units to a sum over `d` needs the spheres
   `Ω_j(d)` to partition the units; Lean proves the `T = 1` identity under that hypothesis
   (`wj_welfare_T1`). The mixed partial over periods `t'` to `t` has order `k = t − t' + 1` and
   sign `(−1)^{k − ∑a}`; the paper prints `(−1)^{t − ∑a}`, which is wrong for even `t'` (exact check with
   `t' = 2`, `t = 3`), and writes `∂^T`.

10. **The independence line of Eq. (A.1) contradicts itself at `i = j` (minor; by hand).** It asks
    `(ε_{Yi}, ε_{Li}^{(t+1)}, A_i^{(1:T)}, L_i^{(1:T)}) ⊥ ε_{Aj}^{(t)} | (A_j^{(1:(t−1))}, L_j^{(1:t)})` for
    any `i, j, t`. With `i = j`, `A_j^{(t)} = f_A(…, ε_{Aj}^{(t)})` cannot be independent of `ε_{Aj}^{(t)}`
    unless `f_A` ignores the noise. For `i ≠ j` the line rules out confounder spillovers that the
    equations above it allow.

11. **Remarks.** The paper says complete randomization satisfies Assumption A.2 (not checked); at
    finite `N` the IPW term then targets something else (`ipwAMR_unbiased_fails_complete`: 0 against
    `1/2`). Appendix A.3 sets a summary `𝒯(A_j) = 𝒯` without saying which history in the class unit
    `j` receives, so `Y_{i;j}(𝒯)` needs a law over the class.

## Severities

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Theorem 1 | False (counterexample) | Major | finding 1 |
| Theorem 2 | False (counterexample) | Major | finding 1 |
| Lemma B.2 | False (counterexample) | Moderate | finding 2 |
| Assumption 4 | As stated | Moderate | finding 1: it does not give the ψ-dependence claimed for it |
| Appendix B.2, `Σ_adj` | Not formalized | Moderate | finding 4 |
| Proposition 1 | As stated | Minor | finding 3: ambiguous estimand |
| Eq. (8) | Corrected | Minor | finding 5 |
| Lemma B.1 | Corrected | Minor | finding 6 |
| Appendix A.2 | Partial | Minor | finding 9 |
| Eq. (A.1) | Not formalized | Minor | finding 10 |
| Assumption 2 | As stated | Nit | finding 8 |
| Assumption A.1 | Not formalized | Nit | finding 8 |
| Assumption A.2, Appendix A.3 | Not formalized | Remark | finding 11 |

## Assumption ledger

| Lean | Hypothesis | Status |
|---|---|---|
| `ipwAMR_pscore_eq_amr` | conditional probabilities of `a` nonzero on the support | implied by Assumption 2 (`condP_ne_zero_of_positivity`) |
| `PositivityWith` | one `η` for all units and periods, closed interval, ends in the usual order | reading of Assumption 2 |
| `SeqExchangeable` | `A_{-j}` is the realized vector; no condition on `L^{(T+1)}` | reading of Assumption 1 |
| `hub_not_normal_vector` | `S_N Σ_N S_N' = I` for large `N` | satisfied by `Σ_N^{-1/2}`; nonsingularity by hand (finding 1) |
| `thm2_false` | the uniform kernel is symmetric; bandwidth from 2 to `N − 1` | true of the design; the bandwidth sequence is free |
| `E_ipw_seq_eq_E_update_of_noFeedback`, `E_ipwAMRseq_eq_amr`, `E_num_seq` | no other unit's kernel reads unit `j`'s history; for every `j` this means own-past kernels | needed only for the independent-draw reading; the prose after Assumption 1 states it |
| `SeqDesign` results | units draw independently within a period given the past | the prose after Assumption 1; not implied by its display (finding 6) |
| `E_gram_seq`, `E_num_seq` | unstabilized weights | what the paper's proof uses (finding 5) |
| `stab_ratio_eq_amr_of_const` | product design, numerator common to all units | reading of Eq. (8); the product design is a restriction |
| `wj_cov_Q_zero` | product design, `Ω_k ⊆ B_d(k)`, `d_ij > 2d` | the footnote in the main text states the strict inequality |
| `hacEst_posPart_conservative` | `K = 1` on every correlated pair | idealizes the bandwidth condition |
| `wj_welfare_T1` | proximity spheres partition the units | omitted by the paper (finding 9) |

## Upstream search

Logs in `~/data/experiment-lib/logs/upstream-search/`: `2026-12-24-wj-rederiv.txt`,
`2026-12-24-wj-rederiv2.txt`, and `2026-12-24-wang-jetsupphasuk-fixes.txt`.

- **Central limit theorem and law of large numbers for ψ-dependent arrays:** partial. This library has
  `clt`, `clt_of_raw`, `lln`, and `lln_lipschitz` in `ExperimentLib/Papers/KojevnikovMarmerSong/`
  (`CLT.lean`, `LLN.lean`), for scalar arrays and with conditions beyond the source's. A paper folder
  may not import another, so they would have to move to a subject folder. They would not rescue
  Theorem 1, because the hub design breaks the ψ-dependence that they assume.
- **Central limit theorem for dependency graphs:** present, `stein_cdf_clt_of_depGraph`
  (`vendor/Causalean/Mathlib/Probability/SteinMethod/DepGraphCLT.lean`), and helper lemmas in
  `ExperimentLib/Probability/CentralLimitTheorem/DependencyGraph.lean`. It would serve a repaired
  theorem with bounded reach; not used.
- **HAC variance estimation under approximate neighborhood interference:** partial,
  `sigmaHat_consistent_grid` (`ExperimentLib/Papers/Leung2022/LeungGridInference.lean`), for units on
  a grid.
- **Finite designs, product designs, and variances of sums over them:** present, Causalean
  `FiniteDesign`, `prodDesign`, `Var_prod_linear_comb`; used.
- **Conditional independence:** present in Mathlib for σ-algebras and measures. The Lean here uses an
  elementary definition for finite designs (`CondIndep`), because `FiniteDesign` carries no measure
  and every use is a finite sum.
- **Marginal structural models:** absent (term `marginal structural` in the third log). Sequential
  ignorability appears only for mediation, in PaperLib's `Statistics/Causal/Mediation.lean`.

## Not formalized

- Any positive large-sample result: Theorems 1 and 2 and Lemma B.2 are refuted, and no repair is
  proved.
- That `Σ_N` is nonsingular in the hub design, the bounded-variance example, `Σ_adj`, and the items of
  finding 7 without a Lean name: by hand.
- Assumptions 6, A.1 to A.3, and B.4, Eq. (11), the structural equations (A.1), and Appendix A.3. The
  counterexamples use the known propensity, the first alternative of Assumption 6.
- Appendix A.2 for `T > 1`. Table C.1 is descriptive.
- Not checked: Assumption A.3's "straightforward to verify", the claims about diffusion in the
  Extensions, the simulation, and the applications.

## Modules

- `Assumptions.lean`: Assumptions 1 to 5, Proposition 1 for `T` periods, the quantities in the
  conditions of Theorems 1 and 2, and the estimators of eqs. (8) to (10).
- `HubExample.lean`, `HubEstimator.lean`, `HubLimit.lean`: the hub design, its estimators at fixed
  `N`, and the refutation of Theorems 1 and 2.
- `KernelLemma.lean`: the refutation of Lemma B.2.
- `WangJetsupphasuk.lean`: estimands, Proposition 1 for one draw per unit, the bridges to EATE,
  AOE, and HT, Lemma B.1 under product designs, and the complete-randomization examples.
- `Estimation.lean`: stabilized weights, WLS with a saturated MSM, Table 1, the `T = 2` Gram
  matrix, and the welfare identity.
- `WangJetsupphasukSeq.lean`: sequential designs, the nested reading of Proposition 1, Lemma B.1, and
  the Theorem 1 centering.
- `WangJetsupphasukHAC.lean`: the covariance step of Lemma B.2 and the finite core of Theorem 2.
- `Witness.lean`, `WitnessApplied.lean`, `Paper.lean`.

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.WangJetsupphasuk.Paper` succeeds.
- `scripts/axcheck.sh WangJetsupphasuk`: 66 of 66 aliases and witnesses use only `propext`,
  `Classical.choice`, and `Quot.sound`; none is vacuous; no witness is missing.
- `tests/test_exact_wang_jetsupphasuk.py`: 49 passed.
- Review of 2026-12-24: a re-derivation from the LaTeX, a separate grading of the Lean statements, and
  a pass that applied both and wrote the new Lean. The new Lean statements were graded by their
  author. A second reader then graded them from the Lean on 2026-12-24 and
  disagreed on three (`thm_1_inconsistent`, `lemma_B2_false_block`, and `prop_1`), now corrected.

## Statement grades

```yaml
- alias: "eq_4_amr"
  label: "Eq. (4)"
  grade: "matched"
  back_translation: |
    AMR(a) = (1/N) sum_j P_j(mu_{.j}(a)), where mu_{ij}(a) = E_D[y_i(z with z_j := a)] and P_j averages over i in
    Omega_j. The other units' treatments have their marginal law under D. Zero if N = 0 or Omega_j is empty.
- alias: "eq_4_self_eate"
  label: "Eq. (4)"
  grade: "side result"
  back_translation: |
    Common objects
     U: finite set of N = |U| units (decidable equality). alpha: finite set of treatment values.
     Design D on a finite set W: nonnegative weights p summing to 1. E_D[X] = sum_w p(w) X(w);
       Var, Cov are the usual central moments; Pr(event) = E[indicator].
     Product design: coordinates independent. Bernoulli(pi): product of coins, pi_i in [0,1].
     Potential outcomes y_i : (U -> alpha) -> R, fixed functions of the whole assignment z.
     Omega_j: any finite subset of U. Proximity average P_j(v) = sum_{i in Omega_j} v_i / |Omega_j|
       (0 if Omega_j is empty, by x/0 = 0).
     mu_{ij}(a) = E_D[y_i(z with z_j := a)]; mu_j(a) = P_j(mu_{.j}(a)); AMR(a) = (1/N) sum_j mu_j(a)
       (0 if N = 0). pi_j(a) = Pr_D(z_j = a).
     IPW term T_j[Y](z) = 1{z_j = a} Y(z) / pi_j(a) (0 if pi_j(a) = 0).
     IPW AMR estimator = (1/N) sum_j T_j[P_j(y_.(z))](z).
     Sequential design (U, T): histories w : U -> {1..T} -> Bool. Kernels k_{u,t}(b | w) >= 0, sum
       over b is 1, depend only on all units' treatments strictly before t. p(w) = prod_t prod_u
       k_{u,t}(w_u(t) | w): units are conditionally independent within a period given the whole past.
       e_j(a; w) = prod_t k_{j,t}(a_t | w). There are no separate confounder variables.
       do(A, a): units in A have point-mass kernels at histories a; others keep their kernels.
       NoFeedback(j): no kernel of a unit other than j depends on j's history.

    For every design D on {0,1}^U and every outcome schedule y, with Omega_j = {j}:
    AMR(1) - AMR(0) = E_D[ (1/N) sum_i ( y_i(z_i:=1) - y_i(z_i:=0) ) ]  (Causalean's EATE).
- alias: "eq_4_univ_aoe"
  label: "Eq. (4)"
  grade: "side result"
  back_translation: |
    For every design D on {0,1}^U and every y, with Omega_j = U for all j:
    AMR(1) - AMR(0) = AOE / N, where AOE = (1/N) sum_i sum_j E_D[y_j(z_i:=1) - y_j(z_i:=0)].
- alias: "eq_5_saturated"
  label: "Eq. (5)"
  grade: "matched"
  back_translation: |
    For a finite set of periods P, the linear map beta -> ( a -> sum_{S subset of a} beta_S ),
    from functions on subsets of P to functions on subsets of P, is a bijection
    (a history a is identified with its set of treated periods).
    Pure linear algebra: no weights, AMRs, or estimation appear.
- alias: "table_1"
  label: "Table 1"
  grade: "matched"
  back_translation: |
    For every beta in R^4, with m(a1,a2) = beta0 + beta1 a1 + beta2 a2 + beta3 a1 a2:
    m(0,0) = beta0, m(0,1) = beta0+beta2, m(1,0) = beta0+beta1, m(1,1) = beta0+beta1+beta2+beta3.
- alias: "table_1_inverse"
  label: "Table 1"
  grade: "matched"
  back_translation: |
    For every beta in R^4 and every mu : {0,1}^2 -> R: (m(a1,a2) = mu(a1,a2) for all a1,a2) iff
    beta = (mu00, mu10 - mu00, mu01 - mu00, mu11 - mu10 - mu01 + mu00).
    mu is an arbitrary table, not an AMR built from a design.
- alias: "assumption_1"
  label: "Assumption 1"
  grade: "matched"
  back_translation: |
    Setting for this and the entries on Assumptions 2 to 5: D is any law on joint histories w : U -> {1..T} -> {0,1};
    L_j^t(w) and y_i(w) are functions of the whole joint history. V_j^t(w) = (j's treatments before t, L_j up to t).
    For all i, j, t, and histories a: under D, the pair (y_i(w with w_j := a), L_i^{t+1}(w with w_j := a)) is
    conditionally independent of w_j(t) given V_j^t. In the last period only the outcome appears. The other units'
    treatments are the realized ones.
- alias: "assumption_2"
  label: "Assumption 2"
  grade: "regularity"
  back_translation: |
    For all j, t, and all w with positive probability: eta <= P(w_j(t) = 1 | V_j^t)(w) <= 1 - eta.
    One eta for all j and t; the paper lets eta depend on them and prints the ends of the interval swapped.
    For a finite set of units and periods the two differ only in the value of eta.
- alias: "assumption_3"
  label: "Assumption 3"
  grade: "matched"
  back_translation: |
    For all i, t: if two joint histories agree on all units' treatments before t, then L_i^t is the same at both.
- alias: "prop_1"
  label: "Proposition 1"
  grade: "matched"
  back_translation: |
    Let D satisfy Assumption 1 (alias assumption_1) for L and y. Let a be a history such that, for all j, t, and all w
    of positive probability, P(w_j(t) = a_t | V_j^t)(w) != 0. Then for all sets Omega_j:
    (1/N) sum_j E_D[ 1{w_j = a} P_j(y_.(w)) / e_j(a; w) ] = AMR(a), with e_j(a; w) = prod_t P(w_j(t) = a_t | V_j^t)(w).
    AMR(a) uses E_D[y_i(w with w_j := a)], the realized reading of the estimand. Any T. No anticipation is not needed.
- alias: "prop_1_g_formula"
  label: "Proposition 1"
  grade: "side result"
  back_translation: |
    Let S be a sequential design, j a unit, a a history of length T, with k_{j,t}(a_t | w) != 0 for
    every t and every w. For every Y of the joint history:
    E_S[ 1{w_j = a} Y(w) / e_j(a; w) ] = E_{do(j, a)}[Y].
    Other units' kernels continue to respond to j's set history.
    The target is the interventional (g-formula) expectation, not E_S[Y(a, w_{-j})] with w_{-j} from the natural law; the two differ under cross-unit feedback (see prop_1_spillover_counterexample).
    Unit-level identity for an arbitrary Y; no proximity average or AMR.
    The design class adds within-period conditional independence across units. The target is the intervention (nested) reading of mu_{i;j}; the proximity average and the average over j are not taken in the statement.
- alias: "assumption_A1_g_formula"
  label: "Proposition 1"
  grade: "side result"
  back_translation: |
    Let S be a sequential design, A a set of units, a their histories, with k_{u,t}(a_u(t) | w) != 0
    for u in A and all t, w. For every Y:
    E_S[ prod_{u in A} 1{w_u = a_u}/e_u(a_u; w) * Y(w) ] = E_{do(A,a)}[Y].
    A change-of-measure theorem for a set of units; the nested reading.
- alias: "prop_1_no_feedback"
  label: "Proposition 1"
  grade: "side result"
  back_translation: |
    Same setting and positivity for j, and additionally NoFeedback(j). Then for every Y:
    E_S[ 1{w_j = a} Y / e_j(a; w) ] = E_S[ Y(w with w_j := a) ].
    NoFeedback(j) is an extra structural restriction (no other unit's kernel reads j's history).
- alias: "prop_1_amr"
  label: "Proposition 1"
  grade: "side result"
  back_translation: |
    Let S be a sequential design with NoFeedback(j) for EVERY j and k_{j,t}(a_t | w) != 0 for all
    j, t, w. For all sets Omega_j and schedules y:
    E_S[ (1/N) sum_j 1{w_j = a} P_j(y_.(w)) / e_j(a; w) ] = AMR(a) under S.
    NoFeedback for every j is equivalent (U finite, change one unit at a time) to every kernel reading only its own unit's past, so units' whole histories are mutually independent: this is the product-design case (prop_1_product), with no extra generality for cross-unit confounding.
    N = 0 or empty Omega_j give 0 on both sides (junk values, harmless).
- alias: "prop_1_product"
  label: "Proposition 1"
  grade: "side result"
  back_translation: |
    Let D be a product design on alpha^U with coordinate probability of a nonzero for every unit.
    For all Omega and y: E_D[ (1/N) sum_j 1{z_j = a} P_j(y_.(z)) / pi_j(a) ] = AMR(a).
    One draw per unit, independent across units (product design is a hypothesis).
- alias: "prop_1_iff"
  label: "Proposition 1"
  grade: "side result"
  back_translation: |
    For any design D on alpha^U, unit j, value a with pi_j(a) != 0:
    ( for every Y : alpha^U -> R, E_D[1{z_j=a} Y/pi_j(a)] = E_D[Y(z_j:=a)] )
    iff ( for every z, p(z_j:=a) = pi_j(a) * sum_c p(z_j:=c) ),
    that is, the event {z_j = a} is independent of z_{-j}.
    'Only if' relies on Y ranging over all functions, not over a restricted outcome class.
- alias: "prop_1_spillover_counterexample"
  label: "Proposition 1"
  grade: "side result"
  back_translation: |
    Two units, two periods; all kernels fair coins except unit 1 in period 2, treated with
    probability 3/4 if unit 0 was treated in period 1 and 1/4 otherwise. With Y = w_1(2), a = (1,1):
    E[1{w_0 = a} Y / e_0(a;w)] = 3/4 and E[Y(w_0 := a)] = 1/2.
- alias: "prop_1_complete_counterexample"
  label: "Proposition 1"
  grade: "side result"
  back_translation: |
    Two units, exactly one treated (each arrangement probability 1/2), Omega_j = {j}, and
    y_j(z) = z_{1-j}. Then E[IPW AMR estimator at a = 1] = 0 while AMR(1) = 1/2.
- alias: "eq_8_stab_ratio"
  label: "Eq. (8)"
  grade: "side result"
  back_translation: |
    For any real vectors s, mu on U with sum_j s_j != 0, writing bars for unweighted means:
    (sum s_j mu_j)/(sum s_j) - (1/N) sum mu_j = ( sum_j (s_j - sbar)(mu_j - mubar) ) / (sum_j s_j).
- alias: "eq_8_corrected"
  label: "Eq. (8)"
  grade: "repair"
  back_translation: |
    Product design D on alpha^U with probability of a nonzero for every unit; numbers s_j(.) with
    s_j(a) = c != 0 for all j. Define Num = sum_j s_j(a) T_j[P_j(y_.)], Den = sum_j s_j(a) T_j[1].
    Then E_D[Num] / E_D[Den] = AMR(a).
    Ratio of expectations, not expectation (or limit) of the ratio estimator.
    s_j(a) is a deterministic constant; history- or covariate-dependent numerators are not covered. Since c cancels, this is the unstabilized (Hajek-type) target.
    N = 0: 0/0 = 0 = AMR (junk, harmless).
- alias: "eq_8_counterexample"
  label: "Eq. (8)"
  grade: "counterexample"
  back_translation: |
    Bernoulli design on two units with pi = (9/10, 1/10), Omega_j = {j}, y_0 = 1, y_1 = 0,
    s_j(b) = pi_j(b). Then E[Num]/E[Den] = 9/10 at a = 1, while AMR(1) = 1/2.
- alias: "eq_8_wls_saturated"
  label: "Eq. (8)"
  grade: "side result"
  back_translation: |
    Finite index set with weights w_j >= 0, responses y_j, histories A_j (subsets of P), and any beta.
    There is betahat with sum_{S subset a} betahat_S = chat_a for every a, where chat_a =
    (sum_{A_j=a} w_j y_j)/(sum_{A_j=a} w_j) (0 if the cell has no weight), and
    sum_j w_j (y_j - m_betahat(A_j))^2 <= sum_j w_j (y_j - m_beta(A_j))^2.
    Zero-weight or empty cells get fitted value 0 (junk convention; the minimizer is not unique there).
    Weights are arbitrary nonnegative numbers; no link to stabilized or IPW weights.
- alias: "assumption_4"
  label: "Assumption 4"
  grade: "matched"
  back_translation: |
    For a proximity function dist, a sequence theta_p, and every unit i and p:
    E |y_i(w) - y_i(w')| <= theta_p, where w is drawn from D and w' equals w on units k with dist(i,k) <= p and an
    independent draw from D elsewhere. One population; the condition sup_N theta_{N,p} tends to 0 is not part of the predicate.
- alias: "assumption_5"
  label: "Assumption 5"
  grade: "matched"
  back_translation: |
    |y_i(w)| <= B for every unit i and joint history w.
- alias: "thm_1_false"
  label: "Theorem 1"
  grade: "counterexample"
  back_translation: |
    Hub design with n pairs, N = 2n + 1, T = 2: all period-1 treatments and the hub's period-2 treatment are fair coins;
    a pair member's period-2 treatment is 1 with probability 3/4 if the hub's period-1 treatment is 1, else 1/4;
    all draws are independent given the hub's period-1 coin. L^2 of a pair member is that coin. y = 1 if the partners'
    period-2 treatments differ, 1/2 for the hub. dist = 1 within a pair, N otherwise. Omega_j = {j}.
    For every n this design satisfies the predicates of Assumptions 1 to 5 (eta = 1/4, theta_p = 1{p = 0}, B = 1), and
    beta = (1/2, 0, 0, 0) reproduces AMR(a) for every a. With V_N = N Var(m(1,1)'betahat), epsilon = 1/2, q_N = n, the
    three conditions of Theorem 1 tend to 0 (H_N with i' free, as printed). Yet it is false that
    P( sqrt(N) m(1,1)'(betahat - beta) / sqrt(m(1,1)' Sigma_N m(1,1)) <= t ) tends to Phi(t) for all t.
    betahat is the WLS estimator with the true stabilized weights, 0 when the Gram matrix is singular.
    The conditions are stated for the scalar variance of one contrast, not for a matrix Sigma_N.
- alias: "thm_1_false_vector"
  label: "Theorem 1"
  grade: "counterexample"
  back_translation: |
    In the hub design, for any 4x4 matrices S_N with S_N Sigma_N S_N' = I for all large N:
    P( |S_N sqrt(N)(betahat - beta)|^2 < 1/64 ) tends to 0. A standard normal limit would give a positive limit.
    Existence of S_N is a hypothesis, not proved here.
- alias: "thm_1_inconsistent"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    In the hub design with n >= 4 pairs: P( |m(1,1)'betahat - 1/2| < 1/8 ) <= 10000/n.
- alias: "thm_1_false_gram_invertible"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    In the hub design P(the weighted Gram matrix M'WM is singular) tends to 0 as n tends to infinity.
- alias: "thm_1_gram"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    N >= 1, sequential design with every kernel giving both treatments positive probability after
    every history. For sets of periods Q, Q', with m_Q(h) = 1{h_t = 1 for all t in Q}:
    E[ (1/N) sum_j m_Q(w_j) m_Q'(w_j) / e_j(w_j; w) ] = sum_{h in {0,1}^T} m_Q(h) m_Q'(h).
    Finite-population expectation only: no convergence, consistency, or asymptotic normality.
    Unstabilized weights 1/e only.
- alias: "thm_1_numerator"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    Sequential design, every kernel positive, NoFeedback(j) for every j. For every set of periods Q,
    Omega and y:
    E[ (1/N) sum_j m_Q(w_j) P_j(y_.(w)) / e_j(w_j; w) ] = sum_h m_Q(h) AMR(h).
    NoFeedback for every j means every unit's history is independent of the others' (own-past kernels only): a strong restriction, and it removes the cross-unit feedback that thm_1_gram allows.
    Expectation only; no limit statement.
- alias: "thm_1_normal_eq"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    For any mu : {0,1}^T -> R and beta (indexed by sets of periods) with sum_Q m_Q(h) beta_Q = mu(h)
    for all h: for every Q,
    sum_Q' ( sum_h m_Q(h) m_Q'(h) ) beta_Q' = sum_h m_Q(h) mu(h).
    The hypothesis (MSM fits mu exactly) gives the conclusion by multiplying by m_Q(h) and summing: algebraic triviality with no design, estimator, or probability.
- alias: "thm_1_gram_inv"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    The explicit integer 4x4 matrices [[4,2,2,1],[2,2,1,1],[2,1,2,1],[1,1,1,1]] and
    [[1,-1,-1,1],[-1,2,1,-2],[-1,1,2,-2],[1,-2,-2,4]] multiply to the identity.
    Numeric identity; that the first is sum_h m(h)m(h)' for T = 2 is not stated in Lean.
- alias: "thm_1_limit_T2"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    For any mu : {0,1}^2 -> R, the second matrix above times
    (sum_a mu_a, mu10+mu11, mu01+mu11, mu11) equals
    (mu00, mu10-mu00, mu01-mu00, mu11-mu10-mu01+mu00).
- alias: "thm_1_appendix_swap"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    For any mu : {0,1}^2 -> R, with beta = (mu00, mu01-mu00, mu10-mu00, mu11-mu01-mu10+mu00):
    m_beta(1,0) = mu10 iff mu10 = mu01.
    This beta is the vector displayed at the end of the appendix proof of Theorem 1.
- alias: "lemma_B1_seq"
  label: "Lemma B.1"
  grade: "repair"
  back_translation: |
    Sequential design with every kernel of every unit nonzero at both values after every history.
    For units i != j and any g of two histories:
    E[ g(w_i, w_j) / ( e_i(w_i; w) e_j(w_j; w) ) ] = sum_h sum_h' g(h, h').
    Relies on within-period conditional independence across units, built into the design class.
    g depends on the two histories only (no outcomes or covariates).
- alias: "lemma_B1_one_unit"
  label: "Lemma B.1"
  grade: "side result"
  back_translation: |
    Same positivity. For a unit i and any f of a history: E[ f(w_i)/e_i(w_i; w) ] = sum_h f(h).
- alias: "lemma_B1_product"
  label: "Lemma B.1"
  grade: "weaker"
  back_translation: |
    Product design on alpha^U with every value of every unit having positive probability; i != j;
    any f, g on alpha:
    E[ f(z_i) g(z_j) / (pi_i(z_i) pi_j(z_j)) ] = (sum_c f(c)) (sum_c g(c)).
- alias: "lemma_B1_counterexample"
  label: "Lemma B.1"
  grade: "counterexample"
  back_translation: |
    Two units, exactly one treated: E[ 1{z_0} 1{z_1} / (pi_0(z_0) pi_1(z_1)) ] = 0, while
    E[1{z_0}/pi_0(z_0)] * E[1{z_1}/pi_1(z_1)] = 1.
- alias: "lemma_B2_false"
  label: "Lemma B.2"
  grade: "counterexample"
  back_translation: |
    T = 1, a star with n leaves, independent fair coins, y = 1, Omega_j = {j}, X_i = w_i A_i y_i with w_i the
    stabilized weight. The statistic (1/N) sum_i sum_{j: dist(i,j) <= 1} kappa_i (X_i - E X_i), with kappa_i = 1{i = center},
    does not converge to 0 in probability as n tends to infinity.
- alias: "lemma_B2_false_star"
  label: "Lemma B.2"
  grade: "counterexample"
  back_translation: |
    In that example, for every n: P(|statistic| >= 1/2) = 1; the mean ball size at radius 1 is at most 3, and the mean
    squared ball size is at most N + 4.
- alias: "lemma_B2_false_block"
  label: "Lemma B.2"
  grade: "side result"
  back_translation: |
    n >= 1 blocks of n units (N = n^2), dist = 1 within a block and n^2 across, independent fair coins, y = 1,
    kappa_i = 1. For every bandwidth b with 1 <= b < n^2 the statistic has variance 1/4 and the mean ball size is sqrt(N).
- alias: "lemma_B2_false_assumptions"
  label: "Lemma B.2"
  grade: "side result"
  back_translation: |
    For any finite set of units and any dist, independent fair coins over one period with y = 1 and a trivial L satisfy
    the predicates of Assumptions 1 to 5 (eta = 1/2, theta = 0, B = 1).
- alias: "lemma_B2_cov_zero"
  label: "Lemma B.2"
  grade: "side result"
  back_translation: |
    Graph G on U, integer d, sets Omega_k contained in the hop ball B_d(k), a product design on
    alpha^U, any functions g_k on alpha, and units i, j with j not in B_{2d}(i). With
    Q_i(z) = sum_{k : i in Omega_k} g_k(z_k):  Cov(Q_i, Q_j) = 0.
    Q_i carries the assignment weights only, not the outcome: nothing is said about Cov(y_i(z) Q_i(z), y_j(z) Q_j(z)), which need not vanish under interference.
    One draw per unit with independence across units (product design).
- alias: "lemma_B2_counterexample"
  label: "Lemma B.2"
  grade: "side result"
  back_translation: |
    On the path 0-1-2 with Omega_k = neighbours of k: Omega_k lies in B_1(k); unit 2 is not in B_1(0)
    and is in B_2(0); under independent fair coins with the IPW weights
    g_k(b) = (1/N) 1{b=1}/pi_k(1)/|Omega_k|, Cov(Q_0, Q_2) = 1/36.
    Shows vanishing can fail at hop distance exactly 2d (here d = 1).
- alias: "lemma_B2_linear"
  label: "Lemma B.2"
  grade: "side result"
  back_translation: |
    For every design D, Omega, y, a and assignment z: the IPW AMR estimator at a equals
    sum_i y_i(z) Q_i(z), with Q_i built from g_k(b) = (1/N) 1{b=a}/pi_k(a)/|Omega_k|.
    Holds as an identity even with pi_k = 0 or empty Omega_k (both sides use x/0 = 0).
- alias: "eq_9_hac"
  label: "Eq. (9)"
  grade: "matched"
  back_translation: |
    N (M'WM)^{-1} (e' K e) (M'WM)^{-1} with K_ij = 1{dist(i,j) <= b}, M'WM = sum_j w_j m_j m_j', and residual rows
    e_i = Z_i y_i - sum_{k: i in Omega_k} w_k m_k (m_k'beta)/|Omega_k|, Z_i = sum_{k: i in Omega_k} w_k m_k/|Omega_k|.
    Weights, regressors, and beta are arguments. The inverse is 0 when M'WM is singular.
- alias: "eq_10_hac_pos"
  label: "Eq. (10)"
  grade: "matched"
  back_translation: |
    The same with K replaced by K+ = Q max(Lambda, 0) Q' from the eigendecomposition of K, for symmetric K.
- alias: "thm_2_false"
  label: "Theorem 2"
  grade: "counterexample"
  back_translation: |
    Hub design (see thm_1_false), any bandwidths d_n from 2 to 2n = N - 1. From n = 2 on: thetatilde(d_n) = 0; for each i
    the sum over p of #{j : dist(i,j) = p} thetatilde_p^{1/2} is at most 2; the first and second kernel moments are at
    most 2 and 4; sum_p J_N(p, d_n) thetatilde_p <= 8N; and K+ - K = 0. Yet for every real M,
    P( m(1,1)' HAC+ m(1,1) + M < m(1,1)' Sigma_N m(1,1) ) tends to 1, with HAC+ the Eq. (10) estimator with plug-in betahat.
    Assumptions 1 to 5 for the design are in thm_1_false, not in this statement.
- alias: "thm_2_finite"
  label: "Theorem 2"
  grade: "side result"
  back_translation: |
    Any finite design, scalar terms X_i, symmetric K with K_il = 1 whenever Cov(X_i,X_l) != 0, and
    K+ = Q max(Lambda,0) Q' from its eigendecomposition:
    Var(sum_i X_i) <= E[ X' K+ X ].
    Finite-sample inequality with uncentred X and exact dependence support; no residual estimation, scaling by N, consistency, or limit.
    Covariance-support hypothesis requires K to be exactly 1 on every correlated pair (approximate or decaying dependence is excluded).
- alias: "thm_2_conservative"
  label: "Theorem 2"
  grade: "side result"
  back_translation: |
    Any finite design, terms X_i, matrices K, K' with K_il = 1 whenever Cov(X_i,X_l) != 0, K' PSD and
    K'-K PSD: Var(sum_i X_i) <= E[X'K'X].
- alias: "thm_2_posPart_psd"
  label: "Theorem 2"
  grade: "side result"
  back_translation: |
    For every real symmetric matrix K, K+ is positive semidefinite.
- alias: "thm_2_posPart_sub_psd"
  label: "Theorem 2"
  grade: "side result"
  back_translation: |
    For every real symmetric matrix K, K+ - K is positive semidefinite.
- alias: "thm_2_bias"
  label: "Theorem 2"
  grade: "side result"
  back_translation: |
    Any finite design, matrix K, terms X_i with mu_i = E X_i:
    E[X'KX] = sum_{i,l} K_il Cov(X_i,X_l) + mu' K mu.
    An expectation identity, not a bias: Var(sum X) is not subtracted and there is no K+ or covariance condition.
- alias: "eq_9_anticonservative"
  label: "Theorem 2"
  grade: "side result"
  back_translation: |
    With K = [[1,1,0],[1,1,1],[0,1,1]] and, on one fair coin, X = (1, 0 or -2, 1):
    K is symmetric; K_il = 1 whenever Cov(X_i, X_l) != 0; E[X'KX] = 0; Var(sum_i X_i) = 1.
    The driver is nonzero means: E[X] = (1,-1,1) and the shortfall is mu'K mu = -1. The only correlated pair is (1,1). For mean-zero terms (as residuals would be in expectation) the same conditions give E[X'KX] = Var exactly, so the example says nothing about anticonservativeness in that case.
    K is a hand-chosen matrix, not defined from a distance or bandwidth.
    This K is the uniform kernel 1{d_il <= 1} on a three-unit path. X is an abstract unit term, not a residual, and the (M'WM)^{-1} sandwich does not appear.
- alias: "app_A2_partial"
  label: "Appendix A.2"
  grade: "weaker"
  back_translation: |
    pi in [0,1]^U, outcomes y on {0,1}^U, units i, j. The polynomial t -> E_{Bern(pi with pi_j:=t)}[y_i]
    has derivative mu_{ij}(1) - mu_{ij}(0) at t = pi_j (mu under Bern(pi)).
- alias: "app_A2_T1"
  label: "Appendix A.2"
  grade: "weaker"
  back_translation: |
    Finite set of values delta, any function dist : U x U -> delta, Omega_j(d) = {i : dist(j,i) = d},
    pi in [0,1]^U, any y. With Ybar = (1/N) sum_i y_i:
    sum_k d/dpi_k E_{Bern(pi)}[Ybar] = sum_d (1/N) sum_j |Omega_j(d)| (mu_j(1;d) - mu_j(0;d)).
    dist is arbitrary (no metric axioms needed); d ranges over all values, including the one for i = j.
    Empty spheres contribute 0 (card times a 0/0 average), consistent.
- alias: "app_A2_T1_const"
  label: "Appendix A.2"
  grade: "weaker"
  back_translation: |
    Same setting, plus |Omega_j(d)| = c_d for every unit j and value d:
    sum_k d/dpi_k E[Ybar] = sum_d c_d (AMR_d(1) - AMR_d(0)).
    Constant sphere size across units is a strong added hypothesis.
```

## Proof sketches

```yaml
- label: "Eq. (4)"
  sketch: |
    The AMR is a definition: average over j of the proximity average of E[Y_i(a, A_{-j})]. Two
    identities tie it to known estimands. With Omega_j = {j} the contrast is the average direct
    effect of Sävje, Aronow, and Hudgens (`ade_eq_EATE`). With Omega_j = U every average has
    denominator N, which gives the average overall effect divided by N.
- label: "Eq. (5)"
  sketch: |
    A history is the set of treated periods and the saturated MSM is beta -> (a -> sum of beta_S
    over S contained in a). Strong induction on |S| shows the map is injective: the coefficients
    of proper subsets agree, so the top one does too. An injective linear endomorphism of a
    finite-dimensional space is surjective.
- label: "Table 1"
  sketch: |
    Evaluate beta_0 + beta_1 a1 + beta_2 a2 + beta_3 a1 a2 at the four histories. For the inverse,
    the four equations are solved by linear arithmetic, and substituting the solution back gives
    the converse.
- label: "Assumption 1"
  sketch: |
    A definition, not a theorem. For a finite design, conditional independence of X and Z given V
    is stated as P(x, z, v) P(v) = P(x, v) P(z, v) for all values. The potential outcome is
    evaluated at the realized treatments of the other units with unit j's history set to a. The
    hub design satisfies it (`hub_seqExchangeable`).
- label: "Assumption 2"
  sketch: |
    A definition: the conditional probability of treatment lies between eta and 1 - eta at every
    history of positive probability. With one eta it gives the nonzero propensities that
    Proposition 1 uses (`condP_ne_zero_of_positivity`).
- label: "Assumption 3"
  sketch: |
    A definition: period-t confounders agree at any two joint histories that agree before t. For
    the hub design it holds because the period-2 confounder reads only the hub's period-1 coin.
- label: "Proposition 1"
  sketch: |
    Fix i and j, and let Z = Y_i(a, A_{-j}) with the realized treatments of the other units. On
    the event A_j = a the observed outcome equals Z. Assumption 1 says that Z is independent of
    A_j^(t) given V_j^(t), so E[1{A_j^(t) = a_t} Z / P(a_t | V_j^(t))] = E[Z] with the earlier
    factors, which are functions of V_j^(t), carried along (`E_ipw_step`). Removing the periods
    one at a time from the last gives E[Z], and averaging over i in Omega_j and over j gives the
    AMR. If A_{-j} is instead an independent draw, a two-unit design with confounder spillover
    gives 3/4 against 1/2; if the other units respond to a, the identity is a change of measure
    that holds in every sequential design.
- label: "Eq. (8)"
  sketch: |
    The difference between the s-weighted and plain means is an s-weighted covariance
    (`stab_ratio_sub_mean`). Under a product design the expected weighted totals are sum s_j mu_j
    and sum s_j, so a numerator common to all units gives the AMR as a ratio of expectations;
    Bernoulli probabilities 9/10 and 1/10 with unit-specific numerators give 9/10 against 1/2. For
    the WLS fit, the objective splits into the cell-mean objective plus a nonnegative between-cell
    term (`wlsObj_eq_add`), and `msmEval_bijective` shows the saturated MSM attains the cell
    means.
- label: "Assumption 4"
  sketch: |
    A definition: the expected change in an outcome when treatments beyond proximity p are redrawn
    independently is at most theta_p. It bounds the reach of outcomes only. In the hub design it
    holds with theta_p = 0 for p at least 1, since an outcome reads only its own pair, while the
    weights read the hub's coin at distance N.
- label: "Assumption 5"
  sketch: |
    A definition: one constant bounds every outcome at every history. The outcomes of the
    counterexamples lie in [0, 1].
- label: "Theorem 1"
  sketch: |
    The hub's first coin is a confounder of all pair members' second treatments, with propensity
    3/4 or 1/4. A partner's outcome is the XOR of two such treatments, whose law is the same for
    both biases, so Assumption 1 holds. Given the coin, Chebyshev's inequality puts the weighted
    totals of the cell (1, 1) near their means (`pairSum_small_prob`), so the fitted AMR is at
    most 3/8 or at least 5/8 outside an event of probability 10000/n, while the target is 1/2. Its
    variance is then bounded below, Sigma_N grows like N, and the theorem's three conditions hold.
    The standardized estimate puts vanishing mass on a fixed interval around zero, which a normal
    limit does not. The displayed algebra of the proof (Gram matrix, its inverse for T = 2, and
    the swapped coefficients) is checked separately for unstabilized weights.
- label: "Lemma B.1"
  sketch: |
    Write g(A_i, A_j)/(e_i e_j) as a sum over pairs of histories of g(h, h') times the two
    inverse-propensity indicators, then apply the change of measure for the set {i, j}
    (`E_ipw_eq_E_do`) with Y = 1. This uses the within-period independence built into the
    sequential design, which Assumption 1 as displayed does not give. Under product designs the
    two coordinate blocks factor directly. Complete randomization of two units gives 0 on the left
    and 1 on the right.
- label: "Lemma B.2"
  sketch: |
    Take one period, independent fair coins, and constant outcomes, so the summand for the
    regressor A_i is the coin itself. On a star with bandwidth 1 and kappa the indicator of the
    center, the center's N neighbors cancel the factor 1/N, and the statistic is the center's coin
    minus 1/2. With n blocks of n units the statistic is (1/n) times a sum of n^2 centered coins,
    whose variance is 1/4 by independence. Separately, the covariance of the assignment weights
    Q_i and Q_j is zero beyond distance 2d, because they use disjoint coordinates of a product
    design, and it is 1/36 at distance 2d on a three-unit path.
- label: "Eq. (9)"
  sketch: |
    A definition in matrix form: N times the inverse Gram matrix, the kernel-weighted cross
    product of the outcome-level residuals, and the inverse Gram matrix again, with K_ij = 1 when
    the proximity is at most the bandwidth. The residual of unit i collects every weighted
    regression row whose proximity set contains i.
- label: "Eq. (10)"
  sketch: |
    A definition: Eq. (9) with K replaced by its positive part, built from the eigendecomposition
    with negative eigenvalues set to zero. When K is already positive semidefinite, as in the hub
    design, the two estimators coincide (`posPart_eq_self`).
- label: "Theorem 2"
  sketch: |
    Use the hub design of Theorem 1. For any bandwidth from 2 to N - 1 the kernel has 2 by 2
    blocks, so it is positive semidefinite and equals its positive part, and every neighborhood
    sum in the conditions is bounded or of order N. On the event where the cell totals are near
    their means the residual sums are bounded, so the estimated variance of the contrast is at
    most 10368 (`hub_quad_hac_le`). The true normalized variance is at least N/256, since the
    fitted AMR moves with the hub's coin. A finite inequality does hold: if K is 1 on every
    correlated pair, the expected quadratic form with the positive part is at least the variance
    of the sum.
- label: "Appendix A.2"
  sketch: |
    Differentiating the Bernoulli expectation polynomial in pi_j gives the expected pair effect
    (`hasDerivAt_bernPoly_update`, `margEffect_eq_E`). The sum of all partials is the average
    overall effect (`infEffect_eq_aoe`); splitting each unit's sum over the fibres of the distance
    function writes it as sum over d of |Omega_j(d)| times the contrast of unit-level responses.
    Constant sphere sizes turn this into a combination of AMR contrasts.
```
