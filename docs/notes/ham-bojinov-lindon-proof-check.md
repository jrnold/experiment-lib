# Proof check: Ham, Lindon, Tingley & Bojinov, "Design-Based Confidence Sequences: A General Approach to Risk Mitigation in Panel Experiments" (arXiv:2210.08639)

Lean: `ExperimentLib/Papers/HamBojinovLindon/` (namespace `ExperimentLib.HamBojinovLindon`).
Sorry-free; `scripts/axcheck.sh HamBojinovLindon` passes on the 77 aliases of `Paper.lean` (66
results and 11 witnesses; one more witness is a theorem), with only `propext`, `Classical.choice`
and `Quot.sound`. Built by the `ExperimentLib.Papers.HamBojinovLindon.+` glob in `lakefile.toml`.
`Paper.lean` indexes the numbered results by the paper's numbering.
Python mirror: `tests/test_exact_ham_bojinov_lindon.py`, 190 tests. Exact `Fraction` checks:
Theorem 2.1 on 125 two-point designs, eqs. (9), (10) and (12), the Appendix B slip, the panel
counterexample, the `limsup` counterexample to Theorem C.1, the error terms in the counterexample to
eq. (15), and the post-treatment covariate example. Floating point: the gamma and Gaussian mixtures,
the printed `₁F₁` formula, Fan's inequality on a grid, the mirror counterexample by quadrature,
eq. (13)'s counterexample, and Appendix F with the Lambert W root. One seeded simulation: the
coverage in eq. (14).
Linear: JRN-674. Zotero: `P74QMDC4`.

Source: arXiv v4 (20 Aug 2026, the latest on 2026-12-13); PDF, LaTeX source and a text dump in
`~/data/experiment-lib/papers/2210.08639/` (`src/`, `2210.08639v4.pdf`, `v4.txt`).
Licence: arXiv non-exclusive distribution license 1.0 (so `formalPapers := .ineligible`). v4 lists
the authors as Ham, Lindon, Tingley and Bojinov; the arXiv listing orders them Ham, Bojinov,
Lindon, Tingley, and gives the related DOI 10.1287/mnsc.2024.08235 (Management Science). Theorems
and lemmas share one counter per section (Lemma 3.1, Theorem 3.2; Theorem 4.1, Lemma 4.2,
Theorem 4.3); definitions, assumptions and examples are numbered separately; equations run
(1)–(17). Appendix C adds Theorem C.1 and Example C.1, and Appendix F derives the choice of `η`.

Read from: LaTeX source (`src/main.tex`, v4). This backfill of the source line and outline read it on
2026-12-23. How the original check read the paper is unrecorded: the line above lists the PDF, the
LaTeX source, and a text dump without saying which was used.

## Summary

The design-based core is right. Theorem 2.1 holds exactly, and with the outcome bound imposed at
every time the Fan supermartingale (eq. (13)), Theorem C.1 and the lower half of Theorem 3.2, under
its intended reading, hold as non-asymptotic, time-uniform statements under the randomization
alone. All of these are proved in Lean, including Fan, Grama & Liu's inequality itself, so no cited
inequality enters as a hypothesis. The asymptotic results (Theorem 4.1, Lemma 4.2 and Theorems 4.3,
5.1 and 5.2) rest on Strassen's strong approximation, which no library searched has. Their proofs
were checked by hand, and the exact steps are formalized: eq. (14) with its coverage, and a repair
of Step 3 of Theorem 4.1. No finding shows an asymptotic theorem to be false.

Findings, most severe first:

1. **Theorem 3.2's printed limits are vacuous, and under the intended reading the upper limit
   misses (major; Lean counterexample).** `L_t` is printed as the infimum of the rejection set,
   which is `−∞`, and `U_t = 1 − L_t = +∞`: the whole line, which covers trivially. Under the
   intended reading, `L_t = inf{c : V_t(c) < 2/α}`, the lower limit is valid, but the printed mirror
   `U_t = 1 − L_t` misses the truth on every path in a design that meets every assumption. Negating
   the outcomes gives a valid upper limit, proved in Lean.
2. **Theorem 4.1's Step 3 proves the wrong kind of consistency (moderate; gap by hand, repair
   in Lean).** It shows at best `σ̃²_t − σ̄²_t → 0`, but the coupling needs `σ̃²_t/σ̄²_t → 1`,
   which does not follow when `S̃_t` grows sublinearly, as Assumption 4.1 allows. Lean proves the
   repair: under the outcome bound, `(S_t − S̃_t)/S̃_t → 0` almost surely on `{S̃_t → ∞}`.
3. **Theorem 4.3's "stacking" needs within-period independence (moderate; Lean counterexample for
   the step, exact arithmetic for the first interval, by hand for the rest).** Assumptions 4.2 to
   4.4 allow one coin to assign several units in a period. Then
   `Var(τ̂_1 + τ̂_2) = 16 > 8 = σ²_1 + σ²_2`, and in the stacked filtration positivity fails.
   Theorem 5.2 inherits the gap.
4. **Assumption 2.2's `limsup` bound is too weak for the exact Theorems 3.2 and C.1 and for
   eq. (13) (minor; Lean counterexamples).** One large early outcome makes Theorem C.1 and the
   corrected Theorem 3.2 miss with probability at least `1/2`, and eq. (13)'s process is then not a
   supermartingale. The proofs use the bound at every time.
5. **Appendix F prints `e` for `e^{−1}` (minor; Lean).** The recommended `η` is off (by a factor
   of about 0.85 at `α = 0.05`, computed numerically); validity is unaffected. Lean proves that the
   corrected Lambert W formula gives the unique minimizer.
6. **Appendix B misapplies AM–GM (minor; Lean).** Its choice of `a`, `b` gives the bound
   `2p₀Y(1)²/p₁ + 2p₁Y(0)²/p₀`, not `σ²`. Theorem 2.1 is true.
7. **Eq. (15), a step in the proof of Theorem 4.1, is false as printed (minor; Lean
   counterexample).** It couples `Σ u_j` with Gaussians scaled by the variance bound of eq. (7)
   instead of the true conditional variance. Theorem 4.1 is not refuted: with the true variance the
   step is Strassen's theorem, and the bound then only widens the sequence.
8. **Section 5.1 allows covariates that break positivity (minor; Lean).** The covariates may respond
   to earlier treatment, yet all of `X_{1:T}` is conditioned on. With `X_{t+1} = W_t` the propensity
   given `F_{X,t−1}` is `0` or `1`. Theorem 5.1 assumes positivity, so it is not refuted; the claim
   that such covariates do no harm is.
9. Nits: an index slip in Theorem 2.1; eq. (3) is a tautology; index slips in `A_t` (Theorem 3.2,
   eq. (13)) and in Appendix C; `δ ≥ 0` should be `δ > 0`; Appendix D inverts the rejection set;
   "Taking `α = α̃/2`" is reversed; Assumption 4.3 lacks an absolute value; Assumption 4.1's
   sufficient conditions omit `σ*² > 0`; Theorem 5.2's rate drops the `1/n`; Example 4.1 describes a
   0/1 outcome and simulates a Gaussian one; several captions and cross-references disagree with the
   text.
10. Remarks: Definition 4.1 is weak enough that the asymptotic claims survive findings 2 and 3;
    Strassen's theorem needs the true conditional variance to diverge (a case split covers the
    rest); `p_min` is defined as a realized minimum but must be fixed in advance; Examples 4.1 and
    A.1 and Figure 4's Cauchy errors violate the boundedness or positivity assumptions.

What each finding rests on: findings 1, 4, 5, 6, 7 and 8, the variance step and the positivity
failure in finding 3, and the repair in finding 2 are proved in Lean, with exact or numerical
mirrors in Python. The gap in finding 2 (that the printed argument gives only absolute
consistency), finding 3's consequence for the asymptotic claim, that eq. (15) with the true variance
is Strassen's theorem, and the remarks are hand arguments and are not machine-checked. The nits come
from reading the source.

## Paper outline

Statements are copied by line range from `src/main.tex` (v4). This outline was written after the
Lean, as a backfill on 2026-12-23.

```yaml
estimand: "taubar_t(w^obs_{1:(t-1)}), the running mean of the contemporaneous effects tau_j = Y_j(w^obs_{1:(j-1)}, 1) - Y_j(w^obs_{1:(j-1)}, 0); tau_N for independent units; taubar_{n,t} for panels"
settings:
  intervals:
    random: "the intervals or sets and, as written, nothing else is specified"
    fixed: "the target mu_t"
    law: "generic coverage statements"
    results:
    - "Equation (1)"
    - "Equation (2)"
    - "Definition 4.1"
    - "Equation (6)"
  martingale:
    random: "a nonnegative supermartingale Q_n"
    fixed: "the filtration"
    law: "any law under which Q_n is a supermartingale with Q_0 = 1"
    results:
    - "Lemma 3.1"
  time_series:
    random: "the treatment path W_{1:T} of one unit; propensities p_{t|t-1} may depend on past data; T may be a data-dependent stopping time"
    fixed: "all potential outcomes Y_t(w_{1:t})"
    law: "sequential randomization, p_{t|t-1}(w) = Pr(W_t = w | F_{t-1})"
    results:
    - "Equation (3)"
    - "Definition 2.1"
    - "Equation (4)"
    - "Assumption 2.1"
    - "Equation (5)"
    - "Theorem 2.1"
    - "Assumption 2.2"
    - "Theorem 3.2"
    - "Equation (7)"
    - "Assumption 4.1"
    - "Theorem 4.1"
    - "Example 4.1"
    - "Theorem C.1"
    - "Example C.1"
    - "Equation (13)"
    - "Equation (15)"
    - "Equation (16)"
    - "Equation (17)"
  units:
    random: "the assignments W_i of units arriving one at a time"
    fixed: "potential outcomes Y_i(1), Y_i(0), no interference"
    law: "sequential, possibly adaptive, randomization"
    results:
    - "Definition 4.2"
    - "Lemma 4.2"
    - "Example A.1"
  panel:
    random: "the assignments W_{i,t}, which may adapt to all units' past"
    fixed: "all potential outcomes Y_{i,t}(w_{i,1:t}); n units"
    law: "p_{i,t|t-1}(w) = Pr(W_{i,t} = w | F_{n,t-1})"
    results:
    - "Assumption 4.2"
    - "Assumption 4.3"
    - "Equation (8)"
    - "Assumption 4.4"
    - "Theorem 4.3"
    - "Assumption 5.2"
    - "Theorem 5.2"
    - "Example 5.1"
    - "Equation (11)"
  proxy:
    random: "the treatment assignments"
    fixed: "potential outcomes and the covariates X_{1:T}, both in the filtration F_{X,t-1}; the proxy Y-hat_{t|t-1} is F_{X,t-1}-measurable"
    law: "sequential randomization given F_{X,t-1}"
    results:
    - "Equation (9)"
    - "Equation (10)"
    - "Assumption 5.1"
    - "Theorem 5.1"
    - "Equation (12)"
  gaussian_coupling:
    random: "iid standard Gaussians Z_t"
    fixed: "the variances sigma^2_{j|j-1} as treated in Step 1 of the proof"
    law: "mixture over lambda ~ N(0, eta^2)"
    results:
    - "Equation (14)"
  tuning:
    random: "nothing"
    fixed: "t, alpha, unit variances"
    law: "deterministic minimization over x = eta^2"
    results:
    - "Appendix F"
results:
- label: "Equation (1)"
  kind: "definition"
  source: "own"
  statement: |
    Unfortunately, performing multiple hypothesis tests (what is known informally as ``peeking'' at the data) invalidates the statistical guarantees when the experiment is designed for a single analysis at one fixed time. To formalize this, for a fixed $t$, $I_t$ is a valid confidence interval with type-1 error $\alpha$ for the true treatment effect $\mu_t$ iff
    \begin{equation}
    \label{eq:CI}
    \Pr( \mu_t \in I_t) \geq 1 - \alpha
    \end{equation}
  inherits: []
  depends_on: []
  readings: []
- label: "Equation (2)"
  kind: "definition"
  source: "own"
  statement: |
    To overcome the inflated type-1 error issue, researchers have proposed using methods to compute sequences of confidence intervals that allow analysts to continuously monitor the experiment \citep{michael_paper, nonasymp1, CS_ref1, CS_paper2, howard_nonasymp}. \dwh{For example, many companies, such as Adobe \citep{time_uniform}, Microsoft \citep{ian_bandit}, and Netflix \citep{michael_paper, michael_paper2}, have recently started incorporating the aforementioned methods in their experimentation platforms.} Confidence sequences are sequences of confidence sets with time-uniform coverage guarantees, that is, the probability that \textit{all} confidence sets cover the estimand is at least $1-\alpha$. Formally, a sequence of intervals $\{V_t\}_{t=1}^\infty$ is a $1-\alpha$ confidence sequence for a parameter $\mu_t$, \emph{\emph{e.g.}}, time-varying ATE, if
    \begin{equation}
        \Pr(\forall t, \mu_t \in V_t) \geq 1 - \alpha \iff \Pr(\exists t, \mu_t \notin V_t) \leq \alpha.
    \label{eq:validity}
    \end{equation}
  inherits: []
  depends_on: []
  readings: []
- label: "Equation (3)"
  kind: "definition"
  source: "own"
  statement: |
    We can connect the potential outcomes to the observed outcome by noting that
    \begin{equation}
    \label{eq:obs_outcome}
     \dwh{Y_t = \mathbf{1}(W_{1:t} = w_{1:t}^{obs}) Y_t(w_{1:t}^{obs}) },
    \end{equation}
    \dwh{under the assumption of no non-compliance that is trivially satisfied in our experimental setup throughout the whole paper.} \dwh{For the remainder of the paper for any variable $O_t$, we denote $O_{1:t} = (O_1, \dots, O_t)$.}
  inherits: []
  depends_on: []
  readings:
  - choice: "The printed indicator is of the realized path, so it is always 1"
    reading: "Y_t = Y_t(W_{1:t}), that is, the sum over w of 1(W_{1:t} = w) Y_t(w)"
    evidence: "the next paragraph says Y_t is random only through W_t because the potential outcomes are fixed"
- label: "Definition 2.1"
  kind: "definition"
  source: "cited: Bojinov and Shephard 2019 (key timeseries)"
  statement: |
    \begin{definition}[Contemporaneous Causal Effect \citep{timeseries}]
    \label{def:causal_estimand}
        $$\tau_t(w_{1:(t-1)}^{obs}) := Y_t(w_{1:(t-1)}^{obs}, 1) - Y_t(w_{1:(t-1)}^{obs}, 0), \quad \bar{\tau}_t \coloneqq \frac{1}{t} \sum_{j = 1}^t \tau_j(w_{1:(j-1)}^{obs})$$
    \end{definition}
  inherits: []
  depends_on: []
  readings: []
- label: "Equation (4)"
  kind: "definition"
  source: "own"
  statement: |
    Although the individual treatment effect at time $t$, $Y_t(w_{1:(t-1)}^{obs}, 1) - Y_i(w_{1:(t-1)}^{obs}, 0)$, is never jointly observed, we use the inverse propensity score estimator \citep{IPW, rubin:imbens} $\hat\tau_{t \mid t-1}$ that is unbiased for the individual treatment effect, where
    \begin{equation}
        \hat\tau_{t \mid t-1} \coloneqq \frac{\mathbbm{1}\{W_t = 1 \} Y_t}{p_{t \mid t-1}(1)} - \frac{\mathbbm{1}\{W_t = 0 \} Y_t}{p_{t \mid t-1}(0)}
        \label{eq:IPW}
    \end{equation}
    and \dwh{$p_{t \mid t-1}(w) \coloneqq \Pr(W_t = w \mid \mathcal{F}_{t-1})$. We purposefully allow the treatment assignment to be fully adaptive based on the past data $\mathcal{F}_{t-1}$, as is the case when multi-armed bandits are used. This allows our results to accommodate any adaptive time series experiments, where the propensity scores themselves are changing. For example, in our empirical application evaluating messaging, the company used an adaptive treatment allocation to learn how individuals responded to these message alerts in the past and updated the assignment probabilities of sending another message or not at day $t$ accordingly. Furthermore, this also allows us to tackle the common bandit settings, where an agent is typically tasked to maximize reward and pull the next arm as a function of all the previous treatment assignments \citep{MAB_overview, RLbook}.}
  inherits: []
  depends_on:
  - "Equation (3)"
  readings: []
- label: "Assumption 2.1"
  kind: "assumption"
  source: "own"
  statement: |
    \begin{assumption}[Probabilistic Treatment Assignment]
    \label{assumption:PTA}
    There exists an $\epsilon > 0$ such that for every $t \in \mathbb{N}$, $w \in \{0, 1\}$ the following holding almost surely
    $$0 + \epsilon < p_{t \mid t-1}(w) < 1 - \epsilon$$
    \end{assumption}
  inherits: []
  depends_on: []
  readings: []
- label: "Equation (5)"
  kind: "definition"
  source: "own"
  statement: |
    \begin{equation}
    \text{Var}(\hat\tau_{t \mid t-1} \mid \mathcal{F}_{t-1}) \leq E(\hat \sigma_{t \mid t-1}^2\mid \mathcal{F}_{t-1}), \quad  \hat\sigma_{t \mid t-1}^2 \coloneqq \frac{ \mathbbm{1}\{W_t = 1 \} Y_t^2}{p_{t \mid t-1}(1)^2} + \frac{\mathbbm{1}\{W_t = 0 \}Y_t^2}{p_{{t \mid t-1}}(0)^2},
    \label{eq:sigma_estimate}
    \end{equation}
  inherits: []
  depends_on:
  - "Equation (4)"
  readings: []
- label: "Theorem 2.1"
  kind: "result"
  source: "own"
  statement: |
    \begin{theorem}[Mean and Variance of Inverse Propensity Score Estimator]
    \label{lemma:moment_cond}
    Under Assumption~\ref{assumption:PTA},
    $$\frac{1}{T}\sum_{t = 1}^T E(\hat\tau_{t \mid t-1} \mid \mathcal{F}_{t-1}) = \tau_t(w_{1:(t-1)}^{obs}).$$
    Furthermore, the upper bound of the variance has the following unbiased estimator
    \begin{equation}
    \text{Var}(\hat\tau_{t \mid t-1} \mid \mathcal{F}_{t-1}) \leq E(\hat \sigma_{t \mid t-1}^2\mid \mathcal{F}_{t-1}), \quad  \hat\sigma_{t \mid t-1}^2 \coloneqq \frac{ \mathbbm{1}\{W_t = 1 \} Y_t^2}{p_{t \mid t-1}(1)^2} + \frac{\mathbbm{1}\{W_t = 0 \}Y_t^2}{p_{{t \mid t-1}}(0)^2},
    \label{eq:sigma_estimate}
    \end{equation}
    where all expectations throughout the rest of this paper is taken with respect to the randomness of the treatment assignment conditioning on the potential outcomes.
    \end{theorem}
  inherits:
  - "Assumption 2.1"
  depends_on:
  - "Definition 2.1"
  - "Equation (4)"
  - "Equation (5)"
  readings:
  - choice: "The first display averages over t but keeps a t-indexed effect on the right"
    reading: "E(tauhat_{t|t-1} | F_{t-1}) = tau_t for each t, hence the average of the left side is the running mean taubar_T"
    evidence: "Appendix B (proof of Theorem 2.1) states and proves the per-t identity"
- label: "Assumption 2.2"
  kind: "assumption"
  source: "own"
  statement: |
    \begin{assumption}[Bounded Potential Outcomes Under Carryover Effects]
    $$ \limsup_{t} |Y_t(w_{1:t})| \leq M$$ for all $w_{1:t} \in \{0, 1\}^t$, $M \in \mathbb{R}$, where $\limsup$ is taken over all time points $t = 1, 2, \dots, \infty$.
    \label{assumption:boundedPO_general}
    \end{assumption}
  inherits: []
  depends_on: []
  readings: []
- label: "Lemma 3.1"
  kind: "result"
  source: "cited: Ville (key vile)"
  statement: |
    \begin{lemma}[Ville's Maximal Inequality]
    \label{lemma:ville}
    Let $Q_n$ be a non-negative supermartingale with respect to a filtration $\mathcal{F}$ with initial value $Q_0 = 1$. Then,
        $$\Pr\left(\exists n \in \mathbb{N}_0: Q_n \geq \frac{1}{\alpha}\right) \leq \alpha .$$
    \end{lemma}
  inherits: []
  depends_on: []
  readings: []
- label: "Theorem 3.2"
  kind: "result"
  source: "own"
  statement: |
    We now construct an exact (finite-sample valid) confidence sequence. Building upon existing works in \citep{ian_bandit, fan_lemma} and applying it to our time series setting, we utilize a truncated gamma mixture given by
    $$f(\lambda) = \frac{\delta^\delta e^{-\delta \left(1 - \lambda\right)} \left(1 - \lambda\right)^{\delta - 1}}{\Gamma(\delta) - \Gamma(\delta, \delta)}$$
    \dwh{for any $\delta >0$, where $\Gamma(., .)$ is the incomplete gamma function to help build our exact confidence sequence.}
    \begin{theorem}[Design-based Non-asymptotic Confidence Sequence for the CTE with Gamma Mixture]
    \label{theorem:nonasymp_CS_gamma_mixture}
    Suppose $\{W_t, Y_t\}_{t = 1}^T$ are observed for arbitrary data dependent stopping time $T$, where Assumptions~\ref{assumption:PTA} and \ref{assumption:boundedPO_general} are satisfied. Let $m \coloneqq M/p_{min}$, where $p_{min} = \min\limits_{t, w} p_{t \mid t-1}(w)$, \emph{\emph{i.e.}}, $m$ is the most extreme value our estimate $\hat\tau_t$ can take for any $t$. Denote $S_{t \mid t-1} \coloneqq \sum_{j = 1}^t \hat\sigma_{j \mid j-1}^2$. Let the lower confidence sequence $L_t$ be defined as
      $$L_t := \inf \{\tau_t(w_{1:(t-1)}^{obs}) : V_t(\tau_t(w_{1:(t-1)}^{obs}) \geq \frac{2}{\alpha} \},$$
    where
    $$V_t(\tau_t(w_{1:(t-1)}^{obs})) \coloneqq \left(\frac{\delta^\delta e^{-\delta}}{\Gamma(\delta) - \Gamma(\delta, \delta)}\right) \left(\frac{1}{B_t + \delta}\right) {_1F_1}(1, B_t + \delta + 1, A_t + B_t + \delta)$$ $$A_t \coloneqq \frac{\sum_{j = 1}^t \hat \tau_{t \mid t-1} - \tau_t(w_{1:(t-1)}^{obs}) }  {m}, \quad B_t \coloneqq \frac{S_{t \mid t-1}}{m^2}.$$
    and ${_1F_1}(., .,.)$ is Kummer's confluent hypergeometric function. Similarly, define the upper confidence sequence as
    $$U_t := 1 - \inf \{1 - \tau_t(w_{1:(t-1)}^{obs}) : V_t(1 - \tau_t(w_{1:(t-1)}^{obs}) \geq \frac{2}{\alpha} \}.$$
    Then $(L_t, U_t)$ forms a valid $(1-\alpha)$ confidence sequence for the running mean of the contemporaneous average treatment effect $\bar{\tau}_t(w_{1:(t-1)}^{obs})$.
    \end{theorem}
  inherits:
  - "Assumption 2.1"
  - "Assumption 2.2"
  depends_on:
  - "Definition 2.1"
  - "Equation (4)"
  - "Equation (5)"
  - "Lemma 3.1"
  readings:
  - choice: "A_t writes the summand with index t inside a sum over j, and the argument of V_t is written as tau_t"
    reading: "A_t = (sum_{j<=t} tauhat_{j|j-1} - t tau)/m, with tau the candidate value of the running mean"
    evidence: "the theorem claims coverage of the running mean taubar_t"
  - choice: "Whether p_min is the realized minimum propensity or a constant fixed in advance"
    reading: "m = M/p_min is a pre-specified constant with |tauhat_{t|t-1}| <= m for every t"
    evidence: "the text after the theorem says p_min must be determined before the start of the experiment"
  - choice: "L_t is printed as the infimum of {tau : V_t(tau) >= 2/alpha}, a down-set that is unbounded below, so read literally L_t = -infinity, U_t = +infinity, and the interval covers trivially"
    reading: "L_t = inf{tau : V_t(tau) < 2/alpha}, the smallest candidate not rejected; the Lean counterexamples and the corrected statement are about this reading, and the literal one is recorded as vacuous (not_bddBelow_VFun_ge)"
    evidence: "the theorem calls L_t a lower confidence limit, Appendix D describes the set as bounded from below, and its proof rejects tau when V_t(tau) reaches the threshold"
  - choice: "What the infimum over 1 - tau in U_t ranges over"
    reading: "the printed mirror as it stands: 1 - tau runs over all candidates, so U_t = 1 - L_t"
    evidence: "the display uses the same V_t with argument 1 - tau, and Appendix D justifies it by the mirror trick tau -> 1 - tau"
- label: "Definition 4.1"
  kind: "definition"
  source: "cited: Waudby-Smith et al. 2021 (key time_uniform)"
  statement: |
    \begin{definition}[Asymptotic Confidence Sequences \citep{time_uniform}]
    \label{def:asymp_CS}
    We say that ($\hat\mu_i \pm V_i$) is a two-sided $(1-\alpha)$ asymptotic confidence sequence for a target parameter $\mu_i$ if there exists a non-asymptotic confidence sequence $(\hat\mu_i \pm \tilde{V}_i)$ for $\mu_i$ such that
    \begin{equation}
    \label{eq:asymp_CS_req}
    \frac{\tilde{V}_t}{V_t} \xrightarrow{a.s.} 1.
    \end{equation}
    Furthermore, we say $V_t$ has an approximation rate $R$ if
    $\tilde{V}_t- V_t = O_{a.s.}(R)$, where $R$ can be interpreted as how fast the approximation error $\tilde{V}_t - V_t$ is decreasing.
    \end{definition}
  inherits: []
  depends_on: []
  readings: []
- label: "Equation (6)"
  kind: "definition"
  source: "cited: Waudby-Smith et al. 2021 (key time_uniform)"
  statement: |
    \begin{equation}
    \label{eq:asymp_CS_req}
    \frac{\tilde{V}_t}{V_t} \xrightarrow{a.s.} 1.
    \end{equation}
  inherits: []
  depends_on:
  - "Definition 4.1"
  readings: []
- label: "Equation (7)"
  kind: "definition"
  source: "own"
  statement: |
    In Appendix~\ref{appendix:proof_moments}, we show that $\text{Var}(\hat\tau_{t \mid t-1}) \leq \sigma_{t \mid t-1}^2$, where
    \begin{equation}
    \label{eq:sigma_exp}
        \sigma_{t \mid t-1}^2 =  \frac{Y_t(w_{1:(t-1)}^{obs}, 1)^2}{p_{t \mid t-1}(1)} + \frac{Y_t(w_{1:(t-1)}^{obs}, 0)^2}{p_{t \mid t-1}(0)}.
    \end{equation}
  inherits: []
  depends_on: []
  readings: []
- label: "Assumption 4.1"
  kind: "assumption"
  source: "own"
  statement: |
    \begin{assumption}[Non-Vanishing Variance]
    \label{assumption:var_no_vanish}
    In Appendix~\ref{appendix:proof_moments}, we show that $\text{Var}(\hat\tau_{t \mid t-1}) \leq \sigma_{t \mid t-1}^2$, where
    \begin{equation}
    \label{eq:sigma_exp}
        \sigma_{t \mid t-1}^2 =  \frac{Y_t(w_{1:(t-1)}^{obs}, 1)^2}{p_{t \mid t-1}(1)} + \frac{Y_t(w_{1:(t-1)}^{obs}, 0)^2}{p_{t \mid t-1}(0)}.
    \end{equation}
    We say Assumption~\ref{assumption:var_no_vanish} holds if
    $$\frac{1}{\sum_{j = 1}^t \sigma_{t \mid t-1}^2} = o(1) \iff \tilde{S}_t \coloneqq \sum_{j = 1}^t \sigma_{j \mid j-1}^2 \xrightarrow{t \rightarrow \infty} \infty  \text{ almost surely.}$$
    \end{assumption}
  inherits: []
  depends_on:
  - "Equation (7)"
  readings:
  - choice: "The sum over j has summand index t"
    reading: "Stilde_t = sum_{j<=t} sigma^2_{j|j-1}"
    evidence: "the second half of the same display writes the summand with index j"
- label: "Theorem 4.1"
  kind: "result"
  source: "own"
  statement: |
    \begin{theorem}[Design-based Asymptotic Confidence Sequences for the Contemporaneous Treatment Effect with Carryover Effects]
    Suppose $\{W_t, Y_t\}_{t = 1}^T$ are observed for arbitrary data dependent stopping time $T$, where Assumptions~\ref{assumption:PTA}-~\ref{assumption:var_no_vanish} are satisfied. Then,
    $$ \frac{1}{t} \sum_{j = 1}^t \hat\tau_{j \mid j -1} \pm  \frac{1}{t} \sqrt{ \frac{S_{t \mid t-1} \eta^2 + 1}{\eta^2} \log \Bigg( \frac{S_{t \mid t-1} \eta^2 + 1}{\alpha^2}\Bigg) } $$
    forms a valid $(1-\alpha)$ asymptotic confidence sequence for the running mean of the CTE, $\bar{\tau}_t(w_{1:(t-1)}^{obs})$, with approximation rate $o\left(\sqrt{\tilde{S}_{t \mid t-1} \log \tilde{S}_{t \mid t-1}}/t\right)$ for any pre-specified constant $\eta > 0$, where $S_{t \mid t-1}$ is defined in Theorem~\ref{theorem:nonasymp_CS_gamma_mixture}.
    \label{theorem:main_general_thm}
    \end{theorem}
  inherits:
  - "Assumption 2.1"
  - "Assumption 2.2"
  - "Assumption 4.1"
  depends_on:
  - "Definition 2.1"
  - "Equation (4)"
  - "Equation (5)"
  - "Definition 4.1"
  readings: []
- label: "Example 4.1"
  kind: "result"
  source: "own"
  statement: |
    \begin{example}[Novelty Effect of Message Alerting Treatment]
    \label{example:carryover}
    Inspired by a Netflix case discussed later in Section~\ref{section:application}, suppose  one individual is experimented on across day $t$ and the treatment is whether to send a push notification over text or email to this individual at day $t$ ($W_t = 1$) or not ($W_t = 0$). We record whether the individual engaged with the product on day $t$ or not, \emph{i.e.}, $Y_t = 1$ if the individual engaged on day $t$. For simplicity, suppose the individual is randomly selected to receive a message at day $t$ or not with a fair $\text{Bern}(0.5)$ coin flip. Suppose the user's engagement increases substantially in the beginning based on the new treatment but the treatment effect diminishes over time (to zero) because the user has grown used to the treatment (often known as novelty effect). Furthermore, we assume that the message alerting treatment is only effective if the user did not receive a message alert at the previous time. Formally, we simulate data under the following model:
    $$Y_t(w_{t-1} = 0, w_t = 1) = Y_t(w_{t-1} = 0, w_t = 0) + 500/\sqrt{t}$$
    and $Y_t(w_{t-1} = 0, w_t = 0) = Y_t(w_{t-1} = 1, w_t = 0) = Y_t(w_{t-1} = 1, w_t = 1) \sim N(25, 10^2)$, \emph{\emph{i.e.}}, there is indeed carryover effects. We exaggerate the initial treatment effect to start at 500, which decreases with order $1/\sqrt{t}$, to clearly show the time varying effect. Figure~\ref{fig:carryover_example} shows that the confidence sequence uniformly covers the true time varying running mean of the contemporaneous treatment effect (in red) at all times. Although the analyst would reject the null effect at approximately $t = 200$, the analyst would also see a diminishing time varying treatment effect had the analyst suspected a novelty effect and continued running the experiment.
    \end{example}
  inherits: []
  depends_on:
  - "Theorem 4.1"
  readings: []
- label: "Definition 4.2"
  kind: "definition"
  source: "own"
  statement: |
    \begin{definition}[Finite-Sample Average Treatment Effect]
    \label{def:ATE}
        $$\tau_N := \frac{1}{N} \sum_{i = 1}^N Y_i(1) - Y_i(0),$$
    \end{definition}
  inherits: []
  depends_on: []
  readings: []
- label: "Lemma 4.2"
  kind: "result"
  source: "own"
  statement: |
    \begin{lemma}[Design-based Asymptotic Confidence Sequence for the ATE]
    Assume the same setting as that in Theorem~\ref{theorem:main_general_thm}\footnote{In Assumption~\ref{assumption:var_no_vanish} the expression of $\sigma_{t \mid t-1}^2$ contained $Y_t(w_{1:(t-1)}^{obs}, 1)^2, Y_t(w_{1:(t-1)}^{obs}, 0)^2$. For this setting, we replace those potential outcomes with $Y_i(1)^2, Y_i(0)^2$ since there is no carryover effect.} is satisfied. Then,
    $$ \frac{1}{n} \sum_{i = 1}^n \hat\tau_i \pm  \frac{1}{n} \sqrt{ \frac{S_n \eta^2 + 1}{\eta^2} \log \Bigg( \frac{S_n \eta^2 + 1}{\alpha^2}\Bigg) }$$
    forms a valid $(1-\alpha)$ asymptotic confidence sequence for the average treatment effect $\tau_n$ with approximation rate $o\left(\sqrt{\tilde{S}_n \log \tilde{S}_n}/n \right)$ for any pre-specified constant $\eta > 0$.
    \label{theom:main_thm1_ATE}
    \end{lemma}
  inherits:
  - "Assumption 2.1"
  - "Assumption 2.2"
  - "Assumption 4.1"
  depends_on:
  - "Theorem 4.1"
  - "Definition 4.2"
  readings: []
- label: "Assumption 4.2"
  kind: "assumption"
  source: "own"
  statement: |
    \begin{assumption}[Independence of Potential Outcome Across Units]
    $Y_{i, t}(w_{-i, 1:t}, w_{i, 1:t}) = Y_{i, t}(w_{-i, 1:t}', w_{i, 1:t})$ for all $w_{-i, 1:t}, w_{-i, 1:t}'$,  $i = 1, 2, \dots, n$, and $t = 1, 2, \dots, T$, where $w_{-i, 1:t}$ denotes the treatment assignment paths for all units up to time $t$ except unit $i$.
    \label{assumption:ind_PO}
    \end{assumption}
  inherits: []
  depends_on: []
  readings: []
- label: "Assumption 4.3"
  kind: "assumption"
  source: "own"
  statement: |
    \begin{assumption}[Bounded Potential Outcomes and Treatment Assignment in Panel Data Setting]
    \label{assumption:panel_data_regularity}
    $$\limsup_{i, t} Y_{i, t}(w_{i, 1:t}) \leq  M, \quad 0 + \epsilon < p_{i,t \mid t-1}(w) \coloneqq \Pr(W_{i,t} = w \mid \mathcal{F}_{n, t-1}) < 1 - \epsilon,$$
    for $M \in \mathbb{R}$ and all $i = 1, 2, \dots, n$, $t = 1, 2, \dots, T$, and $w_{i, 1:t} \in \{0, 1\}^t$, where $\limsup$ is taken over all units $i$ and time periods $t$.
    \end{assumption}
  inherits: []
  depends_on: []
  readings: []
- label: "Equation (8)"
  kind: "definition"
  source: "own"
  statement: |
    \begin{equation}
    \label{eq:ATE}
    \tau_{n,t}(w_{1:n, 1:(t-1)}^{obs}) := \frac{1}{n} \sum_{i = 1}^{n}Y_{i, t}(w_{i, 1:(t-1)}^{obs}, 1) - Y_{i,t}(w_{i, 1:(t-1)}^{obs}, 0),
    \end{equation}
  inherits:
  - "Assumption 4.2"
  depends_on: []
  readings: []
- label: "Assumption 4.4"
  kind: "assumption"
  source: "own"
  statement: |
    \begin{assumption}[None Vanishing Variance for Panel Data Setting]
    \label{assumption:var_no_vanish_panel}
    Let $\text{Var}(\hat\tau_{i, t \mid t-1} \mid \mathcal{F}_{n, t-1}) \leq \sigma_{i, t \mid t-1}^2$, where $\sigma_{i, t \mid t-1}^2$ is equivalent to $\sigma_{t \mid t-1}^2$ (defined in Assumption~\ref{assumption:var_no_vanish}) except it is defined for individual level potential outcomes. Then we assume that
    $$\frac{1}{\sum_{j = 1}^t \sigma_{\bullet, j \mid j-1}^2} = o(1) \iff \tilde{S}_{\bullet, t \mid t-1}\coloneqq \sum_{j = 1}^t \sigma_{\bullet, j \mid j-1}^2 \xrightarrow{t \rightarrow \infty} \infty \text{ almost surely,}$$
    where $\sigma_{\bullet, t \mid t-1}^2 = \sum_{i = 1}^n \sigma_{i, t \mid t-1}^2$.
    \end{assumption}
  inherits: []
  depends_on:
  - "Assumption 4.1"
  - "Equation (7)"
  readings: []
- label: "Theorem 4.3"
  kind: "result"
  source: "own"
  statement: |
    \begin{theorem}[Design-Based Confidence Sequence for the Average Contemporaneous Treatment Effect for Panel Data]
    Suppose $\{W_{i,t}, Y_{i,t}\}_{i,t}$ are observed for all units $i = 1, 2, \dots, n$ and $t = 1, 2, \dots, T$ for any arbitrary data dependent stopping time $T$, where Assumptions~\ref{assumption:ind_PO}-\ref{assumption:var_no_vanish_panel} are satisfied. Denote $\bar{\tau}_{n, t}(w_{1:n, 1:(t-1)}^{obs}) \coloneqq \frac{1}{t}\sum_{j = 1}^t \tau_{n,j}(w_{1:n, 1:(j-1)}^{obs})$ as the running mean for the average contemporaneous treatment effect defined in Equation~\eqref{eq:ATE} and $S_{\bullet, t \mid t-1} \coloneqq \sum_{j = 1}^t  \hat\sigma_{\bullet, j \mid j -1}^2 $. Then,
    $$\frac{1}{t} \sum_{j = 1}^t \hat\tau_{\bullet, j \mid j-1} \pm  \frac{1}{tn} \sqrt{ \frac{S_{\bullet, t \mid t-1} \eta^2 + 1}{\eta^2} \log \Bigg( \frac{S_{\bullet, t \mid t-1} \eta^2 + 1}{\alpha^2}\Bigg) } $$
    forms a valid $(1-\alpha)$ asymptotic confidence sequence for $\bar{\tau}_{n, t}(w_{1:n, 1:(t-1)}^{obs})$ with approximation rate $\break o\left(\sqrt{\tilde{S}_{\bullet, t \mid t-1} \log \tilde{S}_{\bullet, t \mid t-1}} /tn\right)$ and for any pre-specified constant $\eta > 0$.
    \label{theom:panel_aggregation}
    \end{theorem}
  inherits:
  - "Assumption 4.2"
  - "Assumption 4.3"
  - "Assumption 4.4"
  depends_on:
  - "Equation (8)"
  - "Definition 4.1"
  - "Theorem 4.1"
  readings: []
- label: "Equation (9)"
  kind: "definition"
  source: "own"
  statement: |
    \begin{equation}
    \hat{\tau}_{t \mid t-1}^X \coloneqq \frac{\mathbbm{1}\{W_t = 1 \} \{Y_t - \hat Y_{t \mid t-1} \}}{p_{t \mid t-1}(1)} - \frac{\mathbbm{1}\{W_t = 0 \}\{Y_t - \hat Y_{t \mid t-1} \}}{p_{t \mid t-1}(0)},
    \label{eq:proxy_outcome}
    \end{equation}
  inherits: []
  depends_on:
  - "Equation (4)"
  readings: []
- label: "Equation (10)"
  kind: "definition"
  source: "own"
  statement: |
    \begin{equation}
        \hat \gamma_{t \mid t-1}^2 \coloneqq \frac{ \mathbbm{1}\{W_t = 1 \} \{Y_t - \hat Y_{t \mid t-1} \}^2}{p_{t \mid t-1}(1)^2} + \frac{\mathbbm{1}\{W_t = 0 \}\{Y_t - \hat Y_{t \mid t-1} \}^2}{p_{t \mid t-1}(0)^2},
    \label{eq:sigma2_estimate}
    \end{equation}
  inherits: []
  depends_on:
  - "Equation (9)"
  readings: []
- label: "Assumption 5.1"
  kind: "assumption"
  source: "own"
  statement: |
    \begin{assumption}[Non-Vanishing Variance with Proxy Outcomes]
    $\text{Var}(\hat\tau_{t \mid t-1}^X \mid \mathcal{F}_{X, t-1}) \leq \gamma_{t \mid t-1}^2 $, where $\gamma_{t \mid t-1}^2$ is provided in Appendix~\ref{appendix:proof_moments} Equation~\eqref{eq:gamma_exp_appendix} and similar to the expression in Equation~\eqref{eq:sigma_exp} except we replace each potential outcome in the numerator with $Y_t(w_{1:(t-1)}^{obs}, \bullet) - \hat Y_{t \mid t-1}$. Then we assume that
    $$\frac{1}{\sum_{j = 1}^t \gamma_{j \mid j-1}^2} = o(1) \iff \tilde{S}_{t \mid t - 1}^X \coloneqq \sum_{j = 1}^t \gamma_{j \mid j-1}^2 \xrightarrow{t \rightarrow \infty} \infty \text{ almost surely.}$$
    Further, we have that the predictions do not return infinity, \emph{\emph{i.e.}}, $|\hat Y_{t \mid t-1}| \leq M'$ for all $t$ and $M' \in \mathbb{R}$.
    \label{assumption:proxy_var_vanish}
    \end{assumption}
  inherits: []
  depends_on:
  - "Equation (9)"
  - "Equation (12)"
  readings: []
- label: "Theorem 5.1"
  kind: "result"
  source: "own"
  statement: |
    \begin{theorem}[Design-based Asymptotic Confidence Sequence Using Proxy Outcomes]
    Suppose $\{W_t, Y_t, X_t\}_{t = 1}^T$ are observed for arbitrary data dependent stopping time $T$, where Assumptions~\ref{assumption:PTA}\footnote{In Assumption~\ref{assumption:PTA}, we allow our adaptive probability treatment assignments to adapt to the covariate values $X$ by replacing $\mathcal{F}_{t-1}$ with $\mathcal{F}_{X, t-1}$ for this theorem.}, \ref{assumption:boundedPO_general}, and \ref{assumption:proxy_var_vanish} are satisfied. Let $S_{t \mid t-1}^X \coloneqq \sum_{j = 1}^t \hat\gamma_{j \mid j -1}^2$. Then,
    $$ \frac{1}{t} \sum_{j = 1}^t \hat\tau_{j \mid j -1}^X \pm  \frac{1}{t} \sqrt{ \frac{S_{t \mid t-1}^X \eta^2 + 1}{\eta^2} \log \Bigg( \frac{S_{t \mid t-1}^X \eta^2 + 1}{\alpha^2}\Bigg) }$$
    forms a valid $(1-\alpha)$ asymptotic confidence sequence for the running mean of the contemporaneous treatment effect $\bar{\tau}_t(w_{1:(t-1)}^{obs})$ with approximation rate $o\left(\sqrt{\tilde{S}_{t \mid t-1}^X \log \tilde{S}_{t \mid t-1}^X}/t\right)$ for any pre-specified constant $\eta > 0$.
    \label{theom:proxy_outcome}
    \end{theorem}
  inherits:
  - "Assumption 2.1"
  - "Assumption 2.2"
  - "Assumption 5.1"
  depends_on:
  - "Equation (9)"
  - "Equation (10)"
  - "Definition 4.1"
  - "Theorem 4.1"
  readings:
  - choice: "Which covariates the theorem allows: Section 5.1 lets X_t depend on earlier assignments and puts all of X_{1:T} in F_{X,t-1}"
    reading: "any covariates for which Assumption 2.1 holds given F_{X,t-1}, as the theorem's footnote requires"
    evidence: "footnote to the theorem; the prose claim that conditioning on X_{1:T} does no harm is recorded as a finding"
- label: "Assumption 5.2"
  kind: "assumption"
  source: "own"
  statement: |
    \begin{assumption}[Non-Vanishing Variance with Proxy Outcome Variances for Panel Data]
    Let $\text{Var}(\hat\tau_{i, t \mid t-1}^X \mid \mathcal{F}_{X, n, t-1}) \leq \gamma_{i, t \mid t-1}^2 $, where $\gamma_{i, t \mid t-1}^2$ is equivalent to $\gamma_{t \mid t-1}^2$ (defined in Assumption~\ref{assumption:proxy_var_vanish}) except for individual level potential outcomes and adaptive probability assignments. Then we assume that
    $$\frac{1}{\sum_{j = 1}^t \gamma_{\bullet, j \mid j-1}^2} = o(1) \iff \tilde{S}_{\bullet, t \mid t - 1}^X \coloneqq \sum_{j = 1}^t \gamma_{\bullet, j \mid j-1}^2 \xrightarrow{t \rightarrow \infty} \infty \text{ almost surely,}$$
    where $\gamma_{\bullet, t \mid t-1}^2 = \sum_{i = 1}^n \gamma_{i, t \mid t-1}^2$. Further, we have that the predictions do not return infinity, \emph{i.e.}, $|\hat Y_{i, t \mid t-1}| \leq M'$ for all $i, t$ and $M' \in \mathbb{R}$.
    \label{assumption:proxy_var_vanish_panel}
    \end{assumption}
  inherits: []
  depends_on:
  - "Assumption 5.1"
  readings: []
- label: "Theorem 5.2"
  kind: "result"
  source: "own"
  statement: |
    \begin{theorem}[Design-based Asymptotic Confidence Sequence Using Proxy Outcomes for Panel Data]
    Suppose $\{W_{i,t}, Y_{i,t}, X_{i,t}\}_{i, t}$ are observed for arbitrary data dependent stopping time $T$ and $i = 1, 2, \dots, n$ units, where Assumptions~\ref{assumption:ind_PO}, \ref{assumption:panel_data_regularity}\footnote{In Assumption~\ref{assumption:panel_data_regularity}, we further allow our adaptive probability treatment assignments to adapt to covariate values $X$ by replacing $\mathcal{F}_{n, t-1}$ with $\mathcal{F}_{X, n, t-1}$ for this theorem.}, and \ref{assumption:proxy_var_vanish_panel} are satisfied. Let $S_{\bullet, t \mid t-1}^X \coloneqq \sum_{j = 1}^t \hat\gamma_{\bullet, j \mid j -1}^2$. Then,
    $$ \frac{1}{t} \sum_{j = 1}^t \hat\tau_{\bullet, j \mid j -1}^X \pm  \frac{1}{tn} \sqrt{ \frac{S_{\bullet, t \mid t-1}^X \eta^2 + 1}{\eta^2} \log \Bigg( \frac{S_{\bullet, t \mid t-1}^X \eta^2 + 1}{\alpha^2}\Bigg) } $$
    forms a valid $(1-\alpha)$ asymptotic confidence sequence for the running mean of the average contemporaneous treatment effect $\bar{\tau}_{n, t}(w_{1:n, 1:(t-1)}^{obs})$ with approximation rate $o\left(\sqrt{\tilde{S}_{\bullet, t \mid t-1}^X \log \tilde{S}_{\bullet, t \mid t-1}^X}/t\right)$ for any pre-specified constant $\eta > 0$.
    \label{theom:proxy_outcome_paneldata}
    \end{theorem}
  inherits:
  - "Assumption 4.2"
  - "Assumption 4.3"
  - "Assumption 5.2"
  depends_on:
  - "Equation (8)"
  - "Definition 4.1"
  - "Theorem 4.3"
  - "Theorem 5.1"
  readings: []
- label: "Example 5.1"
  kind: "result"
  source: "own"
  statement: |
    \begin{example}[Unit Varying Treatment Effects in Linear Models]
    \label{example:panel_data}
    Suppose that every individual has an engagement score that is a function of the previous day's engagement and covariate $X$. Further suppose that each user has a user-specific treatment effect. More formally,
    \begin{align*}
        Y_{i,t}(0) &= \rho Y_{i, t-1}(0) + \beta X_i + \epsilon_{i, t}, \quad |\rho| \leq 1, \quad \epsilon_{i,t} \overset{iid}{\sim} N(0, 10^2) \\
        Y_{i, t}(1) &= Y_{i, t}(0) + \mu_i, \quad \mu_i \sim N(\mu, 10^2) \\
        Y_{i, 0} & \overset{iid}{\sim} \beta X_i + \epsilon_{i, 0}, \quad X_i \overset{iid}{\sim} N(25, 5^2), \quad  W_{i, t} \overset{iid}{\sim} \text{Bern}(0.5) \text{ for all } i, t
    \end{align*}
    This scenario reflects a practical example where each unit may react differently to the treatment, but overall the treatment effect changes the engagement level by $\mu$ on average. For simplicity, we use a time-invariant covariate $X_i$ that also has a stationary relationship $\beta$ across time. Lastly, all examples thus far have assumed the potential outcomes come from some independent distribution. Because the design-based approach conditions on the potential outcome, we can allow for any arbitrary dependence. In this case, we demonstrate it for an AR(1) process, where each user's current engagement is only dependent on previous engagement. We set $n = 20, T = 100, \beta = 1, \rho = 0.5, \mu = 20$ for this example.
    For the left panel of Figure~\ref{fig:panel_data_ex}, we build the confidence sequence using Theorem~\ref{theom:panel_aggregation} by pretending we do not observe $X_i$. For the right panel of Figure~\ref{fig:panel_data_ex}, we build the confidence sequence using Theorem~\ref{theom:proxy_outcome_paneldata}, where $\hat Y_{i, t \mid t-1}^X$ is the predicted response from an ordinary least square regression of all responses $Y$ on all covariates $X$ available at time $t$. Consequently, as $t$ grows, $\hat\beta$ becomes more accurate, allowing a reduction in variance proportional to $(\beta X_i)^2$. Figure~\ref{fig:panel_data_ex} shows that using proxy outcomes substantially reduces the confidence sequence width. For example, the right panel would reject the null average treatment effect by $t = 6$ while the left panel would reject it by $t = 43$, approximately a seven times reduction.
    \end{example}
  inherits: []
  depends_on:
  - "Theorem 4.3"
  - "Theorem 5.2"
  readings: []
- label: "Equation (11)"
  kind: "definition"
  source: "own"
  statement: |
    \begin{equation}
    Y_{i,t}(0) = \rho Y_{i, t-1}(0) + |x \sin(x)| + \epsilon_{i, t}
    \label{eq:non_linear_setup}
    \end{equation}
  inherits: []
  depends_on:
  - "Example 5.1"
  readings: []
- label: "Example A.1"
  kind: "result"
  source: "own"
  statement: |
    \begin{example}[Two Arm Bandit]
    \label{example:bandit}
    Suppose for simplicity the two-arm bandit problem, where an agent pulls either arm A (control) or arm B (treatment). Suppose the rewards under arms A and B have distributions $N(1, 1)$ and $N(2,1)$, respectively. Consider the following adaptive probabilities for the $n^\text{th}$ individual
    $$p_{n \mid n-1}(1) = \frac{\bar{Y}_{1, n-1}}{\bar{Y}_{1, n-1} + \bar{Y}_{0, n-1}}, \quad n > 10$$
    and $p_{n \mid n-1}(0) = 1-  p_{n \mid n-1}(1)$, where $\bar{Y}_{1, n-1}$ is the sample mean of arm B using the realized samples for $i = 1, 2, \dots, n-1$ and $\bar{Y}_{0, n-1}$ is defined similarly. In other words, the agent upweights the arm that produce a higher mean reward based on the sample means. Lastly, the agent flips a fair coin for the first ten time periods (exploration period). Figure~\ref{fig:bandit_example} shows that even under adaptively sampled data, our confidence sequence tightens to the desired truth. For this case, the agent would likely terminate the experiment at approximately $n = 150$ because the reward from arm $B$ is statistically significantly higher than the reward from arm $A$.
    \end{example}
  inherits: []
  depends_on:
  - "Lemma 4.2"
  readings: []
- label: "Equation (12)"
  kind: "definition"
  source: "own"
  statement: |
    Lastly, $\gamma_{t \mid t-1}^2$ defined in Assumption~\ref{assumption:proxy_var_vanish} can be obtained by replacing $Y_t(w_{1:(t-1)}^{obs}, \bullet)$ with a new ``residualized'' potential outcome $\tilde{Y}_t(w_{1:(t-1)}^{obs}, \bullet) := Y_t(w_{1:(t-1)}^{obs}, \bullet) - \hat Y_{t \mid t-1}$. Since all the proof is conditioned on the filtration, the above is equivalent to introducing a constant and therefore we have that
    \begin{equation}
    \label{eq:gamma_exp_appendix}
     \gamma_{t \mid t-1}^2 =  \frac{\tilde{Y}_t(w_{1:(t-1)}^{obs}, 1)^2}{p_{t \mid t-1}(1)} + \frac{\tilde{Y}_t(w_{1:(t-1)}^{obs}, 0)^2}{p_{t \mid t-1}(0)}.
    \end{equation}
  inherits: []
  depends_on:
  - "Equation (7)"
  - "Equation (9)"
  readings: []
- label: "Theorem C.1"
  kind: "result"
  source: "own"
  statement: |
    \begin{theorem}[Design-based Non-asymptotic Confidence Sequence for the CTE]
    \label{theorem:nonasymp_CS}
    Suppose $\{W_t, Y_t\}_{t = 1}^T$ are observed for arbitrary data dependent stopping time $T$, where Assumptions~\ref{assumption:PTA} and \ref{assumption:boundedPO_general} are satisfied. Then,
      $$ \frac{1}{t} \sum_{j = 1}^t \hat\tau_{j \mid j-1} \pm \left[\frac{m(m+1)}{t} \log \Bigg( \frac{2}{\alpha} \Bigg) + \frac{S_{t \mid t-1}}{t} \left(\frac{m+1}{m}\log\Big(1 + \frac{1}{m} \Big) - \frac{1}{m} \right) \right] $$
    forms a valid $(1-\alpha)$ confidence sequence for \dwh{the running mean of the contemporaneous average treatment effect $\bar{\tau}_t(w_{1:(t-1)}^{obs})$}.
    \end{theorem}
  inherits:
  - "Assumption 2.1"
  - "Assumption 2.2"
  depends_on:
  - "Definition 2.1"
  - "Equation (4)"
  - "Equation (5)"
  - "Theorem 3.2"
  - "Lemma 3.1"
  readings:
  - choice: "m and S_{t|t-1} are not redefined in Appendix C"
    reading: "m = M/p_min and S_{t|t-1} = sum_{j<=t} sigmahat^2_{j|j-1}, as in Theorem 3.2"
    evidence: "the proof uses |tauhat_{t|t-1}| <= m and tauhat^2 = sigmahat^2"
- label: "Example C.1"
  kind: "result"
  source: "own"
  statement: |
    \begin{example}[Simple Messaging Alerting Treatment]
    \label{example:nonasymp}
    Suppose the same scenario as Example~\ref{example:carryover} but simplified to a stationary constant treatment effect, \emph{i.e.}, no novelty effect but there is a constant treatment effect of $0.10$ across time.
    Then, in the notation from Theorem \ref{theorem:nonasymp_CS}, $M = 1$ and $m = 1/0.5 = 2$. Furthermore, the \dwh{the running mean of the CTE} is roughly -0.1 at any time $t$. \dwh{Although this scenario is largely simplified to remove any non-stationary, i.e., the user responds exactly the same way to a message alert at any time $t$, we present it this way to pedagogically demonstrate the theoretical properties of Theorem~\ref{theorem:nonasymp_CS}.}
    The left and right panels of Figure~\ref{fig:nonasymp_example} show the confidence sequence from applying Theorem~\ref{theorem:nonasymp_CS} on one simulated experimental data in the aforementioned setting for $T = 500$ and $T = 10,000$ time points, respectively. The left panel shows that the analyst would likely stop at the $t = 210^\text{th}$ time because the confidence sequence shows a statistically significant negative treatment effect (the first time the red contours do not overlap the black dotted line), mitigating further harm. However, the right panel shows that the confidence width does not shrink despite a large $T = 10,000$, illustrating the aforementioned limitations.
    \end{example}
  inherits: []
  depends_on:
  - "Theorem C.1"
  - "Example 4.1"
  readings: []
- label: "Equation (13)"
  kind: "result"
  source: "own"
  statement: |
    \label{appendix:proof_extension}
    The above proof shows that
    \begin{equation}
    \label{eq:super_martingale}
    M_t \coloneqq \exp\left( \lambda A_t  + B_t (\lambda + \log(1 - \lambda)) \right)
    \end{equation}
    is a super-martingale with initial value 1, where
    $$A_t \coloneqq \frac{\sum_{j = 1}^t \hat \tau_{t \mid t-1} - \tau_t(w_{1:(t-1)}^{obs}) }  {m}, \quad B_t \coloneqq \frac{S_{t \mid t-1}}{m^2}.$$
  inherits:
  - "Assumption 2.1"
  - "Assumption 2.2"
  depends_on:
  - "Theorem 2.1"
  - "Theorem 3.2"
  readings:
  - choice: "A_t writes the summand with index t inside a sum over j; the range of lambda is not repeated"
    reading: "A_t = sum_{j<=t} (tauhat_{j|j-1} - tau_j)/m and lambda in [0, 1)"
    evidence: "Appendix C proves the supermartingale from Fan's inequality with that range and per-step terms"
- label: "Equation (14)"
  kind: "result"
  source: "own"
  statement: |
    Since $M_t$ is a non-negative martingale with initial value one, we can use Lemma~\ref{lemma:ville} to claim that
    \begin{equation}
    \label{eq:gaussian_CS}
    \begin{aligned}
    &\Pr(\forall t \geq 1, M_t < 1/\alpha) \geq 1 - \alpha \\
    =& \Pr\left(\forall t \geq 1, \left|\frac{1}{t} \sum_{j = 1}^t \sigma_{j \mid j-1} Z_j\right| < \sqrt{ \frac{2(t\bar{\sigma}_t^2 \eta^2 + 1)}{t^2 \eta^2} \text{log}\Bigg( \frac{\sqrt{t\bar{\sigma}_t^2\eta^2 + 1}}{\alpha} \Bigg)} \right) \geq 1 - \alpha,
    \end{aligned}
    \end{equation}
    where the last line follows from taking the logarithm and simple algebraic manipulation.
  inherits: []
  depends_on:
  - "Lemma 3.1"
  - "Equation (7)"
  readings:
  - choice: "Whether the sigma_{j|j-1} are constants or functions of the past"
    reading: "functions of the past, with Z_j standard Gaussian and independent of the past; constants are a special case"
    evidence: "sigma_{j|j-1} is F_{j-1}-measurable by eq. (7), while Step 1 treats it as fixed"
- label: "Equation (15)"
  kind: "result"
  source: "cited: Strassen 1967, Theorem 4.4, eq. (159) (key stratssen)"
  statement: |
    The remaining conditions are identical and we omit the uniform integrability condition in Equation (138) of \citep{stratssen} since it holds trivially under our bounded potential outcome for Assumption~\ref{assumption:boundedPO_general} and our strong positivity in Assumption~\ref{assumption:boundedPO_general}.  Lastly, although this theorem uses the actual variance (not an upper bound), using an upper bound only makes the confidence sequence width strictly wider and hence the validity still holds.
    Finally, utilizing Theorem 4.4 Equation (159) in \citep{stratssen}, we have that
    \begin{equation}
    \label{eq:strong_approx}
        \frac{1}{t} \sum_{j = 1}^t u_j = \frac{1}{t} \sum_{j = 1}^t \sigma_{j \mid j-1} Z_j + o\left(\frac{\tilde{S}_{t \mid t-1}^{3/8}\log(\tilde{S}_{t \mid t-1})}{t} \right) \quad a.s.,
    \end{equation}
  inherits:
  - "Assumption 2.1"
  - "Assumption 2.2"
  depends_on:
  - "Theorem 2.1"
  - "Assumption 4.1"
  readings:
  - choice: "Which sigma_{j|j-1} multiplies Z_j"
    reading: "the printed symbol, that is the square root of the variance bound in eq. (7)"
    evidence: "the notation is defined once, in eq. (7), and the sentence before the display contrasts it with the actual variance the theorem uses"
- label: "Equation (16)"
  kind: "result"
  source: "own"
  statement: |
    Combining Equation~\eqref{eq:gaussian_CS} and Equation~\eqref{eq:strong_approx} implies that with probability at least $(1 - \alpha)$,
    \begin{equation}
    \label{eq:nonasymp_proofCS}
      \forall t \geq 1, \left|\frac{1}{t} \sum_{i=1}^t u_i \right| < \sqrt{ \frac{2(t\bar{\sigma}_t^2 \eta^2 + 1)}{t^2 \eta^2} \text{log}\Bigg( \frac{\sqrt{t\bar{\sigma}_t^2\eta^2 + 1}}{\alpha} \Bigg)} +  o\left(\frac{\tilde{S}_{t \mid t-1}^{3/8}\log(\tilde{S}_{t \mid t-1})}{t} \right).
    \end{equation}
  inherits:
  - "Assumption 2.1"
  - "Assumption 2.2"
  - "Assumption 4.1"
  depends_on:
  - "Equation (14)"
  - "Equation (15)"
  readings: []
- label: "Equation (17)"
  kind: "result"
  source: "own"
  statement: |
    Using Assumption~\ref{assumption:var_no_vanish}, we have that
    \begin{equation}
    \frac{1}{t} \sum_{j = 1}^t \hat\tau_{j \mid j-1} \pm \sqrt{ \frac{2(t\bar{\sigma}_t^2 \eta^2 + 1)}{t^2 \eta^2} \text{log}\Bigg( \frac{\sqrt{t\bar{\sigma}_t^2\eta^2 + 1}}{\alpha} \Bigg)}
    \label{eq:true_CS}
    \end{equation}
    forms an $(1 - \alpha)-$asymptotic confidence sequence for $\bar{\tau}_t(w_{1:(t-1)}^{obs})$, where we used Assumption~\ref{assumption:var_no_vanish} so that the $\tilde{V}_t/V_t \xrightarrow{a.s.} 1$ holds where $\tilde{V}_t$ is the non-asymptotic confidence width in Equation~\eqref{eq:nonasymp_proofCS} (with the little $o$ term) and $V_t$ is defined in Equation~\eqref{eq:true_CS} (without the little $o$ term).
  inherits:
  - "Assumption 2.1"
  - "Assumption 2.2"
  - "Assumption 4.1"
  depends_on:
  - "Equation (16)"
  - "Definition 4.1"
  readings: []
- label: "Appendix F"
  kind: "result"
  source: "own"
  statement: |
    In this section, we show in detail how an analyst can choose $\eta$ to optimize the confidence sequence width for a desired specific time $t^*$. The derivations are nearly identical to those presented in \citep{time_uniform}, but we repeat them here for completeness.
    Our confidence width presented in all the theorems have the following structure
    $$B_t(\alpha) \coloneqq \sqrt{ \frac{2(t \eta^2 + 1)}{t^2\eta^2} \text{log}\Bigg( \frac{\sqrt{t \eta^2 + 1}}{\alpha}\Bigg) }, $$
    where we have omitted the variance terms and instead substituted each $\hat\sigma_i = 1$ since we want $\eta$ to be data-independent.\footnote{Consequently, we are not formally optimizing $\eta$ for the actual confidence width, but $\eta$ can still be conceptually interpreted as minimizing the confidence sequence width at a desired time $t^*$ (See Appendix C.3 in \citep{time_uniform} for more details).} Then,
    $$\argmin_{\eta > 0} B_t(\alpha) = \sqrt{\argmin_{x > 0} f(x)},$$
    $$\text{where } \quad f(x) \coloneqq \frac{t  x + 1}{t^2 x} \text{log}\left(\frac{t x + 1}{\alpha^2} \right), \quad x \coloneqq \eta^2.$$
    Furthermore, $\lim_{x \rightarrow 0} f(x) = \lim_{x \rightarrow \infty} f(x)$ and thus if we can find the critical point by finding a solution for $\partial{f}/\partial{x} = 0$, then this must be the unique minimum.
    Therefore, we have that
    $$\frac{\partial{f}}{\partial{x}} = -\frac{1}{t^2 x^2}\text{log}\left(\frac{tx + 1}{\alpha^2} \right) + \frac{1}{tx}.$$
    Setting the above to zero, we obtain
    $$-\alpha^2 \text{exp}(1) = -(tx + 1) \text{exp}(-(tx + 1)).$$
    Therefore, we have that the solution is $-(tx + 1) = W_{-1}(-\alpha^2 \text{exp}(1))$, where $W_{-1}$ is the lower branch of the Lambert $W$ function. The solution only exists if
    $$-\alpha^2 \text{exp}(1) \geq -\text{exp}(1),$$
    or equivalently if $\alpha^2 \leq 1$, which is always true for any $\alpha \in [0, 1]$. Therefore, we have that
    $$\argmin_{\eta > 0} B_t(\alpha) = \sqrt{\frac{-W_{-1}(-\alpha^2 \text{exp}(1)) - 1}{t^* }}.$$
  inherits: []
  depends_on: []
  readings: []
symbols:
- name: "F_t"
  meaning: "sigma-algebra of the potential outcomes and the data {W_j, Y_j} for j <= t (Section 2.2)"
- name: "taubar_t"
  meaning: "running mean (1/t) sum_{j<=t} tau_j of the contemporaneous effects (Definition 2.1); tau_N and taubar_{n,t} are different averages"
- name: "sigma^2_{t|t-1}"
  meaning: "upper bound on Var(tauhat_{t|t-1} | F_{t-1}), eq. (7), not the variance itself; no n or n-1 divisor"
- name: "S_{t|t-1}, Stilde_{t|t-1}"
  meaning: "sum_{j<=t} of the estimated bounds sigmahat^2 (Theorem 3.2), and of the true bounds sigma^2 (Assumption 4.1)"
- name: "sigmabar_t^2, sigmatilde_t^2"
  meaning: "Stilde_t/t and S_t/t (Appendix E)"
- name: "tauhat_{bullet,t}, sigmahat^2_{bullet,t}"
  meaning: "the panel effect estimate is the average (1/n) sum_i tauhat_{i,t}; the variance estimate is the sum sum_i sigmahat^2_{i,t} (before Assumption 4.4), so the width carries 1/(tn)"
- name: "proxy panel estimators"
  meaning: "tauhat^X_{bullet,t} = (1/n) sum_i tauhat^X_{i,t}, gammahat^2_{bullet,t} = sum_i gammahat^2_{i,t} (Section 5.2)"
- name: "psi-term"
  meaning: "lambda + log(1 - lambda), nonpositive on [0, 1)"
- name: "n, N"
  meaning: "number of units; also used as a time index in Lemma 3.1 and in the filtration F_{N,n-1} of Appendix C"
```

## Setting as formalized

- `SeqDesign μ 𝒢` (`Setting.lean`): one unit observed at draws `n = 0, 1, …` (the paper's
  `t = n + 1`) on a probability space with filtration `𝒢`. The assignment `W n` is
  `𝒢 (n + 1)`-measurable with `P(W n | 𝒢 n) = p n`; the propensity `p n` and the potential
  outcomes at the observed past, `a n = Y_t(w^obs, 1)` and `b n = Y_t(w^obs, 0)`, are
  `𝒢 n`-measurable. Outcomes may depend on the whole past (carryover) and propensities may adapt.
  Positivity is `ε ≤ p ≤ 1 − ε` (non-strict, so slightly more general than Assumption 2.1).
  `tauHat`, `sigmaHatSq` and `sigmaSq` are eqs. (4), (5) and (7).
- `Bounded m` (`Supermartingale.lean`): `|a| ≤ m p` and `|b| ≤ m(1 − p)` at every time and on
  every path, that is, both values of `τ̂` lie in `[−m, m]`. `bounded_of_paper` derives it from
  `|Y| ≤ M` at every time and `p_min ≤ p ≤ 1 − p_min`, with `m = M/p_min`. This replaces
  Assumption 2.2 (finding 4).
- The gamma mixture (`Gamma.lean`, `GammaMixture.lean`, `Kummer.lean`): `V_t` is defined as the
  mixture integral `VFun δ m (Σ τ̂) S_t t c = ∫_0^1 f(λ) exp(λ(Σ τ̂ − tc)/m + ψ(λ)S_t/m²) dλ`, with
  the normalizer kept as `γ(δ, δ) = ∫_0^δ e^{−v}v^{δ−1} dv` (`gammaLower`). `VFun_eq_kummerM` proves
  that this is the paper's formula,
  `(δ^δe^{−δ}/(Γ(δ) − Γ(δ, δ))) (1/(B + δ)) ₁F₁(1; B + δ + 1; A + B + δ)`, with PaperLib's
  `Complex.kummerM` and `Real.upperIncompleteGamma`.
- The Gaussian mixture (`GaussianCoverage.lean`): `gaussExp s Z l n` is Appendix E's `M_t(λ)`, for
  standard Gaussians `Z n` that are `𝒢 (n + 1)`-measurable and independent of `𝒢 n`, and
  `𝒢 n`-measurable standard deviations `s n`.
- Witnesses (`Witness.lean`): i.i.d. fair coins on `ℕ → Bool` (`Measure.infinitePi`), the
  filtration of the first `n` coins, and `coinDesign a b` with `p ≡ 1/2` and deterministic
  outcomes. `coin_condExp` proves `P(W_n = 1 | 𝒢 n) = 1/2` from independence of the coordinates.
- The post-treatment covariate example (`PostTreatment.lean`) uses the same coins with
  `X_{t+1} = W_t` and the filtration of the past coins and every covariate.
- The panel counterexample (`Panel.lean`) uses Causalean's `FiniteDesign` on `Bool` and
  `Bool × Bool`.
- Reused from the library: Ville's inequality (`Probability.Martingale.ville_prob`, from PaperLib's
  `Supermartingale.mul_measure_exists_ge_le`), the mixture supermartingale (PaperLib's
  `supermartingale_mixtureProcess`, via `Probability/Martingale/Mixture.lean`) and the normal-mixture closed form
  (`normal_mixture_closed_form`).

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eqs. (1), (2) | coverage of an interval; validity of a sequence | definitions | none (the theorems state `P(∃ t, miss) ≤ α` directly) |
| Definition 2.1 | contemporaneous effect `τ_t` | definition | `SeqDesign.tau` |
| Eq. (3) | observed outcome | tautology as printed (nit) | `SeqDesign.Yobs` |
| Assumption 2.1 | `ε < p < 1 − ε` | as stated (non-strict) | `SeqDesign.p_ge`, `p_le` |
| Eqs. (4), (5), (7) | `τ̂`, `σ̂²`, `σ²` | definitions | `tauHat_eq_paper`, `sigmaHatSq_eq_paper`, `sigmaSq` |
| Theorem 2.1 | `E(τ̂ ∣ F) = τ`; `Var ≤ E(σ̂² ∣ F)` | true; Appendix B slip (finding 6), index slip (nit) | `condExp_tauHat`, `avg_condExp_tauHat`, `condExp_sigmaHatSq`, `condVar_tauHat`, `condVar_add_tau_sq`, `condVar_tauHat_le`; `appB_amgm_slip`, `amgm_correct` |
| Assumption 2.2 | `limsup \|Y\| ≤ M` | too weak for exact results (finding 4) | `Bounded`, `bounded_of_paper`; counterexamples below |
| Lemma 3.1 | Ville's inequality | library theorem | `ville_prob` |
| Eq. (13) | `exp(λA_t + B_tψ(λ))` supermartingale | false under the `limsup` bound (finding 4); true for `λ ∈ [0, 1)` with the bound at every time; index slip (nit) | `fanProc_supermartingale`, `fan_inequality`, `fan_two_point`; `fanProc_limsup_counterexample` |
| Theorem 3.2 | gamma-mixture exact CS | printed limits vacuous, and under the intended reading the upper limit misses (finding 1); needs the bound at every time (finding 4); corrected version proved | `measure_exists_VFun_ge_or_neg_le`, `measure_gammaMix_interval`, `measure_exists_VFun_ge_le`, `gammaMix_supermartingale`, `mixture_supermartingale`, `integral_gammaDensity`, `VFun_eq_kummerM`, `VFun_eq_kummer`, `VFun_antitone`; `not_bddBelow_VFun_ge`, `mirrorDesign_upper_limit_fails`, `Vmir_counterexample`, `gammaMixture_limsup_counterexample` |
| Theorem C.1 | closed-form exact CS | true with the bound at every time (finding 4); nits | `measure_fanWidth_div_le_abs_mean_le`, `measure_fanWidth_le_abs_devSum_le`, `measure_fanWidth_le_devSum_le`; `fanWidth_limsup_counterexample` |
| Definition 4.1, eq. (6) | asymptotic CS | not formalized (remark 1) | none |
| Assumption 4.1 | `S̃_t → ∞` a.s. | not formalized (nit) | none |
| Theorem 4.1 | asymptotic CS | not formalized; Step 3 gap (finding 2), eq. (15) false as printed (finding 7); Step 1, eq. (14) and the Step 3 repair proved | `gauss_mixture_closed_form`, `gauss_boundary_iff`, `ae_tendsto_S_sub_Stilde_div`, `ae_isBigO_S_sub_Stilde` |
| Eq. (14) | the Gaussian mixture stays below `1/α`, equivalently the running mean stays inside the half-width, with probability `≥ 1 − α` | true | `gauss_mixture_coverage`, `gaussExp_martingale`, `gauss_boundary_iff` |
| Eq. (15) | strong approximation with the variance bound (Strassen) | false as printed (finding 7) | `strongApprox_counterexample` |
| Eqs. (16), (17) | later steps of Theorem 4.1's proof | not formalized; they inherit eq. (15) | none |
| Example 4.1 | novelty-effect simulation | not formalized (nit) | none |
| Definition 4.2, Lemma 4.2 | ATE and its asymptotic CS | not formalized; reduction to Theorem 4.1 is right | none |
| Assumptions 4.2–4.4, eq. (8) | panel setting | not formalized (4.3: nit) | none |
| Theorem 4.3 | panel asymptotic CS by stacking | not formalized; stacking gap (finding 3) | `panel_coupled_var`, `panel_indep_var`, `panel_coupled_stacked_propensity`, `panel_coupled_mean` |
| Eqs. (9), (10), (12), Theorem 5.1 | proxy outcomes | reduction to shifted outcomes proved; asymptotics not formalized; Section 5.1's post-treatment covariates break positivity (finding 8) | `shift_tauHat`, `shift_sigmaHatSq`, `condVar_proxy_le`, `condExp_proxy`, `shift_tau`; `postTreatment_positivity_fails`, `postTreatment_proxy_biased` |
| Eq. (11) | nonlinear simulation model | not formalized | none |
| Assumptions 5.1, 5.2 | proxy variance conditions | not formalized | none |
| Theorem 5.2 | proxy panel CS | not formalized; inherits findings 3 and 8; rate drops `1/n` (nit) | none |
| Examples 5.1, A.1, C.1 | simulations | not formalized (nits, remark) | none |
| Appendix F | optimal `η` | derivative right; critical-point equation misprinted (finding 5); corrected minimizer proved | `hasDerivAt_etaObj`, `etaObj_lambertW_isMin`, `etaObj_crit_iff`, `etaObj_deriv_at_printed`, `etaObj_printed_witness` |

Non-vacuity: `coinDesign` is a `SeqDesign` (`witness_coin_design`); `coinDesign_fanWidth_bound`
shows that `Y(1) ≡ 1`, `Y(0) ≡ 0`, `p ≡ 1/2` satisfies `Bounded 2` and the conclusion of
Theorem C.1; `WitnessApplied.lean` applies the corrected Theorem 3.2 and eq. (13) to
`mirrorDesign`; and `gauss_mixture_coverage_model` applies eq. (14) to i.i.d. standard Gaussians on
`ℕ → ℝ`.

## Findings

### 1. Theorem 3.2's printed limits are vacuous, and under the intended reading the upper one misses (major)

Theorem 3.2 defines `L_t := inf{τ : V_t(τ) ≥ 2/α}` and
`U_t := 1 − inf{1 − τ : V_t(1 − τ) ≥ 2/α}`, where `V_t(τ)` is the gamma mixture evaluated with
`A_t = (Σ_j τ̂_j − tτ)/m`. Two things go wrong.

The inequality points the wrong way. `V_t` is antitone in the candidate (`VFun_antitone`): `A_t`
decreases in `τ`, and `V_t` integrates `exp(λA_t + …)` against a positive density. So
`{τ : V_t(τ) ≥ 2/α}` is the set of candidates rejected from below, a down-set. In every design and
at every `t ≥ 1` it is unbounded below (`not_bddBelow_VFun_ge`), so read literally `L_t` is `−∞` and
`U_t = 1 − L_t` is `+∞`: the whole line, which covers trivially. The literal statement is therefore
true but useless, and everything below is about the intended reading.
Appendix D's root-finding sentence ("find all `{τ : V_t(τ) ≥ 1/α̃}`") has the same inversion. The
evident intent, `L'_t = inf{c : V_t(c) < 2/α}`, is a valid lower limit (`measure_exists_VFun_ge_le`:
`P(∃ t ≥ 1, V_t(τ̄_t) ≥ 2/α) ≤ α/2`, from the gamma-mixture supermartingale and Ville's
inequality).

The upper limit is not, under that reading. The substitution `τ ↦ 1 − τ` is the mirror that Waudby-Smith and Ramdas
use for `[0, 1]`-valued observations, where `1 − X` is again `[0, 1]`-valued. Here it just
renames the variable: `{1 − τ : V_t(1 − τ) ≥ 2/α}` is the same set of numbers as
`{c : V_t(c) ≥ 2/α}`, so under the intended reading `U'_t = 1 − L'_t`, an upper limit computed from
the lower side's statistic. Counterexample (`mirrorDesign_upper_limit_fails`, `Vmir_counterexample`): take
`p ≡ 1/2`, `Y(1) ≡ 1` and `Y(0) ≡ −1` on every path. Then `τ̂_t = 2 = τ_t` whatever the coin,
`σ̂²_t = 4`, `M = 1`, `p_min = 1/2`, `m = 2`, and I take `δ = 1`. At `t = ⌈500/α⌉` and any
`α ∈ (0, 1)`, `V_t(c) ≥ 2/α` for every `c ≤ −1/2` while `V_t(2) ≤ 1 < 2/α`. Hence
`L'_t ≥ −1/2` and `U'_t ≤ 3/2 < 2 = τ̄_t` on every assignment path: under the intended reading the
sequence misses with probability one. The estimates are explicit: for `δ = 1` the density is
`e^{λ−1}/γ(1, 1) ≥ λ`, and on `[2/5, 1/2]` the exponent `t((9/4)λ + log(1 − λ))` is at least
`t/10`, so `V_t(−1/2) ≥ e^{t/10}/25`. The quadrature in the Python mirror shows the failure much
earlier: at `α = 0.05`, `L'_20 ≈ 0.237` and `U'_20 ≈ 0.763`; at `t = 100`, `U'_100 ≈ −0.249`
lies below `L'_100 ≈ 1.249`, so the interval is empty under the intended reading.

Repair (`measure_exists_VFun_ge_or_neg_le`): run the lower construction on the negated outcomes. `−τ̂` has the same
`σ̂² = τ̂²` and the same bound `m`, so `V⁻_t(c)`, the mixture with `−Σ τ̂` in place of `Σ τ̂`,
gives `U_t = −inf{c : V⁻_t(c) < 2/α}`, and
`P(∃ t ≥ 1 : V_t(τ̄_t) ≥ 2/α or V⁻_t(−τ̄_t) ≥ 2/α) ≤ α`. `measure_gammaMix_interval` states this as
an interval: with probability at least `1 − α`, `L'_t ≤ τ̄_t ≤ U_t` for every `t ≥ 1`. In the example `U_t = 4 − L'_t ≥ 2`.

The Lean proof of the corrected theorem has these parts: the Fan supermartingale
(`fanProc_supermartingale`), a general Fubini lemma for mixtures of bounded nonnegative
supermartingales (`mixture_supermartingale`), the normalization `∫_0^1 f = 1` by the substitutions
`u = 1 − λ`, `v = δu` (`integral_gammaDensity`), the mixture itself (`gammaMix_supermartingale`)
and its identification with `V_t(τ̄_t)` (`gammaMix_eq_VFun`). Severity: major. This is a
headline result, and the slip changes what a reader computes: the upper limit misses the truth in a
design that meets every assumption. The gamma-mixture sequence itself survives with a one-line fix,
and the error is visible in use (the literal interval is the whole line, and the one under the
intended reading is empty once `L'_t > 1/2`). Smaller slips in the same result: Appendix D allows `δ ≥ 0`, but `f` is undefined at
`δ = 0` (nit); `A_t` sums `τ̂_{t|t−1} − τ_t` over `j` (nit).

### 2. Theorem 4.1's Step 3 proves absolute, not relative, consistency (moderate)

Step 3 (Appendix E) replaces the true variance `σ̄²_t = S̃_t/t` by the estimate
`σ̃²_t = S_t/t`. The width uses `tσ̃²_t` where the coupling of Step 2 has `tσ̄²_t`, so Definition
4.1 needs `(S_t − S̃_t)/S̃_t → 0`, that is `σ̃²_t − σ̄²_t = o(σ̄²_t)`, which is how the step begins.
The proof then sets `U_t := σ̃²_t − σ̄²_t`, calls it a martingale difference sequence, and applies
Kronecker's lemma to `Σ U_i/i` to get `U_t → 0`. `U_t` is not a martingale difference (it is `1/t`
times the martingale `Σ_{j≤t}(σ̂²_j − σ²_j)`); the intended argument, with the increments
`d_j = σ̂²_j − σ²_j`, gives `σ̃²_t − σ̄²_t → 0`. That is absolute consistency. It implies the
relative version only if `σ̄²_t` stays away from zero, but Assumption 4.1 only asks `S̃_t → ∞`,
which allows `S̃_t` to grow like `√t` and `σ̄²_t → 0`.

Repair, verified in Lean (`RelativeConsistency.lean`, added for JRN-689). Under `Bounded m`
(both values of `τ̂` in `[−m, m]` at every time) and positivity `ε ≤ p ≤ 1 − ε`, almost surely,
if `S̃_t → ∞` then `(S_t − S̃_t)/S̃_t → 0` (`ae_tendsto_S_sub_Stilde_div`). The proof does not use
the strong law with the random normalizer `S̃_t` first sketched here (Chow 1965; Hall and
Heyde 1980, Theorem 2.18), because the strong laws found upstream normalize by `n` or another
deterministic sequence, and `S̃_t` depends on the realized path. Instead the increments `d_j = σ̂²_j − σ²_j`, martingale differences by Theorem 2.1, factor as
`d_j = σ_j e_j` with `σ_j = √σ²_j` predictable and `e_j = d_j/σ_j` a martingale difference
bounded by `√(2(m²/ε + m²))` (`sq_eNorm_le`: `(σ̂²)² ≤ (m²/ε)σ²` and `σ² ≤ m²`; where `σ_j = 0`
both potential outcomes vanish and `d_j = 0`). The Lai–Wei growth estimate
(`IsMartingaleDifference.ae_isBigO_sum_inner_rpow` in
`ExperimentLib/Probability/Martingale/SublinearGrowth.lean`, copied from PaperLib v4.36.0;
hypotheses:
a probability space, a uniformly bounded martingale-difference sequence, a predictable multiplier
bounded at each stage) gives `S_t − S̃_t = Σ σ_j e_j = O((1 + S̃_t)^{3/4})` almost surely
(`ae_isBigO_S_sub_Stilde`, with `δ = 1/4`), which is `o(S̃_t)` on `{S̃_t → ∞}`. The rate is
stronger than the paper needs. The theorem survives. Two smaller points: Step 2 cites "strong
positivity in Assumption 2.2" for Assumption 2.1 (nit), and Strassen's approximation needs the
true conditional variance `Σ Var(u_j ∣ F_{j−1})` to diverge, which Assumption 4.1 does not give
(remark): in the design `Y(1) ≡ 1`, `Y(0) ≡ −1`, `p ≡ 1/2` the true variance is `0` while
`σ² = 4`. A case split covers it: if the true variance stays bounded, `Σ u_j` converges almost
surely and the width dominates. The boundary `g(V) = √((η²V + 1) log((η²V + 1)/α²))/η` is
increasing in `V`, so using the upper bound `σ²` only widens the sequence, as the paper says; but
its display (15) does not carry that argument out (finding 7).

Lean covers Step 1: the Gaussian-mixture closed form
`∫ exp(λL − λ²V/2) dN(0, η²)(λ) = (1 + η²V)^{−1/2} exp(η²L²/(2(1 + η²V)))`
(`gauss_mixture_closed_form`, from the library's normal-mixture formula with variance `1/V`, one
observation and mean `L/V`), eq. (14) with its probability statement (`gauss_mixture_coverage`: the
mixture is a martingale mixture with mean `1`, Ville's inequality bounds it, and
`gauss_boundary_iff` turns the event into the printed half-width), and the repaired Step 3 (above).
Strassen's strong approximation was not found in any library searched ("Upstream search" below;
PaperLib's `Strassen` files are the unrelated 1965 coupling theorem, and its KMT coupling needs
i.i.d. data), so the theorem stays `notFormalized`, with the Step 3 repair as two more substitutes
(`thm_4_1_step_3_repair`, `thm_4_1_step_3_rate`). The verdict and the severity (moderate) are
unchanged: the theorem itself is still unproved and the gap in the printed proof is still there.

### 3. Theorem 4.3's stacking needs within-period independence (moderate)

Theorem 4.3's proof is omitted as "identical to that of Theorem 4.1 replacing time with
`t̃ = 1, …, nT` and stacking the panel data into one time series". Stacking treats
`Σ_i τ̂_{i,t}` as a sum of martingale differences whose conditional variances add up to at most
`Σ_i σ²_{i,t}`. That needs the assignments within a period to be conditionally independent given
the past. Assumption 4.3 conditions each unit's propensity on the past periods only, and
Assumption 4.4 bounds each unit's variance separately, so neither rules out one coin assigning
several units.

Counterexample (`Panel.lean`): one period, two units, `p = 1/2`, `Y_i(1) = Y_i(0) = 1`, so
`τ_i = 0`, `τ̂_i = ±2` and `σ²_i = 4`. If one fair coin assigns both units, every assumption holds,
`τ̂_1 + τ̂_2` is unbiased (`panel_coupled_mean`), and `Var(τ̂_1 + τ̂_2) = 16 > 8 = σ²_1 + σ²_2`
(`panel_coupled_var`); with independent coins it is `8` (`panel_indep_var`). In the stacked
filtration the second unit's propensity given the first unit's draw is `1`
(`panel_coupled_stacked_propensity`), so Assumption 2.1 fails for the stacked series and
Theorem 4.1 does not apply. Repeating the coupled period over time, `S_{•,t}` underestimates the
variance of `Σ_{i,j} τ̂_{i,j}` by a factor of `n`.

The first interval can already miss with probability one. Take `n = 10` units on one coin, `Y = 1`,
`p = 1/2`, `α = 0.05` and `η = 1`. At `t = 1`, `|Σ_i τ̂_i| = 20` on both outcomes of the coin while
`S_{•,1} = 40` gives a half-width of `19.95` for the sum (both before dividing by `n`). At
`η² = 0.821`, about the optimal choice for `t* = 10`, the half-width is `19.80`. This is
arithmetic (`test_stacked_first_interval_misses`), not Lean. It does not contradict Theorem 4.3,
whose claim is asymptotic.

The asymptotic conclusion survives only through the weakness of Definition 4.1 (remark 1): the
stacked width is of order `√(nt log t)/(tn)` and the error, by the law of the iterated logarithm,
of order `√(n² t log log t)/(tn)`, so the width dominates eventually, but only once `log t` is
large compared with `n log log t`. For a panel of any size that is far beyond any experiment, so
the stated sequence is too narrow in practice. By hand, not in Lean. Theorem 5.2 inherits the gap;
its approximation rate also omits the `1/n` that Theorem 4.3's has (nit).

### 4. Assumption 2.2's `limsup` bound is too weak for the exact results and eq. (13) (minor)

Assumption 2.2 asks `limsup_t |Y_t(w_{1:t})| ≤ M`, which says nothing about any finite stretch of
time. Theorems 3.2 and C.1 are non-asymptotic, and their proofs apply Fan's inequality to
`κ = τ̂_t/m`, which needs `τ̂_t ≥ −m` at every `t`.

Counterexamples (`Witness.lean`, `GammaCounterexamples.lean`): `p ≡ 1/2`, `M = 1`, so `m = 2`;
`Y_1(1) = 0`, `Y_1(0) = B` and every later outcome `0`, so the `limsup` is `0`. On `{W_1 = 1}`
(probability `1/2`), `τ̂_1 = 0`, `τ_1 = −B` and `S_1 = 0`. For Theorem C.1 the half-width at
`t = 1` is `6 log(2/α)`, below `B = 12/α`, so the sequence misses
(`fanWidth_limsup_counterexample`). For Theorem 3.2 with `δ = 1`,
`V_1(τ̄_1) = ∫ f(λ) e^{λB/2} dλ ≥ e^{B/4}/8 ≥ 2/α` at `B = 64/α`
(`gammaMixture_limsup_counterexample`, for the lower side of the corrected theorem). Both miss with
probability at least `1/2`; the Lean statements give more than `α`, for `α < 1/2`.

Eq. (13) fails the same way. For any `λ ∈ (0, 1)` take `B = 4/λ`: on `{W_1 = 1}` the process is
`M_1 = e^{λB/2} = e²`, so `E M_1 ≥ e²/2 > 1 = M_0` and it is not a supermartingale
(`fanProc_limsup_counterexample`). Eq. (13) is therefore tagged `corrected`: the failure under the
printed Assumption 2.2 is exhibited, and `fanProc_supermartingale` proves it with the bound at every
time.

Repair: the bound at every time (`Bounded m`), which is what the proofs use; with it Theorem C.1
(`measure_fanWidth_div_le_abs_mean_le`) and the corrected Theorem 3.2 (`measure_exists_VFun_ge_or_neg_le`) are proved. Minor: the fix is a
one-word change and the proofs need no other change. Related remark: Theorem 3.2 defines
`p_min = min_{t,w} p_{t|t−1}(w)`, a realized minimum over the whole experiment, while the text
after it says `p_min` must be fixed before the experiment starts. The formalization takes `m` as a
constant with `|τ̂_t| ≤ m` on every path, which is the pre-specified reading. Assumption 4.3, the
panel analogue, also lacks the absolute value (`limsup Y_{i,t} ≤ M`; nit); for the asymptotic
results a `limsup` bound is enough.

### 5. Appendix F prints `e` for `e^{−1}` (minor)

With unit variances the squared width is proportional to `f(x) = ((tx + 1)/(t²x)) log((tx + 1)/α²)`,
`x = η²`. The printed derivative is right (`hasDerivAt_etaObj`). Setting it to zero gives
`log((tx + 1)/α²) = tx`, that is `(tx + 1)e^{−(tx+1)} = α²e^{−1}` (`etaObj_crit_iff`), so
`η* = √((−W_{−1}(−α²e^{−1}) − 1)/t*)`, as in Waudby-Smith et al. (2021). The paper prints
`−α² exp(1) = −(tx + 1)exp(−(tx + 1))` and `W_{−1}(−α² exp(1))`. At any solution of the printed
equation `f'(x) = −2/(t²x²) ≠ 0` (`etaObj_deriv_at_printed`), and such solutions exist
(`α = √(2e^{−3})`, `t = x = 1`: `etaObj_printed_witness`). At `α = 0.05` the right root is
`tx + 1 ≈ 9.21` and the printed one `≈ 6.93`, so the printed `η` is about `0.85` of the optimal
one (Python check). The printed existence condition "`−α² exp(1) ≥ −exp(1)`" is not the domain of
`W_{−1}` at the printed argument (that would need `α ≤ e^{−1}`); with `e^{−1}` on both sides it
is the right condition, `α ≤ 1`. The paper argues that the critical point is the unique minimizer
because the two limits of `f` are equal (both are in fact infinite). That is incomplete, but the
claim is true, and `etaObj_lambertW_isMin` proves it: for `0 < α < 1`,
`x* = (−W_{−1}(−α²e^{−1}) − 1)/t` is positive, critical, and the unique minimizer of `f` on `x > 0`,
because `f'` has the sign of `u − 1 − log u + 2 log α` with `u = tx + 1`, which increases on
`u > 1`. `W_{−1}` is PaperLib's `Real.lambertWNeg`. Validity does not depend on `η`.

### 6. Appendix B misapplies AM–GM (minor)

The exact conditional variance is `Y(1)²p₀/p₁ + Y(0)²p₁/p₀ + 2Y(1)Y(0)` (`condVar_tauHat`), with
`p₁ = p` and `p₀ = 1 − p`. Appendix B bounds the cross term by `a² + b² ≥ 2ab` with `a = p₀Y(1)`
and `b = p₁Y(0)`, which gives `2p₀Y(1)²/p₁ + 2p₁Y(0)²/p₀`, not the stated `σ²`. At `p₁ = 1/10`,
`Y = (1, 0)` this is `18`, while `σ² = 10` and the variance is `9` (`appB_amgm_slip`). With
`a = Y(1)`, `b = Y(0)` the same step gives `σ²` (`amgm_correct`), and exactly
`Var + τ² = σ²` (`condVar_add_tau_sq`). Theorem 2.1 holds as stated. Its first display also
averages `E(τ̂_t ∣ F_{t−1})` over `t` but leaves `τ_t` on the right; the average is the running
mean `τ̄_T` (`avg_condExp_tauHat`; nit).

### 7. Eq. (15) is false as printed (minor)

Step 2 of Theorem 4.1's proof applies Strassen's strong approximation to the errors
`u_j = τ̂_j − τ_j` and writes `(1/t)Σ u_j = (1/t)Σ σ_{j|j−1}Z_j + o(S̃_t^{3/8} log(S̃_t)/t)` almost
surely, where `σ²_{j|j−1}` is the bound of eq. (7). Strassen's theorem gives this with the true
conditional standard deviation of `u_j`.

Counterexample (`strongApprox_counterexample`, Lean): `p ≡ 1/2`, `Y(1) ≡ 1`, `Y(0) ≡ −1`. Then
`τ̂_j = 2 = τ_j` for either coin, so `u_j = 0`, while `σ²_{j|j−1} = 4` and `S̃_t = 4t`. The printed
display would make `Σ_{j≤t} Z_j = o(t^{3/8} log t) = o(√t)` almost surely. But `(Σ_{j≤t} Z_j)/√t` is
`N(0, 1)` for every `t`, so it does not tend to `0` in probability, let alone almost surely. The
Lean statement covers every i.i.d. standard Gaussian sequence, on any space and coupled in any way
with the assignments.

The sentence before the display says that using an upper bound "only makes the confidence sequence
width strictly wider". That is the repair, but it has to come after the approximation: write (15)
with `v_j = Var(u_j ∣ F_{j−1})`, then use that the boundary increases in the variance (finding 2).
Theorem 4.1 is not refuted by this; in the example its sequence covers with room to spare. That the
repaired display is Strassen's theorem is a hand reading, not formalized. Eq. (16) combines (14) and
(15) and needs the same change.

### 8. Section 5.1 allows covariates that break positivity (minor)

Section 5.1 puts the potential outcomes and all of `X_{1:T}` in `F_{X,t−1}`, says that "conditioning
on all the `X_{1:T}` does not harm our inference", and lets the covariates "evolve over time (even as
a function of previous treatment assignments ...)". These do not go together. If `X_{t+1}` depends
on `W_t`, then conditioning on `X_{1:T}` before period `t` reveals something about `W_t`.

Counterexample (`PostTreatment.lean`): fair coins and `X_{t+1} = W_t`. Then
`P(W_t = 1 ∣ F_{X,t−1}) = 1{W_t = 1}`, so no `ε > 0` satisfies Assumption 2.1 with `F_{X,t−1}` in
place of `F_{t−1}`, which is how the theorem's footnote states it (`postTreatment_positivity_fails`).
Ignoring this and using the design probability `1/2` does not help: with `Y ≡ 0` and the proxy
`Ŷ_t = X_{t+1}`, a function of `X_{1:T}`, the estimator (9) is `−2·1{W_t = 1}`, with mean `−1`, while
`τ_t = 0` (`postTreatment_proxy_biased`).

Theorem 5.1 is not refuted, since its positivity assumption excludes the example; what fails is the
prose about which covariates are allowed. Repair: let `X_t` be fixed before `W_t`, and condition and
predict on `X_{1:t}` only, or require that `X_{1:T}` is unaffected by the assignments. The Lean proxy
results are unaffected, because `SeqDesign.shift` takes a proxy that is measurable in the filtration
for which the propensity is defined. The panel version (Theorem 5.2) has the same problem.

### 9. Nits

- Eq. (3), `Y_t = 1(W_{1:t} = w^obs_{1:t}) Y_t(w^obs_{1:t})`, is a tautology since `w^obs` is the
  realized path; the intended statement is `Y_t = Σ_w 1(W_{1:t} = w) Y_t(w)`.
- Theorem C.1's proof says "Taking `α = α̃/2`" where it means `α̃ = α/2`, and its key display sums
  `τ̂_j − τ_t` over `j`.
- Assumption 4.1 writes `σ²_{t|t−1}` inside `Σ_j`, and its sufficient conditions
  (`S̃_t/t → σ*²`, or equal `σ²_t`) need `σ*² > 0` and a positive common value.
- Definition 4.2's text says Theorem 3.2 formalizes a growing population `N`; Lemma 4.2 does.
- Example 4.1 introduces `Y_t` as a 0/1 indicator of engagement, then simulates `N(25, 10²)` outcomes
  and adds `500/√t`.
- Appendix B's display writes `σ_{t|t−1}` and `σ̂_{t|t−1}` without squares. Step 3 of Appendix E states
  its conclusion for `τ_t` and then `μ_t`, where the target is the running mean `τ̄_t`.
- Appendix E, Step 2, calls `σ(u_1, …, u_t)` a "larger" filtration than the one generated by the
  data; it is coarser, and the same paragraph later calls the data filtration the "smaller" one.
- Figure 4's text calls the Cauchy curve "blue dotted", but blue is the Gaussian one. Figure 6's
  caption cites Theorem 4.1 where the text cites Lemma 4.2. Section 5.1 cites the panel section as
  the single time series setting.
- Example 5.1: the caption of Figure 3 says the true effect "diminishes to zero", but `μ = 20`
  is fixed.
- Example C.1 states a constant effect of `0.10`, then a running mean of "roughly −0.1" and a
  "statistically significant negative treatment effect"; it also takes `M = 1` in "the same
  scenario as Example 4.1", whose outcomes are `N(25, 10²)`.
- Table 1's caption describes a last row (`n = 1`) that is not there and calls the
  "Type-1 Error" column a coverage proportion; Table 2's "Type-1 Error" column reports coverage
  (96% to 98%) and its caption cites Theorem 5.1, the single-series proxy result, for a two-unit
  panel (`n = 2`), where the panel results are Theorems 4.3 and 5.2.

### 10. Remarks

1. **Definition 4.1 is weak.** It asks only for some valid sequence whose width ratio to the
   stated one tends to `1` almost surely. With bounded outcomes, any width that eventually
   dominates the martingale iterated-logarithm envelope qualifies at every `α`: use a crude
   always-valid width (`2m`) before a deterministic time `T_α` chosen so that the stated width
   fails after `T_α` with probability at most `α`, and the stated width afterwards. This is why
   findings 2 and 3 leave the asymptotic claims true. By hand.
2. Examples 4.1 (i.i.d. `N(25, 10²)` outcomes) and 5.1 (Gaussian AR(1) outcomes), and Figure 4
   (Cauchy errors), use unbounded outcomes, so Assumption 2.2 fails in the simulations.
3. Example A.1's propensity `Ȳ_{1,n−1}/(Ȳ_{1,n−1} + Ȳ_{0,n−1})` with `N(1, 1)` and `N(2, 1)`
   rewards can leave `(0, 1)` when a sample mean is negative or the sum is near zero, so
   Assumption 2.1 can fail; the rewards are unbounded.
4. Fan, Grama and Liu's inequality `exp(λκ + κ²ψ(λ)) ≤ 1 + λκ` for `κ ≥ −1`, `λ ∈ [0, 1)`, with
   `ψ(λ) = λ + log(1 − λ)`, is proved in Lean (`fan_inequality`, by monotonicity of the gap). No
   cited inequality (Fan et al., Howard et al., Waudby-Smith et al.) enters as a hypothesis.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| all `SeqDesign` results | `W_n` is `𝒢 (n + 1)`-measurable; `p_n`, `a_n`, `b_n` are `𝒢 n`-measurable | conditional expectations | implied by the setting: `F_{t−1}` contains the potential outcomes and the past data |
| all `SeqDesign` results | the outcomes at draw `n` are bounded by a constant `C n` | integrability | implied by the setting: at each `t` there are finitely many paths and the outcomes are fixed numbers |
| Theorem 2.1 and eqs. (12), (13) | the measure is finite | conditional expectations | regularity (the paper's measure is a probability) |
| Assumption 2.1 | non-strict `ε ≤ p ≤ 1 − ε` | none; slightly weaker than the paper | none needed |
| Theorems 3.2 and C.1, eq. (13) | `Bounded m`: `\|τ̂_t\| ≤ m` at every time, for a fixed `m` | Fan's inequality needs `τ̂_t ≥ −m` | omitted by the paper, which bounds only the `limsup` (finding 4) |
| Theorems 3.2 and C.1, eq. (13) | `m > 0` | division by `m` | implied by the setting unless every outcome is `0` |
| Theorem 3.2 | `δ > 0` | the density is undefined at `0` | stated in Section 3.2; Appendix D writes `δ ≥ 0` |
| Eq. (13) | `λ ∈ [0, 1)` | `log(1 − λ)` and Fan's inequality | stated in Appendix C |
| Eq. (14) | `Z_n` is independent of `𝒢 n`, and `s_n` is `𝒢 n`-measurable | the martingale step with variances that depend on the past | implied for constant `σ_j` by i.i.d. `Z_j`; the reading is in the outline |
| Eq. (14) | `η² ≠ 0`, `α > 0` | division by `η²` and `α` | stated (`η > 0`) and implied |
| Eqs. (9), (10), (12) | the proxy is `𝒢 n`-measurable and bounded at each draw | it is subtracted from past-measurable outcomes | stated in Section 5.1 and Assumption 5.1 |
| Appendix F | `0 < α < 1`, `t > 0` | the root `x*` is `0` at `α = 1` and undefined at `α = 0` | regularity; the paper writes `α ∈ [0, 1]` |

The counterexample to eq. (15) assumes nothing beyond the paper's setting: it holds for every i.i.d.
standard Gaussian sequence.

## Not formalized

- Theorem 4.1, Lemma 4.2 and Theorems 4.3, 5.1 and 5.2 as asymptotic statements: they need
  Strassen's strong approximation, which was not found upstream (next section). The exact steps are
  proved: Step 1, eq. (14), the repaired Step 3, the proxy reduction, and the panel variance
  counterexample.
- Eqs. (16) and (17), later steps of the same proof.
- Definition 4.1, Assumptions 4.1 to 4.4, 5.1 and 5.2, Definition 4.2 and eq. (8): the asymptotic
  and panel framework, which no formalized result uses.
- The simulations (Examples 4.1, 5.1, A.1 and C.1, Section 6 and the tables and figures).

## Upstream search

Logs in `~/data/experiment-lib/logs/upstream-search/`, all dated 2026-12-23:
`ham-bojinov-lindon-strassen`, `-specfun`, `-rederiv` and `-rederiv2`. The searches covered Mathlib,
PaperLib, TauCeti, Causalean, cslib, cslib-frontier, Statlib, LML, LMLExplore and this repository.

| Ingredient | Verdict | Declaration or search |
|---|---|---|
| Strassen's strong approximation for martingales (1967, Theorem 4.4) | absent | terms `Strassen`, `strong approximation`, `strong invariance`, `almost sure invariance`, `Skorokhod embedding`, `Komlos\|KMT`, `martingale.*Brownian motion embedding` (log `-strassen`). PaperLib's `Strassen` files are coupling theorems; its KMT files concern the empirical process of i.i.d. data |
| Ville's inequality | present, used | `ville_prob`, from PaperLib's `Supermartingale.mul_measure_exists_ge_le` |
| Mixtures of supermartingales | present, used | PaperLib's `supermartingale_mixtureProcess`; `mixture_typeI` in `ExperimentLib/Probability/Martingale/Mixture.lean` |
| Gaussian mixture closed form | present, used | `normal_mixture_closed_form`, `gauss_mixture_closed_form` in `ExperimentLib/Statistics/Sequential/NormalMixture.lean` |
| Kummer's `₁F₁` and Euler's integral | present, used | `Complex.kummerM_eq_euler_integral` (PaperLib, `Analysis/SpecialFunctions/Hypergeometric/Kummer.lean`) |
| Incomplete gamma function | present, used | `Real.upperIncompleteGamma_eq_gamma_sub` (PaperLib, `UpperIncompleteGamma.lean`), `TauCeti.lowerIncompleteGamma` |
| Lower branch of Lambert W | present, used | `Real.lambertWNeg_eq_iff` (PaperLib, `LambertWBranches.lean`) |
| Lai–Wei growth estimate | present, used | `IsMartingaleDifference.ae_isBigO_sum_inner_rpow` (`ExperimentLib/Probability/Martingale/SublinearGrowth.lean`, copied from PaperLib v4.36.0; no longer in PaperLib) |
| Martingale strong law with a random normalizer | partial | PaperLib's `AdaptiveStrongLaw.lean` normalizes by `n` only (log `-rederiv`); not needed for the repair |
| Martingale law of the iterated logarithm | present, not used | `Martingale.ae_eventually_abs_le_and_limsup_div_sqrt_predictableQuadVariation_le` (PaperLib, `Probability/Martingale/DyadicLil.lean`): an upper bound, so it does not give eq. (15)'s counterexample, which uses the exact Gaussian law instead |
| Fan, Grama & Liu's pointwise inequality | proved here | `fan_inequality` in `ExperimentLib/Probability/FanGramaLiu.lean`; PaperLib's `HoeffdingSupermartingale` is a different result (log `-rederiv2`) |

## Statement grades

Back-translations written by a reviewer who read only the Lean, graded against the outline. The
entries for the statements added while applying the reviews (`eq_13_limsup`, `thm_3_2_interval`,
`thm_3_2_literal_vacuous`, `thm_3_2_formula`, `eq_14_coverage`, `eq_14_martingale`,
`eq_15_counterexample`, `thm_5_1_post_treatment`, `thm_5_1_post_treatment_bias`, `app_F_lambertW`)
were written by the agent that added them; a separate reader (2026-12-23) checked them and agreed
with each grade. Two grades changed once
the outline recorded the intended reading of Theorem 3.2's limits: `thm_3_2_mirror_counterexample`
and `thm_3_2_limsup` are counterexamples to that reading.

```yaml
- alias: "def_2_1"
  label: "Definition 2.1"
  grade: "matched"
  back_translation: |
    Definition. For a design D, draw n and outcome w: tau_n(w) = a_n(w) - b_n(w).
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n.
- alias: "eq_3"
  label: "Equation (3)"
  grade: "matched"
  back_translation: |
    Definition. Y_n(w) = a_n(w) if W_n(w) = treat, else b_n(w).
    Notation. Y_n is a_n under treatment and b_n under control.
- alias: "assumption_2_1_lower"
  label: "Assumption 2.1"
  grade: "matched"
  back_translation: |
    For every design D, every n and every w: eps ≤ p_n(w), where eps > 0 is part of D.
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n.
- alias: "assumption_2_1_upper"
  label: "Assumption 2.1"
  grade: "matched"
  back_translation: |
    For every design D, every n and every w: p_n(w) ≤ 1 - eps, where eps > 0 is part of D.
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n.
- alias: "eq_4"
  label: "Equation (4)"
  grade: "matched"
  back_translation: |
    For every design D, n, w:
    tauhat_n = 1{W_n=treat} * Y_n / p_n - 1{W_n=control} * Y_n / (1 - p_n).
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. Y_n is a_n under treatment and b_n under control. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j.
- alias: "eq_5"
  label: "Equation (5)"
  grade: "matched"
  back_translation: |
    For every design D, n, w:
    shat2_n = 1{W_n=treat} * Y_n^2 / p_n^2 + 1{W_n=control} * Y_n^2 / (1 - p_n)^2.
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. Y_n is a_n under treatment and b_n under control. shat2_n = tauhat_n^2, and S_n is its sum over j < n.
- alias: "thm_2_1_unbiased"
  label: "Theorem 2.1"
  grade: "matched"
  back_translation: |
    A design, mu finite. For every n: E[tauhat_n | G_n] = tau_n, mu-a.e.
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j.
- alias: "thm_2_1_average"
  label: "Theorem 2.1"
  grade: "matched"
  back_translation: |
    A design, mu finite. For every natural T, mu-a.e.:
    (sum_{j<T} E[tauhat_j | G_j]) / T = (sum_{j<T} tau_j) / T.
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j.
- alias: "thm_2_1_sigma"
  label: "Theorem 2.1"
  grade: "matched"
  back_translation: |
    A design, mu finite. For every n: E[shat2_n | G_n] = sig2_n, mu-a.e.
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. shat2_n = tauhat_n^2, and S_n is its sum over j < n. sig2_n = a_n^2/p_n + b_n^2/(1-p_n), and Stilde_n is its sum over j < n.
- alias: "thm_2_1_variance"
  label: "Theorem 2.1"
  grade: "side result"
  back_translation: |
    A design, mu finite. For every n, mu-a.e.:
    E[(tauhat_n - tau_n)^2 | G_n] = (a_n (1-p_n) + b_n p_n)^2 / (p_n (1-p_n)).
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j.
- alias: "thm_2_1_gap"
  label: "Theorem 2.1"
  grade: "side result"
  back_translation: |
    A design. For every n, w:
    (a_n (1-p_n) + b_n p_n)^2 / (p_n (1-p_n)) + tau_n^2 = sig2_n.
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. sig2_n = a_n^2/p_n + b_n^2/(1-p_n), and Stilde_n is its sum over j < n.
- alias: "thm_2_1_bound"
  label: "Theorem 2.1"
  grade: "matched"
  back_translation: |
    A design, mu finite. For every n, mu-a.e.:
    E[(tauhat_n - tau_n)^2 | G_n] ≤ E[shat2_n | G_n].
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. shat2_n = tauhat_n^2, and S_n is its sum over j < n.
- alias: "thm_2_1_appB_slip"
  label: "Theorem 2.1"
  grade: "side result"
  back_translation: |
    Numerical identities with p1 = 1/10, p0 = 9/10, y1 = 1, y0 = 0:
    2 (p0^2 y1^2 + p1^2 y0^2)/(p1 p0) = 18, and y1^2/p1 + y0^2/p0 = 10, and
    (p0 y1 + p1 y0)^2/(p1 p0) = 9.
- alias: "thm_2_1_amgm"
  label: "Theorem 2.1"
  grade: "side result"
  back_translation: |
    For all real p in (0,1) and all real y1, y0:
    ((1-p) y1 + p y0)^2 / (p (1-p)) + (y1 - y0)^2 = y1^2/p + y0^2/(1-p).
- alias: "assumption_2_2"
  label: "Assumption 2.2"
  grade: "repair"
  back_translation: |
    Definition. For a design D and real m, Bounded(m) holds iff for all n, w:
    |a_n| ≤ m p_n and |b_n| ≤ m (1-p_n)   (both possible values of tauhat_n lie in [-m, m]).
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. Bounded(m): |a_n| ≤ m p_n and |b_n| ≤ m(1-p_n) for every n and outcome.
- alias: "assumption_2_2_sup"
  label: "Assumption 2.2"
  grade: "side result"
  back_translation: |
    A design. Let M be real and pmin > 0. If for all n, w: |a_n| ≤ M and |b_n| ≤ M, and for all n, w:
    pmin ≤ p_n and pmin ≤ 1 - p_n, then Bounded(M/pmin).
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. Bounded(m): |a_n| ≤ m p_n and |b_n| ≤ m(1-p_n) for every n and outcome.
- alias: "assumption_2_2_limsup_C1"
  label: "Assumption 2.2"
  grade: "side result"
  back_translation: |
    For every real alpha with 0 < alpha < 1/2, let D = Coin(a, b) with a_n = 0 for all n,
    b_0 = 12/alpha, b_n = 0 for n ≥ 1. Then
    (i) |a_n| ≤ 1 and |b_n| ≤ 1 for all n ≥ 1;  (ii) p_n = 1/2;  (iii)
    alpha < P{ exists n ≥ 1 : [m(m+1) log(2/alpha) + S_n c_m]/n ≤ |THat_n/n - taubar_n| } at m = 2,
    where c_m = ((m+1)/m) log(1+1/m) - 1/m.
    Notation. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. shat2_n = tauhat_n^2, and S_n is its sum over j < n. Coin(a,b): i.i.d. fair coins W_n (probability measure P), p = 1/2, deterministic outcomes a_n, b_n.
- alias: "assumption_2_2_limsup_3_2"
  label: "Assumption 2.2"
  grade: "side result"
  back_translation: |
    For every real alpha with 0 < alpha < 1/2, let D = Coin(a, b) with a_n = 0 for all n,
    b_0 = 64/alpha, b_n = 0 for n ≥ 1. Then
    (i) |a_n| ≤ 1 and |b_n| ≤ 1 for all n ≥ 1;  (ii) p_n = 1/2;  (iii)
    alpha < P{ exists n ≥ 1 : V(1, 2, THat_n, S_n, n, taubar_n) ≥ 2/alpha }.
    Notation. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. shat2_n = tauhat_n^2, and S_n is its sum over j < n. psi(l) = l + log(1-l); Fan_(m,l)(n) = exp(l Dev_n/m + psi(l) S_n/m^2). gam(d) = integral_0^d e^(-v) v^(d-1) dv; f_d(l) = d^d e^(-d(1-l)) (1-l)^(d-1)/gam(d); V(d,m,T,S,n,c) = integral over (0,1) of f_d(l) exp(l (T - n c)/m + psi(l) S/m^2) dl. Coin(a,b): i.i.d. fair coins W_n (probability measure P), p = 1/2, deterministic outcomes a_n, b_n.
- alias: "lemma_3_1"
  label: "Lemma 3.1"
  grade: "matched"
  back_translation: |
    (Ville.) mu a finite measure, G a filtration, (f_n) a supermartingale with f_n(w) ≥ 0 everywhere and
    integral of f_0 d mu ≤ 1. For every real c > 0:
    mu{ exists n ≥ 0 : f_n ≥ c } ≤ 1/c.
- alias: "eq_13"
  label: "Equation (13)"
  grade: "repair"
  back_translation: |
    A design, mu finite, m > 0, Bounded(m), 0 ≤ l < 1. The process n → Fan_{m,l}(n) =
    exp( l Dev_n/m + psi(l) S_n/m^2 ) is a supermartingale for (G_n) under mu.
    The value 1 at n = 0 is not part of the statement (it holds by the definition).
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. shat2_n = tauhat_n^2, and S_n is its sum over j < n. Bounded(m): |a_n| ≤ m p_n and |b_n| ≤ m(1-p_n) for every n and outcome. psi(l) = l + log(1-l); Fan_(m,l)(n) = exp(l Dev_n/m + psi(l) S_n/m^2).
- alias: "eq_13_limsup"
  label: "Equation (13)"
  grade: "counterexample"
  back_translation: |
    For every real l with 0 < l < 1, let D = Coin(a, b) with a_n = 0 for all n, b_0 = 4/l, b_n = 0 for n ≥ 1. Then
    (i) |a_n| ≤ 1 and |b_n| ≤ 1 for all n ≥ 1;  (ii) p_n = 1/2;  (iii) the process
    n → exp( l Dev_n/m + psi(l) S_n/m^2 ) at m = 2 is not a supermartingale for the coin filtration under P.
    Notation. psi(l) = l + log(1-l). Dev_n is the sum of tauhat_j - tau_j over j < n, and S_n the sum of tauhat_j^2. Coin(a,b): i.i.d. fair coins W_n (probability measure P), p = 1/2, deterministic outcomes a_n, b_n.
- alias: "thm_3_2"
  label: "Theorem 3.2"
  grade: "repair"
  back_translation: |
    A design, mu a probability measure, delta > 0, m > 0, Bounded(m), alpha > 0. Then
    mu{ exists n ≥ 1 : V(delta,m,THat_n,S_n,n,taubar_n) ≥ 2/alpha
          or V(delta,m,-THat_n,S_n,n,-taubar_n) ≥ 2/alpha } ≤ alpha.
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. shat2_n = tauhat_n^2, and S_n is its sum over j < n. Bounded(m): |a_n| ≤ m p_n and |b_n| ≤ m(1-p_n) for every n and outcome. psi(l) = l + log(1-l); Fan_(m,l)(n) = exp(l Dev_n/m + psi(l) S_n/m^2). gam(d) = integral_0^d e^(-v) v^(d-1) dv; f_d(l) = d^d e^(-d(1-l)) (1-l)^(d-1)/gam(d); V(d,m,T,S,n,c) = integral over (0,1) of f_d(l) exp(l (T - n c)/m + psi(l) S/m^2) dl.
- alias: "thm_3_2_interval"
  label: "Theorem 3.2"
  grade: "repair"
  back_translation: |
    A design, mu a probability measure, delta > 0, m > 0, Bounded(m), alpha > 0. Then with probability at least 1 - alpha, for every n ≥ 1:
    inf{c : V(delta,m,THat_n,S_n,n,c) < 2/alpha} ≤ taubar_n ≤ - inf{c : V(delta,m,-THat_n,S_n,n,c) < 2/alpha}.
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. shat2_n = tauhat_n^2, and S_n is its sum over j < n. Bounded(m): |a_n| ≤ m p_n and |b_n| ≤ m(1-p_n) for every n and outcome. psi(l) = l + log(1-l); Fan_(m,l)(n) = exp(l Dev_n/m + psi(l) S_n/m^2). gam(d) = integral_0^d e^(-v) v^(d-1) dv; f_d(l) = d^d e^(-d(1-l)) (1-l)^(d-1)/gam(d); V(d,m,T,S,n,c) = integral over (0,1) of f_d(l) exp(l (T - n c)/m + psi(l) S/m^2) dl.
- alias: "thm_3_2_lower"
  label: "Theorem 3.2"
  grade: "side result"
  back_translation: |
    A design, mu a probability measure, delta > 0, m > 0, Bounded(m), alpha > 0. Then
    mu{ exists n ≥ 1 : V(delta,m,THat_n,S_n,n,taubar_n) ≥ 2/alpha } ≤ alpha/2.
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. shat2_n = tauhat_n^2, and S_n is its sum over j < n. Bounded(m): |a_n| ≤ m p_n and |b_n| ≤ m(1-p_n) for every n and outcome. psi(l) = l + log(1-l); Fan_(m,l)(n) = exp(l Dev_n/m + psi(l) S_n/m^2). gam(d) = integral_0^d e^(-v) v^(d-1) dv; f_d(l) = d^d e^(-d(1-l)) (1-l)^(d-1)/gam(d); V(d,m,T,S,n,c) = integral over (0,1) of f_d(l) exp(l (T - n c)/m + psi(l) S/m^2) dl.
- alias: "thm_3_2_literal_vacuous"
  label: "Theorem 3.2"
  grade: "side result"
  back_translation: |
    For all delta > 0, m > 0, S ≥ 0, real T, every natural n ≥ 1 and every real K:
    the set {c real : K ≤ V(delta,m,T,S,n,c)} is not bounded below.
    Notation. psi(l) = l + log(1-l). gam(d) = integral_0^d e^(-v) v^(d-1) dv; f_d(l) = d^d e^(-d(1-l)) (1-l)^(d-1)/gam(d); V(d,m,T,S,n,c) = integral over (0,1) of f_d(l) exp(l (T - n c)/m + psi(l) S/m^2) dl.
- alias: "thm_3_2_mirror_counterexample"
  label: "Theorem 3.2"
  grade: "counterexample"
  back_translation: |
    For every alpha in (0,1), with D = Coin(a = 1, b = -1) (so tauhat_n = tau_n = 2, shat2_n = 4):
    D satisfies Bounded(2), and there is t ≥ 1 such that for every w:
    (i) the set {c real : 2/alpha ≤ V(1,2,THat_t,S_t,t,c)} is not bounded below; and
    (ii) 1 - inf{c : V(1,2,THat_t,S_t,t,c) < 2/alpha} < taubar_t (= 2).
    The literal limit, an infimum over {c : V ≥ 2/alpha}, is minus infinity by (i), so the printed interval then covers; (ii) concerns the infimum over {V < 2/alpha}.
    Notation. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. shat2_n = tauhat_n^2, and S_n is its sum over j < n. Bounded(m): |a_n| ≤ m p_n and |b_n| ≤ m(1-p_n) for every n and outcome. psi(l) = l + log(1-l); Fan_(m,l)(n) = exp(l Dev_n/m + psi(l) S_n/m^2). gam(d) = integral_0^d e^(-v) v^(d-1) dv; f_d(l) = d^d e^(-d(1-l)) (1-l)^(d-1)/gam(d); V(d,m,T,S,n,c) = integral over (0,1) of f_d(l) exp(l (T - n c)/m + psi(l) S/m^2) dl. Coin(a,b): i.i.d. fair coins W_n (probability measure P), p = 1/2, deterministic outcomes a_n, b_n.
- alias: "thm_3_2_mirror_core"
  label: "Theorem 3.2"
  grade: "side result"
  back_translation: |
    Let Vm_t(c) = V(1, 2, 2t, 4t, t, c). For every alpha in (0,1) there is t ≥ 1 such that:
    Vm_t(c) ≥ 2/alpha for every c ≤ -1/2;  the set {c : Vm_t(c) ≥ 2/alpha} is not bounded below;
    Vm_t(2) < 2/alpha;  and 1 - inf{c : Vm_t(c) < 2/alpha} < 2.
    Notation. psi(l) = l + log(1-l); Fan_(m,l)(n) = exp(l Dev_n/m + psi(l) S_n/m^2). gam(d) = integral_0^d e^(-v) v^(d-1) dv; f_d(l) = d^d e^(-d(1-l)) (1-l)^(d-1)/gam(d); V(d,m,T,S,n,c) = integral over (0,1) of f_d(l) exp(l (T - n c)/m + psi(l) S/m^2) dl.
- alias: "thm_3_2_limsup"
  label: "Theorem 3.2"
  grade: "counterexample"
  back_translation: |
    For every real alpha with 0 < alpha < 1/2, let D = Coin(a, b) with a_n = 0 for all n,
    b_0 = 64/alpha, b_n = 0 for n ≥ 1. Then
    (i) |a_n| ≤ 1 and |b_n| ≤ 1 for all n ≥ 1;  (ii) p_n = 1/2;  (iii)
    alpha < P{ exists n ≥ 1 : V(1, 2, THat_n, S_n, n, taubar_n) ≥ 2/alpha }.
    Notation. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. shat2_n = tauhat_n^2, and S_n is its sum over j < n. psi(l) = l + log(1-l); Fan_(m,l)(n) = exp(l Dev_n/m + psi(l) S_n/m^2). gam(d) = integral_0^d e^(-v) v^(d-1) dv; f_d(l) = d^d e^(-d(1-l)) (1-l)^(d-1)/gam(d); V(d,m,T,S,n,c) = integral over (0,1) of f_d(l) exp(l (T - n c)/m + psi(l) S/m^2) dl. Coin(a,b): i.i.d. fair coins W_n (probability measure P), p = 1/2, deterministic outcomes a_n, b_n.
- alias: "thm_3_2_supermartingale"
  label: "Theorem 3.2"
  grade: "side result"
  back_translation: |
    A design, mu finite, delta > 0, m > 0, Bounded(m). The process
    n → integral over l in R of w_delta(l) F(l,n) dl is a supermartingale for (G_n), where
    w_delta = f_delta on (0,1) and 0 elsewhere, and F(l,n) = Fan_{m,l}(n) for l in [0,1), 1 otherwise.
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. shat2_n = tauhat_n^2, and S_n is its sum over j < n. Bounded(m): |a_n| ≤ m p_n and |b_n| ≤ m(1-p_n) for every n and outcome. psi(l) = l + log(1-l); Fan_(m,l)(n) = exp(l Dev_n/m + psi(l) S_n/m^2). gam(d) = integral_0^d e^(-v) v^(d-1) dv; f_d(l) = d^d e^(-d(1-l)) (1-l)^(d-1)/gam(d); V(d,m,T,S,n,c) = integral over (0,1) of f_d(l) exp(l (T - n c)/m + psi(l) S/m^2) dl.
- alias: "thm_3_2_mixture_eq"
  label: "Theorem 3.2"
  grade: "side result"
  back_translation: |
    A design. For all real delta, m, every n ≥ 1 and every w:
    integral of w_delta(l) F(l,n) dl (the mixture of thm_3_2_supermartingale)
      = V(delta, m, THat_n, S_n, n, taubar_n).
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. shat2_n = tauhat_n^2, and S_n is its sum over j < n. psi(l) = l + log(1-l); Fan_(m,l)(n) = exp(l Dev_n/m + psi(l) S_n/m^2). gam(d) = integral_0^d e^(-v) v^(d-1) dv; f_d(l) = d^d e^(-d(1-l)) (1-l)^(d-1)/gam(d); V(d,m,T,S,n,c) = integral over (0,1) of f_d(l) exp(l (T - n c)/m + psi(l) S/m^2) dl.
- alias: "thm_3_2_fubini"
  label: "Theorem 3.2"
  grade: "side result"
  back_translation: |
    mu finite on Omega, G a filtration, nu an s-finite measure on a measurable space Theta,
    w : Theta → [0, inf) measurable and nu-integrable. M(theta, n, omega) ≥ 0, with (M(theta,.))_n a
    supermartingale for every theta, (theta, omega) → M(theta,n,omega) measurable for the product of
    Theta's sigma-field with G_n, and for each n a constant C_n with |M(theta,n,omega)| ≤ C_n for all
    theta, omega. Then n → integral w(theta) M(theta,n,.) d nu(theta) is a supermartingale.
- alias: "thm_3_2_density"
  label: "Theorem 3.2"
  grade: "side result"
  back_translation: |
    For every real delta > 0: integral_(0,1) f_delta(l) dl = 1.
    Notation. gam(d) = integral_0^d e^(-v) v^(d-1) dv; f_d(l) = d^d e^(-d(1-l)) (1-l)^(d-1)/gam(d); V(d,m,T,S,n,c) = integral over (0,1) of f_d(l) exp(l (T - n c)/m + psi(l) S/m^2) dl.
- alias: "thm_3_2_formula"
  label: "Theorem 3.2"
  grade: "side result"
  back_translation: |
    For all delta > 0, S ≥ 0, real m, T, c and natural n, with A = (T - n c)/m and B = S/m^2 (as complex numbers):
    V(delta,m,T,S,n,c) = [delta^delta e^(-delta)/(Gamma(delta) - Gamma(delta,delta))] * [1/(B + delta)] * 1F1(1; B + delta + 1; A + B + delta).
    Notation. Gamma(.,.) is the upper incomplete gamma function and 1F1 Kummer's function. psi(l) = l + log(1-l). gam(d) = integral_0^d e^(-v) v^(d-1) dv; f_d(l) = d^d e^(-d(1-l)) (1-l)^(d-1)/gam(d); V(d,m,T,S,n,c) = integral over (0,1) of f_d(l) exp(l (T - n c)/m + psi(l) S/m^2) dl.
- alias: "thm_3_2_kummer"
  label: "Theorem 3.2"
  grade: "side result"
  back_translation: |
    For all real delta, m, T, S, c and natural n:
    V(delta,m,T,S,n,c) = (delta^delta e^{-delta}/gam(delta)) *
      integral_(0,1) exp( l ((T - n c)/m + S/m^2 + delta) ) (1-l)^{S/m^2 + delta - 1} dl.
    Notation. psi(l) = l + log(1-l); Fan_(m,l)(n) = exp(l Dev_n/m + psi(l) S_n/m^2). gam(d) = integral_0^d e^(-v) v^(d-1) dv; f_d(l) = d^d e^(-d(1-l)) (1-l)^(d-1)/gam(d); V(d,m,T,S,n,c) = integral over (0,1) of f_d(l) exp(l (T - n c)/m + psi(l) S/m^2) dl.
- alias: "thm_3_2_antitone"
  label: "Theorem 3.2"
  grade: "side result"
  back_translation: |
    For all delta > 0, m > 0, S ≥ 0, real T and natural n: c → V(delta,m,T,S,n,c) is non-increasing on R.
    Notation. psi(l) = l + log(1-l); Fan_(m,l)(n) = exp(l Dev_n/m + psi(l) S_n/m^2). gam(d) = integral_0^d e^(-v) v^(d-1) dv; f_d(l) = d^d e^(-d(1-l)) (1-l)^(d-1)/gam(d); V(d,m,T,S,n,c) = integral over (0,1) of f_d(l) exp(l (T - n c)/m + psi(l) S/m^2) dl.
- alias: "thm_C1"
  label: "Theorem C.1"
  grade: "repair"
  back_translation: |
    A design, mu a probability measure, m > 0, Bounded(m), alpha > 0, c_m = ((m+1)/m) log(1+1/m) - 1/m.
    mu{ exists n ≥ 1 : [m(m+1) log(2/alpha) + S_n c_m]/n ≤ |THat_n/n - taubar_n| } ≤ alpha.
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. shat2_n = tauhat_n^2, and S_n is its sum over j < n. Bounded(m): |a_n| ≤ m p_n and |b_n| ≤ m(1-p_n) for every n and outcome.
- alias: "thm_C1_sum"
  label: "Theorem C.1"
  grade: "repair"
  back_translation: |
    Same hypotheses as thm_C1. mu{ exists n ≥ 0 : m(m+1) log(2/alpha) + S_n c_m ≤ |Dev_n| } ≤ alpha.
    Notation. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. shat2_n = tauhat_n^2, and S_n is its sum over j < n.
- alias: "thm_C1_upper"
  label: "Theorem C.1"
  grade: "side result"
  back_translation: |
    Same hypotheses as thm_C1. mu{ exists n ≥ 0 : m(m+1) log(2/alpha) + S_n c_m ≤ Dev_n } ≤ alpha/2.
    Notation. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. shat2_n = tauhat_n^2, and S_n is its sum over j < n.
- alias: "thm_C1_limsup"
  label: "Theorem C.1"
  grade: "counterexample"
  back_translation: |
    For every real alpha with 0 < alpha < 1/2, let D = Coin(a, b) with a_n = 0 for all n,
    b_0 = 12/alpha, b_n = 0 for n ≥ 1. Then
    (i) |a_n| ≤ 1 and |b_n| ≤ 1 for all n ≥ 1;  (ii) p_n = 1/2;  (iii)
    alpha < P{ exists n ≥ 1 : [m(m+1) log(2/alpha) + S_n c_m]/n ≤ |THat_n/n - taubar_n| } at m = 2,
    where c_m = ((m+1)/m) log(1+1/m) - 1/m.
    Notation. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. shat2_n = tauhat_n^2, and S_n is its sum over j < n. Coin(a,b): i.i.d. fair coins W_n (probability measure P), p = 1/2, deterministic outcomes a_n, b_n.
- alias: "thm_C1_fan"
  label: "Theorem C.1"
  grade: "side result"
  back_translation: |
    For all real kappa ≥ -1 and l in [0,1): exp( l kappa + kappa^2 psi(l) ) ≤ 1 + l kappa.
    Notation. psi(l) = l + log(1-l); Fan_(m,l)(n) = exp(l Dev_n/m + psi(l) S_n/m^2).
- alias: "thm_C1_fan_step"
  label: "Theorem C.1"
  grade: "side result"
  back_translation: |
    For p in [0,1], m > 0, x1 ≥ -m, x0 ≥ -m, l in [0,1), with t = p x1 + (1-p) x0:
    p exp( l (x1 - t)/m + psi(l) x1^2/m^2 ) + (1-p) exp( l (x0 - t)/m + psi(l) x0^2/m^2 ) ≤ 1.
    Notation. psi(l) = l + log(1-l); Fan_(m,l)(n) = exp(l Dev_n/m + psi(l) S_n/m^2).
- alias: "eq_7"
  label: "Equation (7)"
  grade: "matched"
  back_translation: |
    Definition. sig2_n = a_n^2/p_n + b_n^2/(1-p_n).
    Notation. sig2_n = a_n^2/p_n + b_n^2/(1-p_n), and Stilde_n is its sum over j < n.
- alias: "thm_4_1_step_1"
  label: "Theorem 4.1"
  grade: "substitute"
  back_translation: |
    For all real V > 0, every nonzero variance eta2 ≥ 0 and real L:
    integral exp( l L - l^2 V/2 ) dN(0, eta2)(l) = sqrt(1/(1 + eta2 V)) * exp( eta2 L^2 / (2 (1 + eta2 V)) ).
- alias: "thm_4_1_boundary"
  label: "Theorem 4.1"
  grade: "substitute"
  back_translation: |
    For all real V ≥ 0, eta2 > 0, alpha > 0, t > 0 and L:
    sqrt(1/(1 + eta2 V)) exp( eta2 L^2 / (2 (1 + eta2 V)) ) < 1/alpha
      if and only if (L/t)^2 < ((1 + eta2 V)/(t^2 eta2)) * log( (1 + eta2 V)/alpha^2 ).
- alias: "thm_4_1_step_3_repair"
  label: "Theorem 4.1"
  grade: "substitute"
  back_translation: |
    A design, mu a probability measure, m real with Bounded(m). For mu-a.e. w: if Stilde_n → infinity then
    (S_n - Stilde_n)/Stilde_n → 0 as n → infinity.
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. shat2_n = tauhat_n^2, and S_n is its sum over j < n. sig2_n = a_n^2/p_n + b_n^2/(1-p_n), and Stilde_n is its sum over j < n. Bounded(m): |a_n| ≤ m p_n and |b_n| ≤ m(1-p_n) for every n and outcome.
- alias: "thm_4_1_step_3_rate"
  label: "Theorem 4.1"
  grade: "substitute"
  back_translation: |
    A design, mu a probability measure, m real with Bounded(m). For mu-a.e. w:
    S_n - Stilde_n = O( (1 + Stilde_n)^{3/4} ) as n → infinity (constant may depend on w).
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. shat2_n = tauhat_n^2, and S_n is its sum over j < n. sig2_n = a_n^2/p_n + b_n^2/(1-p_n), and Stilde_n is its sum over j < n. Bounded(m): |a_n| ≤ m p_n and |b_n| ≤ m(1-p_n) for every n and outcome.
- alias: "eq_14_coverage"
  label: "Equation (14)"
  grade: "matched"
  back_translation: |
    mu a probability measure with a filtration (G_n); s_n real and G_n-measurable; Z_n G_(n+1)-measurable, N(0,1), and independent of G_n; eta2 a nonzero variance, alpha > 0. Let V_t = sum_{j<t} s_j^2 and M_t = integral of exp( sum_{j<t} (l s_j Z_j - l^2 s_j^2/2) ) dN(0,eta2)(l). Then
    {for all t ≥ 1: M_t < 1/alpha} = {for all t ≥ 1: |(1/t) sum_{j<t} s_j Z_j| < sqrt( 2 (V_t eta2 + 1)/(t^2 eta2) * log( sqrt(V_t eta2 + 1)/alpha ) )},
    and this event has probability at least 1 - alpha.
- alias: "eq_14"
  label: "Equation (14)"
  grade: "side result"
  back_translation: |
    For all real V ≥ 0, eta2 > 0, alpha > 0, t > 0 and L:
    sqrt(1/(1 + eta2 V)) exp( eta2 L^2 / (2 (1 + eta2 V)) ) < 1/alpha
      if and only if (L/t)^2 < ((1 + eta2 V)/(t^2 eta2)) * log( (1 + eta2 V)/alpha^2 ).
    No random variable appears; the probability statement is eq_14_coverage.
- alias: "eq_14_martingale"
  label: "Equation (14)"
  grade: "side result"
  back_translation: |
    In the setting of eq_14_coverage, for every real l the process n → exp( sum_{j<n} (l s_j Z_j - l^2 s_j^2/2) ) is a martingale for (G_n) under mu.
- alias: "eq_15_counterexample"
  label: "Equation (15)"
  grade: "counterexample"
  back_translation: |
    Let D = Coin(a = 1, b = -1). (i) tauhat_n - tau_n = 0 for every n and every assignment path. (ii) For every probability space (Omega, P), every sequence Z_n of i.i.d. N(0,1) variables on it, and every map w from Omega to assignment paths, it is not the case that P-almost surely
    (1/t) sum_{j<t} (tauhat_j - tau_j)(w) - (1/t) sum_{j<t} sqrt(sig2_j(w)) Z_j = o( Stilde_t(w)^(3/8) log(Stilde_t(w))/t ) as t → infinity.
    Notation. sig2_n = a_n^2/p_n + b_n^2/(1-p_n), and Stilde_n is its sum over j < n. Coin(a,b): i.i.d. fair coins W_n, p = 1/2, deterministic outcomes a_n, b_n.
- alias: "thm_4_3_coupled"
  label: "Theorem 4.3"
  grade: "substitute"
  back_translation: |
    Finite design: one bit w, each value with probability 1/2. Let X(w) = 2 if w else -2 (the unit estimate
    with p = 1/2, a = b = 1). Then Var(X(w) + X(w)) = 16, and s + s = 8 where s = 1^2/(1/2) + 1^2/(1/2) = 4.
- alias: "thm_4_3_independent"
  label: "Theorem 4.3"
  grade: "substitute"
  back_translation: |
    Finite design: two bits (z1, z2), each of the four values with probability 1/4, X as in thm_4_3_coupled.
    Then Var(X(z1) + X(z2)) = 8.
- alias: "thm_4_3_positivity"
  label: "Theorem 4.3"
  grade: "substitute"
  back_translation: |
    Under the one-bit fair design: E[1{w and w}] / E[1{w}] = 1.
- alias: "thm_4_3_mean"
  label: "Theorem 4.3"
  grade: "substitute"
  back_translation: |
    Under the one-bit fair design: E[X(w) + X(w)] = 0, with X(w) = 2 if w else -2.
- alias: "eq_9"
  label: "Equation (9)"
  grade: "matched"
  back_translation: |
    A design D and predictable bounded proxy h (G_n-measurable, |h_n| ≤ K_n). For all n, w:
    tauhat_n of D[h] = 1{treat} (Y_n - h_n)/p_n - 1{control} (Y_n - h_n)/(1-p_n).
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. Y_n is a_n under treatment and b_n under control. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. D[h]: the design with a_n - h_n and b_n - h_n for a G_n-measurable bounded h_n, same W and p.
- alias: "eq_10"
  label: "Equation (10)"
  grade: "matched"
  back_translation: |
    Same setting as eq_9. For all n, w:
    shat2_n of D[h] = 1{treat} (Y_n - h_n)^2/p_n^2 + 1{control} (Y_n - h_n)^2/(1-p_n)^2.
    Notation. Y_n is a_n under treatment and b_n under control. shat2_n = tauhat_n^2, and S_n is its sum over j < n. D[h]: the design with a_n - h_n and b_n - h_n for a G_n-measurable bounded h_n, same W and p.
- alias: "eq_12"
  label: "Equation (12)"
  grade: "matched"
  back_translation: |
    A design D, mu finite, predictable bounded proxy h. For every n, mu-a.e.:
    E[ (tauhat_n(D[h]) - tau_n)^2 | G_n ] ≤ (a_n - h_n)^2/p_n + (b_n - h_n)^2/(1-p_n).
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. D[h]: the design with a_n - h_n and b_n - h_n for a G_n-measurable bounded h_n, same W and p.
- alias: "thm_5_1_unbiased"
  label: "Theorem 5.1"
  grade: "substitute"
  back_translation: |
    A design D, mu finite, predictable bounded proxy h. For every n: E[tauhat_n(D[h]) | G_n] = tau_n, mu-a.e.
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. tauhat_n = a_n/p_n under treatment and -b_n/(1-p_n) under control; THat_n is its sum over j < n and Dev_n the sum of tauhat_j - tau_j. D[h]: the design with a_n - h_n and b_n - h_n for a G_n-measurable bounded h_n, same W and p.
- alias: "thm_5_1_effect"
  label: "Theorem 5.1"
  grade: "substitute"
  back_translation: |
    A design D and predictable bounded proxy h. For all n, w: tau_n of D[h] = tau_n of D.
    Notation. Design: one unit, draws n = 0, 1, ... with a filtration (G_n); assignments W_n that are G_(n+1)-measurable, with G_n-measurable propensity p_n = P(W_n = treat | G_n) in [eps, 1-eps] for a constant eps > 0; potential outcomes a_n (treatment) and b_n (control), G_n-measurable and bounded at each n. tau_n = a_n - b_n, and taubar_n is the mean of tau_j over j < n. D[h]: the design with a_n - h_n and b_n - h_n for a G_n-measurable bounded h_n, same W and p.
- alias: "thm_5_1_post_treatment"
  label: "Theorem 5.1"
  grade: "substitute"
  back_translation: |
    Let W_n be i.i.d. fair coins under P, X_0 constant and X_(n+1) = W_n, and let H_n be generated by W_0, ..., W_(n-1) and every X_i, i ≥ 0. For every n there is no eps > 0 such that P-almost surely eps ≤ P(W_n = 1 | H_n) ≤ 1 - eps.
- alias: "thm_5_1_post_treatment_bias"
  label: "Theorem 5.1"
  grade: "substitute"
  back_translation: |
    In the setting of thm_5_1_post_treatment, for every n: 1{X_(n+1)} is H_n-measurable, and
    E[ 1{W_n=1} (0 - 1{X_(n+1)})/(1/2) - 1{W_n=0} (0 - 1{X_(n+1)})/(1 - 1/2) ] = -1.
- alias: "app_F_deriv"
  label: "Appendix F"
  grade: "side result"
  back_translation: |
    Let g(x) = ((t x + 1)/(t^2 x)) log((t x + 1)/alpha^2). For t > 0, alpha > 0, x > 0, g is differentiable at x
    with g'(x) = -(1/(t^2 x^2)) log((t x + 1)/alpha^2) + 1/(t x).
- alias: "app_F_lambertW"
  label: "Appendix F"
  grade: "repair"
  back_translation: |
    For t positive and alpha in (0,1), let W be the lower branch (index -1) of the Lambert W function and x* = (-W(-alpha^2 e^(-1)) - 1)/t. Then x* is positive, the expression g'(x*) of app_F_deriv is 0, and for every positive x other than x*, g(x*) is strictly less than g(x), where g(x) = ((t x + 1)/(t^2 x)) log((t x + 1)/alpha^2).
- alias: "app_F_critical"
  label: "Appendix F"
  grade: "repair"
  back_translation: |
    For t > 0, alpha > 0, x > 0: the expression g'(x) of app_F_deriv equals 0 if and only if
    (t x + 1) exp(-(t x + 1)) = alpha^2 exp(-1).
    No existence, uniqueness, or minimality of the critical point is stated.
- alias: "app_F_printed"
  label: "Appendix F"
  grade: "counterexample"
  back_translation: |
    For t > 0, alpha > 0, x > 0: if (t x + 1) exp(-(t x + 1)) = alpha^2 exp(1), then g'(x) = -2/(t^2 x^2).
- alias: "app_F_printed_witness"
  label: "Appendix F"
  grade: "counterexample"
  back_translation: |
    There is alpha in (0,1) such that with t = x = 1: 2 exp(-2) = alpha^2 exp(1), and g'(1) = -2.
```

## Proof sketches

```yaml
- label: "Definition 2.1"
  sketch: |
    A definition: `SeqDesign.tau n` is `a n - b n`, the two potential outcomes at the observed
    past, both measurable with respect to the past. Assignment paths do not appear; carryover
    enters only through that measurability.
- label: "Equation (3)"
  sketch: |
    A definition: `SeqDesign.Yobs n` is `a n` when `W n` is treatment and `b n` otherwise. This is
    the intended statement; the printed equation multiplies by an indicator that equals 1.
- label: "Assumption 2.1"
  sketch: |
    Both aliases are fields of the structure `SeqDesign`, so there is nothing to prove: the
    propensity lies in `[ε, 1 - ε]`, with non-strict inequalities. `coinDesign` shows the
    assumption can hold.
- label: "Equation (4)"
  sketch: |
    Unfold `tauHat` and `Yobs` and split on the value of the assignment; each branch is algebra.
- label: "Equation (5)"
  sketch: |
    Unfold `sigmaHatSq` and `Yobs` and split on the value of the assignment; each branch is
    algebra.
- label: "Theorem 2.1"
  sketch: |
    Everything rests on `condExp_ite`: for bounded past-measurable `g` and `h`, the conditional
    expectation of `g` on treatment and `h` on control is `p g + (1 - p) h`, by writing the
    variable as `h + (g - h) 1{W}` and pulling `g - h` out. Applying it to `τ̂`, `σ̂²` and
    `(τ̂ - τ)²` gives the mean, the variance estimate and the exact variance, and the printed
    average follows term by term. The bound is the identity `Var + τ² = σ²`
    (`condVar_add_tau_sq`), not Appendix B's AM-GM step, which with its choice of `a` and `b`
    bounds the variance by a different quantity (18 against `σ² = 10` at `p = 1/10`,
    `appB_amgm_slip`).
- label: "Assumption 2.2"
  sketch: |
    `Bounded m` asks that both values of `τ̂` lie in `[-m, m]` at every time, and
    `bounded_of_paper` derives it from `|Y| ≤ M` at every time and `p_min ≤ p ≤ 1 - p_min` with
    `m = M/p_min`. The printed `limsup` bound is too weak: with `p = 1/2`, a first control outcome
    of order `1/α` and all later outcomes zero, the draw `W_1 = 1` gives `τ̂_1 = S_1 = 0` while
    the true effect is huge, so Theorem C.1 and the corrected Theorem 3.2 miss at time 1 with
    probability at least `1/2`.
- label: "Lemma 3.1"
  sketch: |
    The library's `ville_prob`, with threshold `1/α`. It applies the maximal inequality for
    nonnegative supermartingales (`Supermartingale.mul_measure_exists_ge_le`) and divides by the
    threshold, using `E M_0 ≤ 1`.
- label: "Equation (13)"
  sketch: |
    The process is bounded at each time, hence integrable. One step multiplies it by a factor that
    takes one of two past-measurable values according to the assignment, so `condExp_ite` reduces
    the supermartingale inequality to `fan_two_point`. That follows from Fan's inequality
    (`fan_inequality`, proved by showing the gap between the two sides of its logarithm is
    monotone in `λ`), the identity `σ̂² = τ̂²` and `1 + x ≤ exp x`.
    The bound on `τ̂` is needed at every time: with `p = 1/2`, a first control outcome of `4/λ` and
    every later outcome zero, the mean after one step is at least `e²/2`, above the starting value
    of one.
- label: "Theorem 3.2"
  sketch: |
    Mix the supermartingale of eq. (13) over `λ` with the truncated gamma density, which
    integrates to one (`integral_gammaDensity`); `mixture_supermartingale` keeps the supermartingale
    property, and at `t ≥ 1` the mixture equals `V_t` at the true running mean. Ville gives level
    `α/2` for one side, and the same argument on negated outcomes, which leaves `S_t` unchanged,
    gives the other. Euler's integral for Kummer's function turns the mixture into the printed
    formula (`VFun_eq_kummerM`). `V_t(c)` grows without bound as `c` decreases, so the set whose
    infimum is printed as `L_t` is unbounded below and the literal interval is the whole line. Under
    the intended reading the mirror `1 - τ` gives an upper limit below the truth on every path in the
    design `Y(1) = 1`, `Y(0) = -1`, `p = 1/2`, by explicit bounds on the integral.
- label: "Theorem C.1"
  sketch: |
    Take `λ = 1/(m + 1)` in the supermartingale of eq. (13). A deviation sum at least
    `m(m + 1) log(2/α) + S_t c_m` forces the process to reach `2/α`, so Ville bounds one side by
    `α/2`; negating the outcomes gives the other side, and dividing by `t` gives the printed form.
    The bound on `τ̂` is assumed at every time, because under the printed `limsup` bound the
    sequence misses at time 1 with probability at least `1/2`.
- label: "Equation (7)"
  sketch: |
    A definition: `sigmaSq` is `a²/p + b²/(1 - p)`. Theorem 2.1 shows it is the conditional mean
    of `σ̂²` and bounds the conditional variance of `τ̂`.
- label: "Theorem 4.1"
  sketch: |
    The asymptotic statement is not proved. Lean proves two pieces: the Gaussian mixture of Step 1
    in closed form (rewrite as a normal likelihood ratio and use `normal_mixture_closed_form`)
    with its coverage (eq. (14)), and a repair of Step 3. For the repair, `σ̂² - σ²` factors as
    `σ` times a bounded martingale difference, so the Lai-Wei estimate
    (`IsMartingaleDifference.ae_isBigO_sum_inner_rpow`) gives `S_t - S̃_t = O((1 + S̃_t)^(3/4))`
    almost surely, hence a vanishing relative error when `S̃_t` diverges. The printed Kronecker
    argument gives only an absolute error.
- label: "Equation (14)"
  sketch: |
    Given the past, `Z_t` is standard Gaussian and `σ_t` is known, so multiplying by
    `exp(λσ_tZ_t - λ²σ_t²/2)` keeps the mean, by Fubini on the joint law; hence `M_t(λ)` is a
    martingale started at one. The library's mixture form of Ville's inequality bounds the
    probability that the `N(0, η²)` mixture ever reaches `1/α` by `α`. The mixture has a closed form
    (`gaussMixture_eq`), and comparing exponents turns the event into the printed half-width
    (`gauss_boundary_iff`).
- label: "Equation (15)"
  sketch: |
    In the design `Y(1) = 1`, `Y(0) = -1`, `p = 1/2` both values of `τ̂` equal the effect, so every
    error `u_j` is zero, while the bound of eq. (7) is 4. If the printed approximation held, the sum
    of the first `t` Gaussians would be of smaller order than `t^(3/8) log t`, so after dividing by
    `√t` it would tend to zero almost surely, hence in probability. But that ratio is standard
    Gaussian for every `t`, so the probability that it exceeds one in absolute value is a fixed
    positive number.
- label: "Theorem 4.3"
  sketch: |
    The asymptotic statement is not proved. Lean computes a two-unit, one-period example by finite
    sums: one fair coin for both units gives an unbiased sum with variance 16, above
    `σ²_1 + σ²_2 = 8`, while two independent coins give 8. Under the single coin the second
    unit's assignment is determined by the first, so positivity fails in the stacked order.
- label: "Equation (9)"
  sketch: |
    `SeqDesign.shift` subtracts a bounded past-measurable prediction from both potential outcomes.
    Its `τ̂` is the proxy estimator, by unfolding and splitting on the assignment.
- label: "Equation (10)"
  sketch: |
    The `σ̂²` of the shifted design is the proxy variance estimate, by unfolding and splitting on
    the assignment.
- label: "Equation (12)"
  sketch: |
    Apply the variance bound and the unbiasedness of `σ̂²` from Theorem 2.1 to the shifted design,
    whose effect is the original one (`shift_tau`). This bounds the conditional variance of the
    proxy estimator by the printed `γ²`.
- label: "Theorem 5.1"
  sketch: |
    Only the reduction is proved: the shifted design has the same effect and its estimator is
    conditionally unbiased by Theorem 2.1. The prediction must be measurable with respect to the
    past filtration under which the propensity is defined. The asymptotic sequence is not proved.
    A separate example takes `X_{t+1} = W_t`, which Section 5.1 allows. The covariates then reveal
    the assignment, so its conditional probability is its own indicator and positivity fails.
- label: "Appendix F"
  sketch: |
    Differentiate the objective with the quotient and logarithm rules to get the printed
    derivative. It vanishes exactly when `log((tx + 1)/α²) = tx`, which exponentiates to
    `(tx + 1) exp(-(tx + 1)) = α² exp(-1)`, and the lower branch of Lambert W picks the root with
    `tx + 1 > 1`. The derivative has the sign of `tx - log((tx + 1)/α²)`, which is strictly
    increasing, so the objective falls before the root and rises after it. The paper prints `exp(1)`;
    at any solution of that equation the derivative is `-2/(t²x²)`, and `α = √(2 exp(-3))`,
    `t = x = 1` is one.
```
