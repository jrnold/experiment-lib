# Proof check: Johari, Li, Liskovich & Weintraub, "Experimental Design in Two-Sided Platforms: An Analysis of Bias" (arXiv:2002.05670)

This is the two-sided randomization paper (Management Science 2022), not the always-valid
inference paper of Johari, Koomen, Pekelis and Walsh (`johari-koomen-pekelis-walsh-proof-check.md`).

Lean: `ExperimentLib/Papers/JohariLiLiskovichWeintraub/` (namespace
`ExperimentLib.JohariLiLiskovichWeintraub`): `TwoSided.lean` (the mean-field model and the
bias results), `Witness.lean` (the homogeneous market of Section 6.1.3), `Paper.lean` (the index).
Built by the `ExperimentLib.Papers.JohariLiLiskovichWeintraub.+` glob. Sorry-free; the
aliases use only `propext`, `Classical.choice` and `Quot.sound`. Python mirror:
`tests/test_exact_johari_li_liskovich_weintraub.py`.

Provenance: moved on 2026-12-13 from the budget-splitting project's `prior-work/`
(`PriorWork/Johari.lean`, `PriorWork/Witness/Johari.lean`, written 2026-12-11). Statements are
unchanged.

Source: arXiv v5 (26 Sep 2021, the latest on 2026-12-13); LaTeX in
`~/data/experiment-lib/papers/2002.05670/src/`. Published in Management Science
68(10), 2022, DOI 10.1287/mnsc.2021.4247. Licence: arXiv non-exclusive distribution license 1.0
(`formalPapers := .ineligible`). The class option `TheoremsNumberedThrough` gives separate
counters numbered through the paper: Propositions 1 to 4, Theorems 1 to 4, Corollary 1, appendix
Lemmas 1 to 3.

Read from: LaTeX source (the backfill of the outline read the LaTeX in
`~/data/experiment-lib/papers/2002.05670/src/` on 2026-12-21; how the original check read the
paper is unrecorded)

## Summary

The numbered steady-state results are right, except Corollary 1. Lean proves existence, uniqueness,
and interiority in Theorem 1, Propositions 2 to 4, and Theorems 3 and 4 with a positive intervention
in place of "generically". Corollary 1 is false as printed: it can fail when `λ` and `τ` both diverge. The version
scaled by `λ` or `τ` holds and is proved. The paper's remark after Theorem 4, that the relative bias
of the LR estimator does not vanish in the supply limit, is also false: it tends to zero, which
strengthens the paper's case for LR there.

What is wrong, most severe first:

1. **The relative bias of LR does tend to zero (moderate; by hand and in the mirror test, not in
   Lean).** The error is in the text after Theorem 4, not in the theorem.
2. **Corollary 1 is false without scaling (minor; counterexample by hand and in the mirror test, repair
   in Lean).** The unscaled bias tends to `101/432` or `3/8` in a homogeneous market.
3. **Slips in the text and the appendix proofs (nit; by hand).** None affects a numbered result.

Two remarks, not errors: "generically nonzero" bias is replaced by a positive limit under a positive
intervention, and Theorem 1 is proved by a different route.

Changed on 2026-12-21, after the independent review:

- **Corollary 1**: `partialProof` to `corrected` (severity stays minor). The printed claim was only
  known not to follow from Propositions 2 and 3; it is now shown false, and the scaled theorems are
  the repair.
- **Theorem 4**: severity remark to moderate, for finding 1. The verdict stays `partialProof`.
- **Proposition 4**: the verdict stays `asStated`, now carried by two new aliases that state the
  limits (`prop_4_lr_limit`, `prop_4_cr_limit`). The older aliases state only the sign of a closed
  form and are graded as side results.

## Paper outline

```yaml
estimand: "GTE = Q^{GT} - Q^{GC}: the steady-state booking rate under global treatment (a_C = a_L = 1) minus that under global control (a_C = a_L = 0), in the mean field model"
settings:
  mean-field:
    random: "nothing: the model and its steady state are deterministic"
    fixed: "types, masses, shares, choice parameters, holding rates, and the design fractions a_C and a_L"
    law: "ODE (8) and its steady state (9); limits are along sequences of systems with lambda/tau -> 0 or infinity"
    results: ["Proposition 1", "Theorem 1", "Proposition 2", "Theorem 3", "Proposition 3", "Theorem 4", "Proposition 4", "Corollary 1"]
  finite-system:
    random: "customer arrivals, consideration sets, choices, and occupancy times"
    fixed: "the N listings and their types; the initial state"
    law: "continuous-time Markov chain with Poisson arrivals, exponential holding times, and multinomial logit choice; N -> infinity"
    results: ["Theorem 2"]
  auxiliary:
    random: "the nonnegative random variables X and Z (Lemma 2) and the binomial variable (Lemma 3); Lemma 1 is deterministic"
    fixed: "the constants in each lemma"
    law: "arbitrary with finite means (Lemma 2); binomial with Ny trials (Lemma 3)"
    results: ["Lemma 1", "Lemma 2", "Lemma 3"]
results:
  - label: "Model primitives (Section 3)"
    kind: "assumption"
    source: "own"
    statement: |
      We allow for heterogeneity in the listings. Each listing $\ell$ has a {\em type} $\theta_\ell \in \Theta$, where $\Theta$ is a finite set (the {\em listing type space}).

      Let $m^{(N)}(\theta)$ denote the total number of listings of type $\theta$ in the $N$'th system.  For each $\theta \in \Theta$, we assume that $\lim_{N \to \infty} m^{(N)}(\theta)/N = \rho(\theta) > 0$.  Note that $\sum_\theta \rho(\theta) = 1$.

      Each customer $j$ has a {\em type} $\gamma_j \in \Gamma$, where $\Gamma$ is a finite set (the {\em customer type space}) that represents customer heterogeneity.

      We assume that $\lim_{N \to \infty} \lambda^{(N)}/ N = \lambda > 0$, i.e., the arrival rate of customers grows proportionally with the number of listings when we take the large market limit. Further, we assume that for each $\gamma \in \Gamma$, we have $\lim_{N \to \infty} \lambda_\gamma^{(N)}/\lambda^{(N)} = \phi_\gamma > 0$.  Note that $\sum_\gamma \phi_\gamma = 1$.

      To simplify the model, we capture this process by assuming that on arrival, each listing of type $\theta$ that is available at time $t$ is included in the arriving customer's consideration set independently with probability $\alpha_\gamma(\theta) > 0$ for a customer of type $\gamma$.

      We assume that customers have a {\em utility} for each listing that depends on both customer and listing types: a type $\gamma$ customer has utility $v_\gamma(\theta) > 0$ for a type $\theta$ listing.

      Here $\epsilon_\gamma^{(N)} > 0$ is the value of the {\em outside option} for type $\gamma$ customers in the $N$'th system.

      In particular, we assume that $\lim_{N \to \infty} \epsilon_\gamma^{(N)}/N = \epsilon_\gamma > 0$.

      More formally, let $\tau>0$ and for each type $\theta$ define $\nu(\theta)$ such that, once booked, a listing of this type will remain occupied for an exponential time with parameter $\tau \nu(\theta)$.  We overload notation and define $\tau(\theta) = \tau \nu(\theta)$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Mean field model (7)-(8)"
    kind: "definition"
    source: "own"
    statement: |
      The mean field model we study consists of a continuum unit mass of listings.  The total mass of listings of type $\theta$ in the system is $\rho(\theta) > 0$ (recall that $\sum_\theta \rho(\theta) = 1$).  We represent the state at time $t$ by $\v{s}_t = (s(\theta), \theta \in \Theta)$; $s_t(\theta)$ represents the mass of listings of type $\theta$ available at time $t$.  The state space for this model is:
      \begin{equation}
          \label{eq:S}
       \mcal{S} = \{ \v{s} : 0 \leq s(\theta) \leq \rho(\theta) \}.
      \end{equation}

      \begin{equation}
      \label{eq:meanfieldchoice}
      p_\gamma( \theta | \v{s}) \triangleq \frac{\alpha_\gamma(\theta) v_\gamma(\theta) s(\theta) }{\epsilon_\gamma + \sum_{\theta'} \alpha_\gamma(\theta') v_\gamma(\theta') s(\theta')}.
      \end{equation}

      we define the following system of differential equations for the evolution of $\v{s}_t$:
      \begin{equation}
      \label{eq:ODE}
      \frac{d}{dt} s_t(\theta) = (\rho(\theta) - s_t(\theta))\tau(\theta) - \lambda \sum_\gamma \phi_\gamma  p_\gamma(\theta | \v{s}_t),\ \ \theta \in \Theta.
      \end{equation}

      This is our formal mean field model.
    inherits: []
    depends_on: ["Model primitives (Section 3)"]
    readings: []
  - label: "TSR design (13)-(16)"
    kind: "definition"
    source: "own"
    statement: |
      \textbf{Treatment condition.}  We consider a binary treatment: every customer and listing in the market will either be in {\em treatment} or {\em control}.   (Generalization of our model to more than two treatment conditions is relatively straightforward.)  We model the treatment condition by expanding the set of customer and listing types.  For every customer type $\gamma \in \Gamma$, we create two new customer types $(\gamma, 0), (\gamma, 1)$; and for every listing type $\theta \in \Theta$, we create a two new listing types $(\theta, 0), (\theta, 1)$.  The types $(\gamma, 0), (\theta, 0)$ are {\em control types}; the types $(\gamma, 1), (\theta, 1)$ are {\em treatment types}.

      \textbf{Two-sided randomization.} In this design, randomization takes place on both sides of the market simultaneously. We assume that a fraction $a_C$ of customers are randomized to treatment, and a fraction $1 -a_C$ to control, independently; and we assume that a fraction $a_L$ of listings are randomized to treatment, and a fraction $1 - a_L$ to control, independently.

      In the $\TSR$ designs that we consider, a key feature is that the intervention is applied only when {\em a treated customer interacts with a treated listing}.

      We model this by redefining quantities in the experiment as follows:
      \begin{align}
       v_{\gamma,0}(\theta, 0) = v_{\gamma, 1}(\theta, 0) = v_{\gamma,0}(\theta, 1) = v_\gamma(\theta);&\quad v_{\gamma,1}(\theta, 1) = \tilde{v}_\gamma(\theta);\label{eq:v_expt}\\
       \alpha_{\gamma,0}(\theta, 0) = \alpha_{\gamma, 1}(\theta, 0) = \alpha_{\gamma,0}(\theta, 1) = \alpha_\gamma(\theta);&\quad
       \alpha_{\gamma,1}(\theta, 1) = \tilde{\alpha}_\gamma(\theta);
        \label{eq:alpha_expt}\\
      \epsilon_{\gamma,0} = \epsilon_{\gamma,1} &= \epsilon_\gamma; \label{eq:epsilon_expt}\\
      \nu(\theta,0) = \nu(\theta,1) &= \nu(\theta).\label{eq:nu_expt}
      \end{align}

      \textbf{Customer-side and listing-side randomization.}  Two canonical special cases of the $\TSR$ design are as follows.  When $a_L = 1$, all listings are in the treatment condition; in this case, randomization only takes place on the customer side of the market.  This is the customer-side randomization ($\CR$) design.  When $a_C = 1$, all customers are in the treatment condition and randomization only takes place on the listing side of the market.  This is the listing-side randomization ($\LR$) design.

      \textbf{System dynamics.}  With the specification above, it is straightforward to adapt our mean field system of ODEs, cf.~\eqref{eq:ODE}, and the associated choice model \eqref{eq:meanfieldchoice}, to this setting.  The key changes are as follows:
      \begin{enumerate}
      \item The mass of control (resp., treatment) listings of type $(\theta, 0)$ (resp., $(\theta, 1)$) becomes $(1-a_L)\rho(\theta)$ (resp., $a_L \rho(\theta)$).  In other words, abusing notation, we define $\rho(\theta, 0) = (1-a_L) \rho(\theta)$, and $\rho(\theta, 1) = a_L\rho(\theta)$.
      \item The arrival rate of control (resp., treatment) customers of type $(\gamma, 0)$ (resp., $(\gamma, 1)$) becomes $(1-a_C)\lambda \phi_\gamma$ (resp., $a_C \lambda \phi_\gamma$).  Thus we define $\phi_{\gamma,0} = (1-a_C)\phi_\gamma$, and $\phi_{\gamma,1} = a_C\phi_\gamma$.
      \item The choice probabilities are defined as in \eqref{eq:meanfieldchoice}, with the relevant quantities defined in \eqref{eq:v_expt}-\eqref{eq:epsilon_expt}.
      \end{enumerate}
    inherits: []
    depends_on: ["Model primitives (Section 3)", "Mean field model (7)-(8)"]
    readings: []
  - label: "Booking rates and GTE (17)-(18)"
    kind: "definition"
    source: "own"
    statement: |
      \textbf{Rate of booking}.  In our subsequent development, it will be useful to have a shorthand notation for the rate at which bookings of listings of treatment condition $j \in \{0,1\}$ are made by customers of treatment condition $i \in \{0,1\}$, in the interval $[0,T]$.  In particular, we define:
      \begin{equation}
      \label{eq:QijT}
      Q_{ij}(T | a_C, a_L) = \frac{\lambda}{T} \int_0^T \sum_\theta \sum_\gamma \phi_{\gamma,i} p_{\gamma,i}(\theta, j | \v{s}_t(a_C, a_L))\; dt.
      \end{equation}
      Since $\v{s}_t(a_C, a_L)$ is globally asymptotically stable, bounded, and converges to $\v{s}^*(a_C, a_L)$ as $t \to \infty$, we have:
      \begin{equation}
      \label{eq:Qijinfty}
       Q_{ij}(\infty | a_C, a_L) \triangleq \lim_{T \to \infty} Q_{ij}(T | a_C, a_L) = \lambda \sum_\theta \sum_\gamma \phi_{\gamma,i} p_{\gamma,i}(\theta, j | \v{s}^*(a_C, a_L)).
      \end{equation}

      In the global control condition, the steady state rate at which customers book is: $Q^{\GC} = Q_{00}(\infty | 0, 0)$, and in the global treatment condition, the steady state rate at which customers book is $Q^{\GT} = Q_{11}(\infty | 1,1)$.
      Under these definitions, the global treatment effect is $\GTE = Q^{\GT} - Q^{\GC}$.
    inherits: []
    depends_on: ["TSR design (13)-(16)", "Theorem 1"]
    readings: []
  - label: "Naive estimators (19)-(21)"
    kind: "definition"
    source: "own"
    statement: |
      {\bf Estimators for the $\CR$ design.}
      We start by considering the $\CR$ design, i.e., where $a_L = 1$ and $a_C \in (0,1)$.  A simple naive estimate of the rate of booking is to measure the rate at which bookings are made in a given interval of time by control customers, and compare this to the analogous rate for treatment customers.  Formally, suppose the platform runs the experiment for the interval  $t \in [0, T]$, with a fraction $a_C$ of customers in treatment.
      The rate at which  customers of treatment condition $i \in \{0,1\}$ book in this period is $Q_{i1}(T | a_C, 1)$.
      The {\em naive $\CR$ estimator} is the difference between treatment and control rates, where we correct
      for differences in the size of the control and treatment groups, by scaling with the respective masses:
      \begin{equation}
      \label{eq:naive_CR}
       \widehat{\GTE}^{\CR}(T | a_C) = \frac{Q_{11}(T | a_C,1)}{a_C} - \frac{Q_{01}(T | a_C,1)}{1-a_C}.
       \end{equation}
      We let $\widehat{\GTE}^{\CR}(\infty | a_C) = Q_{11}(\infty | a_C,1)/a_C - Q_{01}(\infty | a_C,1)/(1-a_C)$ denote the steady-state naive $\CR$ estimator.

      {\bf Estimators for the $\LR$ design.}
      Analogously, we can define a naive estimator for the $\LR$ design, i.e., where $a_C = 1$ and $a_L \in (0,1)$.  Formally, suppose the platform runs the experiment for the interval  $t \in [0, T]$, with fraction $a_L$ of listings in treatment.
      The rate at which listings with treatment condition $j \in \{0,1\}$ are booked in this period is $Q_{1j}(T | 1, a_L)$.  The {\em naive $\LR$ estimator} is the difference between treatment and control rates, scaled by the mass of listings in each group:
      \begin{equation}
      \label{eq:naive_LR}
       \widehat{\GTE}^{\LR}(T | a_L) = \frac{Q_{11}(T | 1,a_L)}{a_L} - \frac{Q_{10}(T | 1,a_L)}{1-a_L}.
      \end{equation}
      We let $\widehat{\GTE}^{\LR}(\infty | a_L) = Q_{11}(\infty | 1,a_L)/a_L - Q_{10}(\infty | 1,a_L)/(1-a_L)$ denote the corresponding steady-state naive $\LR$ estimator.

      {\bf Estimators for the $\TSR$ design.}  As with the $\LR$ and $\CR$ designs, it is possible to design a natural naive estimator for the $\TSR$ design as well.  In particular, we have the following definition of the {\em naive $\TSR$ estimator}:
      \begin{equation}
      \label{eq:naive_TSR_est}
       \widehat{\GTE}^{\TSRN}(T | a_C, a_L) = \frac{Q_{11}(T | a_C,a_L)}{a_Ca_L} - \frac{Q_{01}(T | a_C,a_L) + Q_{10}(T | a_C, a_L) + Q_{00}(T | a_C, a_L)}{1 - a_C a_L}.
      \end{equation}

      As before, we can define a steady-state version of this estimator as $\widehat{\GTE}^{\TSRN}(\infty | a_C, a_L)$, with the steady-state versions of the respective quantities on the right hand side of \eqref{eq:naive_TSR_est}.
    inherits: []
    depends_on: ["Booking rates and GTE (17)-(18)"]
    readings: []
  - label: "TSR allocation rule (26)"
    kind: "definition"
    source: "own"
    statement: |
      For example, consider the following heuristic choices of $a_C$ and $a_L$ for the $\TSR$ design, for some fixed values of $\b{a}_C$ and $\b{a}_L$:
      \begin{equation}
      a_C(\lambda/\tau) = \left(1 - e^{-\lambda/\tau}\right) + \b{a}_C e^{-\lambda/\tau}; \quad a_L(\lambda/\tau) = \b{a}_L\left(1 - e^{-\lambda/\tau}\right) + e^{-\lambda/\tau}. \label{eq:aC_aL_naive_TSR}
      \end{equation}
    inherits: []
    depends_on: ["TSR design (13)-(16)"]
    readings: []
  - label: "Positive intervention (Section 6.1.4)"
    kind: "definition"
    source: "own"
    statement: |
      We call an intervention \textit{positive} if $\tilde{\alpha}_\gamma(\theta)\tilde{v}_\gamma(\theta) > \alpha_\gamma(\theta)v_\gamma(\theta)$ for all $\gamma$ and $\theta$.
    inherits: []
    depends_on: ["TSR design (13)-(16)"]
    readings: []
  - label: "Proposition 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      \label{prop:ODE_trajectory}
      Fix an initial state $\hat{\v{s}} \in \mcal{S}$.  The system \eqref{eq:ODE} has a unique solution $\{\v{s}_t:t\geq 0\}$ satisfying $0 \leq s_t(\theta) \leq \rho(\theta)$ and for all $t$ and $\theta$, and $\v{s}_0 = \hat{\v{s}}$.
      \end{proposition}
    inherits: ["Model primitives (Section 3)"]
    depends_on: ["Mean field model (7)-(8)"]
    readings:
      - choice: "The sentence 'and for all $t$ and $\\theta$' has a stray 'and'."
        reading: "$0 \\le s_t(\\theta) \\le \\rho(\\theta)$ for all $t \\ge 0$ and all $\\theta$."
        evidence: "The appendix proof states the solution on $t \\ge 0$ with $s_t$ in $\\mathcal{S}$."
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
      \label{thm:ODE_ss}
      There exists a unique steady state $\v{s}^* \in \mcal{S}$ for \eqref{eq:ODE}, i.e., a unique vector $\v{s}^* \in \mcal{S}$ solving the following system of equations:
      \begin{equation}
      \label{eq:FOC}
       (\rho(\theta) - s^*(\theta))\tau(\theta) = \lambda \sum_\gamma \phi_\gamma  p_\gamma(\theta | \v{s}^*),\ \ \theta \in \Theta.
      \end{equation}
      This limit point has the property that $0 < s^*(\theta) < \rho(\theta)$ for all $\theta$, i.e., it is in the interior of $\mcal{S}$.  Further, this limit point is globally asymptotically stable, i.e., all trajectories of $\eqref{eq:ODE}$ converge to $\v{s}^*$ as $t \to \infty$, for any initial condition $\v{s}_0 \in \mcal{S}$.

      The limit point $\v{s}^*$ is the unique solution to the following optimization problem:
      \begin{align}
      \text{minimize}  \ \ \ & W(\v{s}) \triangleq \sum_\gamma \left( \lambda_\gamma \log\left(\epsilon_\gamma + \sum_\theta \alpha_\gamma(\theta) v_\gamma(\theta) s(\theta) \right) \right) \nonumber \\
      & \hspace{5em}- \tau(\theta) \sum_\theta \rho(\theta) \log s(\theta) + \tau(\theta) \sum_\theta s(\theta)  \label{eq:ss_objective} \\
      \text{subject to} \ \ \ &0 \leq s(\theta) \leq \rho(\theta), \ \ \theta \in \Theta. \label{eq:ss_constraint}
      \end{align}
      \end{theorem}
    inherits: ["Model primitives (Section 3)"]
    depends_on: ["Mean field model (7)-(8)"]
    readings:
      - choice: "The objective (10) prints $\\lambda_\\gamma$ and puts $\\tau(\\theta)$ outside the sums over $\\theta$."
        reading: "$W(s) = \\lambda \\sum_\\gamma \\phi_\\gamma \\log(\\epsilon_\\gamma + \\sum_\\theta \\alpha_\\gamma(\\theta) v_\\gamma(\\theta) s(\\theta)) - \\sum_\\theta \\tau(\\theta) \\rho(\\theta) \\log s(\\theta) + \\sum_\\theta \\tau(\\theta) s(\\theta)$."
        evidence: "The appendix proof's eq. for $V(y) = W(e^y)$ has this form, and only it has (9) as its first-order condition. The optimization part is not formalized."
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
      \label{thm:mf_convergence}
      Assume that $\epsilon_\gamma^{(N)} / N \rightarrow \epsilon_\gamma$ for all $\gamma$ and $\lambda_\gamma^{(N)} / N \rightarrow \lambda_\gamma$ for all $\gamma$ as $N\rightarrow \infty$.  Fix $\hat{\v{s}} \in \mcal{S}$ and assume that $\v{Y}_0^{(N)}$ is deterministic, with $Y_0^{(N)}(\theta)  \rightarrow \hat{s}(\theta)$ for all $\theta$.
      Let $\v{s}_t$ denote the unique solution to the system defined in \eqref{eq:ODE}, with initial condition $\v{s}_0 = \hat{\v{s}}$.

      Then for all $\delta>0$ and for all times $u>0$,
      \begin{equation}
          \P\left[\sup_{0 \leq t \leq u} \| \v{Y}_t^{(N)} - \v{s}_t \| > \delta \right] = O\left(\frac{1}{N}\right).
      \end{equation}
      \end{theorem}
    inherits: ["Model primitives (Section 3)"]
    depends_on: ["Mean field model (7)-(8)", "Proposition 1"]
    readings:
      - choice: "$\\lambda_\\gamma$ (without $N$) is defined only by the theorem's hypothesis, as the limit of $\\lambda_\\gamma^{(N)}/N$; Section 3 does not name it."
        reading: "$\\lambda_\\gamma = \\lambda \\phi_\\gamma$."
        evidence: "Section 3 gives $\\lambda^{(N)}/N \\to \\lambda$ and $\\lambda_\\gamma^{(N)}/\\lambda^{(N)} \\to \\phi_\\gamma$."
  - label: "Proposition 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      \label{prop:Qij_demand_constrained}
      Fix all system parameters except $\lambda$ and $\tau$, and consider a sequence of systems in which $\lambda/\tau \to 0$.  Then along this sequence,
      \begin{equation}
      \label{eq:Qij_demand_constrained}
      \frac{1}{\lambda} Q_{ij}(\infty | a_C, a_L) \to \sum_{\theta} \sum_{\gamma} \phi_{\gamma,i} p_{\gamma,i}( \theta,j | \v{\rho} ).
      \end{equation}
      \end{proposition}
    inherits: ["Model primitives (Section 3)"]
    depends_on: ["Mean field model (7)-(8)", "TSR design (13)-(16)", "Booking rates and GTE (17)-(18)", "Theorem 1"]
    readings: []
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
      \label{thm:demand_constrained}
      Consider a sequence of systems where $\lambda/\tau \to 0$.  Then for all $a_C$ such that $0 < a_C < 1$, $\widehat{\GTE}^{\CR}(\infty|a_C)/\lambda - \GTE/\lambda \to 0$.  However, for $0 < a_L < 1$, generically over parameter values\footnote{Here "generically" means for all parameter values, except possibly for a set of parameter values of Lebesgue measure zero.} we have
      $\lim\ \widehat{\GTE}^{\LR}(\infty|a_C)/\lambda - \GTE/\lambda \neq 0$.
      \end{theorem}
    inherits: ["Model primitives (Section 3)"]
    depends_on: ["TSR design (13)-(16)", "Booking rates and GTE (17)-(18)", "Naive estimators (19)-(21)", "Proposition 2"]
    readings:
      - choice: "The LR limit is printed as $\\widehat{\\mathsf{GTE}}^{\\mathsf{LR}}(\\infty|a_C)$ under '$0 < a_L < 1$'."
        reading: "The estimator is $\\widehat{\\mathsf{GTE}}^{\\mathsf{LR}}(\\infty|a_L)$."
        evidence: "Eq. (20) defines the LR estimator as a function of $a_L$, and the appendix proof uses $a_L$."
  - label: "Proposition 3"
    kind: "result"
    source: "own"
    statement: |
      To state the proposition, we define:
      \[ g_{\gamma,i}(\theta ,j) = \frac{\alpha_{\gamma,i}(\theta,j) v_{\gamma,i}(\theta, j)}{\epsilon_{\gamma,i}}. \]

      \begin{proposition}
      \label{prop:Qij_supp_constrained}
      Fix all system parameters except $\lambda$ and $\tau$, and consider a sequence of systems in which $\lambda/\tau \to \infty$.  Along this sequence, the following limit holds:
      \begin{equation}
      \label{eq:Qij_supp_constrained}
      \frac{1}{\tau}Q_{ij}(\infty | a_C, a_L) \to \sum_\theta \left(\frac{\sum_\gamma \phi_{\gamma,i} g_{\gamma,i}(\theta,j)}{\sum_{i' = 0,1} \sum_{\gamma}\phi_{\gamma,i'} g_{\gamma,i'}(\theta,j)}\right) \rho(\theta,j) \nu(\theta).
      \end{equation}
      \end{proposition}
    inherits: ["Model primitives (Section 3)"]
    depends_on: ["Mean field model (7)-(8)", "TSR design (13)-(16)", "Booking rates and GTE (17)-(18)", "Theorem 1"]
    readings: []
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
      \label{thm:supp_constrained}
      Consider a sequence of systems where $\lambda/\tau \to \infty$.  Then $\GTE/\tau \to 0$, and for all $a_L$ such that $0 < a_L < 1$, there also holds $\widehat{\GTE}^{\LR}(\infty | a_L)/\tau \to 0$.  However, for $0 < a_C < 1$, generically over parameter values we have
      $\lim\ \widehat{\GTE}^{\CR}(\infty|a_C)/\tau - \GTE/\tau \neq 0$.
      \end{theorem}
    inherits: ["Model primitives (Section 3)"]
    depends_on: ["TSR design (13)-(16)", "Booking rates and GTE (17)-(18)", "Naive estimators (19)-(21)", "Proposition 3"]
    readings: []
  - label: "Proposition 4"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      \label{prop:cr_lr_positive_bias}
      Suppose that the treatment is positive, i.e., $\tilde{\alpha}_\gamma(\theta)\tilde{v}_\gamma(\theta) > \alpha_\gamma(\theta)v_\gamma(\theta)$ for all $\gamma, \theta$.
      Then we have the following.
      \begin{enumerate}
          \item $\LR$ bias when demand constrained: Consider a sequence of systems where $\lambda/\tau \to 0$. For any $0 < a_L < 1$, we have
          $\lim\ \widehat{\GTE}^{\LR}(\infty|a_C)/\lambda - \GTE/\lambda > 0$.
          \item $\CR$ bias when supply constrained: Consider a sequence of systems where $\lambda/\tau \to \infty$. For any $0 < a_C < 1$,
          we have $\lim\ \widehat{\GTE}^{\CR}(\infty|a_C)/\tau - \GTE/\tau > 0$.
      \end{enumerate}
      \end{proposition}
    inherits: ["Model primitives (Section 3)"]
    depends_on: ["Positive intervention (Section 6.1.4)", "Naive estimators (19)-(21)", "Proposition 2", "Proposition 3"]
    readings:
      - choice: "Item 1 is printed with $\\widehat{\\mathsf{GTE}}^{\\mathsf{LR}}(\\infty|a_C)$."
        reading: "The estimator is $\\widehat{\\mathsf{GTE}}^{\\mathsf{LR}}(\\infty|a_L)$."
        evidence: "Item 1 quantifies over $a_L$, and eq. (20) defines the LR estimator by $a_L$."
  - label: "Corollary 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{corollary}
      \label{cor:naive_TSR}
      For each $\lambda/\tau$, consider the $\TSR$ design with $a_C$ and $a_L$ defined as in \eqref{eq:aC_aL_naive_TSR}.  Consider a sequence of systems where either $\lambda/\tau \to 0$, or $\lambda/\tau \to \infty$.  Then in either limit:
      \[ \widehat{\GTE}^{\TSRN}(\infty | a_C(\lambda/\tau), a_L(\lambda/\tau)) - \GTE\to 0. \]
      \end{corollary}
    inherits: ["Model primitives (Section 3)"]
    depends_on: ["TSR allocation rule (26)", "Naive estimators (19)-(21)", "Booking rates and GTE (17)-(18)", "Proposition 2", "Proposition 3"]
    readings:
      - choice: "$\\bar{a}_C$ and $\\bar{a}_L$ are only 'some fixed values'."
        reading: "The values are fixed along the sequence; the text does not give their range."
        evidence: "The paragraph before eq. (26): 'for some fixed values of $\\bar{a}_C$ and $\\bar{a}_L$'."
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
      \label{lem:logitbound_outsideoption}
      Fix nonnegative constants $A, B$, and  $\epsilon, \epsilon' > 0$.  Then:
      \[ \left| \frac{A}{\epsilon + A + B} - \frac{A}{\epsilon' + A + B}\right| \leq \frac{A}{\epsilon \epsilon'} \cdot | \epsilon - \epsilon'|. \]
      \end{lemma}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
      \label{lem:logitbound}
      Let $X$ and $Z$ be nonnegative random variables with means $\mu_X$ and $\mu_Z$ respectively.  Fix $\epsilon > 0$.  Then:
      \[ \left| \E\left[ \frac{ X}{\epsilon + X + Z} \right] - \frac{\mu_X}{\epsilon + \mu_X + \mu_Z} \right|  \leq \frac{(\epsilon + \mu_Z) \E[|X-\mu_X|] + \mu_X \E[|Z - \mu_Z|]}{\epsilon^2}. \]
      \end{lemma}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
      \label{lem:binomial_concentration}
      Fix $B > 0$ and $p \in [0,1]$.  For each $y$ such that $0 \leq y \leq B$ and $yN \in \mathbb{Z}$, let $X^{(N)}(y)$ be a binomial random variable with success probability $p$ and number of trials $Ny$.  Then:
      \[ \sup_{0 \leq y \leq B : Ny \in \mathbb{Z}} \E \left[ \left|  \frac{X^{(N)}(y)}{N} - py \right| \right] \to 0 \]
      as $N \to \infty$.
      \end{lemma}
    inherits: []
    depends_on: []
    readings: []
symbols:
  - name: "tau"
    meaning: "a positive scalar; tau(theta) = tau nu(theta) is the holding rate of type theta (overloaded notation)"
  - name: "lambda_gamma"
    meaning: "in (10) and Theorem 2, the limiting arrival rate of type gamma, lambda phi_gamma"
  - name: "phi_{gamma,i}"
    meaning: "(1 - a_C) phi_gamma for i = 0 and a_C phi_gamma for i = 1"
  - name: "rho(theta,j)"
    meaning: "(1 - a_L) rho(theta) for j = 0 and a_L rho(theta) for j = 1"
  - name: "Q_{ij}"
    meaning: "booking rate of listings in condition j by customers in condition i; first index is the customer side"
  - name: "generically"
    meaning: "all parameter values outside a set of Lebesgue measure zero (footnote to Theorem 3)"
```

## Findings

The market used below is the homogeneous one of `Witness.lean`: one customer type, one listing type,
`ρ = ν = ε = φ = 1`, control weight `w = αv = 1`, and treated weight `w̃ = 2`.

1. **The relative bias of LR tends to zero in the supply limit (moderate; by hand, and in the mirror
   test exactly to leading order; not in Lean).** The paragraph after Theorem 4 says that "in general
   the relative bias `(ĜTE_LR − GTE)/GTE` will not generally approach zero", because the GTE also
   tends to zero. Flow balance gives, exactly,
   `ĜTE_LR/τ = ∑_θ ν(θ) (s*(θ,0)/(1 − a_L) − s*(θ,1)/a_L)` and
   `GTE/τ = ∑_θ ν(θ) (s*_GC(θ) − s*_GT(θ))`. With `κ = λ/τ`, step 2 of the paper's proof of
   Proposition 3 gives `κ s*(θ,j) → ρ(θ,j) ν(θ)/G(θ,j)`, so `κ` times either quantity tends to the
   same number `Δ = ∑_θ ρ(θ) ν(θ)² (1/G(θ) − 1/G̃(θ))`, where `G` and `G̃` are the control and treated
   values of `∑_γ φ_γ w_γ(θ)/ε_γ`. Hence `ĜTE_LR/GTE → 1` whenever `Δ ≠ 0`. That holds for every
   positive intervention, and for almost all parameters, since `Δ` is a nonzero rational function of
   them; `Δ = 0` needs no effect at all or effects of mixed sign. In the homogeneous market with `a_L = 1/2` the relative
   bias is `(3/4)/κ²` to leading order. A reader of the remark would think that LR can be badly off
   relative to the GTE in a supply-constrained market; it is not. Theorem 4 itself is right, and its
   severity is set by this remark only.
2. **Corollary 1 is false without scaling (minor; counterexample by hand and in the mirror test, repair
   in Lean).** The corollary claims that `ĜTE_TSRN − GTE → 0` with no scaling, along any sequence with
   `λ/τ → 0` or `λ/τ → ∞`. Propositions 2 and 3 control only the rates divided by `λ` or `τ`. In the
   homogeneous market with `ā_C = ā_L = 1/2`:
   - *Demand side*, `λ = n`, `τ = n²`, so `κ = 1/n`. To first order in `κ`, `a_C = 1/2 + κ/2`,
     `a_L = 1 − κ/2`, `s*(1) = 1 − 13κ/12`, and `s*(0) = κ/2`. Then
     `Q₁₁/(λ a_C a_L) = 2/3 − κ/54`, `(Q₀₁ + Q₁₀ + Q₀₀)/(λ (1 − a_C a_L)) = 1/2 − 11κ/48`, and
     `GTE/λ = 1/6 − 5κ/216`. So `(ĜTE_TSRN − GTE)/λ = (101/432) κ + O(κ²)`, and the unscaled
     difference tends to `101/432`.
   - *Supply side*, `λ = n⁴`, `τ = n³`, so `κ = n`. Put `x = 1/κ`. At `a_C = 1`, a listing group of
     mass `ρ_j` and weight `g_j` has `s_j = ρ_j Dx/(g_j + Dx)` with
     `D = 1 + x + (1 − ∑_j ρ_j/g_j) x² + O(x³)`. The sum `∑_j ρ_j/g_j` is `3/4` under LR, `1` under
     global control, and `1/2` under global treatment, which gives `ĜTE_LR/τ − GTE/τ = (3/8) x³ + O(x⁴)`.
     The design (26) differs from `(1, 1/2)` by `O(e^{−κ})`, so the unscaled TSRN difference tends to
     `3/8`.

   The repair is `tsrn_unbiased_demand` (over `λ`) and `tsrn_unbiased_supply` (over `τ`), the scaling
   of Theorems 3 and 4. So the printed claim does hold when `λ` stays bounded on the demand side, or
   `τ` on the supply side; the paper holds `τ` constant in its discussion before Theorem 4. No Lean
   counterexample: it would need an expansion of the steady state beyond the leading order that
   Propositions 2 and 3 give, which is not short.
   Whether the same scaling is needed for the unnumbered claim that TSRI-k is unbiased in both
   limits was not checked.
3. **Slips in the text and the appendix proofs (nit; by hand; the first, third, fifth, sixth, and ninth
   are also in the mirror test).**
   - Proof of Proposition 1: the off-diagonal derivative should be
     `λ ∑_γ φ_γ α_γ(θ) α_γ(θ̂) v_γ(θ) v_γ(θ̂) s(θ)/D_γ²`; the paper prints
     `α_γ(θ)² s(θ) v_γ(θ) s(θ̂) v_γ(θ̂)` in the numerator. Continuity and boundedness are unaffected.
   - Proof of Proposition 1: it asks for a solution in `S` on times `(−c, ∞)`, but backward from
     `ŝ = ρ` the solution leaves `S`. That `S` is forward invariant is used and not argued; it
     follows from the sign of the right side of (8) at `s(θ) = 0` and `s(θ) = ρ(θ)`.
   - Proof of Proposition 2, step 1: "each term in the sum is bounded by one" is false. The terms are
     `φ α v/D`, bounded by `φ α v/ε`, which suffices.
   - Proof of Proposition 3, step 1: it assumes that the limit inferior of `s*` is positive, which is
     not the negation of `s* → 0`. Passing to a subsequence repairs it.
   - Proof of Lemma 2: the first display fails without absolute values (`X ∈ {0, 2}` with equal odds,
     `Z = 0`, `ε = 1`, at `X = 0`: `−1/2 ≤ −1`). With absolute values it holds, and so does the lemma.
   - Proof of Lemma 3: the bound of `E|X/(Ny) − p|` by `(1 − q) δp + qp` with
     `q = 2e^{−δ²pNy/3}` is false (`Ny = 1`, `p = 0.1`, `δ = 0.5`: `0.18` against `0.149`), because the
     deviation can be as large as `1 − p`. The lemma is true, since `X/N` has variance `p(1 − p)y/N`.
   - Proof of Theorem 2: `I_N ⊆ S` fails when `m^{(N)}(θ)/N > ρ(θ)`, and `μ^{(N)}` and `Σ^{(N)}`
     condition on the state after the jump, `Y_{T_{i+1}} = y`, instead of before it.
   - Section 6.3, the cannibalization term: the text divides `Q₁₀` by `(1 − a_C) a_L`; it should be
     `a_C (1 − a_L)`, as in the display (28).
   - Caption of the figure of estimator bias in the homogeneous market: `α = 0.5` with `v = 0.315` and
     `ṽ = 0.394` gives booking probabilities of 12.1% and 14.4% at `λ = τ`, not 20% and 23%. With
     `α = 1` they are 20.1% and 23.2%. Which value the plotted curves use was not checked.
4. **"Generically nonzero" bias (remark).** Theorems 3 and 4 say the LR (demand side) and CR (supply
   side) biases are nonzero for Lebesgue-almost all parameters. Lean proves instead a strictly
   positive limit under a positive intervention (Proposition 4), a different, checkable sufficient
   condition. The generic claims are true, by hand: both limits are rational functions of the
   parameters that are not identically zero, so their zero sets are null.
5. **Theorem 1 by a different route (remark; Lean).** Existence comes from Knaster–Tarski on the box
   `S`, and uniqueness from a max-ratio argument, instead of the paper's convex program. Global
   asymptotic stability and the optimization characterization (10)–(11) are not proved in Lean; the
   review re-derived both by hand.

## Assumption ledger

Hypotheses the paper does not state, or states elsewhere, and what Lean drops.

- **Dropped**: `∑ φ = 1` and `∑ ρ = 1`. The generic model `Prim` also allows zero `φ`, `w`, and `ρ`.
- **`thm_1_interior`**: `κ > 0`, `ρ_l > 0`, and `∑_c φ_c w_cl > 0`. All follow from the paper's
  positive primitives; they are explicit because the generic model allows zeros.
- **Nonempty customer types** (`prop_3_tsr`, all Theorem 4 aliases, `prop_4_lr_limit`,
  `prop_4_cr_limit`, `thm_3_lr`, `cor_1_supply`): entailed by `∑ φ = 1`. Regularity.
- **Nonempty listing types** (`thm_3_lr`, `thm_4_cr`, and all Proposition 4 aliases): entailed by
  `∑ ρ = 1`. Regularity.
- **Positive intervention** (`thm_3_lr`, `thm_4_cr`): not in Theorems 3 and 4, where the paper says
  "generically"; it is the hypothesis of Proposition 4. This is why both theorems are partial.
- **`G_l > 0` for every listing type** (`prop_3_kappa`, `prop_3_flow`; for the given type in
  `prop_3_steady`): follows from positive primitives.
- **Ranges of the fixed fractions in (26)**: `cor_1_demand` takes `ā_C ∈ (0, 1)` and `ā_L ∈ [0, 1]`;
  `cor_1_supply` takes `ā_C ∈ [0, 1]` and `ā_L ∈ (0, 1)`. The paper gives no range; the open ends keep
  the limiting denominators nonzero.
- **`λ_n > 0` and `τ_n > 0`** for all `n`, where the statement needs them: the paper's setting.

## What is formalized

A generic mean-field model `Prim` (customer types `C`, listing types `L`) with choice
probabilities (7) and the steady-state equation (9) in `κ = λ/τ` (`isSteady_div_iff`):
Theorem 1's existence, uniqueness, and interiority; Propositions 2 and 3, steps 1 to 3, along any
filter and with `φ`, `ρ` allowed to move (`FamilyLimit`). The TSR system (13)–(16) (`Market.tsr`),
eq. (18) (`Market.Q`), and the estimators (19)–(21); Propositions 2 and 3 for the TSR system;
Theorems 3 and 4 as in finding 4; Proposition 4; Corollary 1 with the design (26), scaled as in
finding 2.

## What is not formalized, and why

- **Proposition 1** (ODE well-posedness) and **global stability and the optimization problem in
  Theorem 1**: not attempted. The tools exist upstream (see below).
- **The generic claims of Theorems 3 and 4**: not attempted. The null-set theorem they need exists
  upstream.
- **Theorem 2** (Kurtz mean-field limit): upstream has only a partial ingredient.
- **Appendix Lemmas 1 to 3**: elementary, and used only for Theorem 2.
- **Finding 1 and the counterexamples of finding 2**: by hand and in the mirror test.
- The transient (`T < ∞`) estimators, the TSRI-k heuristics (28), and the simulations.

## Upstream search

Logs in `~/data/experiment-lib/logs/upstream-search/`: `2026-12-21-jllw-review-meanfield.txt`,
`2026-12-21-jllw-review-ode.txt`, `2026-12-21-jllw-review-lemmas.txt` (the reviewer's), and
`2026-12-21-jllw-fix-nullset.txt`.

- **Fixed points of monotone maps** (Theorem 1, existence): present and used. Mathlib `OrderHom.lfp`
  (`Mathlib/Order/FixedPoints.lean`).
- **Kurtz mean-field limit** (Theorem 2): partial. The nearest is
  `ProbabilityTheory.ae_tendstoUniformlyOn_unitPoissonCount_comp`
  (`PaperLib/Probability/PointProcess/PoissonFluidLimit.lean`), an almost-sure law of large numbers
  for time-changed Poisson counts. It is not a limit theorem for a density-dependent Markov chain and
  gives no `O(1/N)` rate. Terms: `Kurtz`, `mean.?field`, `fluid limit`, `density.?dependent`,
  `differential equation method`, `Darling`, `Wormald`, `jump Markov process(es)?`,
  `continuous.?time Markov chain` (meanfield log).
- **ODE existence and uniqueness** (Proposition 1): present. Picard–Lindelöf in
  `Mathlib/Analysis/ODE/PicardLindelof.lean`. Forward invariance of the box would still need a proof.
- **Global asymptotic stability** (Theorem 1): present. `ODE.tendsto_of_lasalle`
  (`PaperLib/Analysis/ODE/LyapunovComparison.lean`), LaSalle's principle with compact sublevel sets
  of the Lyapunov function, and a set version for uniform stability in
  `PaperLib/Analysis/ODE/SetLasalle.lean`. Their hypotheses were not checked against this model in
  detail.
- **Zero sets of nonzero analytic functions are null** (generic claims of Theorems 3 and 4): present.
  `RealAnalytic.measure_setOf_eq_zero_of_analyticOnNhd`
  (`PaperLib/Geometry/RealAnalytic/ZeroSetMeasure.lean`), on an
  open connected set such as the positive orthant (nullset log).
- **Binomial variance** (Lemma 3): present. `ProbabilityTheory.variance_natCast_binomial`
  (`PaperLib/Probability/Distributions/BinomialMoments.lean`).
- **Lemmas 1 and 2**: not searched; both are elementary inequalities.

## Statement grades

By the independent back-translation grader (step 9), who read the Lean before the paper. On
2026-12-21 the two sign lemmas of Proposition 4 were regraded from weaker to side result, and the two
limit aliases were added; they alias the same theorems as `thm_3_lr` and `thm_4_cr`, so their
back-translations are the same.

```yaml
- alias: thm_1_exists
  label: Theorem 1
  grade: weaker
  back_translation: |
    Setting A (generic mean-field system). Finite sets C (customer types) and L (listing types).
    Reals phi_c >= 0, eps_c > 0, w_cl >= 0, rho_l >= 0, nu_l > 0 (no normalisation of phi or rho).
    p_c(l|s) = w_cl s_l / (eps_c + sum_l' w_cl' s_l'). A vector s is a steady state at kappa if
    0 <= s_l <= rho_l and (rho_l - s_l) nu_l = kappa sum_c phi_c p_c(l|s) for every l.
    s*(kappa) is a chosen steady state (rho if none exists).
    Claim: for every valid system and every kappa >= 0 there exists a steady state at kappa.
- alias: thm_1_unique
  label: Theorem 1
  grade: weaker
  back_translation: |
    Setting A (generic mean-field system). Finite sets C (customer types) and L (listing types).
    Reals phi_c >= 0, eps_c > 0, w_cl >= 0, rho_l >= 0, nu_l > 0 (no normalisation of phi or rho).
    p_c(l|s) = w_cl s_l / (eps_c + sum_l' w_cl' s_l'). A vector s is a steady state at kappa if
    0 <= s_l <= rho_l and (rho_l - s_l) nu_l = kappa sum_c phi_c p_c(l|s) for every l.
    s*(kappa) is a chosen steady state (rho if none exists).
    Claim: for every valid system and every kappa >= 0, any two steady states at kappa are equal.
- alias: thm_1_interior
  label: Theorem 1
  grade: weaker
  back_translation: |
    Setting A (generic mean-field system). Finite sets C (customer types) and L (listing types).
    Reals phi_c >= 0, eps_c > 0, w_cl >= 0, rho_l >= 0, nu_l > 0 (no normalisation of phi or rho).
    p_c(l|s) = w_cl s_l / (eps_c + sum_l' w_cl' s_l'). A vector s is a steady state at kappa if
    0 <= s_l <= rho_l and (rho_l - s_l) nu_l = kappa sum_c phi_c p_c(l|s) for every l.
    s*(kappa) is a chosen steady state (rho if none exists).
    Claim: for a valid system, every kappa > 0, and each listing type l with rho_l > 0 and
    sum_c phi_c w_cl > 0, the steady state s*(kappa) satisfies 0 < s*_l(kappa) < rho_l.
- alias: prop_2_steady
  label: Proposition 2
  grade: side result
  back_translation: |
    Setting A (generic mean-field system). Finite sets C (customer types) and L (listing types).
    Reals phi_c >= 0, eps_c > 0, w_cl >= 0, rho_l >= 0, nu_l > 0 (no normalisation of phi or rho).
    p_c(l|s) = w_cl s_l / (eps_c + sum_l' w_cl' s_l'). A vector s is a steady state at kappa if
    0 <= s_l <= rho_l and (rho_l - s_l) nu_l = kappa sum_c phi_c p_c(l|s) for every l.
    s*(kappa) is a chosen steady state (rho if none exists).
    Family: a filter F on an arbitrary index set, systems P_n that are each valid (as in setting A)
    and a limit system Q; eps, w, nu are identical for every n and equal to Q's; phi_n -> phi,
    rho_n -> rho along F (phi, rho of Q). s*_n is the steady state of P_n at kappa_n.
    Claim: if kappa_n >= 0 for all n and kappa_n -> 0 along F, then s*_n -> rho (limit of rho_n), as vectors.
- alias: prop_2_flow
  label: Proposition 2
  grade: side result
  back_translation: |
    Setting A (generic mean-field system). Finite sets C (customer types) and L (listing types).
    Reals phi_c >= 0, eps_c > 0, w_cl >= 0, rho_l >= 0, nu_l > 0 (no normalisation of phi or rho).
    p_c(l|s) = w_cl s_l / (eps_c + sum_l' w_cl' s_l'). A vector s is a steady state at kappa if
    0 <= s_l <= rho_l and (rho_l - s_l) nu_l = kappa sum_c phi_c p_c(l|s) for every l.
    s*(kappa) is a chosen steady state (rho if none exists).
    Family: a filter F on an arbitrary index set, systems P_n that are each valid (as in setting A)
    and a limit system Q; eps, w, nu are identical for every n and equal to Q's; phi_n -> phi,
    rho_n -> rho along F (phi, rho of Q). s*_n is the steady state of P_n at kappa_n.
    Claim: if Q is also valid, kappa_n >= 0 and kappa_n -> 0, then for each c and l
    phi_n,c p_c(l | s*_n) -> phi_c p_c(l | rho), where p uses the common eps and w.
- alias: prop_2_tsr
  label: Proposition 2
  grade: matched
  back_translation: |
    Setting B (two-sided market). Finite customer types Gamma and listing types Theta.
    All of phi_g, eps_g, alpha, v, alpha~, v~, rho_th, nu_th are > 0 (no normalisations).
    w = alpha v, w~ = alpha~ v~. The system TSR(aC,aL) is setting A on (g,i), (th,j), i,j in {0,1}:
    mass of customer (g,i) is phi_g times (aC if i=1, 1-aC if i=0), rho of (th,j) is rho_th times
    (aL or 1-aL), eps and nu do not depend on the condition, and the weight is w~ if i=j=1 and w
    otherwise. s* is its steady state at kappa = lambda/tau, and
    Q_ij(lambda,tau,aC,aL) = lambda * sum_th sum_g phi_(g,i) p_(g,i)((th,j) | s*).
    W_g = sum_th w_g(th) rho_th, W~_g = sum_th w~_g(th) rho_th.
    Claim: for a valid market, fixed aC, aL in [0,1], sequences lambda_n > 0, tau_n > 0 (all n) along a
    filter F with lambda_n/tau_n -> 0, and each i, j:
    Q_ij(lambda_n,tau_n,aC,aL)/lambda_n -> sum_th sum_g phi_(g,i) p_(g,i)((th,j) | rho_TSR),
    the choice probabilities of TSR(aC,aL) evaluated at full availability rho_TSR.
- alias: prop_3_steady
  label: Proposition 3
  grade: side result
  back_translation: |
    Setting A (generic mean-field system). Finite sets C (customer types) and L (listing types).
    Reals phi_c >= 0, eps_c > 0, w_cl >= 0, rho_l >= 0, nu_l > 0 (no normalisation of phi or rho).
    p_c(l|s) = w_cl s_l / (eps_c + sum_l' w_cl' s_l'). A vector s is a steady state at kappa if
    0 <= s_l <= rho_l and (rho_l - s_l) nu_l = kappa sum_c phi_c p_c(l|s) for every l.
    s*(kappa) is a chosen steady state (rho if none exists).
    Family: a filter F on an arbitrary index set, systems P_n that are each valid (as in setting A)
    and a limit system Q; eps, w, nu are identical for every n and equal to Q's; phi_n -> phi,
    rho_n -> rho along F (phi, rho of Q). s*_n is the steady state of P_n at kappa_n.
    G_l = sum_c phi_c w_cl / eps_c, computed from the limit Q.
    Claim: if Q is valid, kappa_n -> +infinity, and l is a listing type with G_l > 0, then s*_n(l) -> 0.
- alias: prop_3_kappa
  label: Proposition 3
  grade: side result
  back_translation: |
    Setting A (generic mean-field system). Finite sets C (customer types) and L (listing types).
    Reals phi_c >= 0, eps_c > 0, w_cl >= 0, rho_l >= 0, nu_l > 0 (no normalisation of phi or rho).
    p_c(l|s) = w_cl s_l / (eps_c + sum_l' w_cl' s_l'). A vector s is a steady state at kappa if
    0 <= s_l <= rho_l and (rho_l - s_l) nu_l = kappa sum_c phi_c p_c(l|s) for every l.
    s*(kappa) is a chosen steady state (rho if none exists).
    Family: a filter F on an arbitrary index set, systems P_n that are each valid (as in setting A)
    and a limit system Q; eps, w, nu are identical for every n and equal to Q's; phi_n -> phi,
    rho_n -> rho along F (phi, rho of Q). s*_n is the steady state of P_n at kappa_n.
    G_l = sum_c phi_c w_cl / eps_c from Q.
    Claim: if Q is valid, kappa_n -> +infinity and G_l' > 0 for every listing type l', then for each l
    kappa_n s*_n(l) -> rho_l nu_l / G_l.
- alias: prop_3_flow
  label: Proposition 3
  grade: side result
  back_translation: |
    Setting A (generic mean-field system). Finite sets C (customer types) and L (listing types).
    Reals phi_c >= 0, eps_c > 0, w_cl >= 0, rho_l >= 0, nu_l > 0 (no normalisation of phi or rho).
    p_c(l|s) = w_cl s_l / (eps_c + sum_l' w_cl' s_l'). A vector s is a steady state at kappa if
    0 <= s_l <= rho_l and (rho_l - s_l) nu_l = kappa sum_c phi_c p_c(l|s) for every l.
    s*(kappa) is a chosen steady state (rho if none exists).
    Family: a filter F on an arbitrary index set, systems P_n that are each valid (as in setting A)
    and a limit system Q; eps, w, nu are identical for every n and equal to Q's; phi_n -> phi,
    rho_n -> rho along F (phi, rho of Q). s*_n is the steady state of P_n at kappa_n.
    G_l = sum_c phi_c w_cl / eps_c from Q.
    Claim: if Q is valid, kappa_n -> +infinity and G > 0 at every listing type, then for each c, l
    kappa_n phi_n,c p_c(l | s*_n) -> phi_c w_cl (rho_l nu_l / G_l) / eps_c.
- alias: prop_3_tsr
  label: Proposition 3
  grade: regularity
  back_translation: |
    Setting B (two-sided market). Finite customer types Gamma and listing types Theta.
    All of phi_g, eps_g, alpha, v, alpha~, v~, rho_th, nu_th are > 0 (no normalisations).
    w = alpha v, w~ = alpha~ v~. The system TSR(aC,aL) is setting A on (g,i), (th,j), i,j in {0,1}:
    mass of customer (g,i) is phi_g times (aC if i=1, 1-aC if i=0), rho of (th,j) is rho_th times
    (aL or 1-aL), eps and nu do not depend on the condition, and the weight is w~ if i=j=1 and w
    otherwise. s* is its steady state at kappa = lambda/tau, and
    Q_ij(lambda,tau,aC,aL) = lambda * sum_th sum_g phi_(g,i) p_(g,i)((th,j) | s*).
    Claim: for a valid market with Gamma nonempty, fixed aC, aL in [0,1], sequences lambda_n, tau_n with
    lambda_n/tau_n -> +infinity, and each i, j:
    Q_ij(lambda_n,tau_n,aC,aL)/tau_n -> sum_th sum_g phi_(g,i) w_(g,i)(th,j) / eps_g
      * rho_(th,j) nu_th / G_TSR(th,j),
    where G_TSR(th,j) = sum over (g,i') of phi_(g,i') w_(g,i')(th,j)/eps_g.
- alias: thm_3_cr
  label: Theorem 3
  grade: matched
  back_translation: |
    Setting B (two-sided market). Finite customer types Gamma and listing types Theta.
    All of phi_g, eps_g, alpha, v, alpha~, v~, rho_th, nu_th are > 0 (no normalisations).
    w = alpha v, w~ = alpha~ v~. The system TSR(aC,aL) is setting A on (g,i), (th,j), i,j in {0,1}:
    mass of customer (g,i) is phi_g times (aC if i=1, 1-aC if i=0), rho of (th,j) is rho_th times
    (aL or 1-aL), eps and nu do not depend on the condition, and the weight is w~ if i=j=1 and w
    otherwise. s* is its steady state at kappa = lambda/tau, and
    Q_ij(lambda,tau,aC,aL) = lambda * sum_th sum_g phi_(g,i) p_(g,i)((th,j) | s*).
    GTE = Q_11(lambda,tau,1,1) - Q_00(lambda,tau,0,0).
    CR = Q_11(aC,1)/aC - Q_01(aC,1)/(1-aC) (all listings treated, at the same lambda, tau).
    Claim: for a valid market, fixed aC in (0,1), lambda_n, tau_n > 0 with lambda_n/tau_n -> 0:
    CR_n/lambda_n - GTE_n/lambda_n -> 0.
- alias: thm_3_lr
  label: Theorem 3
  grade: weaker
  back_translation: |
    Setting B (two-sided market). Finite customer types Gamma and listing types Theta.
    All of phi_g, eps_g, alpha, v, alpha~, v~, rho_th, nu_th are > 0 (no normalisations).
    w = alpha v, w~ = alpha~ v~. The system TSR(aC,aL) is setting A on (g,i), (th,j), i,j in {0,1}:
    mass of customer (g,i) is phi_g times (aC if i=1, 1-aC if i=0), rho of (th,j) is rho_th times
    (aL or 1-aL), eps and nu do not depend on the condition, and the weight is w~ if i=j=1 and w
    otherwise. s* is its steady state at kappa = lambda/tau, and
    Q_ij(lambda,tau,aC,aL) = lambda * sum_th sum_g phi_(g,i) p_(g,i)((th,j) | s*).
    GTE = Q_11(lambda,tau,1,1) - Q_00(lambda,tau,0,0).
    LR = Q_11(1,aL)/aL - Q_10(1,aL)/(1-aL) (all customers treated). Positive intervention: w~ > w for all g, th.
    Claim: for a valid market with Gamma and Theta nonempty and a positive intervention, fixed aL in (0,1),
    lambda_n, tau_n > 0 with lambda_n/tau_n -> 0, there exists beta > 0 with
    LR_n/lambda_n - GTE_n/lambda_n -> beta.
- alias: thm_4_lr
  label: Theorem 4
  grade: weaker
  back_translation: |
    Setting B (two-sided market). Finite customer types Gamma and listing types Theta.
    All of phi_g, eps_g, alpha, v, alpha~, v~, rho_th, nu_th are > 0 (no normalisations).
    w = alpha v, w~ = alpha~ v~. The system TSR(aC,aL) is setting A on (g,i), (th,j), i,j in {0,1}:
    mass of customer (g,i) is phi_g times (aC if i=1, 1-aC if i=0), rho of (th,j) is rho_th times
    (aL or 1-aL), eps and nu do not depend on the condition, and the weight is w~ if i=j=1 and w
    otherwise. s* is its steady state at kappa = lambda/tau, and
    Q_ij(lambda,tau,aC,aL) = lambda * sum_th sum_g phi_(g,i) p_(g,i)((th,j) | s*).
    GTE = Q_11(lambda,tau,1,1) - Q_00(lambda,tau,0,0).
    LR = Q_11(1,aL)/aL - Q_10(1,aL)/(1-aL).
    Claim: for a valid market with Gamma nonempty, fixed aL in (0,1), lambda_n/tau_n -> +infinity:
    LR_n/tau_n - GTE_n/tau_n -> 0.
- alias: thm_4_gte
  label: Theorem 4
  grade: regularity
  back_translation: |
    Setting B (two-sided market). Finite customer types Gamma and listing types Theta.
    All of phi_g, eps_g, alpha, v, alpha~, v~, rho_th, nu_th are > 0 (no normalisations).
    w = alpha v, w~ = alpha~ v~. The system TSR(aC,aL) is setting A on (g,i), (th,j), i,j in {0,1}:
    mass of customer (g,i) is phi_g times (aC if i=1, 1-aC if i=0), rho of (th,j) is rho_th times
    (aL or 1-aL), eps and nu do not depend on the condition, and the weight is w~ if i=j=1 and w
    otherwise. s* is its steady state at kappa = lambda/tau, and
    Q_ij(lambda,tau,aC,aL) = lambda * sum_th sum_g phi_(g,i) p_(g,i)((th,j) | s*).
    GTE = Q_11(lambda,tau,1,1) - Q_00(lambda,tau,0,0).
    Claim: for a valid market with Gamma nonempty and lambda_n/tau_n -> +infinity: GTE_n/tau_n -> 0.
- alias: thm_4_lr_zero
  label: Theorem 4
  grade: regularity
  back_translation: |
    Setting B (two-sided market). Finite customer types Gamma and listing types Theta.
    All of phi_g, eps_g, alpha, v, alpha~, v~, rho_th, nu_th are > 0 (no normalisations).
    w = alpha v, w~ = alpha~ v~. The system TSR(aC,aL) is setting A on (g,i), (th,j), i,j in {0,1}:
    mass of customer (g,i) is phi_g times (aC if i=1, 1-aC if i=0), rho of (th,j) is rho_th times
    (aL or 1-aL), eps and nu do not depend on the condition, and the weight is w~ if i=j=1 and w
    otherwise. s* is its steady state at kappa = lambda/tau, and
    Q_ij(lambda,tau,aC,aL) = lambda * sum_th sum_g phi_(g,i) p_(g,i)((th,j) | s*).
    LR = Q_11(1,aL)/aL - Q_10(1,aL)/(1-aL).
    Claim: for a valid market with Gamma nonempty, fixed aL in (0,1), lambda_n/tau_n -> +infinity: LR_n/tau_n -> 0.
- alias: thm_4_cr
  label: Theorem 4
  grade: weaker
  back_translation: |
    Setting B (two-sided market). Finite customer types Gamma and listing types Theta.
    All of phi_g, eps_g, alpha, v, alpha~, v~, rho_th, nu_th are > 0 (no normalisations).
    w = alpha v, w~ = alpha~ v~. The system TSR(aC,aL) is setting A on (g,i), (th,j), i,j in {0,1}:
    mass of customer (g,i) is phi_g times (aC if i=1, 1-aC if i=0), rho of (th,j) is rho_th times
    (aL or 1-aL), eps and nu do not depend on the condition, and the weight is w~ if i=j=1 and w
    otherwise. s* is its steady state at kappa = lambda/tau, and
    Q_ij(lambda,tau,aC,aL) = lambda * sum_th sum_g phi_(g,i) p_(g,i)((th,j) | s*).
    GTE = Q_11(lambda,tau,1,1) - Q_00(lambda,tau,0,0).
    CR = Q_11(aC,1)/aC - Q_01(aC,1)/(1-aC). Positive intervention: w~ > w for all g, th.
    Claim: for a valid market with Gamma and Theta nonempty and a positive intervention, fixed aC in (0,1),
    lambda_n/tau_n -> +infinity, there exists beta > 0 with CR_n/tau_n - GTE_n/tau_n -> beta.
- alias: prop_4_lr_limit
  label: Proposition 4
  grade: regularity
  back_translation: |
    Setting B (two-sided market). Finite customer types Gamma and listing types Theta.
    All of phi_g, eps_g, alpha, v, alpha~, v~, rho_th, nu_th are > 0 (no normalisations).
    w = alpha v, w~ = alpha~ v~. The system TSR(aC,aL) is setting A on (g,i), (th,j), i,j in {0,1}:
    mass of customer (g,i) is phi_g times (aC if i=1, 1-aC if i=0), rho of (th,j) is rho_th times
    (aL or 1-aL), eps and nu do not depend on the condition, and the weight is w~ if i=j=1 and w
    otherwise. s* is its steady state at kappa = lambda/tau, and
    Q_ij(lambda,tau,aC,aL) = lambda * sum_th sum_g phi_(g,i) p_(g,i)((th,j) | s*).
    GTE = Q_11(lambda,tau,1,1) - Q_00(lambda,tau,0,0).
    LR = Q_11(1,aL)/aL - Q_10(1,aL)/(1-aL) (all customers treated). Positive intervention: w~ > w for all g, th.
    Claim: for a valid market with Gamma and Theta nonempty and a positive intervention, fixed aL in (0,1),
    lambda_n, tau_n > 0 with lambda_n/tau_n -> 0, there exists beta > 0 with
    LR_n/lambda_n - GTE_n/lambda_n -> beta.
- alias: prop_4_cr_limit
  label: Proposition 4
  grade: regularity
  back_translation: |
    Setting B (two-sided market). Finite customer types Gamma and listing types Theta.
    All of phi_g, eps_g, alpha, v, alpha~, v~, rho_th, nu_th are > 0 (no normalisations).
    w = alpha v, w~ = alpha~ v~. The system TSR(aC,aL) is setting A on (g,i), (th,j), i,j in {0,1}:
    mass of customer (g,i) is phi_g times (aC if i=1, 1-aC if i=0), rho of (th,j) is rho_th times
    (aL or 1-aL), eps and nu do not depend on the condition, and the weight is w~ if i=j=1 and w
    otherwise. s* is its steady state at kappa = lambda/tau, and
    Q_ij(lambda,tau,aC,aL) = lambda * sum_th sum_g phi_(g,i) p_(g,i)((th,j) | s*).
    GTE = Q_11(lambda,tau,1,1) - Q_00(lambda,tau,0,0).
    CR = Q_11(aC,1)/aC - Q_01(aC,1)/(1-aC). Positive intervention: w~ > w for all g, th.
    Claim: for a valid market with Gamma and Theta nonempty and a positive intervention, fixed aC in (0,1),
    lambda_n/tau_n -> +infinity, there exists beta > 0 with CR_n/tau_n - GTE_n/tau_n -> beta.
- alias: prop_4_lr
  label: Proposition 4
  grade: side result
  back_translation: |
    Setting B (two-sided market). Finite customer types Gamma and listing types Theta.
    All of phi_g, eps_g, alpha, v, alpha~, v~, rho_th, nu_th are > 0 (no normalisations).
    w = alpha v, w~ = alpha~ v~. The system TSR(aC,aL) is setting A on (g,i), (th,j), i,j in {0,1}:
    mass of customer (g,i) is phi_g times (aC if i=1, 1-aC if i=0), rho of (th,j) is rho_th times
    (aL or 1-aL), eps and nu do not depend on the condition, and the weight is w~ if i=j=1 and w
    otherwise. s* is its steady state at kappa = lambda/tau, and
    Q_ij(lambda,tau,aC,aL) = lambda * sum_th sum_g phi_(g,i) p_(g,i)((th,j) | s*).
    W_g = sum_th w_g(th) rho_th, W~_g = sum_th w~_g(th) rho_th.
    Claim: for a valid market with Gamma, Theta nonempty, w~ > w for all pairs, and aL in (0,1):
    sum_g phi_g [ (W~_g - W_g)/(eps_g + (1-aL) W_g + aL W~_g)
                  - ( W~_g/(eps_g + W~_g) - W_g/(eps_g + W_g) ) ] > 0.
    (In Lean the left side is lrBiasDemand(aL), written through the full-availability booking values
    qD; the display above is its unfolding.)
- alias: prop_4_cr
  label: Proposition 4
  grade: side result
  back_translation: |
    Setting B (two-sided market). Finite customer types Gamma and listing types Theta.
    All of phi_g, eps_g, alpha, v, alpha~, v~, rho_th, nu_th are > 0 (no normalisations).
    w = alpha v, w~ = alpha~ v~. The system TSR(aC,aL) is setting A on (g,i), (th,j), i,j in {0,1}:
    mass of customer (g,i) is phi_g times (aC if i=1, 1-aC if i=0), rho of (th,j) is rho_th times
    (aL or 1-aL), eps and nu do not depend on the condition, and the weight is w~ if i=j=1 and w
    otherwise. s* is its steady state at kappa = lambda/tau, and
    Q_ij(lambda,tau,aC,aL) = lambda * sum_th sum_g phi_(g,i) p_(g,i)((th,j) | s*).
    G(th) = sum_g phi_g w_g(th)/eps_g, G~(th) = sum_g phi_g w~_g(th)/eps_g.
    Claim: for a valid market with Gamma, Theta nonempty, w~ > w for all pairs, and aC in (0,1):
    crBiasSupply(aC) > 0, where crBiasSupply(aC) unfolds to
    sum_th rho_th nu_th (G~(th) - G(th)) / ((1-aC) G(th) + aC G~(th)).
- alias: cor_1_demand
  label: Corollary 1
  grade: repair
  back_translation: |
    Setting B (two-sided market). Finite customer types Gamma and listing types Theta.
    All of phi_g, eps_g, alpha, v, alpha~, v~, rho_th, nu_th are > 0 (no normalisations).
    w = alpha v, w~ = alpha~ v~. The system TSR(aC,aL) is setting A on (g,i), (th,j), i,j in {0,1}:
    mass of customer (g,i) is phi_g times (aC if i=1, 1-aC if i=0), rho of (th,j) is rho_th times
    (aL or 1-aL), eps and nu do not depend on the condition, and the weight is w~ if i=j=1 and w
    otherwise. s* is its steady state at kappa = lambda/tau, and
    Q_ij(lambda,tau,aC,aL) = lambda * sum_th sum_g phi_(g,i) p_(g,i)((th,j) | s*).
    GTE = Q_11(lambda,tau,1,1) - Q_00(lambda,tau,0,0).
    TSRN(aC,aL) = Q_11/(aC aL) - (Q_01 + Q_10 + Q_00)/(1 - aC aL), all Q at (aC,aL).
    Design: with kappa = lambda/tau, aC(kappa) = 1 - e^-kappa + a e^-kappa,
    aL(kappa) = b (1 - e^-kappa) + e^-kappa.
    Claim: for a valid market, a in (0,1), b in [0,1], lambda_n, tau_n > 0 with kappa_n = lambda_n/tau_n -> 0:
    TSRN(aC(kappa_n), aL(kappa_n))/lambda_n - GTE_n/lambda_n -> 0.
- alias: cor_1_supply
  label: Corollary 1
  grade: repair
  back_translation: |
    Setting B (two-sided market). Finite customer types Gamma and listing types Theta.
    All of phi_g, eps_g, alpha, v, alpha~, v~, rho_th, nu_th are > 0 (no normalisations).
    w = alpha v, w~ = alpha~ v~. The system TSR(aC,aL) is setting A on (g,i), (th,j), i,j in {0,1}:
    mass of customer (g,i) is phi_g times (aC if i=1, 1-aC if i=0), rho of (th,j) is rho_th times
    (aL or 1-aL), eps and nu do not depend on the condition, and the weight is w~ if i=j=1 and w
    otherwise. s* is its steady state at kappa = lambda/tau, and
    Q_ij(lambda,tau,aC,aL) = lambda * sum_th sum_g phi_(g,i) p_(g,i)((th,j) | s*).
    GTE = Q_11(lambda,tau,1,1) - Q_00(lambda,tau,0,0).
    TSRN(aC,aL) = Q_11/(aC aL) - (Q_01 + Q_10 + Q_00)/(1 - aC aL), all Q at (aC,aL).
    Design: with kappa = lambda/tau, aC(kappa) = 1 - e^-kappa + a e^-kappa,
    aL(kappa) = b (1 - e^-kappa) + e^-kappa.
    Claim: for a valid market with Gamma nonempty, a in [0,1], b in (0,1), lambda_n, tau_n > 0 with
    kappa_n -> +infinity: TSRN(aC(kappa_n), aL(kappa_n))/tau_n - GTE_n/tau_n -> 0.
```

## Proof sketches

By the re-derivation reviewer (step 9), from the Lean proofs.

```yaml
- label: "Theorem 1"
  sketch: |
    Write `κ = λ/τ` and `A_l(s) = ∑_c φ_c w_cl / D_c(s)`, so a steady state is a fixed point of
    `update κ s l = ρ_l ν_l / (ν_l + κ A_l(s))`. `A_l` is antitone in `s`, so `update` is monotone
    on the box `[0, ρ]` and maps it into itself; Knaster–Tarski (`OrderHom.lfp`) gives a fixed
    point. For uniqueness, take two steady states `s`, `t` with `t` not below `s`, and the listing
    type that maximizes `r = t_l / s_l > 1`; then `D_c(t) ≤ r D_c(s)`, so `A_l(s) ≤ r A_l(t)`,
    which contradicts the two flow balances at that type. Interiority follows from the balance
    equation: `s_l = 0` would force `ρ_l ν_l = 0`, and `A_l(s) > 0` with `κ > 0` forces `s_l < ρ_l`.
    The paper instead minimizes a potential that is strictly convex in `log s`; that
    characterization and global stability are not proved.
- label: "Proposition 2"
  sketch: |
    Each choice probability is at most 1, so the balance equation gives
    `0 ≤ ρ_l − s*_l ≤ κ ∑_c φ_c / ν_l`, and `s* → ρ` by squeezing as `κ → 0`
    (`tendsto_steady_demand`). The choice probabilities are continuous where the denominator is
    positive, so each flow `φ_c p_c(l | s*)` tends to its value at `ρ` (`tendsto_flow_demand`).
    The experiment is the same model on the doubled types (`Market.tsr`), so summing the flows
    gives `Q_ij/λ` (`tendsto_Q_div_lam`).
- label: "Proposition 3"
  sketch: |
    Since `A_l` is antitone and `s* ≤ ρ`, the balance equation gives
    `s*_l ≤ ρ_l ν_l / (κ A_l(ρ))`, so `s*_l → 0` as `κ → ∞` (`tendsto_steady_supply`). Then
    `A_l(s*) → G_l = ∑_c φ_c w_cl / ε_c`, and solving the balance for
    `κ s*_l = (ρ_l − s*_l) ν_l / A_l(s*)` gives the limit `ρ_l ν_l / G_l`
    (`tendsto_kappa_mul_steady`). Multiplying by `φ_c w_cl / D_c(s*)` gives the scaled flows, which
    are summed over the doubled types (`tendsto_Q_div_tau`). The paper's first step assumes a
    positive limit inferior, which is not the negation of `s* → 0`; the upper bound avoids this.
- label: "Theorem 3"
  sketch: |
    `qD_true` and `qD_false` give closed forms for the limits of Proposition 2, with denominators
    `ε_γ + W_γ` for control customers and `ε_γ + (1 − a_L) W_γ + a_L W̃_γ` for treated customers,
    where `W_γ` and `W̃_γ` are the control and treated weights summed against `ρ`. At `a_L = 1`
    the CR limit minus the limit of `GTE/λ` cancels algebraically. The paper claims a nonzero LR
    bias for almost all parameters; Lean proves a positive one under a positive intervention
    (`lrBiasDemand_pos`, `tendsto_lr_bias_demand`).
- label: "Theorem 4"
  sketch: |
    Proposition 3 and the closed forms `qS_true` and `qS_false` give the limits of the rates over
    `τ`. When all customers are in one condition, the supply weights cancel between numerator and
    denominator, so the limits of `GTE/τ` and of the LR estimate over `τ` are both
    zero (`qS_gte_eq_zero`, `qS_lr_eq_zero`). The CR limit equals
    `∑_θ ρ(θ) ν(θ) (G̃(θ) − G(θ)) / ((1 − a_C) G(θ) + a_C G̃(θ))`, which is positive under a
    positive intervention. The paper's almost-everywhere claim is not proved. Its remark after
    the theorem, that the relative bias of LR need not vanish, is false (finding 1, by hand).
- label: "Proposition 4"
  sketch: |
    For LR, the limiting bias is a sum over customer types of
    `φ_γ (W̃ − W) [1/(ε + (1 − a_L) W + a_L W̃) − ε/((ε + W̃)(ε + W))]`, and each term is positive
    because `W̃ > W` (`lr_gap_pos`). For CR, it is the sum over listing types given under
    Theorem 4, and `G̃ > G` makes every term positive. The limits themselves are
    `tendsto_lr_bias_demand` and `tendsto_cr_bias_supply`; `lr_biased_demand` and
    `cr_biased_supply` combine them with the signs. The paper states the result without a
    written proof.
- label: "Corollary 1"
  sketch: |
    As printed the claim can fail when `λ` and `τ` both diverge. With one customer type, one listing
    type, unit control weight, treated weight 2, and `ā_C = ā_L = 1/2`, expanding the steady state
    in `λ/τ` shows that the unscaled difference tends to `101/432` along `λ = n`, `τ = n²`, and to
    `3/8` along `λ = n⁴`, `τ = n³` (by hand and in the mirror test, not in Lean). The failing
    step is passing from Propositions 2 and 3, which control rates divided by `λ` or `τ`, to the
    unscaled rates. Lean proves the repair: the difference over `λ` (or `τ`) tends to zero, because
    the design (26) tends to `(ā_C, 1)` or `(1, ā_L)`, the scaled rates converge along moving
    designs (`tendsto_qbar_demand`, `tendsto_qbar_supply`), and the limiting closed forms cancel.
```

## Verification

- **Lean**: every tagged statement; `scripts/axcheck.sh JohariLiLiskovichWeintraub` passes.
- **Mirror test** (`tests/test_exact_johari_li_liskovich_weintraub.py`): exact power series for the
  coefficients `101/432` and `3/8`, for the shared leading term of `ĜTE_LR/τ` and `GTE/τ` in a
  homogeneous and a two-by-two market, and for the witness values `7/30` and `2/3`; 60-digit numerics
  for the limits with the design (26) up to `n = 10⁴`.
- **By hand only**: the null exceptional sets in findings 1 and 4, global stability, and the slips of
  finding 3 not named there as tested.
- **Not checked**: the journal version, the variance section, the cluster and transient appendices,
  and the simulations and figures beyond the caption in finding 3.
