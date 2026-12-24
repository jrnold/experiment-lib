# Proof check: Deng, Yuan, Kanai & Salama-Manteau, "Zero to Hero: Exploiting Null Effects to Achieve Variance Reduction in Experiments with One-sided Triggering" (arXiv:2112.13299)

Lean: `ExperimentLib/Papers/DengYuanTriggering/` (namespace `ExperimentLib.DengYuanTriggering`):
`SelfNormalized.lean`, `General.lean`, `Balancing.lean`, `Trigger.lean`, `Optimality.lean`,
`Witness.lean`, and `Paper.lean`. Built by the `ExperimentLib.Papers.DengYuanTriggering.+` glob in
`lakefile.toml`. `General.lean` and `Balancing.lean` rest on Mathlib alone for the probability;
`Trigger.lean` imports `ExperimentLib/Statistics/DesignBased/{Variance,Conditional}.lean` and
`ExperimentLib/Statistics/Regression/ControlVariateSampling.lean`. Python mirror:
`tests/test_exact_deng_yuan_triggering.py` (exact `Fraction` arithmetic, and one seeded simulation).

Source: arXiv v3 (latest on 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/2112.13299/src/arxiv.tex`, licence CC BY 4.0 (so
`formalPapers := .eligible`). Published at WSDM 2023 (DOI 10.1145/3539597.3570413). Zotero
`J9F7RXEB`. Numbered displays are equations (1)–(5), Assumption 1 and Theorem 1. The proof of
Theorem 1 is in an online appendix on OSF, not in the arXiv source. I did not read that appendix;
the proof here is my own.

Read from: LaTeX source (this backfill read `src/arxiv.tex`, v3, on 2026-12-23 and transcribed the outline from it by line range; the line numbers in the outline are lines of that file). The original check's Source line above names the same LaTeX source and says the online appendix was not read.

## Summary

The paper is a method paper with one theorem. Theorem 1 and the estimator hold, but one claim about
which weights reduce the variance most (§3.1) is false. Theorem 1 says the expectation of the
augmentation (3) is asymptotically zero under weak principal ignorability. Lean proves it on any
probability space, for integrable outcomes, together with the almost sure version, and extends it to
the propensity-score weights of §2.1.1. The findings are:

1. **Theorem 1 also needs the exclusion restriction (remark).** The section assumes it; the theorem
   statement does not repeat it. Without it the limit of (3) is the average effect on the
   trigger-complement. Lean.
2. **"Asymptotically" cannot be dropped for eq. (3) as printed (remark).** Its mean is nonzero at
   small samples on one population (exact enumeration). An unnormalized form is exactly mean zero
   (Lean).
3. **The prediction and propensity-score weights are proportional (remark).** The odds
   `e(X)/(1 − e(X))` are `π/(1 − π)` times the prediction weight, and (3) is scale invariant. Lean.
4. **Eq. (5) reads `0/0` in the point-mass case of §3 (nit).** The conclusion is right. Lean.
5. **The §3.1 optimality claim is false (moderate).** Balancing one more covariate can increase the
   variance reduction (Lean, for eq. (3) as printed), and estimated weights can beat the true ones
   (first-order calculation and simulation; the paper's Table 2 shows the same). A weaker statement
   about nested true scores holds to first order (hand derivation).
6. **Study 1 prints the wrong weights (minor).** It says `P(S = 1 | X)`; §2.1.1 uses
   `1 − P(S = 1 | X)`. Exact computation of the bias that the printed weights give.

## Paper outline

```yaml
estimand: "the overall ITT effect $\\EE[Y_i(1) - Y_i(0)]$"
settings:
  experiment:
    random: "the subjects, drawn from a population, and their treatment assignment Z_i (the paper does not say which of the two its expectations average over; the reading is both)"
    fixed: "nothing beyond the population law of (S_i, X_i, Y_i(0), Y_i(1)) and, where stated, theta"
    law: "randomized binary assignment independent of (S, X, Y(0), Y(1)), with D(0) = 0; T0 and C treated as random samples from one population (line 289)"
    results: ['Section 1.1, setup', 'Section 2.1, exclusion restriction', 'Section 1, trigger-dilute identity', 'Section 1, variance heuristic', 'Equation (1)', 'Section 2, variance display', 'Equation (2)', 'Equation (3)', 'Assumption 1', 'Theorem 1', 'Section 2.1.1, balancing weights', 'Equation (4)', 'Equation (5)', 'Section 3, bias of the estimator', 'Section 3, point mass at zero', 'Section 3.1, largest variance reduction']
  generic:
    random: "a random outcome Y and covariates X"
    fixed: "their joint law"
    law: "any joint law with E(Y^2) finite"
    results: ['Section 3.1, law of total variance']
results:
  - label: 'Section 1.1, setup'
    kind: definition
    source: 'own'
    statement: |
      We consider a randomized experiment with binary treatment assignment $Z_i \in \{0,1\}$.
      A binary label $D_{i}\left(Z_i=z\right) \in \{0, 1\}$ indicates whether a subject triggered exposure to the active treatment when assigned to study group $z$.
      For example, $D_{i}(0) = 1$ indicates that subject $i$ was assigned to the control group and triggered exposure to the active treatment.
      $\{Y_i(0), \ Y_i(1)\}$ is the pair of counterfactual outcomes under assignment to control and treatment, respectively~\cite{Imbens:2015}.
      Similarly, $S_i = \{D_i(0), \; D_i(1)\}$ is the counterfactual pair of triggered exposure conditions under assignment to control and treatment~\cite{angrist1994,frangakis2002}.
      We call $S$ the ``triggering counterfactual status'', or ``triggering status'', for short.

      We focus on the typical case for online experiments where $D_i(0) = 0$ by design; that is, subjects assigned to control have no access to the active treatment and can only be exposed to the control condition.
      This allows us to simplify notation: We use $S_i = 1$ interchangeably with $S_i=(D_i(0)=0, \; D_i(1)=1)$ to denote subjects who would trigger exposure to the active treatment if and only if assigned to the treatment group ($T1$ and $C1$).
      We use $S_i = 0$ interchangeably with $S_i=(D_i(0)=0,\; D_i(1)=0)$ to denote subjects who would not trigger exposure to the active treatment, regardless of their treatment assignment ($T0$ and $C0$).
      Mapping to Figure~\ref{fig:trigger_illustrate}, $S_i=1$ corresponds to the Triggered group while $S_i=0$ corresponds to the Trigger-Complement group.
      $Y_i$ and $D_i$ refer to subject $i$'s observed outcome and observed exposure condition, respectively.
      We use subscripts $T$ and $C$ to denote treatment and control groups, so $\Delta(Y) := \overline{Y}_T - \overline{Y}_C$ denotes the ``delta'' of the average observed outcome $Y$ between the two study groups.
      The causal impact we wish to estimate is the overall ITT effect $\EE[Y_i(1) - Y_i(0)]$, also known as the overall average treatment effect.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Section 2.1, exclusion restriction'
    kind: assumption
    source: 'own'
    statement: |
      The key assumption is that there is no treatment effect for $T0$ and $C0$ subjects; these are trigger-complement subjects who would not be exposed to the intervention regardless of their study group assignment.

      We exploit a key assertion that there is no treatment effect for the trigger-complement group, e.g., the intervention has no effect on the $T0$ and $C0$ subjects who would never opt-in regardless of whether we give them the choice to opt-in.
    inherits: ['Section 1.1, setup']
    depends_on: []
    readings:
      - choice: 'strength of ''no treatment effect'' on the trigger-complement'
        reading: 'Y_i(1) = Y_i(0) for every subject with S_i = 0'
        evidence: 'Line 300 calls Y from T1 the source of a treatment effect only, and line 332 says T0 and C observations are free of a treatment effect. A mean-zero average effect on S = 0 would also serve the population form of Theorem 1; the unit-level form is what the wording ''no effect'' says.'
  - label: 'Section 1, trigger-dilute identity'
    kind: result
    source: 'own'
    statement: |
      A more precise estimator can be obtained via trigger-dilute analysis: estimate an average treatment effect for the triggered subjects ($T1$ vs. $C1$) and then multiply this triggered average treatment effect by the triggering rate (also called coverage).

      The standard IV estimator for LATE is $\Delta(Y)$ divided by the estimated proportion of Compliers (i.e., the triggering rate).
      Multiplying this IV estimator by the triggering rate therefore recovers $\Delta(Y)$.
    inherits: ['Section 1.1, setup', 'Section 2.1, exclusion restriction']
    depends_on: []
    readings:
      - choice: 'which population quantity the product of triggered effect and triggering rate equals'
        reading: 'E[Y_i(1) - Y_i(0)] = P(S_i = 1) E[Y_i(1) - Y_i(0) | S_i = 1]'
        evidence: 'Line 129 calls the product an estimator of the overall intent-to-treat effect, which line 192 defines as E[Y_i(1) - Y_i(0)].'
  - label: 'Section 1, variance heuristic'
    kind: result
    source: 'own'
    statement: |
      As a rough heuristic, trigger-dilute analysis can reduce sampling variance by a factor of the inverse of the triggering rate, e.g., approximately $20x$ variance reduction with a triggering rate of $5\%$.
    inherits: ['Section 1.1, setup', 'Section 2.1, exclusion restriction']
    depends_on: []
    readings:
      - choice: 'force of ''rough heuristic'''
        reading: 'not a theorem; the conditions under which the factor is exact are not stated'
        evidence: 'The sentence opens ''As a rough heuristic'' and no proof or condition follows.'
  - label: 'Equation (1)'
    kind: result
    source: 'own'
    statement: |
      At its core, CUPED is an efficiency augmentation method applied on top of any existing unbiased estimator.
      If $\that$ is an unbiased estimator for $\tau$, the basic CUPED estimator is defined as
      \begin{equation}
          \that_{cuped.basic}~:=~\that - \that_0 \ ,  \label{eq:cuped}
      \end{equation}
      where $\that_0$ is an augmentation such that $\EE (\that_0)=0$. The mean-zero requirement ensures that the CUPED estimator has the same expectation as the original estimator $\that$, and therefore is also unbiased for $\tau$.
    inherits: []
    depends_on: []
    readings:
      - choice: 'what tau-hat is'
        reading: 'any estimator unbiased for the target tau, on the same sample as tau-hat_0'
        evidence: 'Line 246 says ''If tau-hat is an unbiased estimator for tau''.'
  - label: 'Section 2, variance display'
    kind: result
    source: 'own'
    statement: |
      Variance reduction is achieved when there is sufficient correlation between $\that$ and $\that_0$, since
      $$
      \var (\that - \that_0) = \var (\that) + \var (\that_0) - 2\cov (\that, \that_0) < \var (\that)
      $$
      whenever $\var (\that_0) < 2\cov (\that, \that_0)$.
    inherits: []
    depends_on: ['Equation (1)']
    readings: []
  - label: 'Equation (2)'
    kind: result
    source: 'cited: deng2013cuped (the paper attributes the optimal theta to it)'
    statement: |
      Moreover, for any fixed $\theta$, $\theta \cdot \that_{0}$ is also a mean-zero augmentation, so we can solve for a $\theta$ that minimizes the variance of the new augmentation
      \begin{equation}
          \that_{cuped}: = \that - \theta\cdot \that_{0}\ .  \label{eq:cuped2}
      \end{equation}
      \citet{deng2013cuped} showed that this optimization has a solution similar to an ordinary least squares regression, where $\theta = \cov(\that, \that_{0})/\var(\that_{0})$ is the multiplier that minimizes the variance of $\that_{cuped}$, providing a variance reduction rate equal to $\cor(\that,\that_{0})^2$.
    inherits: []
    depends_on: ['Equation (1)']
    readings:
      - choice: 'whether theta is fixed or estimated'
        reading: 'theta is a non-random constant, the population ratio Cov/Var with Var(tau-hat_0) > 0'
        evidence: 'Line 256 says ''for any fixed theta'' and line 260 writes theta with population Cov and Var.'
      - choice: 'meaning of ''variance reduction rate'''
        reading: '1 - Var(tau-hat_cuped)/Var(tau-hat) = Corr(tau-hat, tau-hat_0)^2'
        evidence: 'It is the standard meaning, and Table 1 reports variance reduction as a percentage of the baseline variance.'
  - label: 'Equation (3)'
    kind: result
    source: 'own'
    statement: |
      \begin{equation}\label{eq:h_sn}
      \that_{0} :=    \frac{\sum_{i \in T}((1-D_i) Y_i)}{\sum_{i \in T} (1- D_i)} - \frac{\sum_{i \in C}(w_i Y_i)}{\sum_{i \in C} w_i} \ .
      \end{equation}

      $\that_{0}$ is the difference of two weighted averages, where for treated subjects we use a hard weight of observed $D_i$, and for control subjects we use a soft weight $w_i$.\footnote{Compliance weighted IV estimators use soft weights $w_i$ for both treatment and control units. This won't provide a mean-zero augmentation in our framework because $Y$ from $T1$ will carry a treatment effect to bias our augmentation.}
    inherits: ['Section 1.1, setup', 'Section 2.1, exclusion restriction']
    depends_on: []
    readings:
      - choice: 'finite-sample definedness of the two ratios'
        reading: '(3) is read on samples with at least one treated subject with D_i = 0 and a nonzero sum of control weights'
        evidence: 'The display divides by both sums and states no convention for zero.'
      - choice: 'what the footnote claims'
        reading: 'a common soft weight w in both arms leaves E[w 1{S = 1}(Y(1) - Y(0))], which is not zero in general'
        evidence: 'The footnote says Y from T1 carries a treatment effect that biases the augmentation.'
  - label: 'Assumption 1'
    kind: assumption
    source: 'own'
    statement: |
      \begin{ass}[Weak Principal Ignorability]\label{ass:ignorability}
      There exists a set of pre-experiment covariates $\bX$ such that
      $$
      \EE (Y_i(0)|S_i=1, \bX_i) = \EE (Y_i(0)|S_i=0, \bX_i) = \EE (Y_i(0)|\bX_i) \ .
      $$
      This is implied by a slightly stronger assumption that $Y_i(0)$ and the triggering counterfactual $S_i$ are conditionally independent given $\bX_i$.
      \end{ass}
    inherits: ['Section 1.1, setup']
    depends_on: []
    readings:
      - choice: 'positivity of the conditioning cells'
        reading: 'each conditional expectation is asked only where its conditioning event has positive probability'
        evidence: 'The display states no overlap condition, and the conditional means are undefined otherwise.'
  - label: 'Theorem 1'
    kind: result
    source: 'own'
    statement: |
      The \textbf{prediction} approach uses a set of pre-experiment covariates $\bX$ to predict the triggering probability, or \emph{principal score}, of each subject $i$, and defines $w_i = 1 - \PP(S_i=1|\bX_i)$.

      \begin{thm}\label{thm:zero-mean-one-side-aug}
      Under weak principal ignorability Assumption~\eqref{ass:ignorability}, the expectation of~\eqref{eq:h_sn} asymptotically equals $0$.
      \end{thm}
    inherits: ['Section 1.1, setup', 'Section 2.1, exclusion restriction']
    depends_on: ['Assumption 1', 'Equation (3)']
    readings:
      - choice: 'which weights (3) uses'
        reading: 'w_i = 1 - P(S_i = 1 | X_i), the true principal score of the covariates X of Assumption 1'
        evidence: 'Line 307 defines the prediction weights immediately before the theorem; the theorem itself names no weights, and (3) is not mean zero for arbitrary ones.'
      - choice: 'meaning of ''the expectation asymptotically equals 0'''
        reading: 'E(tau-hat_0) tends to 0 as both arm sizes grow, with a ratio whose denominator is 0 read as 0; the almost sure limit of (3) is also 0'
        evidence: 'These are the words of the theorem. (3) is undefined with positive probability at finite n, so the expectation needs a convention, which does not affect the limit because that probability vanishes. The proof is in an online appendix that neither check read.'
      - choice: 'nondegeneracy'
        reading: 'P(S_i = 0) > 0 and both arm sizes grow without bound'
        evidence: 'Otherwise the first ratio in (3) is undefined or does not converge.'
      - choice: 'whether the exclusion restriction is assumed'
        reading: 'it is assumed, although the theorem lists only Assumption 1'
        evidence: 'Section 2.1 asserts it at line 287; without it the limit is the average effect on the trigger-complement.'
  - label: 'Section 2.1.1, balancing weights'
    kind: result
    source: 'cited: rosenbaum1983central and Imbens:2015 (assumptions and proof of the mean-zero claim)'
    statement: |
      The \textbf{balancing} approach, in contrast, aims to find weights that directly balance $T0$ and $C$.
      One option is to use the balancing property of the \emph{propensity score} $e(\bX):=\PP(T0|\bX, T0 \cup C)$, and define $w_i = e(\bX_i)/\left(1 - e(\bX_i)\right)$.
      (We refer readers to the rich propensity score literature~\cite{rosenbaum1983central, Imbens:2015} for assumptions and proof of the mean-zero claim under this balancing score.)
    inherits: ['Section 1.1, setup', 'Section 2.1, exclusion restriction', 'Assumption 1']
    depends_on: ['Equation (3)', 'Theorem 1']
    readings:
      - choice: 'the probability space of e(X)'
        reading: 'e(x) = P(Z = 1, S = 0 | X = x, {Z = 1, S = 0} or {Z = 0}), with Z independent of (S, X, Y(0), Y(1))'
        evidence: 'T0 and C are the treated non-triggering and the control subjects (lines 126 and 325), and assignment is randomized.'
      - choice: 'overlap'
        reading: '0 < e(x) < 1'
        evidence: 'The odds e/(1 - e) are undefined at e = 1.'
  - label: 'Equation (4)'
    kind: result
    source: 'own'
    statement: |
      \item Define $\that_{0}$ as in Eq~\eqref{eq:h_sn} and
          define $\theta = \frac{\cov(\dd{Y},~\that_{0})}{ \var (\that_{0})}$. \
          \item The CUPED One-Sided Trigger estimator is
          \begin{equation}\label{eq:mutrig}
              \widehat{\tau}_{trg1}~:=~\Delta(Y) ~ - ~\theta \cdot \that_{0} \ ,
          \end{equation}

      In Section~\ref{sec:cuped-oneside}, we discussed how $\widehat{\tau}_{trg1}$ is asymptotically unbiased for ITT under weak principal ignorability.

      However, we can still make practical progress by way of the testable assertion that $\tghat$ is unbiased for ITT as long as the augmentation $\that_0$ equals zero in expectation.
    inherits: ['Section 1.1, setup', 'Section 2.1, exclusion restriction']
    depends_on: ['Equation (2)', 'Equation (3)', 'Theorem 1']
    readings:
      - choice: 'sense of ''unbiased'''
        reading: 'asymptotically unbiased for ITT when (3) and an estimated theta are used; exactly unbiased only if theta is fixed and E(tau-hat_0) = 0'
        evidence: 'Line 362 says ''asymptotically unbiased''; line 364 states the condition E(tau-hat_0) = 0.'
  - label: 'Equation (5)'
    kind: result
    source: 'own'
    statement: |
      and has variance
          \begin{equation}\label{eq:mutrig-var}
              \var(\widehat{\tau}_{trg1})~=~\var(\Delta(Y))~-~ \cov(\Delta(Y),~\that_{0})^2~/~\var(\that_{0}).
          \end{equation}
    inherits: []
    depends_on: ['Equation (4)']
    readings:
      - choice: 'which theta and which variances'
        reading: 'theta = Cov(Delta(Y), tau-hat_0)/Var(tau-hat_0) as a constant, with Var(tau-hat_0) > 0; bootstrap estimation of theta is not part of the identity'
        evidence: 'Line 344 defines theta with population Cov and Var; lines 356 and 357 describe how they are estimated.'
  - label: 'Section 3, bias of the estimator'
    kind: result
    source: 'own'
    statement: |
      However, we can still make practical progress by way of the testable assertion that $\tghat$ is unbiased for ITT as long as the augmentation $\that_0$ equals zero in expectation.

      On one end, we only use pre-experiment covariates, with the possibility of missing some confounders of triggering status and outcome.
      Then $\EE \left[\that_0\right] \neq 0$ and the CUPED estimator is biased, though we will see efficiency gains.
      On the other end, we balance on the in-experiment outcome $Y$ and the augmentation $\that_0$ becomes trivially mean-zero.
      Then, the CUPED estimator is unbiased, but provides no efficiency gains.
    inherits: []
    depends_on: ['Equation (4)']
    readings:
      - choice: 'converse claim that a nonzero mean biases the estimator'
        reading: 'E(tau-hat_trg1) = ITT - theta E(tau-hat_0) for fixed theta, so it is biased when theta and E(tau-hat_0) are both nonzero'
        evidence: 'Line 430 states the bias without the condition theta != 0, under which there would also be no efficiency gain.'
      - choice: 'measure of the tradeoff'
        reading: 'bias and variance separately; no mean squared error formula is stated'
        evidence: 'Lines 428 to 433 speak of bias and variance only.'
  - label: 'Section 3, point mass at zero'
    kind: result
    source: 'own'
    statement: |
      In one extreme case, by treating the outcome of interest $Y$ itself as an in-experiment covariate, we can force~\eqref{eq:h_sn} to be exactly 0 and trivially satisfy the mean-zero requirement.
      However, this would also forgo any precision gains.
      Following Eq~\eqref{eq:mutrig-var}, if $\that_{0}$ is a point mass at zero, then $\var(\tghat) = \var\left(\dd{Y}\right) - 0 = \var\left(\dd{Y}\right)$.
    inherits: []
    depends_on: ['Equation (5)']
    readings:
      - choice: 'theta when Var(tau-hat_0) = 0'
        reading: 'the conclusion holds for any finite theta'
        evidence: 'Eq. (5) reads 0/0 there, while tau-hat_trg1 = Delta(Y) for every theta.'
  - label: 'Section 3.1, law of total variance'
    kind: result
    source: 'cited: none given (textbook identity)'
    statement: |
      Consider the law of total variance:
      $\var(Y) = \var \left \{ \EE(Y|\bX) \right \} + \EE \left \{ \var(Y|\bX) \right \}\ ,
      $
      in which we decompose the variance of $Y$ into the variance explained by $\bX$
      and the remaining variance not explained by $\bX$.
    inherits: []
    depends_on: []
    readings:
      - choice: 'moment condition'
        reading: 'E(Y^2) finite'
        evidence: 'Needed for Var(Y) to be finite; the paper states none.'
  - label: 'Section 3.1, largest variance reduction'
    kind: result
    source: 'cited: rosenbaum1983central (coarsest balancing score); the variance claim itself has no proof'
    statement: |
      Specifically, under a weak ignorability assumption, if we know ground truth triggering probabilities, or equivalently, the propensity score of a data point from $T0 \cup C$ belonging to $T0$, then using these probabilities to construct weights for $\that_0$~\eqref{eq:h_sn} will lead to the largest variance reduction while keeping $\widehat{\tau}_{trg1}$ unbiased.
      Any additional covariate balancing would lessen the amount of variance reduced.
      This follows from the propensity score $e(\bX):=\PP(T0|\bX, T0 \cup C)$ being the coarsest balancing score~\citep{rosenbaum1983central}.
    inherits: ['Section 1.1, setup', 'Section 2.1, exclusion restriction', 'Assumption 1']
    depends_on: ['Equation (3)', 'Equation (5)', 'Section 2.1.1, balancing weights']
    readings:
      - choice: 'the class over which the reduction is largest, and the sense of ''weak ignorability'''
        reading: 'the competitors are weights for (3) that keep tau-hat_trg1 unbiased, including the true scores of richer covariate sets that also satisfy Assumption 1, and estimated scores; the claim is false for both (finding 5)'
        evidence: 'Line 408 speaks of ''any additional covariate balancing'', and line 407 of the largest reduction ''while keeping tau-hat_trg1 unbiased''. ''Weak ignorability'' is Assumption 1. The cited coarseness of the propensity score is not by itself a variance statement.'
symbols:
  - name: "S_i"
    meaning: "triggering counterfactual status; S_i = 1 if the subject would trigger when assigned to treatment (line 187)"
  - name: "D_i"
    meaning: "observed exposure; equals S_i in treatment and 0 in control"
  - name: "Delta(Y)"
    meaning: "difference of the average observed outcome between treatment and control, the macro \\dd{Y}"
  - name: "tau-hat_0"
    meaning: "a generic mean-zero augmentation in (1) and (2); from (3) on, the self-normalized one-sided augmentation"
  - name: "w_i"
    meaning: "control-arm weight, a weight for membership in C0: 1 - P(S=1|X) in Section 2.1.1 (line 541 of Study 1 calls P(S=1|X) itself the weight, a slip)"
  - name: "e(X)"
    meaning: "P(T0 | X, T0 or C), the probability of being a treated non-trigger within T0 and C (line 325)"
```

## Setting as formalized

- The population is a probability measure `μ` on a measurable space of users. A user carries the
  triggering status `S` (`true` means the user triggers if assigned to treatment; `D(0) = 0` by
  design), potential outcomes `Y₁` and `Y₀`, and covariates `X` in any measurable space. `comp S` is
  `1{S = 0}` and `trig S` is `1{S = 1}`.
- The exclusion restriction `ExclAE` is `Y₁ = Y₀` for almost every user with `S = 0`.
- Assumption 1 is `WeakPrincipalIgnorability`: `E(Y₀ | S, X) = E(Y₀ | X)` almost surely, with
  Mathlib's conditional expectation. This is the paper's display, both halves.
- `predWeight = E(1{S = 0} | X)` is the paper's `w = 1 − P(S = 1 | X)` (`predWeight_eq`).
- The treatment and control arms are sequences of independent draws from `μ` (`IsIIDSample`), and
  `augSN` is eq. (3) with `n.1` treated and `n.2` control users. Limits are along both arm sizes
  going to infinity, at any relative rate. The two arms need not be independent of each other. A
  ratio with denominator zero is `0`.
- For §2.1.1 a user also carries an assignment `Z` independent of `(S, X)`, and
  `propScore = P(T0 | X, T0 ∪ C)` is a conditional expectation under `μ` conditioned on `T0 ∪ C`.
- `Trigger.lean` has the same population identities on a finite population (`FiniteDesign`). They are
  not tagged. `Optimality.lean` and the Python mirror use that setting.
- `Witness.lean` applies each limit theorem to a population of three fair coins with a nonzero ITT
  effect, so the hypotheses can all hold.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §1 | ITT is the triggering rate times the triggered effect | correct under exclusion | `integral_itt_eq_dilute`, `integral_itt_eq_trig` |
| §1 | variance falls by the inverse triggering rate | a stated heuristic | none |
| Eq. (1), §2 | `τ̂ − τ̂₀` unbiased; variance display and the condition for a reduction | correct | `integral_cupedBasic`, `variance_cupedBasic`, `variance_cupedBasic_lt_iff` |
| Eq. (2) | `θ = cov/var` is optimal, reduction rate `corr²` | correct | `integral_cuped_eq`, `variance_cuped_opt_le`, `variance_cuped_rate` |
| Eq. (3), footnote | soft weights on both arms are not mean zero | correct | `soft_both_eq`, `soft_both_tendsto` |
| Theorem 1 | `E τ̂₀` is asymptotically zero under Assumption 1 | correct with the exclusion restriction (findings 1, 2) | `tendsto_integral_augSN`, `ae_tendsto_augSN`, `tendsto_integral_augSN_general`, `integral_comp_mul_eq`, `integral_predWeight`, `integral_augUnnorm` |
| §2.1.1 | balancing weights `e/(1 − e)` also give mean zero | correct; proportional to the prediction weights (finding 3) | `odds_propScore`, `wmean_const_mul`, `tendsto_integral_augSN_propScore` |
| Eq. (4) | `τ̂_trg1 = Δ(Y) − θτ̂₀` unbiased for ITT | partial: asymptotically unbiased and consistent for given bounded `θ`; exact when `E τ̂₀ = 0` | `tendsto_integral_trg1`, `ae_tendsto_trg1`, `integral_trg_of_mean_zero`, `integral_trg_unnorm_eq`, `integral_trg_unnorm` |
| Eq. (5) | `var τ̂_trg1 = var Δ(Y) − cov²/var τ̂₀` | correct at the population `θ` | `variance_cuped_opt` |
| §3 | unbiased when `E τ̂₀ = 0`; bias otherwise | correct; bias `−θ E τ̂₀` | `cuped_bias`, `cuped_unbiased_iff`, `integral_sq_cuped` |
| §3 | point mass at zero gives no reduction | correct (finding 4) | `variance_cuped_pointMass` |
| §3.1 | law of total variance | correct | `variance_eq_condExp_add_condVar` |
| §3.1 | true triggering probabilities give the largest reduction, and more balancing lessens it | false (finding 5) | `balancing_increases_reduction` |
| §§4–5 | real experiment, simulations | not formalized | none |

## Severities

The tags in `ExperimentLib/Papers/DengYuanTriggering/Paper.lean` record a verdict and a severity per
result; this table gives the reasons. Results not listed have severity `none`.

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Section 3.1, largest variance reduction | falseCounterexample | moderate | A secondary claim that guides which covariates to balance and whether true scores are the target. Theorem 1 and the estimator do not use it. No repair is proved. |
| Theorem 1 | asStated | remark | The statement omits the exclusion restriction, which the section assumes. |
| Equation (4) | partialProof | remark | "Unbiased" is asymptotic for (3) and an estimated `θ`; that `θ = cov/var` stays bounded is not proved. |
| Section 3, point mass at zero | asStated | nit | Eq. (5) reads `0/0` there. |
| Study 1's weights (no label) | none | minor | A misprint that gives a biased estimator if copied. |

## Findings

### 1. Theorem 1 uses the exclusion restriction as well as Assumption 1 (remark; Lean)

The proof has two steps. First, the treated trigger-complement mean `Ȳ_{T0}` has limit
`E[1{S = 0}Y₁]/P(S = 0)`, and the exclusion restriction turns `Y₁` into `Y₀` there. Second, the
weighted control mean has limit `E[w(X)Y₀]/E[w(X)]`, and

- `E[w(X)] = P(S = 0)` (`integral_predWeight`), with no assumption;
- `E[w(X)Y₀] = E[1{S = 0}Y₀]` under weak principal ignorability (`integral_comp_mul_eq`).

For the second, condition on `(S, X)`: `E[1{S = 0}Y₀] = E[1{S = 0} E(Y₀ | S, X)]`, which Assumption 1
turns into `E[1{S = 0} E(Y₀ | X)]`. Conditioning on `X` twice gives `E[w(X)Y₀]`.

Without the exclusion restriction the limit is `E[1{S = 0}(Y₁ − Y₀)]/P(S = 0)`, the average effect on
the trigger-complement (`tendsto_integral_augSN_general`). Theorem 1 as printed lists only
Assumption 1. The exclusion restriction is the premise of the whole section, so this is a remark
about the statement, not an error. Python checks both directions on finite populations: the identity
holds on populations that are weakly but not strongly ignorable, and it fails when either the
exclusion restriction or Assumption 1 is dropped (`test_theorem_1_population`,
`test_theorem_1_needs_exclusion`, `test_theorem_1_needs_ignorability`).

The step from the limit of (3) to the limit of its expectation is not automatic, because the
denominator `∑ wᵢ` can be close to zero. `integral_wmean_tendsto` handles it for any integrable
outcome. The paper's own proof is in an online appendix that I did not read, so I can't say whether it
treats this step.

### 2. Eq. (3) is mean zero only asymptotically; an unnormalized form is exactly mean zero (remark)

Eq. (3) is a difference of two ratios. At a finite sample size the treatment ratio is undefined when
no treated user is in the trigger-complement, and the control ratio `∑wY/∑w` is in general a biased
ratio estimator. `test_self_normalized_augmentation_is_only_asymptotically_mean_zero` enumerates a
four-type population exactly for `n = 1, …, 5`: conditional on being defined the treatment ratio has
mean exactly `E(Y₀ | S = 0)`, the control ratio's mean differs from it at every `n`, and the gap
shrinks as `n` grows. So Theorem 1's "asymptotically" is needed, and the paper is careful to say it.
The contribution list says "unbiased ITT estimator" without the qualifier.

The unnormalized augmentation `nt⁻¹∑_{T}(1 − Dᵢ)Yᵢ − nc⁻¹∑_{C} wᵢYᵢ` (`augUnnorm`) has mean exactly
zero at every sample size (`integral_augUnnorm`), and `Δ(Y) − θ ·` (that augmentation) is exactly
unbiased for the ITT effect for every fixed `θ` (`integral_trg_unnorm_eq`). Dividing by the known
`P(S = 0)` gives the analogue of (3) with population normalizers; the constant is absorbed by `θ`.
Both use the true weights. These are Lean results.

### 3. The propensity-score weights are a constant multiple of the prediction weights (remark; Lean)

§2.1.1 offers `w = 1 − P(S = 1 | X)` (prediction) or `w = e(X)/(1 − e(X))` with
`e(X) = P(T0 | X, T0 ∪ C)` (balancing), and refers to the propensity-score literature for the second.
With assignment probability `π` independent of `(S, X)`, `e = πw/(πw + 1 − π)` (`propScore_ae`), so
`e/(1 − e) = (π/(1 − π)) w` almost surely (`odds_propScore`). Eq. (3) is self-normalized, so a
constant factor cancels (`wmean_const_mul`), and the prediction and propensity-score weights give the
same statistic when both scores are known. Theorem 1 therefore holds for the second
(`tendsto_integral_augSN_propScore`). This confirms §3.1's "or equivalently, the propensity score of
a data point from `T0 ∪ C` belonging to `T0`". Direct balancing (entropy balancing and the like,
line 327) is not covered. The two sets of weights differ once the scores are estimated.

### 4. Eq. (5) in the point-mass case (nit; Lean)

§3 says that if `τ̂₀` is a point mass at zero then, "following Eq (5)",
`var(τ̂_trg1) = var(Δ(Y)) − 0`. Eq. (5)'s second term is then `0²/0`, and `θ = 0/0`. The conclusion is
right for every `θ` (`variance_cuped_pointMass`).

### 5. The §3.1 optimality claim is false (moderate)

§3.1 says that "under a weak ignorability assumption", using the true triggering probabilities "will
lead to the largest variance reduction while keeping `τ̂_trg1` unbiased", that "any additional
covariate balancing would lessen the amount of variance reduced", and that this "follows from the
propensity score ... being the coarsest balancing score". It gives no other argument. Write the
reduction as `cov(Δ(Y), τ̂₀)²/var τ̂₀`, as in eq. (5).

**Additional balancing can increase the reduction (Lean).** This uses eq. (3) as printed, with two
users in each arm. Four equally likely users have `(S, X, Y₀, Y₁)` equal to `(0, 0, 0, 0)`,
`(1, 0, 0, 1)`, `(0, 1, 1, 1)`, and `(0, 1, −1, −1)`.

- Assumption 1 holds with no covariate, since `E(Y₀ | S)` is 0 for both values of `S`, so the smallest
  sufficient set is empty and the true score is `P(S = 0) = 3/4`. It also holds given `X`, where the
  true score is `1/2` or `1`.
- Both versions of (3) have mean exactly 0, so both estimators are exactly unbiased for every fixed `θ`.
- `var Δ(Y) = 19/32`. The reduction is `81/176 ≈ 0.4602` without `X` and `841/1808 ≈ 0.4652` with it.

`balancing_increases_reduction` proves that the estimator with `X`, at its optimal `θ`, has a strictly
smaller variance than the one without `X` at any `θ`. A treatment ratio that is `0/0` (both treated
users trigger, probability `1/16`) is read as 0. The ordering is the same conditional on (3) being
defined (`test_additional_balancing_can_increase_the_reduction`, exact). In this population the users
with `X = 1` never trigger. That is not what drives the result:
`test_additional_balancing_unnormalized_with_overlap` has `P(S = 0 | x)` equal to `1/10` and `9/10`,
`Y₀ = ±1` or `±3`, and ten users per arm. There the reduction for the *unnormalized* augmentation is
exactly `2178/2675 ≈ 0.814` without `x` and `3362/3875 ≈ 0.868` with it, both with mean exactly zero.
Since `E Y₀ = E(Y₀ | S = 0) = 0` there, the same two numbers are the first-order values for eq. (3).

**An estimated score can beat the true one (first-order calculation and simulation, not Lean).** This
uses eq. (3) and holds even under strong ignorability. Take `X` equal to 0 or 1 with probability
`1/2`, `P(S = 0 | X)` equal to `1/5` or `4/5`, and `Y₀ = Y₁ = m(X) ± 1` with `m` equal to 0 or 4,
independent of `S` given `X`. Replace the true score by the treated fractions within each value of `X`,
which is what the prediction approach does. To first order, with `n` users per arm, the covariance
with `Δ(Y)` stays `178/25` (times `1/n`) and the variance of `τ̂₀` falls from `6324/625` to `4148/625`,
so `n` times the reduction rises from 5.01 to 7.64
(`test_estimated_score_beats_true_score_to_first_order`). The estimation error cancels the part of the
treatment ratio that comes from chance imbalance in triggering across `X`. Simulations agree: 5.08
and 7.74 at 2,000 per arm (the lead's), 5.00 and 7.58 at 4,000 (the reviewer's), and a seeded one in
the mirror test.

The paper's Table 2 (lines 593 and 594) shows the same ordering: a true standard error of 0.00227
with the ground-truth probabilities and 0.00195 with the predicted ones, with both estimators
reported as unbiased. I did not rerun that simulation, and its fitted model is logistic while its
triggering rate is linear, so it is supporting evidence only.

**What does hold (hand derivation, to first order).** Linearize both ratios of (3) around
`μ₀ = E(Y₀ | S = 0)`. The reduction is `(a + A(w)/nc)²/(b + V(w)/nc)` up to a common factor, where `a`
and `b` come from the treatment arm and do not depend on `w`, `A(w) = E[w(Y₀ − μ₀)²]`, and
`V(w) = E[w²(Y₀ − μ₀)²]`. Suppose strong principal ignorability (`Y₀ ⊥ S | X`) holds for `X` and for
a finer `X′`. Then `A` is `E[1{S = 0}(Y₀ − μ₀)²]` for both true scores, and `E[w′ | X, Y₀] = w`, so
`V(w′) − V(w) = E[(Y₀ − μ₀)² var(w′ | X, Y₀)] ≥ 0`. So among *true* scores of nested covariate sets
that both satisfy *strong* ignorability, the coarser one has at least as large a reduction to first
order. `test_true_score_beats_finer_score_to_first_order` checks this on one population by exact
arithmetic. The first counterexample escapes because under weak ignorability alone `A` differs
between the scores, and the second because the score is not a true one.

### 6. Study 1 prints the wrong weights (minor; exact computation)

Line 541 says "the weights `w_i` are predicted triggering probabilities `P(S_i = 1 | X_{1,i}, X_{2,i})`".
Line 307 defines `w_i = 1 − P(S_i = 1 | X_i)`. With the printed weights and the true score, the
control term of (3) estimates `E(Y₀ | S = 1)` under Assumption 1, not `E(Y₀ | S = 0)`. On the
population of the second example in finding 5 that is `4/5` in place of `16/5`, so the population
value of the augmentation is `12/5` and not 0 (`test_study_1_weights_estimate_the_wrong_mean`). The definition at line 307 makes
the intent plain, so this is a misprint, but a reader who copies Study 1 gets a biased estimator. I
did not see the simulation code.

### Slips in the text (nit; read from the LaTeX)

- Line 607: the propensity model is said to predict "whether a unit belongs to `C`"; `e(X)` at line 325
  is the probability of `T0`.
- Line 539 refers to a section on a "CUPED Two-Sided Trigger" estimator that is commented out of the
  source, so the estimator in Table 1 is never defined.
- Line 289: "`T0` and `C` are random samples from the full experimental population"; `T0` is the
  non-triggering stratum of the treatment arm, not a random sample.
- Line 256: `θ` "minimizes the variance of the new augmentation"; it minimizes the variance of the
  estimator.

### Suspected, not an error

Lines 402 to 404 say that after regression adjustment "there is no need to further balance on these
covariates". If the adjustment is `Y* = Y − E(Y | X)` with a model pooled over both arms, and the
covariates are then dropped from the *weights*, the augmentation may no longer have mean zero when
the treatment effect varies with `X`. The sentence is about efficiency and can be read with `X` still
in the weights. Not checked.

## Checked and correct, with no finding

- The display after eq. (1) and the condition `var τ̂₀ < 2cov(τ̂, τ̂₀)` for the basic estimator.
- §1's remark that the standard IV estimator times the triggering rate is `Δ(Y)` again is the
  identity `(Δ(Y)/p̂)p̂ = Δ(Y)`. The population version of trigger-dilute analysis is
  `E[Y₁ − Y₀] = P(S = 1) · E[Y₁ − Y₀ | S = 1]` (`integral_itt_eq_dilute`), which needs the exclusion
  restriction (`test_itt_trigger_dilute` shows it failing without).
- The footnote to eq. (3): with the same soft weight in both arms the difference of weighted means
  has limit `E[w 1{S = 1}(Y₁ − Y₀)]/E[w]`, which is positive when treatment raises the outcome of
  the users who trigger (`soft_both_tendsto`). Effects of both signs could cancel.
- §3's bias-variance tradeoff: for a fixed `θ` the bias is `−θ E τ̂₀` (`cuped_bias`), so for `θ ≠ 0`
  the estimator is unbiased exactly when the augmentation has mean zero. The mean squared error
  `var + (θ E τ̂₀)²` (`integral_sq_cuped`) is ours; the paper states no such formula.
- The law of total variance in §3.1.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 1, §2.1.1, Eq. (4) | exclusion restriction, almost surely on `S = 0` | without it the limit is the effect on the trigger-complement | stated in §2.1, omitted from the theorem (finding 1) |
| Theorem 1, §2.1.1, Eq. (4) | `P(S = 0) > 0` | the treatment ratio needs a trigger-complement user | regularity |
| Theorem 1, Eq. (4) | the true weights `P(S = 0 \| X)` | the statement is about them | line 307 defines `w` so; estimated weights are not covered |
| All limits and means | `Y₁`, `Y₀` integrable; `S`, `X`, `Y₁`, `Y₀` measurable | the expectations exist | regularity |
| All sample statements | each arm is an independent sequence of draws from one population, with arm sizes fixed in advance | law of large numbers | the paper's randomized experiment (line 289) |
| `augSN`, `augRatio` | `0/0` read as 0 | (3) is undefined when no treated user has `S = 0` | convention; does not affect the limits |
| §2.1.1 | `Z` independent of `(S, X)`, `0 < P(Z = 1) < 1` | Bayes' rule for `e(X)` | implied by randomization; both arms are nonempty |
| Eqs. (2), (5) | square integrability; `var τ̂₀ > 0`, and `var τ̂ > 0` for the rate | division | regularity |
| `cuped_unbiased_iff` | `θ ≠ 0` | with `θ = 0` the estimator is `Δ(Y)` | the paper omits it at line 430; `θ = 0` also gives no reduction |
| `tendsto_integral_trg1`, `ae_tendsto_trg1` | `θ` stays bounded | otherwise `θ E τ̂₀` need not vanish | not in the paper and not proved for `θ = cov/var`, hence partial |
| `soft_both_tendsto` | on users who trigger, `Y₁ > Y₀` and positive weight; weights in `[0, 1]` | effects of both signs can cancel | the paper says only that the effect "will bias" the augmentation |

## Not formalized

- Eq. (4) with `θ` equal to `cov(Δ(Y), τ̂₀)/var τ̂₀` at each sample size or to its bootstrap estimate.
  The limit theorems take a bounded `θ` as given. I expect the ratio to stay bounded when the arm
  sizes are proportional and `Y₀` varies given `S = 0`, but did not prove it. Estimated weights are not
  covered either.
- The second counterexample of finding 5 (estimated scores), and the first-order statement that does
  hold.
- §1's variance heuristic (a factor of the inverse triggering rate), which the paper calls rough. It
  needs equal outcome variances in the triggered and full populations.
- The estimation procedures (principal-score models, entropy balancing, the bootstrap for `θ` and the
  variance), §4's real experiment, and §5's simulation studies.

## Upstream search

Searched with `scripts/find-upstream.py`; logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-23-deng-yuan-triggering-rereview.txt` and `2026-12-23-deng-yuan-triggering-fixes.txt`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Strong law, almost surely and in `L¹` | present, used | `ProbabilityTheory.strong_law_ae_real`, `ProbabilityTheory.strong_law_Lp` (Mathlib, `Probability/StrongLaw.lean`) |
| Law of total variance | present, used | `ProbabilityTheory.integral_condVar_add_variance_condExp` (Mathlib, `Probability/CondVar.lean`) |
| Limit of the expectation of a self-normalized weighted mean | partial | terms `self.?normali[sz]ed`, `importance sampling`, `ratio estimator`, `H[aá]jek`, `weighted (mean\|average)` (second log), judged from file titles and theorem names. TauCeti `Probability/ImportanceSampling/Basic.lean` has the mean and variance of the unnormalized estimate; PaperLib `Probability/ParabolicSPDE/RatioEstimator.lean` has convergence in probability of a ratio; `ExperimentLib/Results/Hajek/HajekRatio.lean` bounds the bias of a ratio on a finite design. None gives the limit of the expectation under i.i.d. sampling. Proved in `SelfNormalized.lean` |
| Optimal control-variate coefficient | present for finite designs; partial in general | `thetaStar_optimal`, `Var_thetaStar` (`ExperimentLib/Statistics/Regression/ControlVariate.lean`), used in `Optimality.lean`. PaperLib `variance_affineMix_optimalMixWeight_le` (`Probability/MonteCarlo/ControlVariate.lean`) is for an affine mixture of two estimators. The general version here is a few lines from Mathlib's `variance_sub` |
| Trigger-dilute identity | present, not used | PaperLib `ProbabilityTheory.waldRatio_eq_localAvgTreatmentEffect` (`Statistics/Causal/InstrumentalVariable.lean`) is the Wald ratio with principal strata and an instrument. The identity here has no instrument and is a few lines |
| Conditional expectation pull-out | present, used | `MeasureTheory.condExp_mul_of_stronglyMeasurable_left` (Mathlib) |
| Principal ignorability | absent outside this folder | terms `principal (ignorability\|score\|strat)`, `balancing score` (second log) |
| Odds of the propensity score of a stratum against all controls | not found | term `propensity.?score` (second log): PaperLib `Statistics/Causal/PotentialOutcome.lean` is about sufficiency of the score, judged from its title. Proved in `Balancing.lean` |

## Statement grades

```yaml
- alias: sec_1_dilute
  label: "Section 1, trigger-dilute identity"
  grade: matched
  back_translation: |
    mu is a probability measure on users; S is a measurable binary trigger status, comp = 1{S =
    0}, trig = 1{S = 1}. (mu finite suffices.) Exclusion: Y1 = Y0 for almost every user with S =
    0. Then E[Y1 - Y0] = P(S = 1) E[Y1 - Y0 | S = 1], the last under mu conditioned on {S = 1}.
    No integrability is assumed; both sides use the integral that is 0 for a non-integrable
    function.
- alias: sec_1_trig
  label: "Section 1, trigger-dilute identity"
  grade: side result
  back_translation: |
    mu is a probability measure on users; S is a measurable binary trigger status, comp = 1{S =
    0}, trig = 1{S = 1}. Exclusion: Y1 = Y0 for almost every user with S = 0. Then E[Y1 - Y0] =
    E[trig (Y1 - Y0)].
- alias: eq_1
  label: "Equation (1)"
  grade: regularity
  back_translation: |
    On any measure space, for integrable t and t0 with E t0 = 0: E(t - t0) = E t.
- alias: sec_2_var
  label: "Section 2, variance display"
  grade: regularity
  back_translation: |
    On any probability space, for square-integrable t and t0: Var(t - t0) = Var t + Var t0 - 2
    Cov(t, t0).
- alias: sec_2_lt
  label: "Section 2, variance display"
  grade: regularity
  back_translation: |
    On any probability space, for square-integrable t and t0: Var(t - t0) < Var t if and only if
    Var t0 < 2 Cov(t, t0).
- alias: eq_2
  label: "Equation (2)"
  grade: regularity
  back_translation: |
    For integrable t and t0 with E t0 = 0 and any real constant theta: E(t - theta t0) = E t.
- alias: eq_2_opt
  label: "Equation (2)"
  grade: regularity
  back_translation: |
    On any probability space, for square-integrable t and t0 with Var t0 > 0 and theta* = Cov(t,
    t0)/Var t0: Var(t - theta* t0) <= Var(t - theta t0) for every real theta.
- alias: eq_2_rate
  label: "Equation (2)"
  grade: regularity
  back_translation: |
    For square-integrable t and t0 with Var t > 0 and Var t0 > 0 and theta* = Cov(t, t0)/Var t0:
    1 - Var(t - theta* t0)/Var t = (Cov(t, t0)/(sd t sd t0))^2.
- alias: eq_3_footnote
  label: "Equation (3)"
  grade: matched
  back_translation: |
    mu is a probability measure on users; S is a measurable binary trigger status, comp = 1{S =
    0}, trig = 1{S = 1}. Exclusion: Y1 = Y0 for almost every user with S = 0. For any weight
    function w with w Y1 and w Y0 integrable: E[w Y1]/E[w] - E[w Y0]/E[w] = E[w trig (Y1 -
    Y0)]/E[w].
- alias: eq_3_footnote_limit
  label: "Equation (3)"
  grade: matched
  back_translation: |
    mu is a probability measure on users; S is a measurable binary trigger status, comp = 1{S =
    0}, trig = 1{S = 1}. Exclusion: Y1 = Y0 for almost every user with S = 0. T and C are
    sequences on one probability space, each i.i.d. with law mu (no independence between them
    assumed). Y1, Y0 are measurable and integrable; w is measurable with values in [0, 1]; P(S =
    1) > 0; and almost every user with S = 1 has w > 0 and Y1 > Y0. Then L = E[w trig (Y1 -
    Y0)]/E[w] is positive, and the expectation of (sum_T w Y1/sum_T w - sum_C w Y0/sum_C w)
    converges to L as both arm sizes go to infinity. The footnote's claim is read as 'not mean
    zero in general'.
- alias: thm_1
  label: "Theorem 1"
  grade: regularity
  back_translation: |
    mu is a probability measure on users; S is a measurable binary trigger status, comp = 1{S =
    0}, trig = 1{S = 1}. S, X, Y1, Y0 are measurable, Y1 and Y0 integrable, and P(S = 0) > 0.
    Exclusion: Y1 = Y0 for almost every user with S = 0. Assumption 1: E(Y0 | S, X) = E(Y0 | X)
    almost surely. w = E(comp | X) = P(S = 0 | X). T and C are sequences on one probability
    space, each i.i.d. with law mu (no independence between them assumed). aug(n1, n2) = sum_T
    comp Y1 / sum_T comp - sum_C w Y0 / sum_C w over the first n1 treated and n2 control draws,
    with x/0 = 0. Then E[aug(n1, n2)] converges to 0 as n1 and n2 go to infinity, at any
    relative rate.
- alias: thm_1_ae
  label: "Theorem 1"
  grade: side result
  back_translation: |
    Under the hypotheses of thm_1, aug(n1, n2) converges to 0 almost surely as n1 and n2 go to
    infinity.
- alias: thm_1_general
  label: "Theorem 1"
  grade: side result
  back_translation: |
    As thm_1 but without exclusion, and with any control weight that equals kappa w almost
    everywhere for a constant kappa != 0: E[aug(n1, n2)] converges to E[comp (Y1 - Y0)]/P(S =
    0).
- alias: thm_1_key
  label: "Theorem 1"
  grade: side result
  back_translation: |
    mu is a probability measure on users; S is a measurable binary trigger status, comp = 1{S =
    0}, trig = 1{S = 1}. S and X are measurable and Y0 is integrable. Assumption 1: E(Y0 | S, X)
    = E(Y0 | X) almost surely. w = E(comp | X) = P(S = 0 | X). Then E[comp Y0] = E[w Y0].
- alias: thm_1_weight
  label: "Theorem 1"
  grade: side result
  back_translation: |
    mu is a probability measure on users; S is a measurable binary trigger status, comp = 1{S =
    0}, trig = 1{S = 1}. X is measurable. With w = E(comp | X): E[w] = E[comp].
- alias: thm_1_exact
  label: "Theorem 1"
  grade: side result
  back_translation: |
    mu is a probability measure on users; S is a measurable binary trigger status, comp = 1{S =
    0}, trig = 1{S = 1}. S and X are measurable, Y1 and Y0 integrable. Exclusion: Y1 = Y0 for
    almost every user with S = 0. Assumption 1: E(Y0 | S, X) = E(Y0 | X) almost surely. w =
    E(comp | X) = P(S = 0 | X). T and C are sequences on one probability space, each i.i.d. with
    law mu (no independence between them assumed). For n1, n2 != 0: E[(1/n1) sum_T comp Y1 -
    (1/n2) sum_C w Y0] = 0. The augmentation is unnormalized.
- alias: sec_2_1_1_odds
  label: "Section 2.1.1, balancing weights"
  grade: regularity
  back_translation: |
    mu is a probability measure on users; S is a measurable binary trigger status, comp = 1{S =
    0}, trig = 1{S = 1}. Z is a measurable binary assignment, independent of (S, X) under mu,
    with q = P(Z = 1). T0 = {Z = 1, S = 0}, C = {Z = 0}, and e(X) = P(T0 | X) under mu
    conditioned on the union of T0 and C. S and X are measurable and 0 <= q < 1. Then e/(1 - e)
    = (q/(1 - q)) P(S = 0 | X) for mu-almost every user.
- alias: sec_2_1_1_scale
  label: "Section 2.1.1, balancing weights"
  grade: side result
  back_translation: |
    For any sample, weight function w, function v, and constant c != 0: sum c w v / sum c w =
    sum w v / sum w over the first n draws, with x/0 = 0.
- alias: sec_2_1_1_zero
  label: "Section 2.1.1, balancing weights"
  grade: regularity
  back_translation: |
    mu is a probability measure on users; S is a measurable binary trigger status, comp = 1{S =
    0}, trig = 1{S = 1}. Z is a measurable binary assignment, independent of (S, X) under mu,
    with q = P(Z = 1). T0 = {Z = 1, S = 0}, C = {Z = 0}, and e(X) = P(T0 | X) under mu
    conditioned on the union of T0 and C. S, X, Y1, Y0 are measurable, Y1 and Y0 integrable, and
    P(S = 0) > 0. Exclusion: Y1 = Y0 for almost every user with S = 0. Assumption 1: E(Y0 | S,
    X) = E(Y0 | X) almost surely. w = E(comp | X) = P(S = 0 | X). T and C are sequences on one
    probability space, each i.i.d. with law mu (no independence between them assumed). 0 < q <
    1. With control weights e/(1 - e), where e is the true propensity score, the expectation of
    the self-normalized augmentation (3) converges to 0 as both arm sizes go to infinity.
- alias: eq_4_limit
  label: "Equation (4)"
  grade: weaker
  back_translation: |
    mu is a probability measure on users; S is a measurable binary trigger status, comp = 1{S =
    0}, trig = 1{S = 1}. S, X, Y1, Y0 are measurable, Y1 and Y0 integrable, and P(S = 0) > 0.
    Exclusion: Y1 = Y0 for almost every user with S = 0. Assumption 1: E(Y0 | S, X) = E(Y0 | X)
    almost surely. w = E(comp | X) = P(S = 0 | X). T and C are sequences on one probability
    space, each i.i.d. with law mu (no independence between them assumed). aug(n1, n2) = sum_T
    comp Y1 / sum_T comp - sum_C w Y0 / sum_C w over the first n1 treated and n2 control draws,
    with x/0 = 0. Delta = (1/n1) sum_T Y1 - (1/n2) sum_C Y0. For constants theta(n1, n2) bounded
    by some B: E[Delta - theta aug] converges to E[Y1 - Y0]. Weaker than the paper, whose theta
    is Cov(Delta, aug)/Var(aug) or an estimate of it: that this is bounded is assumed, not
    shown.
- alias: eq_4_consistent
  label: "Equation (4)"
  grade: side result
  back_translation: |
    Under the hypotheses of eq_4_limit, for random theta(n1, n2) that along almost every sample
    path are eventually bounded: Delta - theta aug converges to E[Y1 - Y0] almost surely.
- alias: eq_4_mean_zero
  label: "Equation (4)"
  grade: matched
  back_translation: |
    T and C are sequences on one probability space, each i.i.d. with law mu (no independence
    between them assumed). Y1 and Y0 are integrable and n1, n2 != 0. For any integrable
    statistic t0 with E t0 = 0 and any constant theta: E[Delta - theta t0] = E[Y1 - Y0]. This is
    the claim of line 364.
- alias: eq_4
  label: "Equation (4)"
  grade: side result
  back_translation: |
    mu is a probability measure on users; S is a measurable binary trigger status, comp = 1{S =
    0}, trig = 1{S = 1}. S and X are measurable, Y1 and Y0 integrable. Exclusion: Y1 = Y0 for
    almost every user with S = 0. Assumption 1: E(Y0 | S, X) = E(Y0 | X) almost surely. w =
    E(comp | X) = P(S = 0 | X). T and C are sequences on one probability space, each i.i.d. with
    law mu (no independence between them assumed). For n1, n2 != 0 and any constant theta:
    E[Delta - theta ((1/n1) sum_T comp Y1 - (1/n2) sum_C w Y0)] = E[Y1 - Y0]. The augmentation
    is unnormalized, not eq. (3).
- alias: eq_4_mean
  label: "Equation (4)"
  grade: side result
  back_translation: |
    T and C are sequences on one probability space, each i.i.d. with law mu (no independence
    between them assumed). For any weight function w with comp Y1 and w Y0 integrable, Y1 and Y0
    integrable, n1, n2 != 0, and any constant theta: E[Delta - theta ((1/n1) sum_T comp Y1 -
    (1/n2) sum_C w Y0)] = E[Y1 - Y0] - theta (E[comp Y1] - E[w Y0]).
- alias: eq_5
  label: "Equation (5)"
  grade: regularity
  back_translation: |
    On any probability space, for square-integrable t and t0 with Var t0 > 0 and theta = Cov(t,
    t0)/Var t0: Var(t - theta t0) = Var t - Cov(t, t0)^2/Var t0. The paper's case is t =
    Delta(Y) and t0 = the augmentation (3).
- alias: sec_3_bias
  label: "Section 3, bias of the estimator"
  grade: regularity
  back_translation: |
    For integrable t and t0 with E t = tau and any constant theta: E(t - theta t0) - tau =
    -theta E t0.
- alias: sec_3_unbiased_iff
  label: "Section 3, bias of the estimator"
  grade: regularity
  back_translation: |
    For integrable t and t0 with E t = tau and any constant theta != 0: E(t - theta t0) = tau if
    and only if E t0 = 0.
- alias: sec_3_mse
  label: "Section 3, bias of the estimator"
  grade: side result
  back_translation: |
    On any probability space, for square-integrable t and t0 with E t = tau and any constant
    theta: E[(t - theta t0 - tau)^2] = Var(t - theta t0) + (theta E t0)^2.
- alias: sec_3_point_mass
  label: "Section 3, point mass at zero"
  grade: matched
  back_translation: |
    On any measure space, if t0 = 0 almost everywhere then Var(t - theta t0) = Var t for every t
    and every constant theta.
- alias: sec_3_1_total_variance
  label: "Section 3.1, law of total variance"
  grade: regularity
  back_translation: |
    On any probability space, for measurable X and square-integrable Y: Var Y = Var(E(Y | X)) +
    E[Var(Y | X)], with Var(Y | X) the conditional variance given the sigma-algebra of X.
- alias: sec_3_1_counterexample
  label: "Section 3.1, largest variance reduction"
  grade: counterexample
  back_translation: |
    Four users with probability 1/4 each have (S, X, Y0, Y1) = (0, 0, 0, 0), (1, 0, 0, 1), (0,
    1, 1, 1), (0, 1, -1, -1). Two treated and two control users are drawn independently.
    Exclusion holds. E(Y0 | S = s) = E(Y0) for s = 0, 1, and E(Y0 | S = s, X = v) = E(Y0 | X =
    v) on every cell of positive probability. Let a0 be the self-normalized augmentation (3)
    with control weight P(S = 0), and a1 the one with weight P(S = 0 | X), with x/0 = 0. For
    every theta, Delta - theta a0 and Delta - theta a1 have mean E Y1 - E Y0. For every theta',
    Var(Delta - theta* a1) < Var(Delta - theta' a0), where theta* = Cov(Delta, a1)/Var(a1).
```

## Proof sketches

```yaml
- label: "Section 1, trigger-dilute identity"
  sketch: |
    Under the exclusion restriction `Y₁ − Y₀ = 1{S = 1}(Y₁ − Y₀)` for almost every user, so the
    two sides of `integral_itt_eq_trig` have the same integrand. For `integral_itt_eq_dilute`
    the integral is restricted to `{S = 1}`, and the measure conditioned on that event is `μ`
    restricted to it and divided by `P(S = 1)`. When `P(S = 1) = 0` both sides are zero.
- label: "Equation (1)"
  sketch: |
    Linearity of the integral: `E(t − t₀) = E t − E t₀`, and `E t₀ = 0` (`integral_cupedBasic`).
- label: "Section 2, variance display"
  sketch: |
    `variance_cuped` expands `var(t − θt₀)` as a quadratic in `θ` from Mathlib's `variance_sub`,
    and the display is the case `θ = 1`. The condition for a reduction follows by rearranging.
- label: "Equation (2)"
  sketch: |
    Unbiasedness is linearity (`integral_cuped_eq`). For optimality, `variance_cuped` writes
    `var(t − θt₀)` as a quadratic in `θ`, and its excess over the value at `θ* = cov(t, t₀)/var
    t₀` is `(θ var t₀ − cov(t, t₀))²/var t₀ ≥ 0` (`variance_cuped_opt_le`). Dividing the optimal
    value by `var t` gives one minus the squared correlation (`variance_cuped_rate`). The paper
    cites Deng et al. (2013) for this.
- label: "Equation (3)"
  sketch: |
    This is the footnote to the display. The exclusion restriction gives `w(Y₁ − Y₀) = w 1{S =
    1}(Y₁ − Y₀)` almost everywhere, so with the same weight in both arms the difference of the
    population weighted means is `E[w 1{S = 1}(Y₁ − Y₀)]/E[w]` (`soft_both_eq`).
    `integral_wmean_tendsto`, applied to each arm, shows that the expectation of the sample
    version converges to it. When almost every user who triggers has positive weight and a
    positive effect, the integrand is nonnegative and positive on a set of positive probability,
    so the limit is positive (`soft_both_tendsto`).
- label: "Theorem 1"
  sketch: |
    Conditioning on `(S, X)`, then using weak principal ignorability, then conditioning on `X`
    gives `E[1{S = 0}Y₀] = E[w(X)Y₀]` (`integral_comp_mul_eq`); also `E w(X) = P(S = 0)`. So the
    two ratios in (3) have the same population value once the exclusion restriction replaces
    `Y₁` by `Y₀` on the trigger-complement. Each ratio is a self-normalized weighted mean with
    weights in `[0, 1]`, and `integral_wmean_tendsto` shows that its expectation converges to
    its population value. That proof bounds the weighted mean by a multiple of the sample mean
    of `w|Y|`, which converges in `L¹` by `strong_law_Lp`, plus a term for a small denominator,
    whose expectation is at most a constant times `n exp(−cn)` by independence. After clipping
    at a constant, dominated convergence and the almost sure limit (`wmean_ae_tendsto`, from
    `strong_law_ae_real`) finish the argument. The paper's proof is in an online appendix that
    was not read.
- label: "Section 2.1.1, balancing weights"
  sketch: |
    By independence of the assignment, `E[1{T0} g(X)] = q E[w g]` and `E[1{T0 ∪ C} g(X)] = E[(qw
    + 1 − q) g]` for bounded `g`. So `qw/(qw + 1 − q)` has the defining property of `P(T0 | X,
    T0 ∪ C)` (`propScore_ae`, by uniqueness of the conditional expectation), first almost surely
    given `T0 ∪ C` and then almost surely, because the density `qw + 1 − q` is at least `1 − q >
    0`. Its odds are `(q/(1 − q)) w` (`odds_propScore`). A self-normalized mean does not change
    when its weights are rescaled (`wmean_const_mul`), so the limit in Theorem 1 carries over.
    The paper cites the propensity-score literature for this.
- label: "Equation (4)"
  sketch: |
    `Δ(Y)` has mean equal to the ITT effect at every sample size (`integral_diffMeans`), so
    `Δ(Y) − θτ̂₀` has mean ITT minus `θ E τ̂₀`. This is exact when `E τ̂₀ = 0`, for any
    augmentation (`integral_trg_of_mean_zero`), and for the unnormalized augmentation with the
    true weights (`integral_trg_unnorm_eq`). For eq. (3), `E τ̂₀` tends to zero by Theorem 1,
    and a bounded `θ` keeps the product going to zero (`tendsto_integral_trg1`). The almost sure
    version combines the strong law for `Δ(Y)` with `ae_tendsto_augSN`. That the paper's `θ =
    cov/var` stays bounded is not proved.
- label: "Equation (5)"
  sketch: |
    Evaluate the quadratic `var t − 2θ cov(t, t₀) + θ² var t₀` (`variance_cuped`) at `θ = cov(t,
    t₀)/var t₀`, with `var t₀ > 0` (`variance_cuped_opt`).
- label: "Section 3, bias of the estimator"
  sketch: |
    `E(t − θt₀) = E t − θ E t₀` by linearity, so when `t` is unbiased the bias is `−θ E t₀`
    (`cuped_bias`), which vanishes for `θ ≠ 0` exactly when `E t₀ = 0` (`cuped_unbiased_iff`).
    The mean squared error is the variance plus the squared bias, from `variance_eq_sub`
    (`integral_sq_cuped`); the paper states no mean squared error formula.
- label: "Section 3, point mass at zero"
  sketch: |
    If the augmentation is almost surely zero, `t − θt₀ = t` almost surely for every `θ`, so the
    variances agree (`variance_congr`). This avoids eq. (5), which reads `0/0` here.
- label: "Section 3.1, law of total variance"
  sketch: |
    This is Mathlib's `integral_condVar_add_variance_condExp` for the σ-algebra generated by
    `X`.
- label: "Section 3.1, largest variance reduction"
  sketch: |
    The counterexample has four equally likely users and two users per arm, with eq. (3) as
    printed. Every conditional mean of `Y₀` given `S`, or given `S` and `X`, is zero, so weak
    principal ignorability holds without covariates and with `X`. The kernel evaluates the
    moments as rational sums over the 256 samples (`E_eq_sumQ`): both augmentations have mean
    zero, `cov²/var` is `81/176` for the score without `X` and `841/1808` for the score given
    `X`, and `thetaStar_optimal` extends the comparison to every `θ` for the first. The paper
    argues from the propensity score being the coarsest balancing score, which says which
    covariates are balanced and nothing about variance. Under weak ignorability alone the
    covariance of the augmentation with `Δ(Y)` can grow when a covariate is added. No repair is
    proved; the note gives a first-order version for nested true scores under strong
    ignorability.
```

## Review

A re-derivation review (2026-12-23) derived every result from the LaTeX before reading this note. It
confirmed findings 1 to 4, overturned the earlier finding 5, which had called the §3.1 claim unproved
and said that Study 2 supports it, and added finding 6 and the slips. A back-translation review of the
earlier Lean graded the finite-population statements as weaker than the paper's, and the statements
were then proved on a general probability space. The grades above for the new statements were written
by the agent that wrote the Lean; a separate reader (2026-12-23) checked them and agreed with each.
The reports are in
`~/data/experiment-lib/logs/jrn-714/batch-4/` (`deng-yuan-triggering-rederivation.md`,
`deng-yuan-triggering-grades-report.md`, `deng-yuan-triggering-fixes.md`).
