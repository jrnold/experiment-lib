# Proof check: Deng, Lu & Chen, "Continuous Monitoring of A/B Tests without Pain: Optional Stopping in Bayesian Testing" (arXiv:1602.05549)

Lean: `ExperimentLib/Papers/DengLuChen/` (namespace `ExperimentLib.DengLuChen`). `Paper.lean` has 48
aliases, 29 results and 19 witnesses; `scripts/axcheck.sh DengLuChen` finds only `propext`,
`Classical.choice`, and `Quot.sound`. Python mirror: `tests/test_exact_deng_lu_chen.py` (exact
`Fraction` enumeration of random laws on `{0,1}³`, the two-flip examples, and float checks of the
normal formulas; 123 tests pass).

Source: arXiv v1 (the only version, checked 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/1602.05549/src/KDD2015-Submission.tex`, licence arXiv
non-exclusive distribution 1.0 (so `formalPapers := .ineligible`). Published at IEEE DSAA 2016
(doi 10.1109/DSAA.2016.33); the published version was not compared. The paper has one theorem, four
examples, and fourteen numbered equations in order of appearance: (1) Bayes rule, (2) the main
identity, (3) the normal Bayes factor, (4) the composite Bayes factor, (5) to (8) the proof, (9) and
(10) the NHST and Bayesian rejection boundaries, (11) to (14) Appendices A and B. Line numbers refer
to the LaTeX file.

Read from: LaTeX source. This backfill read the v1 LaTeX on 2026-12-24 to write the outline below. The original check also used the LaTeX source, as the paragraph above records.

## Summary

Theorem 1 is true, and Lean proves it in the generality the paper claims: any data, continuous or
dependent, and any stopping time that is finite almost surely, bounded or not. The posterior
probability of `H₁` given `PostOdds_τ` is `PostOdds_τ/(1 + PostOdds_τ)`, and rejecting when
`PostOdds_τ ≥ K` keeps the false discovery rate at most `1/(1 + K)`. Two of the three bad practices of
Section 5 have Lean counterexamples (Examples 2 and 3, each on two coin flips); the third, Example 4,
is a caveat and is not formalized.

I found one gap in the proof and four errors in side statements, all minor, plus nits:

1. **The proof covers only atoms (minor).** It conditions on `{PostOdds_τ = K}` with positive
   probability. For the paper's own normal examples at a fixed time such events have probability zero,
   so the printed proof says nothing there. The same change of measure, applied to all events seen at
   `τ`, proves the theorem.
2. **The Bayesian boundary (10) is one-sided, not `|√n x̄|` (minor).** For `δ > 0`, `BF > K` iff
   `√N x̄ > (δ/2)√N + log K/(δ√N)`. The printed absolute value would reject `H₀` at large negative
   `x̄`, where `BF → 0`.
3. **Eq. (11) has a spurious `σ` (minor).** With `δ = Δ/σ`, `Z = δ√N_E`, not `δ/√(σ²/N_E)`.
4. **The law of the iterated logarithm is misquoted in Section 6 (minor).** `√n |x̄|` crosses
   `C √(log log n)` infinitely often for `C < √2`, not "for any `C`"; for `C > √2` it does so only
   finitely often. Theorem 1 then shows that a valid Bayes boundary is at least of this order, not
   "larger than" it.
5. **Multiplying the likelihood ratios of replications needs a point alternative (minor).** With a
   normal prior on a common effect the product is not the Bayes factor.

## Paper outline

```yaml
estimand: 'the posterior odds P(H1 | PostOdds_tau) / P(H0 | PostOdds_tau) at a stopping time tau, compared with PostOdds_tau'
settings:
  sequential_testing:
    random: 'which hypothesis holds (H1 with prior probability P(H1)) and the observed data path X_t'
    fixed: 'the prior odds, the stopping rule, and the horizon N when finite'
    law: 'P(X_t | H0) and P(X_t | H1) for each t; no i.i.d. structure required (line 320)'
    results: ['Equation (1)', 'Section 3, prior odds convention', 'Example 1', 'Theorem 1', 'Equation (2)', 'Section 3.2, FDR bound', 'Section 4, stopping time', 'Equation (5)', 'Equation (6)', 'Equation (7)', 'Equation (8)', 'Section 4, Important Remark', 'Example 2', 'Example 3', 'Example 4', 'Section 5, independent replications']
  normal_mean:
    random: 'X_1, ..., X_N given the mean'
    fixed: 'delta, N, and the thresholds'
    law: 'i.i.d. N(mu, 1) with mu = 0 under H0 and mu = delta under H1'
    results: ['Section 3.1, normal-mean model', 'Equation (3)', 'Equation (9)', 'Equation (10)', 'Section 6, LIL boundary', 'Table 1']
  normal_prior:
    random: 'the mean under H1, then the observations given it'
    fixed: 'the prior variance (sigma_0^2 in Section 3.4, V^2 in Section 6) and N'
    law: 'mean 0 under H0; mean drawn from a centered normal prior under H1; observations N(mean, 1) given the mean'
    results: ['Section 3.4, composite alternative', 'Equation (4)', 'Section 6, composite boundary']
  two_sample:
    random: 'the treatment observations Y_i and control observations X_i'
    fixed: 'the group means tau_T and tau_C, the variances, N_T and N_C'
    law: 'i.i.d. within each group; large-sample normal approximation with variances treated as known'
    results: ['Appendix A, two-sample setup', 'Equation (11)', 'Equation (12)']
  historical_tests:
    random: 'which historical tests come from H1, their effects mu, and the observed delta_i'
    fixed: 'the effective sample sizes N_Ei and the unknown parameters p and V being estimated'
    law: 'H1 with probability p; mu = 0 under H0 and mu ~ N(0, V^2) under H1; delta ~ N(mu, 1/N_E)'
    results: ['Appendix B, prior model', 'Equation (13)', 'Equation (14)']
results:
  - label: 'Equation (1)'
    kind: definition
    source: own
    statement: |
      Recently, interests in using Bayesian model comparison for two sample hypothesis testing are growing \citep{DengBayesAB, Rouder2009,Kass1995}. The type of statistical interpretations we make from Bayesian tests is fundamentally different from NHST. Under the Bayesian framework, we assume there is a prior probability $P(H_1)$ for $H_1$ (the alternative) to be true, and similarly $P(H_0)$ for $H_0$ to be true. The ratio between the two is called the prior odds. After collecting data from an experiment, we update prior odds using the Bayes Rule:
      \begin{align}\label{bayesrule}
      \frac{P(H_1|Data)}{P(H_0|Data)} = \frac{P(H_1)}{P(H_0)} \times \frac{P(Data|H_1)}{P(Data|H_0)},
      \end{align}
      which is commonly referred as
      \begin{align*}
      \text{Posterior Odds} = \text{Prior Odds} \times \text{Bayes Factor}.
      \end{align*}
      Note that the Bayes Factor(BF) is the likelihood ratio of observing the data between $H_1$ and $H_0$. From the posterior odds, it is straightforward to calculate the posterior probabilities $P(H_1|Data)$ and $P(H_0|Data)$. The test result can be interpreted as follows. Conditioning on a posterior odds $K$, rejecting $H_1$ will expose us to a risk of a false rejection/discovery with probability $P(H_0|Data) = 1/(K+1)$.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Section 3, prior odds convention'
    kind: assumption
    source: own
    statement: |
      \textbf{Important:} Recall
      \begin{align*}
         \text{Posterior Odds} = \text{Prior Odds} \times \text{Bayes Factor}.
      \end{align*} Prior odds is considered known and is independent of the observations collected for the test. Prior odds is easy to interpret and interpretation of Bayes Factor, hence the posterior odds is the essence of a Bayesian test. Without loss of generality, from now on we will assume a prior odds of 1:1, \textit{i.e.} $H_1$ and $H_0$ are equally likely based on our belief without seeing any data. In this case \emph{Posterior Odds and Bayes Factor are the same.} Readers can treat them as interchangeable in this paper.
    inherits: []
    depends_on: ['Equation (1)']
    readings: []
  - label: 'Example 1'
    kind: definition
    source: own
    statement: |
      \begin{ex}[Optional Stopping]\label{ex:cm} \ \newline
      We observe data sequentially through time and at any time we can conduct statistical analysis on the data already observed. Let $t = 1, \dots, N$ be all the interim check points that we can take a peek at our A/B test results\footnote{A test result could be something like test statistics, p-value or Bayes Factor/posterior. We use this vague notion when the detail is not important.}. For any given metric M, let $R_t$ be its test result at check-point $t$. We define an event $S_t$ that is observed at time $t$ and stop the experiment at the first t such that the event happens ($R_t \in S_t$) and return result $R_t$, e.g. when we deem the result is ``significant'' or ``conclusive''. Typically event $S_t$ is defined as p-value < $\alpha$ or $P(H_0|Data) < r$. If this event didn't happen at $t=N$ we return test result $R_N$. In fact we don't even need to collect data after that. A general version could have infinite horizon.
      \end{ex}
    inherits: []
    depends_on: []
    readings:
      - choice: 'What the event S_t may depend on'
        reading: 'S_t concerns R_t, a function of the data observed by time t'
        evidence: 'line 145 says S_t is observed at time t and R_t is the result at check point t'
  - label: 'Theorem 1'
    kind: result
    source: own
    statement: |
      \begin{thm}\label{mainthm} Let $\bX_t$ be all the observed data up to time $t$ and $BF_t$ be the Bayes Factor defined as $\frac{P(\bX_t|H_1)}{P(\bX_t|H_0)}$ and posterior odds $PostOdds_t$ defined as in \eqref{bayesrule} with known prior odds $P(H_1)/P(H_0)$. Let $\tau$ be any stopping time defined by a proper stopping rule, i.e. a mechanism for deciding whether to continue or stop on the basis of \emph{only the present and past events} and $\tau$ is finite almost surely. Then the interpretation of the Bayes Factor and posterior odds remains unbiased with optional stopping at $\tau$. Specifically, we have
      \begin{align}\label{eq:main}
          \frac{P(H_1|PostOdds_\tau)}{P(H_0|PostOdds_\tau)} = PostOdds_\tau.
      \end{align}
      \end{thm}
    inherits: []
    depends_on: ['Equation (1)', 'Equation (2)', 'Section 4, stopping time']
    readings:
      - choice: 'What conditioning on PostOdds_tau means when the data are continuous'
        reading: 'P(H_i | PostOdds_tau) is the conditional probability given the random variable PostOdds_tau, on the event that tau is finite; the proof treats only values K that PostOdds_tau takes with positive probability'
        evidence: 'line 283 calls both sides random variables depending on PostOdds_tau, and line 288 restricts to atoms; the gap is finding 1'
      - choice: 'Whether the Bayes factor is finite'
        reading: 'the law of X_t under H1 is absolutely continuous with respect to its law under H0'
        evidence: 'line 294 uses d Q_t / d P_t and gives both laws densities'
  - label: 'Equation (2)'
    kind: result
    source: own
    statement: |
      \begin{align}\label{eq:main}
          \frac{P(H_1|PostOdds_\tau)}{P(H_0|PostOdds_\tau)} = PostOdds_\tau.
      \end{align}
    inherits: ['Section 3, prior odds convention']
    depends_on: ['Equation (1)', 'Section 4, stopping time']
    readings: []
  - label: 'Section 3.1, normal-mean model'
    kind: definition
    source: own
    statement: |
      We consider a simple problem of testing a normal mean. We observe N $i.i.d.$ observations $X_i, i=1,\dots,N$ from a normal distribution $N(\mu, 1)$ with unknown mean $\mu$. $\mu = 0$ under the null hypothesis $H_0$, and $\mu = \delta $ under the alternative hypothesis $H_1$. Equivalently, sample mean $\xbar$ is the sufficient statistics and it has distribution $N(0,1/N)$ under $H_0$ and $N(\delta, 1/N)$ under $H_1$. Note that this is even simpler than a A/B test because there is only one group. For two sample A/B test we replace $\xbar$ by $\Delta = \xbar_T - \xbar_C$, e.g. difference of two sample means, and the test is essentially the same as one sample test. See Appendix~\ref{apx:twosample}.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Equation (3)'
    kind: result
    source: own
    statement: |
      The Bayes Factor is
      \begin{align}\label{eq:bf1}
          \frac{P(\xbar|H_1)}{P(\xbar|H_0)} = \frac{\exp(-(\xbar - \delta)^2/(2/N))}{\exp(-(\xbar)^2/(2/N))} = \exp\left(\frac{N}{2}\delta(2\xbar - \delta)\right)
      \end{align}
    inherits: []
    depends_on: ['Section 3.1, normal-mean model']
    readings: []
  - label: 'Section 3.2, FDR bound'
    kind: result
    source: own
    statement: |
      If rejecting $H_0$ when observing a posterior odds no less than $K$ exposes us to a risk of false discovery at most $1/(1+K)$, a natural stopping rule is to prescribe a false discovery rate (FDR) bound and stop the test immediately if observed posterior odds already can guarantee the FDR control. We can set $K=9$ to guarantee a FDR bound of $10\% = 1/(9+1)$.
    inherits: ['Section 3, prior odds convention']
    depends_on: ['Theorem 1']
    readings:
      - choice: 'Rejection at equality'
        reading: 'reject H0 when PostOdds_tau >= K'
        evidence: 'line 221 says no less than K; lines 235 and 252 write BF > 1/K (a slip) and BF > 9'
      - choice: 'What the false discovery rate is'
        reading: 'P(H0 | reject H0) under the joint law of hypothesis and data'
        evidence: 'footnote at line 369 and line 221 define it as the chance of false rejection given rejection'
  - label: 'Section 3.4, composite alternative'
    kind: definition
    source: own
    statement: |
      So far in this section we have been using a overly simple alternative model $H_1$ where the treatment effect is assumed to be known. This is not very realistic since we never know the effect so that alternative is always a composite alternative where $\delta$ can be anything nonzero. In Bayesian model comparison we need to put a prior distribution for $\delta$ under $H_1$, in addition to the prior odds. Following \citep{johari2015always} and \citep{DengBayesAB}, we put a normal prior $N(0, \sigma_0^2))$. Under this $H_1$, $X_i \sim N(0, \sigma_0^2+1)$ and the formula for Bayes Factor assuming a fixed sample size $N$ changes to
    inherits: []
    depends_on: ['Section 3.1, normal-mean model']
    readings: []
  - label: 'Equation (4)'
    kind: result
    source: own
    statement: |
      So far in this section we have been using a overly simple alternative model $H_1$ where the treatment effect is assumed to be known. This is not very realistic since we never know the effect so that alternative is always a composite alternative where $\delta$ can be anything nonzero. In Bayesian model comparison we need to put a prior distribution for $\delta$ under $H_1$, in addition to the prior odds. Following \citep{johari2015always} and \citep{DengBayesAB}, we put a normal prior $N(0, \sigma_0^2))$. Under this $H_1$, $X_i \sim N(0, \sigma_0^2+1)$ and the formula for Bayes Factor assuming a fixed sample size $N$ changes to
      \begin{align}\label{eq:composite}
         \frac{N(\xbar; 0, \sigma_0^2+1/N)}{ N(\xbar;0,1/N)}
      \end{align}
    inherits: []
    depends_on: ['Section 3.4, composite alternative', 'Section 3.1, normal-mean model']
    readings:
      - choice: 'Meaning of N(x; 0, v) in the display'
        reading: 'the normal density with mean 0 and variance v, evaluated at x'
        evidence: 'line 190 gives the sample mean these variances; line 419 uses the same convention for phi'
  - label: 'Section 4, stopping time'
    kind: definition
    source: own
    statement: |
      We can generalize this argument for random time $\tau$. Theorem~\ref{mainthm} requires $\tau$ to be a stopping time\footnote{$\tau$ is a stopping time w.r.t. to a filtration $\fil_t$ if $\{\tau \le t \} \in \fcal_t$.} so that the event $\{ \tau = t\}$ is observable at time $t$. This is a necessary requirement to ensure that we can apply the likelihood ratio identity for the event $\{ BF_t = K' \text{ and } \tau = t\}$(observable at $t$) to get
    inherits: []
    depends_on: []
    readings: []
  - label: 'Equation (5)'
    kind: result
    source: own
    statement: |
      for any K where $P(PostOdds_\tau = K)>0$. Let $K'= K\times P(H_0)/P(H_1)$. The event $\{PostOdds_\tau = K\}$ is equivalent to $\{ BF_\tau = K' \}$. The last equality above after rearranging the prior odds $P(H_1)/P(H_0)$ to the right side becomes
      \begin{align}\label{eq:bfeq}
          \frac{P(BF_\tau = K'|H_1)}{P(BF_\tau = K'|H_0)} = K'.
      \end{align}
      Without loss of generality, we only need to prove \eqref{eq:bfeq}.
    inherits: ['Section 3, prior odds convention']
    depends_on: ['Theorem 1']
    readings:
      - choice: 'Range of K'''
        reading: 'values with P(BF_tau = K'') > 0'
        evidence: 'line 288 states the restriction'
  - label: 'Equation (6)'
    kind: result
    source: own
    statement: |
      We first prove for the fixed horizon case, which is a direct result of \emph{likelihood ratio identity}, or \emph{change of measure}. For any fixed $t$, let $\q_t = P(\cdot|H_1)$ and $\p_t = P(\cdot|H_0)$ be the probability measure under $H_1$ and $H_0$ respectively for observations up to $t$, both have a density function w.r.t. to Lebesgue measure on the real line. Let $A$ be any event observable at time $t$.\footnote{$A\in \fcal_t$ where $\fcal_t$ represents the set of measurable events at time $t$. $\fcal_t$ is called a filtration because $\fcal_s \subseteq \fcal_t$ for any $s\le t$.} The likelihood ratio identity\footnote{It is also called change of measure identity because the equation transforms an expectation under a measure $\p$ into an expectation under another measure $\q$. This is a special case of the Radon-Nykodym Theorem in measure theory.} ensures
      \begin{align*}
         \q_t(A) = E_{\p_t}\left(\indicator_{A} \times \frac{d\q_t}{d\p_t}\right),
      \end{align*}
      where $d\q_t/d\p_t$ is the likelihood ratio and $\indicator_{A}$ is the binary indicator function for event $A$. Recall Bayes Factor is defined as the likelihood ratio. Replace $d\q_t/d\p_t$ by $BF_t$, set $A = \{ BF_t = K'\}$ in the above to get
      \begin{align}
          \q_t(BF_t = K') = E_{\p_t}(\indicator_{A})\times K' = K' \times \p_t(BF_t = K'),
      \end{align}
      which is \eqref{eq:bfeq}.
    inherits: []
    depends_on: []
    readings:
      - choice: 'Which time t'
        reading: 'any fixed t, with A = {BF_t = K''}'
        evidence: 'line 294 and line 298 say so'
  - label: 'Equation (7)'
    kind: result
    source: own
    statement: |
      We can generalize this argument for random time $\tau$. Theorem~\ref{mainthm} requires $\tau$ to be a stopping time\footnote{$\tau$ is a stopping time w.r.t. to a filtration $\fil_t$ if $\{\tau \le t \} \in \fcal_t$.} so that the event $\{ \tau = t\}$ is observable at time $t$. This is a necessary requirement to ensure that we can apply the likelihood ratio identity for the event $\{ BF_t = K' \text{ and } \tau = t\}$(observable at $t$) to get
      \begin{align}\label{eq:bfeq2}
          \q_t(BF_t = K',\tau = t) = K' \times \p_t(BF_t = K',\tau = t).
      \end{align}
    inherits: []
    depends_on: ['Section 4, stopping time', 'Equation (6)']
    readings: []
  - label: 'Equation (8)'
    kind: result
    source: own
    statement: |
      which is \eqref{eq:bfeq} and the proof is completed. Notice how we changed $BF_\tau = K'$ to $BF_t = K'$ once we restrict ourselves to the set $\tau = t$ in the second and fifth equality. The essence of the proof is to show
      \begin{align}\label{eq:intuition}
          \frac{P(BF_\tau = K',\tau=t|H_1)}{P(BF_\tau = K',\tau=t|H_0)} = K'
      \end{align}
      for every $t\le N$ by applying likelihood ratio identity \eqref{eq:bfeq2} and then sum up both numerator and denominator of \eqref{eq:intuition} over $t$ to recover \eqref{eq:bfeq}. For potentially unbounded $\tau$, we just need to sum up to infinity and the result still holds because the sum series of both numerator and denominator of \eqref{eq:intuition} are finite.
    inherits: []
    depends_on: ['Equation (7)']
    readings:
      - choice: 'Times at which the denominator is zero'
        reading: 'read as the product identity of Equation (7)'
        evidence: 'line 318 obtains it from the identity eq:bfeq2 and sums numerators and denominators separately'
  - label: 'Section 4, Important Remark'
    kind: result
    source: own
    statement: |
      \textbf{Important Remark}. We make the remark that Theorem~\ref{mainthm} \textbf{does not} require observation $\bX$ to be sequential \textit{i.i.d.} observations as in earlier simulation examples. All we used in the proof is the likelihood ratio identity for \emph{the whole path of observations $\bX_t$ up to $t$ for any $t$}. In a typical A/B test with user level tracking, users who visit the site multiple times will provide multiple observations sequentially. Since there is a strong between-user correlation, when we look at $\bX_t$, which includes all sequential observations (page-views) from different users, they are not independent. However, at any given time $t$, we can always first aggregate $\bX_t$ to the randomization unit, which is user. Take the metric Revenue per user as example, $\bX_t$ is the sequence of revenues for each page-view up to time $t$. For each user, we can sum up revenues as $Y_{it}, i=1,\dots,N_t$ where $N_t$ is number of unique users. We can treat $Y_{it}$ as \textit{i.i.d.} when computing likelihoods under both $H_1$ and $H_0$. For ratio metrics such as Click-Through-Rate(CTR), $Y_{it}$ can either be CTR for each user and average of $Y_{it}$ is the average CTR over all users --- a double average metric, or $Y_{it}$ can be a pair $(Clicks_{it},PageViews_{it})$ and the metric is the sum of clicks over all users divided by sum of page-views. Delta Method is required to compute the likelihood for the latter case. The main point is that the original sequential observations might not be \textit{i.i.d.} but after aggregated to randomization unit level, likelihood ratio can be easily calculated using those aggregated values which can be assumed \textit{i.i.d.} because of the randomization design.
    inherits: []
    depends_on: ['Theorem 1']
    readings:
      - choice: 'What claim is made'
        reading: 'Theorem 1 needs no i.i.d. or other dependence structure on the observations, only the likelihood ratio of the whole observed path'
        evidence: 'line 320 says all the proof uses is that identity'
  - label: 'Example 2'
    kind: result
    source: own
    statement: |
      Theorem~\ref{mainthm} says that even though posterior odds is calculate at a random stopping time $\tau$, conditioning on observing a posterior odds of $K$, rejecting $H_1$ will expose us to a risk of a false rejection/discovery probability of $1/(K+1)$. This is a nontrivial result, because $BF_\tau$ and $PostOdds_\tau$ are calculated as if $\tau$ is a fixed time $t$. Theorem~\ref{mainthm} guarantees that the Bayesian test result remains the same interpretation even with continuous monitoring, provided that the Bayes Factor (and hence the posterior odds) are calculated using all available observations up to the stopping time $\tau$, and the stopping rule is properly defined to be based on only the present and past events. In particular, the theorem does not hold if Bayes Factor is calculated on a selected subset of the observations available at time $t$, or if the stopping rule peeked ahead into the future. These requirements are met in all common practices of continuous monitoring as in Example~\ref{ex:cm} where the stopping time is called a ``hitting time''. In conclusion, Theorem~\ref{mainthm} formally endorsed the practice of continuous monitoring in the framework of Bayesian Hypothesis Testing. This is in stark contrast to NHST, where special adjustment has to be done. Still, practices like ``re-analyze the same data using continuous monitoring after failed to reject using all data'' is not supported by Theorem~\ref{mainthm}. More bad practices are discussed later in Section~\ref{sec:bad}.

      Theorem~\ref{mainthm} is a general result with very mild assumptions which are satisfied in most cases. But failure of satisfying those assumptions can result invalid test results. We list three bad practices so readers can be aware of the limitations of the result in this paper. One critical assumption is that the stopping rule is properly defined that only uses information already observed, without peeking into the future. One example for an improper stopping rule is to reassess all the observations at some time $t'$, and then decide to only use the data up to an earlier time $t<t'$, e.g. stop at $t$ after seeing data at a later time $t'$. This practice is called \emph{data snooping} and is not supported by Theorem~\ref{mainthm}. There are two common bad practices related to data snooping:

      \begin{ex}[Re-analysis after Fail to Reject]\ \newline
      Finite horizon test at $N$ failed to reject $H_0$. The same data is then reanalyzed using continuous monitoring as in Example~\ref{ex:cm}.
      \end{ex}

      In both examples above, if we collected all the data up to horizon $N$ and \emph{did the test}, we should always report this test result instead of re-analysing the data or try to cherry pick the optimal stopping time. This is because Bayesian test is consistent: as we observe more data, posterior $P(H_1|Data)$ converges to 1 if $H_1$ is true and to 0 otherwise. This means we should always prefer the decision made from more data. However, it \emph{is} possible that continuous monitoring might have rejected $H_1$ (if it were used) but the finite horizon test at $N$ does not. Does that mean continuous monitoring makes more error? No! Table~\ref{tbl:detail} shows continuous monitoring does increase the amount of null rejection, without sacrificing the false discovery rate. In the above case the posterior odds realized in the end of the experiment at horizon $N$ shows $H_1$ is unlikely to be true. It is fair to say \emph{if we had been using continuous monitoring, we would likely be making a false discovery at that time, based on newer observations}. However, let $K'$ be the posterior odds reported by continuous monitoring, Theorem~\ref{mainthm} guarantees that it is $K'$ to 1 odds that we will see posterior odds increasing to $\infty$ if we keep getting more data, than decreasing to $0$. In other words, it is $K'-1$ more likely our decision still uphold in the end of the experiment, than reversed as in the hypothetical case.
    inherits: []
    depends_on: ['Example 1', 'Theorem 1']
    readings:
      - choice: 'What being a bad practice asserts'
        reading: 'applying a stopping rule only to data whose fixed-horizon test failed can break the identity of Theorem 1'
        evidence: 'line 157 says Theorem 1 does not support it and line 332 says violating the assumptions can give invalid results'
  - label: 'Example 3'
    kind: result
    source: own
    statement: |
      Theorem~\ref{mainthm} is a general result with very mild assumptions which are satisfied in most cases. But failure of satisfying those assumptions can result invalid test results. We list three bad practices so readers can be aware of the limitations of the result in this paper. One critical assumption is that the stopping rule is properly defined that only uses information already observed, without peeking into the future. One example for an improper stopping rule is to reassess all the observations at some time $t'$, and then decide to only use the data up to an earlier time $t<t'$, e.g. stop at $t$ after seeing data at a later time $t'$. This practice is called \emph{data snooping} and is not supported by Theorem~\ref{mainthm}. There are two common bad practices related to data snooping:

      \begin{ex}[Optimal Stopping]\label{ex:optimalstop} \ \newline
      The basic setup is the same as in Example~\ref{ex:cm}. This time we first collect all the data up to finite horizon $N$. Then, we look at our data and try to find the \emph{best} check-point $t$ so the test result $R_t$ is the most favorable. The difference between this example and continuous monitoring is that for the latter the decision of stopping the experiment is made without peeking at the data in \emph{future}.
      \end{ex}
      In both examples above, if we collected all the data up to horizon $N$ and \emph{did the test}, we should always report this test result instead of re-analysing the data or try to cherry pick the optimal stopping time. This is because Bayesian test is consistent: as we observe more data, posterior $P(H_1|Data)$ converges to 1 if $H_1$ is true and to 0 otherwise. This means we should always prefer the decision made from more data. However, it \emph{is} possible that continuous monitoring might have rejected $H_1$ (if it were used) but the finite horizon test at $N$ does not. Does that mean continuous monitoring makes more error? No! Table~\ref{tbl:detail} shows continuous monitoring does increase the amount of null rejection, without sacrificing the false discovery rate. In the above case the posterior odds realized in the end of the experiment at horizon $N$ shows $H_1$ is unlikely to be true. It is fair to say \emph{if we had been using continuous monitoring, we would likely be making a false discovery at that time, based on newer observations}. However, let $K'$ be the posterior odds reported by continuous monitoring, Theorem~\ref{mainthm} guarantees that it is $K'$ to 1 odds that we will see posterior odds increasing to $\infty$ if we keep getting more data, than decreasing to $0$. In other words, it is $K'-1$ more likely our decision still uphold in the end of the experiment, than reversed as in the hypothetical case.
    inherits: []
    depends_on: ['Example 1', 'Theorem 1']
    readings:
      - choice: 'Which check point is the most favorable'
        reading: 'the t with the largest Bayes factor, chosen after seeing all data up to N'
        evidence: 'line 338 says to look at all the data and pick the most favorable result; the measure of favorable is not fixed'
  - label: 'Equation (9)'
    kind: definition
    source: own
    statement: |
      First we test $H_0:\mu=0$ against $H_1:\mu=\delta$. In NHST we reject $H_0$ when the z-statistics is larger than a constant threshold, while in Bayes testing we reject when the Bayes Factor \eqref{eq:bf1} is larger than a constant threshold. Simplifying both rejection boundary resulted in
      \begin{align}\label{eq:boundary}
          |\sqrt{n} \xbar_n| & > C_1 \quad \text{NHST},\\
          |\sqrt{n}\xbar_n|& > C_2\sqrt{n} + C_3/\sqrt{n} \quad \text{Bayesian},
      \end{align}
      where $C_i,i=1,2,3$ are constants. Asymptotically, NHST reject when test statistics is larger than $O(1)$ and the Bayesian test's rejection boundary is $O(\sqrt{n})$. Why $O(\sqrt{n})$? The reason of having a $O(\sqrt{n})$ in this case is due to the fact that we put a precise alternative $\mu = \delta$ for $H_1$. If $H_1$ is true, by central limit theorem, we would expect most of times we should observe $\xbar$ within $1/\sqrt{n}$ neighborhood of $\delta$. If $H_0$ is true, then $\xbar$ should be within $1/\sqrt{n}$ neighborhood of $0$. In NHST, we only assess the likelihood of $H_0$, so we reject if $\xbar$ is outside of $1/\sqrt{n}$ neighborhood of $0$. Bayesian testing is symmetric, \textit{i.e.}, we compare the likelihood of $H_1$ vs $H_0$. In this case since both hypothesis expect observation to be within their $1/\sqrt{n}$ neighborhood, the ``classification'' line should naturally be for $\xbar$ at the midway $\delta/2$, which means $\delta/2\times\sqrt{n}$ for z-statistics.
    inherits: []
    depends_on: ['Section 3.1, normal-mean model']
    readings: []
  - label: 'Equation (10)'
    kind: result
    source: own
    statement: |
      First we test $H_0:\mu=0$ against $H_1:\mu=\delta$. In NHST we reject $H_0$ when the z-statistics is larger than a constant threshold, while in Bayes testing we reject when the Bayes Factor \eqref{eq:bf1} is larger than a constant threshold. Simplifying both rejection boundary resulted in
      \begin{align}\label{eq:boundary}
          |\sqrt{n} \xbar_n| & > C_1 \quad \text{NHST},\\
          |\sqrt{n}\xbar_n|& > C_2\sqrt{n} + C_3/\sqrt{n} \quad \text{Bayesian},
      \end{align}
      where $C_i,i=1,2,3$ are constants. Asymptotically, NHST reject when test statistics is larger than $O(1)$ and the Bayesian test's rejection boundary is $O(\sqrt{n})$. Why $O(\sqrt{n})$? The reason of having a $O(\sqrt{n})$ in this case is due to the fact that we put a precise alternative $\mu = \delta$ for $H_1$. If $H_1$ is true, by central limit theorem, we would expect most of times we should observe $\xbar$ within $1/\sqrt{n}$ neighborhood of $\delta$. If $H_0$ is true, then $\xbar$ should be within $1/\sqrt{n}$ neighborhood of $0$. In NHST, we only assess the likelihood of $H_0$, so we reject if $\xbar$ is outside of $1/\sqrt{n}$ neighborhood of $0$. Bayesian testing is symmetric, \textit{i.e.}, we compare the likelihood of $H_1$ vs $H_0$. In this case since both hypothesis expect observation to be within their $1/\sqrt{n}$ neighborhood, the ``classification'' line should naturally be for $\xbar$ at the midway $\delta/2$, which means $\delta/2\times\sqrt{n}$ for z-statistics.
    inherits: []
    depends_on: ['Equation (3)', 'Section 3.1, normal-mean model']
    readings:
      - choice: 'Sign of delta and the constants'
        reading: 'delta nonzero and fixed; C2 and C3 constants in n'
        evidence: 'line 357 calls C_i constants and line 359 argues from the midpoint delta/2'
  - label: 'Section 6, composite boundary'
    kind: result
    source: own
    statement: |
      Is a rejection boundary of $O(\sqrt{n})$ means Bayesian test will be much less sensitive than NHST? Not necessarily. First of all, if $H_1$ is indeed true and $X_i$ will have mean $\delta$, then the chance that we observe $\xbar$ within $\sqrt{n}$ neighborhood of $\delta$ is high, meaning it should not be too much problem for the z-statistics to breach the $O(\sqrt{n})$ boundary. Secondly, if we replace the precise alternative to a composite alternative with a normal prior $N(0,V^2)$ on $\mu$ under $H_1$, similar calculation reveals an asymptotic rejection boundary of $O(\sqrt{\log(n)})$, very close and almost can be considered $O(1)$ in practice\footnote{Sample size in practice are typically restricted to 1\% of all traffic to 100\%, only an order of magnitude of 2.}.
    inherits: []
    depends_on: ['Section 3.4, composite alternative', 'Equation (4)']
    readings:
      - choice: 'What O(sqrt(log n)) bounds'
        reading: 'the threshold on |sqrt(n) xbar_n| as n grows with the prior variance V^2 and the Bayes factor threshold fixed'
        evidence: 'line 359 speaks of similar calculation to eq:boundary, whose left sides are that statistic'
  - label: 'Section 6, LIL boundary'
    kind: result
    source: own
    statement: |
      But why not simply $O(1)$? Law of iterative logarithm(LIL) shows in the \textit{i.i.d.} sequential $X_i$ case $\sqrt{n}|\xbar|$ even under $H_0$ will breach the boundary $C\sqrt{\log(\log(n))}$ \emph{infinitely often for any $C$}. Any rejection boundary that is not at least $O\left(\sqrt{\log(\log(n))}\right)$ will be breached with probability $1$ under $H_0$, and with Type-I error $1$ with continuous monitoring, when $n\to \infty$. If Bayesian test have a rejection boundary not bigger than $O\left(\sqrt{\log(\log(n))}\right)$, it will reject $H_0$ every time, and the false discovery rate is solely determined by the prior odds. This is in contradiction to the result of this paper. In other words, because of Theorem~\ref{mainthm}, any valid Bayes test will have a rejection boundary larger than $O\left(\sqrt{\log(\log(n))}\right)$.
    inherits: []
    depends_on: ['Theorem 1', 'Section 3.1, normal-mean model']
    readings:
      - choice: 'What a boundary larger than O(sqrt(log log n)) means'
        reading: 'the ratio of the boundary to sqrt(log log n) is unbounded; line 363 states the weaker at least'
        evidence: 'line 361 contrasts it with a boundary not bigger than that order'
  - label: 'Appendix A, two-sample setup'
    kind: definition
    source: own
    statement: |
      Suppose observations for treatment and control groups are i.i.d. from two distributions with unknown mean $\tau_T$ and $\tau_C$ respectively. Denote our observations by $Y_i,i=1,\dots, N_T$ and $X_i, i=1,\dots, N_C$. We test the null hypothesis $H_0: \tau_T-\tau_C = 0$ against the alternative $H_1: \tau_T\neq \tau_C$. Without assuming distributions of $X$ and $Y$, we use the central limit theorem and hence use Wald test which is large sample version of the well-known t-test. The test statistic is

      \begin{align*}
      \text{Z} := \frac{\xbar-\ybar}{\sqrt{\sigma_T^2/N_T+\sigma_C^2/N_C}} = \frac{\Delta}{\sqrt{\sigma_T^2/N_T+\sigma_C^2/N_C}},
      \end{align*}
      where $\sigma_C$ and $\sigma_T$ are variances of $X$ and $Y$. The variances are also unknown but in large sample scenario we assume they are known and use their estimates. Note that metrics are often in different scales. We first define $N_{E} = 1/(1/N_T+1/N_C)$ to be the \textbf{effective sample size}. And then let $\sigma^2$ be the \textbf{pooled variance} such that $\sigma^2/N_{E} = \sigma_T^2/N_T+\sigma_C^2/N_C$. With $\delta = \Delta/\sigma$, Z-statistics can be rewritten as
    inherits: []
    depends_on: []
    readings: []
  - label: 'Equation (11)'
    kind: result
    source: own
    statement: |
      where $\sigma_C$ and $\sigma_T$ are variances of $X$ and $Y$. The variances are also unknown but in large sample scenario we assume they are known and use their estimates. Note that metrics are often in different scales. We first define $N_{E} = 1/(1/N_T+1/N_C)$ to be the \textbf{effective sample size}. And then let $\sigma^2$ be the \textbf{pooled variance} such that $\sigma^2/N_{E} = \sigma_T^2/N_T+\sigma_C^2/N_C$. With $\delta = \Delta/\sigma$, Z-statistics can be rewritten as
      \begin{align}\label{eq:zformula}
      \text{Z} = \frac{\delta}{\sqrt{\sigma^2/N_{E}}}.
      \end{align}
      $\delta$ is $\Delta$ scaled by pooled standard deviation and is called the \textbf{effect size}. Finally, define
    inherits: []
    depends_on: ['Appendix A, two-sample setup']
    readings: []
  - label: 'Equation (12)'
    kind: definition
    source: own
    statement: |
      \begin{align}
      \mu := E(\delta) = E(\Delta)/\sigma = (\tau_T-\tau_C)/\sigma
      \end{align}
      is the average treatment effect scaled by $\sigma$. When $\sigma$ is known, inference on $\tau_T-\tau_C$ and $\mu$ are equivalent. In Bayesian analysis it is common to define prior for $\mu$ as it is scaleless.
    inherits: []
    depends_on: ['Equation (11)']
    readings: []
  - label: 'Appendix B, prior model'
    kind: assumption
    source: own
    statement: |
      Recall $\mu$ is the average effect size. Under $H_0$, $\mu=0$. Under $H_1$, we assume a prior $\pi$ for $\mu$. For both cases we observe $\delta \sim N(\mu, 1/N_E)$. In addition, we assume a prior probability $p$ for $H_1$ being true, and also under $H_1$, $\pi \sim N(0,V^2)$ for some $V$. Our challenge is to learn both $p$ and $V$ without the need of subjectively assigning one.

      Here we take advantages of historical experiment results and use them to learn the prior. Suppose for a given metric, we have $N$ previously conducted tests with observed effect size and effective sample size $(\delta_i, N_{Ei}),i=1,\dots,N$. We have no idea which of those are from $H_0$ or $H_1$. Fitting the model to find MLE isn't straightforward, due to the fact that we don't know each $\delta_i$ belongs to $H_0$ or $H_1$. Fortunately, a solution for this type of hidden latent variable problem, called Expectation-Maximization, is well-known\citep{Dempster1977}. EM algorithm in our case reduces to a fairly intuitive form as the following.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Equation (13)'
    kind: result
    source: own
    statement: |
      \noindent Step I. If $p$ and $V$ are known, the posterior odds for each $\delta_i$ belonging to $H_1$ against $H_0$ have the simple form
      \begin{align}\label{eq:postodds}
      \frac{\phi(\delta_i;0, 1/N_{Ei}+V^2)}{\phi(\delta_i;0,1/N_{Ei})} \times \frac{p}{1-p}
      \end{align}
      where $\phi(x;\mu,\sigma^2)$ is the normal density with mean $\mu$ and variance $\sigma^2$. Convert posterior odds to $P_i:=P(H_1|\delta_i; p, V)$.
    inherits: []
    depends_on: ['Appendix B, prior model']
    readings: []
  - label: 'Equation (14)'
    kind: result
    source: own
    statement: |
      \noindent Step III. To update $V$, note that under $H_1$, $Var(\delta_i) = E(\delta_i^2) = V^2+E(1/N_{Ei})$. Although we don't know absolutely whether a $\delta_i$ belongs to $H_1$, we can use posterior $P_i$ in Step II as weights:
      \begin{align}\label{eq:updatev}
      V^2 = \text{WAvg}(\delta_i^2;P_i) - \text{WAvg}(1/N_{Ei}; P_i)
      \end{align}
      where $\text{WAvg}(x_i;w_i) = \sum w_i x_i/\sum w_i $. To avoid numerical issue that $V^2$ in \eqref{eq:updatev} can take negative value, we bound $V^2$ away from $0$ by a lower bound.
    inherits: []
    depends_on: ['Appendix B, prior model', 'Equation (13)']
    readings: []
  - label: 'Example 4'
    kind: result
    source: own
    statement: |
      Another critical assumption in Theorem~\ref{mainthm} is that the likelihood ratio has to be correctly calculated with all available observations, \textit{i.e.} the whole subpath $\bX_t$. In particular, we cannot cherry pick only those observations that favors one hypothesis. Here is another bad example which happens a lot in practice.
      \begin{ex}[Continuous Testing until Win]\label{ex:conttest} \ \newline
      With agile development and continuous A/B testing, a team can iteratively modifying and testing a feature until seeing a successful test result.
      \end{ex}
    inherits: []
    depends_on: []
    readings: []
  - label: 'Section 5, independent replications'
    kind: result
    source: own
    statement: |
      In NHST, even if the feature has no effect, there is still $\alpha$(typically 0.05) chance that the result could be statistically significant. This means for every 20 iterations, we might just declare a success without really having any true effect. This is like continuous monitoring, but the difference is that here each new test only uses its own data. Using Bayesian test, if we need to calculate the likelihood ratio up to the $t$-th test, we have to aggregate all the evidence together, not just looking at the last one. If all tests are independent replications of the same test, aggregating evidence in Bayes test is trivial, we just need to multiply likelihood ratio for each of the replications all together. This way even if we might have a few large likelihood ratio favoring $H_1$, but if $H_0$ is the ground truth there have to be more smaller likelihood ratios so the product is small. In fact it will converge to $0$ if we keep doing replication runs. In practice, since iteration runs are not exactly replications, it is still a challenge how we should properly aggregate evidence from multiple experiment runs together. Ignoring the prior runs can still result in more false discovery than nominally controlled. Technically this is the area of multiple testing and selection bias. See \citet{ludeng2016} for some preliminary results.
    inherits: []
    depends_on: ['Example 4', 'Equation (1)']
    readings:
      - choice: 'Which alternative the replications share'
        reading: 'H1 is either the point alternative of Section 3.1 or the composite alternative of Section 3.4 with one effect common to all replications'
        evidence: 'line 346 says independent replications of the same test and names no alternative; the paper uses both'
  - label: 'Table 1'
    kind: result
    source: own
    statement: |
      \begin{table}[hbt]
      \centering
      \caption{Impact of Early Stopping}
      \label{tbl:detail}
      \resizebox{0.47\textwidth}{!}{%
      \begin{tabular}{@{}llllll@{}}
                     &        &       &       & \multicolumn{2}{l}{Early Stop Rate} \\ \midrule
                     & Type-I & Power & FDR   & $H_1$            & $H_0$            \\ \midrule
      Fixed Horizon & 0.018  & 0.465 & 0.037 & NA               & NA               \\
      One-sided Stop & 0.060  & 0.599 & 0.09  & 59.5\%           & NA               \\
      Two-sided Stop & 0.060   & 0.598 & 0.09  & 64.9\%           & 65.0\%           \\ \bottomrule
      \end{tabular}
      }
      \end{table}

      Table~\ref{tbl:detail} shows the comparison of three simulation studies we did so far in terms of Type-I error, power and FDR. In the fixed horizon design, when we reject for BF>9, the Type-I error (proportion of false rejection among the null cases) is 0.018. This value increased to 0.06 when continuous monitoring/optional stopping is introduced. Because we are rejecting more, the power of the test is also improved from 0.465 to 0.599. (Power in two-sided test is 0.598, slightly smaller than in the one-sided test. We leave it to user to figure out why.) FDR in the finite horizon cases is only 0.037, smaller than the designed bound of 0.1. This is because in the finite horizon cases a lot of rejected cases at the end of the test are actually bearing a BF much larger than the threshold 9, see Figure~\ref{fig:bffix}. This suggests that in finite horizon test, using a BF cutoff to calculate FDR might be conservative, also see \citet{efron2012large} for the differences of local FDR and FDR. When optional stopping is introduced, FDR become 0.09, very close to the designed level. The small discrepancies here is due to over-shoot, $i.e.$ we stop once BF is larger than 9 but not exactly at 9. These over-shoots are reflected in Figure~\ref{fig:bfstop} where we found a few bars beyond the spike. In large sample scenario where each individual observation won't make a big change in BF, as in most A/B tests, we can think of the time series of $BF_t$ as continuous. In this case we can stop the test with a BF almost exactly equal to 9, and the FDR will be also almost exactly 0.1. We saw that FDR control in the fixed horizon setting is conservative because we are wasting sample sizes to collect evidence beyond what we really need, and with early stopping the waste is mitigated. The last two columns in Table~\ref{tbl:detail} shows the percentage of the simulated experiment with early stopping. We saw majority of the simulated runs stopped earlier. We also calculated that the average length of the simulated runs with early stopping is about 55, much smaller than the fixed horizon of $N=100$. Based on Table~\ref{tbl:detail}, one could argue that early stopping is always superior than the fixed horizon test, and should be recommended. More discussions are in Section~\ref{sec:compare}.
    inherits: []
    depends_on: []
    readings: []
symbols:
  - name: '\p_t, \q_t'
    meaning: 'macros for blackboard P_t and Q_t: the law of the data up to t under H0 and under H1 respectively'
  - name: '\bX_t, \xbar, \ybar, \indicator, \fcal'
    meaning: 'macros for bold X_t, X bar, Y bar, the indicator, and calligraphic F'
  - name: 'K, K'''
    meaning: 'K is a posterior odds value and K'' = K P(H0)/P(H1) the Bayes factor value (line 288); with prior odds 1:1 they agree'
  - name: 'tau, tau_T, tau_C'
    meaning: 'tau is the stopping time in Sections 1 and 4; tau_T and tau_C are group means in Appendix A'
  - name: 'N'
    meaning: 'maximum horizon in Sections 1 and 4, sample size in Section 3, number of historical tests in Appendix B'
  - name: 'delta'
    meaning: 'the known effect under H1 in Sections 3 and 6; the observed difference divided by the pooled standard deviation in the appendices'
  - name: 'sigma_T, sigma_C'
    meaning: 'called variances at line 400 but used as standard deviations (they are squared in the formulas)'
  - name: 'X_i, Y_i'
    meaning: 'control and treatment observations in Appendix A (line 396); Delta = Xbar - Ybar is control minus treatment as printed'
```

## Setting as formalized

- `P₀` and `P₁` are the laws of the whole data path under `H₀` and `H₁`, on any measurable space, and
  the filtration `ℱ t` is the information in the data `𝐗_t` seen by time `t`. Nothing is assumed about
  how observations depend on each other.
- `IsBayesFactor ℱ P₀ P₁ B` says that `B t ≥ 0` is a function of the data seen by `t` and
  `P₁(A) = E₀[1_A B t]` for every `A ∈ ℱ t`. Such a `B` exists when `P₁ ≪ P₀` on each `ℱ t`
  (`isBayesFactor_rnDeriv`), and `q_t(𝐗_t)/p_t(𝐗_t)` is one when the data have densities
  (`isBayesFactor_density`). `P₁ ≪ P₀` on the whole path is not needed, and usually fails for i.i.d.
  data.
- `τ : Ω → WithTop ℕ` is a stopping time in Mathlib's sense; `⊤` means the test never stops.
- `jointLaw ρ P₀ P₁` is the law of the pair (hypothesis, data path) when `H₁` has prior probability
  `ρ`, `0 ≤ ρ < 1`. `postOddsAt ρ B τ` is `ρ/(1 − ρ) · BF_τ`. Posteriors are Mathlib conditional
  expectations under `jointLaw`.
- `Optional.lean` keeps the elementary form on a finite path space (`bf`, a ratio of masses, and
  `calib`, a finite-sum proof of Theorem 1). The two-flip examples use it, and `isBayesFactor_finite`
  shows it is a special case.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (1) | posterior odds = prior odds × BF | correct | `IsBayesFactor.bayes_rule` |
| Example 1 | optional stopping is a stopping time | correct, with or without a horizon | `isStoppingTime_firstTime` |
| Theorem 1 | posterior odds are calibrated at `τ` | true; the proof covers atoms only (finding 1) | `IsBayesFactor.integral_stopped`, `IsBayesFactor.posterior_eq` |
| Eq. (2) | `P(H₁ \| PostOdds_τ)/P(H₀ \| PostOdds_τ) = PostOdds_τ` | as Theorem 1 | `IsBayesFactor.posterior_odds_eq` |
| Eq. (3) | `BF = exp(N δ(2x̄ − δ)/2)` | correct, also for the whole path | `eq_bf1`, `isBayesFactor_normal` |
| Eq. (4) | composite BF as a ratio of normal densities | correct; marginal law and closed form proved | `composite_bayes_factor` |
| §3.2 | stopping at `PostOdds ≥ K` gives FDR `≤ 1/(1+K)` | correct, for any stopping time | `IsBayesFactor.fdr_le` |
| Eq. (5) | `P(BF_τ = K \| H₁) = K P(BF_τ = K \| H₀)` | correct, but does not give Theorem 1 (finding 1) | `IsBayesFactor.atom_eq` |
| Eq. (6) | fixed-horizon likelihood-ratio identity | correct | `IsBayesFactor.atom_fixed_eq`, `isBayesFactor_density` |
| Eqs. (7), (8) | the identity on `{τ = t}` | correct | `IsBayesFactor.atom_time_eq`, `IsBayesFactor.atom_time_ratio` |
| §4 Important Remark | no i.i.d. needed | correct | `IsBayesFactor.change_of_measure` |
| Example 2 | re-analysis after a failed test is invalid | correct; two flips, any `3/4 < K < 9/4` | `Coin.reanalysis_counterexample` |
| Example 3 | choosing the stopping point after seeing all data is invalid | correct; two flips | `Coin.peek_counterexample` |
| §5, line 346 | multiply the likelihood ratios of replications | right for a point alternative only (finding 5) | `replications_mul`, `replications_composite_counterexample` |
| Eq. (10) | Bayesian boundary `\|√n x̄\| > C₂√n + C₃/√n` | one-sided (finding 2) | `bf1_boundary`, `bf1_boundary_abs_false` |
| §6 | composite boundary is `O(√log n)` | correct; the ratio to `√log n` tends to 1 | `bfComp_boundary`, `bfComp_boundary_order` |
| §6, line 361 | LIL and Bayes boundaries | misquoted (finding 4) | `lil_finitely_often`, `lil_infinitely_often`, `bayes_boundary_ge` |
| Eq. (11) | `Z = δ/√(σ²/N_E)` | `Z = δ√N_E` (finding 3) | `z_formula`, `z_formula_printed`, `z_formula_counterexample` |
| Eqs. (13), (14) | EM steps | correct by hand, with a remark on (14) | not formalized |

## Findings

### 1. The proof of Theorem 1 covers only atoms (minor)

*Basis: the general theorem is proved in Lean; that the printed proof has the gap is a reading of
Section 4.*

The proof rewrites the claim as `P(BF_τ = K' | H₁) = K' P(BF_τ = K' | H₀)` "for any `K` where
`P(PostOdds_τ = K) > 0`" (line 288). In the paper's setting the observations have Lebesgue densities,
and for normal data `BF_t` at a fixed `t` is a strictly monotone function of `x̄`, so every such event
has probability zero and eq. (2) must be read as a statement about conditional probabilities given a
random variable. The argument extends: apply the likelihood-ratio identity to `A ∩ {τ = t}` for every
event `A` seen at `τ`, and sum over `t`. That gives `P₁(A, τ < ∞) = E₀[BF_τ; A, τ < ∞]`
(`IsBayesFactor.change_of_measure`), hence `E₁[f] = E₀[f BF_τ]` (`integral_stopped`), and then
`P(H₁ | PostOdds_τ) = PostOdds_τ/(1 + PostOdds_τ)` almost surely (`posterior_eq`). The severity is minor
because the theorem is true and the paper's own tool fills the gap.

The theorem assumes `τ < ∞` almost surely. The change of measure and the FDR bound hold without it, on
the event that the test stops. The assumption is needed under both hypotheses: a futility rule "stop
when `BF_t ≤ 1/9`" can stop almost surely under `H₀` but, under `H₁`, with probability at most `1/9`,
since `P₁(τ < ∞) = E₀[BF_τ; τ < ∞] ≤ 1/9`. That application is a hand argument; the tests check it by
exact enumeration at truncated horizons for an i.i.d. coin
(`test_futility_rule_never_stops_with_prob_8_9`, `test_unbounded_tau_needs_no_finiteness`).

### 2. The Bayesian boundary in eq. (10) is one-sided (minor)

*Basis: Lean.*

Eq. (10) states the Bayesian rejection region for `H₀ : μ = 0` against `H₁ : μ = δ` as
`|√n x̄| > C₂√n + C₃/√n`. From eq. (3), for `δ > 0`, `BF > K` iff
`√N x̄ > (δ/2)√N + log K/(δ√N)` (`bf1_boundary`), with no absolute value; for `δ < 0` the region is the
mirror image (by hand). With `N = δ = K = 1` and `x̄ = −1` the printed condition holds but
`BF = e^{−3/2} < 1` (`bf1_boundary_abs_false`). The paper's point, a boundary of order `√n`, is
unaffected.

### 3. Eq. (11) has a spurious `σ` (minor)

*Basis: Lean.*

Appendix A defines `N_E = 1/(1/N_T + 1/N_C)`, `σ²/N_E = σ_T²/N_T + σ_C²/N_C`, and `δ = Δ/σ`, then
prints `Z = δ/√(σ²/N_E)`. Substituting `Δ = δσ` into `Z = Δ/√(σ²/N_E)` gives `Z = δ√N_E`
(`z_formula`); the printed form is `Z/σ` (`z_formula_printed`) and differs at `σ = 2`
(`z_formula_counterexample`). Appendix B uses the correct `δ ~ N(μ, 1/N_E)`, so nothing downstream
changes.

### 4. The law of the iterated logarithm in Section 6 (minor)

*Basis: Lean for the two halves of the law and the lower bound on the boundary; a hand argument plus
numerics, not Lean, for the claim that "larger than" can fail.*

Line 361 says that under `H₀`, `√n |x̄|` breaches `C √(log log n)` "infinitely often for any `C`". The
constant in the law is `√2`. For independent `N(0, 1)` data, almost surely, the boundary is crossed
infinitely often if `C < √2` (`lil_infinitely_often`) and only finitely often if `C > √2`
(`lil_finitely_often`). Both follow from PaperLib's Hartman–Wintner theorem.

The paper concludes that "any valid Bayes test will have a rejection boundary larger than
`O(√(log log n))`". What Theorem 1 gives is a lower bound of that order. If crossing `b n` always means
a Bayes factor of at least `K > 1`, then `b n > c √(log log n)` for infinitely many `n`, for every
`c < √2` (`bayes_boundary_ge`): otherwise the test would reject almost surely under `H₀`, while the
change of measure bounds that probability by `1/K`. Line 363 says "at least", which is right.

"Larger than" is not just unproved, I believe it is false. Take under `H₁` the prior on `μ` with
density proportional to `1/(|μ| L (log L)²)`, `L = log(1/|μ|)`, near zero (Robbins's mixture). It is a
proper prior, so Theorem 1 applies, and a Laplace approximation by hand puts its `BF = K` boundary at
`√(2 log log n) (1 + o(1))`. Numerically, for `K = 9`, the boundary divided by `√(2 log log n)` is
1.45, 1.51, 1.51, 1.48, 1.46, and 1.43 at `n = 10⁴, 10⁸, 10¹⁶, 10³², 10⁶⁴, 10¹²⁸`, while its ratio to
`√log n` falls from 1.01 to 0.28 (`test_robbins_boundary_is_loglog`). No Lean theorem covers this
example. The severity is minor: a wrong constant and "larger than" for "at least" in a remark.

### 5. Multiplying the likelihood ratios of replications (minor)

*Basis: Lean.*

Line 346 says that if all tests are independent replications of the same test, "we just need to multiply
likelihood ratio for each of the replications all together". For a point alternative this is right
(`replications_mul`, for any number of replications with any data). For the composite alternative of
Section 3.4 it is not, because the replications share an unknown effect and are dependent under `H₁`.
With `μ ~ N(0, 1)` and one observation in each of two replications, both equal to 0, each Bayes factor
is `1/√2`, the product is `1/2`, and the Bayes factor of the two together is `1/√3`
(`replications_composite_counterexample`). At `x₁ = x₂ = 2` the error goes the other way: product 3.69,
joint 8.31 (Python). The right aggregate updates the prior after each replication. This is a missing
hypothesis in a remark.

### 6. Nits

- Lines 141 and 157 say "rejecting `H₁` will expose us to a risk of a false rejection/discovery"; it is
  rejecting `H₀` whose error probability is `P(H₀ | Data) = 1/(K + 1)`.
- Line 235: "still using the same rejection criteria of BF > 1/K" should be `BF > K`.
- Appendix A takes `Y` as treatment and `X` as control, then defines `Δ = x̄ − ȳ`, control minus
  treatment. Eq. (12), `μ = E(Δ)/σ = (τ_T − τ_C)/σ`, therefore has the sign reversed. The appendix also
  calls `σ_T` and `σ_C` "variances" while using `σ²` as the variance.
- Section 3.2 states the rejection rule as "posterior odds no less than `K`" (line 221) and later, in
  the discussion of Table 1, as "BF>9" (line 252). The two differ when a Bayes factor can equal `K`, so
  the Lean version of Example 2 is stated for both.
- Line 359: "the chance that we observe `x̄` within `√n` neighborhood of `δ` is high" should be `1/√n`,
  as earlier in the same section.
- Section 3.4 says "under this `H₁`, `X_i ~ N(0, σ₀² + 1)`": true marginally, but the `X_i` are not
  independent under the mixture. Eq. (4) correctly uses `x̄ ~ N(0, σ₀² + 1/N)`.

### Checked and correct

**Section 6, `O(√log n)`.** For every prior variance `V² > 0` and threshold `K > 0`, the exact boundary
on `|√n x̄|` is `√((1 + a)/a (2 log K + log(1 + a)))`, `a = nV²`, and its ratio to `√log n` tends to 1
(`bfComp_boundary`, `bfComp_boundary_order`).

**Example 2.** The paper gives no numbers. The Lean instance: two flips, the fixed-horizon test at
`N = 2` with threshold `K`, then the proper rule `stop` (stop after a first heads) applied only to the
paths where the test failed. For every `3/4 < K < 9/4` the test rejects exactly two heads
(`BF₂ = 9/4`), whether it rejects on `BF₂ ≥ K` or `BF₂ > K`, and on the remaining paths
`P₁(selected, BF_τ = 3/2) = 3/16` but `(3/2) P₀(selected, BF_τ = 3/2) = 3/8`. With prior odds 1:1 the
posterior odds on the selected event are 3/4, not the reported 3/2. For `3/4 < K < 3/2` (`K = 1`, say)
`stop` is continuous monitoring at the same `K` (`Coin.stop_eq_one_iff`). The bounds on `K` matter: at
`K = 9/4` with strict rejection the test rejects nothing, no path is dropped, and calibration holds
(Python `test_reanalysis_boundary_thresholds`).

**Example 3.** The paper's rule is "collect all the data up to `N`, then find the best checkpoint `t`".
On two flips with checkpoints `t ∈ {1, 2}`, the checkpoint with the largest Bayes factor is `t = 1`
exactly when the second flip is tails, with no ties (`Coin.peek_argmax`), so the Lean rule `peek` is
that rule. It is not a stopping time, and
`P(BF_τ = 3/2 | H₁) = 3/16 ≠ 3/8 = (3/2) P(BF_τ = 3/2 | H₀)` (`Coin.peek_counterexample`). An example that
a practice can fail needs only one instance; nothing is proved for general `N` or other laws.

**By hand.** Eq. (13), and the moment identity `E δ² = V² + 1/N_E` behind eq. (14). Eq. (14) is a moment
update; it is the exact M-step only when all the `N_Ei` are equal, and the paper claims only that the
likelihood increases "with high probability".

**Table 1 (numerical).** The exact values for the fixed-horizon design (Type-I error 0.0179, power
0.4607, FDR 0.0375) and a grid recursion for the one-sided design (0.0588, 0.5954, 0.0899) agree with
the simulated 0.018, 0.465, 0.037 and 0.060, 0.599, 0.09 (`test_continuous_monitoring_normal_data`). The
two-sided row was recomputed only by the reviewer's script.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 1, eqs. (1), (2), (5) to (8), §3.2, Important Remark | `IsBayesFactor`: `BF_t` is a finite likelihood ratio of `P₁` to `P₀` on `ℱ t` | without `P₁ ≪ P₀` on `ℱ t` there is no finite Bayes factor | implied by the setting (line 294 uses `dQ_t/dP_t`); discharged for normal data (`isBayesFactor_normal`), for densities (`isBayesFactor_density`), and on finite spaces |
| Eq. (6), `eq_6_density` | densities are measurable and nonnegative, and `q_t = 0` where `p_t = 0` | as above | regularity |
| Theorem 1, eqs. (2), (5) | `τ < ∞` almost surely under `P₀` and under `P₁` | mass can escape under one hypothesis only (finding 1) | stated in the paper ("finite almost surely"); the two laws are made explicit |
| Theorem 1, eqs. (1), (2), §3.2 | `0 ≤ ρ < 1` | prior odds must be finite | implied by the setting |
| §3.2 | `K ≥ 0` | the bound `1/(1 + K)` | implied: `K` is a value of the posterior odds |
| Eq. (8) | the denominator is not zero | the printed ratio | regularity |
| Eq. (3) | `N ≠ 0`; independent `N(0, 1)` or `N(δ, 1)` data for the path form | the model of Section 3.1 | stated in the paper |
| Eq. (4) | `M ~ N(0, s²)` independent of i.i.d. `N(0, 1)` errors, `N > 0` | the model of Section 3.4 | stated in the paper |
| §5, replications | a fixed law under `H₁` | a shared random effect makes replications dependent | omitted by the paper (finding 5) |
| Eq. (10) | `δ > 0`, `K > 0`, `N > 0` | the sign of `δ` sets the side | sign omitted by the paper (finding 2) |
| §6, LIL boundary | `C < √2` (or `C > √2`); `K > 1` | the constant in the law; at `K ≤ 1` the bound `1/K` is empty | omitted by the paper (finding 4) |
| Eq. (11) | `N_E > 0` | the effective sample size | implied by the setting |

## What is not formalized, and why

- Eq. (9) is the definition of the NHST region, and eq. (12) the definition of `μ`.
- Eqs. (13) and (14) and the EM algorithm of Appendix B: checked by hand.
- Example 4: a multiple-testing caveat with no mathematical claim. The advice after it is finding 5.
- Table 1 and the figures: simulation output.
- The Robbins mixture of finding 4: a hand argument and numerics.
- Not checked: the figures, the claim that the posterior is consistent (line 340), and results cited
  from other papers.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-24-deng-lu-chen-rederive.txt`,
`2026-12-24-deng-lu-chen-fixes.txt`, and `2026-12-24-deng-lu-chen-fixes-2.txt`.

| Ingredient | Verdict | Where, and how it is used |
|---|---|---|
| Change of measure at a stopping time | partial | `MeasureTheory.trim_stoppingTime_eq_withDensity` (`Statlib/ForMathlib/Probability/Process/Stopping.lean:47`) has densities on each `ℱ n` but needs `τ : Ω → ℕ`, finite everywhere. `setIntegral_stoppedValue_condRNProcess_eq_withDensity` (`PaperLib/Statistics/Sequential/Ville.lean:648`) allows any `τ`, but gives `P₁` itself only when `P₁ ≪ P₀` on the whole path, which fails for i.i.d. normal data. `IsLogLRProcess.measure_stoppedEvent` (`ExperimentLib/Statistics/Sequential/LikelihoodRatio.lean:101`) needs a strictly positive density. `change_of_measure` needs all three relaxed (infinite `τ`, absolute continuity at each time only, Bayes factors that can be 0), so it is proved here |
| Likelihood ratio of i.i.d. observations along the filtration | present | `isLogLRProcess_walk` (`ExperimentLib/Statistics/Sequential/LikelihoodRatio.lean`), used by `isBayesFactor_normal` |
| Hartman–Wintner law, both halves | present | `iIndepFun.ae_eventually_abs_sum_range_le` and `iIndepFun.ae_frequently_sum_range_ge` (`PaperLib/Probability/Concentration/HartmanWintner/Bounds.lean:1077, 1150`), used by `lil_finitely_often` and `lil_infinitely_often` |
| Sum of independent normals | present | `gaussianReal_add_gaussianReal_of_indepFun` (`Mathlib/Probability/Distributions/Gaussian/Real.lean:653`), used by `composite_bayes_factor` |
| `N(δ, 1)` as an exponential tilt of `N(0, 1)` | partial | the same computation is private in `PaperLib/Statistics/Asymptotic/Contiguity/LeCamFirst.lean:457`; `gaussianReal_eq_withDensity_std` follows it |
| Finite products of measures with densities | present | `TauCeti.pi_withDensity` (`TauCeti/MeasureTheory/Measure/PiWithDensity.lean:83`), used by `replications_mul` |
| Normal mixture in closed form | present | `gauss_mixture_closed_form` (`ExperimentLib/Statistics/Sequential/NormalMixture.lean`), used by the replication counterexample |
| Posterior odds or Bayesian false discovery rate at a stopping time | absent | terms "optional stopping", "Bayes factor", "posterior odds", "false discovery rate"; the hits read are unrelated (frequentist FDR, Thompson sampling, the Bayesian t-test as an e-value). Titles were screened; not every file was read |
| Boundary of Robbins's mixture | absent | terms "Robbins", "mixture prior", "mixture boundary", "iterated logarithm"; titles screened |

## Statement grades

The first grades came from a reviewer who read only the Lean. After the generalization the grades and
back-translations of the new and changed statements were rewritten by the agent that made the change.
A separate reader (2026-12-24) checked them and agreed with each grade.

```yaml
- alias: "eq_1"
  label: "Equation (1)"
  grade: "matched"
  back_translation: |
    For probability laws P0 and P1 on any space, a filtration F, a Bayes factor process B along it,
    0 <= rho < 1, and any fixed time t: under the joint law of (hypothesis, path) with prior P(H1) =
    rho, almost surely P(H1 | F_t)/P(H0 | F_t) = rho/(1 - rho) * B_t.
- alias: "example_1"
  label: "Example 1"
  grade: "matched"
  back_translation: |
    For any filtration F and events S_t in F_t, t = 0, 1, 2, ..., let T be the first t at which S_t
    happens, infinity if none does. T is a stopping time, and so is min(T, N) for every N.
- alias: "thm_1"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    Setting: any measurable space, a filtration F, laws P0 and P1, and B_t >= 0 that is
    F_t-measurable with P1(A) = E0[1_A B_t] for all A in F_t (a likelihood ratio at each time); tau
    is a stopping time with values in {0, 1, ...} or infinity, and tau is finite almost surely under
    P0 and under P1. For every real f measurable with respect to F_tau, E1[f] = E0[f B_tau] (Bochner
    integrals, both 0 if f is not P1-integrable).
- alias: "thm_1_cond"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    Setting: any measurable space, a filtration F, laws P0 and P1, and B_t >= 0 that is
    F_t-measurable with P1(A) = E0[1_A B_t] for all A in F_t (a likelihood ratio at each time); tau
    is a stopping time with values in {0, 1, ...} or infinity, and tau is finite almost surely under
    P0 and under P1, both probability laws, and 0 <= rho < 1. Let O = rho/(1 - rho) * B_tau. Under
    the joint law of (hypothesis, path) with P(H1) = rho, almost surely P(H1 | sigma(O)) = O/(1 + O)
    and P(H0 | sigma(O)) = 1/(1 + O).
- alias: "eq_2"
  label: "Equation (2)"
  grade: "matched"
  back_translation: |
    Setting: any measurable space, a filtration F, laws P0 and P1, and B_t >= 0 that is
    F_t-measurable with P1(A) = E0[1_A B_t] for all A in F_t (a likelihood ratio at each time); tau
    is a stopping time with values in {0, 1, ...} or infinity, and tau is finite almost surely under
    P0 and under P1, both probability laws, and 0 <= rho < 1. With O = rho/(1 - rho) * B_tau, almost
    surely under the joint law P(H1 | sigma(O))/P(H0 | sigma(O)) = O.
- alias: "eq_3"
  label: "Equation (3)"
  grade: "matched"
  back_translation: |
    For real N != 0, x, and delta: exp(-(x - delta)^2/(2/N))/exp(-x^2/(2/N)) = exp((N/2) delta (2x -
    delta)). The two normal densities share their constant, which the display also leaves out.
- alias: "eq_3_path"
  label: "Equation (3)"
  grade: "matched"
  back_translation: |
    Let X_0, X_1, ... be independent N(0, 1) under P0 and independent N(delta, 1) under P1. Then for
    every n, exp((n/2) delta (2 xbar_n - delta)) is the likelihood ratio of P1 to P0 on the
    sigma-field of the first n observations.
- alias: "eq_4"
  label: "Equation (4)"
  grade: "matched"
  back_translation: |
    Let M ~ N(0, s2) be independent of i.i.d. N(0, 1) variables e_i, and N >= 1. The mean of M + e_i
    over i < N has law N(0, s2 + 1/N). That law has density g(x; s2 + 1/N)/g(x; 1/N) with respect to
    N(0, 1/N), g(x; v) the centered normal density with variance v. This ratio equals exp(N x^2
    a/(2(1 + a)))/sqrt(1 + a), a = N s2.
- alias: "sec_3_2_fdr"
  label: "Section 3.2, FDR bound"
  grade: "matched"
  back_translation: |
    Setting: any measurable space, a filtration F, laws P0 and P1, and B_t >= 0 that is
    F_t-measurable with P1(A) = E0[1_A B_t] for all A in F_t (a likelihood ratio at each time); tau
    is a stopping time with values in {0, 1, ...} or infinity, and tau may be infinite, P0 and P1
    are probability laws, 0 <= rho, rho < 1, and K is nonnegative. With O = rho/(1 - rho) * B_tau,
    under the joint law P(H0, tau finite, O >= K)/P(tau finite, O >= K) <= 1/(1 + K), the ratio read
    as 0 when the denominator is 0.
- alias: "eq_5"
  label: "Equation (5)"
  grade: "matched"
  back_translation: |
    Setting: any measurable space, a filtration F, laws P0 and P1, and B_t >= 0 that is
    F_t-measurable with P1(A) = E0[1_A B_t] for all A in F_t (a likelihood ratio at each time); tau
    is a stopping time with values in {0, 1, ...} or infinity, and tau is finite almost surely under
    P0 and under P1. For every real K, P1(B_tau = K) = K P0(B_tau = K), and if P0(B_tau = K) != 0
    then P1(B_tau = K)/P0(B_tau = K) = K.
- alias: "eq_6"
  label: "Equation (6)"
  grade: "matched"
  back_translation: |
    For a Bayes factor process B, every fixed t, and every real K: P1(B_t = K) = K P0(B_t = K).
- alias: "eq_6_density"
  label: "Equation (6)"
  grade: "regularity"
  back_translation: |
    Suppose F_t is generated by data D_t, which have measurable nonnegative densities p_t under P0
    and q_t under P1 with respect to a common measure, with q_t = 0 almost everywhere that p_t = 0.
    Then q_t(D_t)/p_t(D_t) is a Bayes factor process: P1(A) = E0[1_A q_t(D_t)/p_t(D_t)] for every A
    in F_t.
- alias: "eq_7"
  label: "Equation (7)"
  grade: "matched"
  back_translation: |
    Setting: any measurable space, a filtration F, laws P0 and P1, and B_t >= 0 that is
    F_t-measurable with P1(A) = E0[1_A B_t] for all A in F_t (a likelihood ratio at each time); tau
    is a stopping time with values in {0, 1, ...} or infinity, and tau may be infinite. For every t
    and real K, P1(B_t = K, tau = t) = K P0(B_t = K, tau = t).
- alias: "eq_8"
  label: "Equation (8)"
  grade: "regularity"
  back_translation: |
    Setting: any measurable space, a filtration F, laws P0 and P1, and B_t >= 0 that is
    F_t-measurable with P1(A) = E0[1_A B_t] for all A in F_t (a likelihood ratio at each time); tau
    is a stopping time with values in {0, 1, ...} or infinity, and tau may be infinite. For every t
    and real K with P0(B_tau = K, tau = t) != 0, P1(B_tau = K, tau = t)/P0(B_tau = K, tau = t) = K.
- alias: "sec_4_remark"
  label: "Section 4, Important Remark"
  grade: "matched"
  back_translation: |
    Setting: any measurable space, a filtration F, laws P0 and P1, and B_t >= 0 that is
    F_t-measurable with P1(A) = E0[1_A B_t] for all A in F_t (a likelihood ratio at each time); tau
    is a stopping time with values in {0, 1, ...} or infinity, and tau may be infinite. For every
    event A in F_tau, P1(A, tau < infinity) = E0[B_tau; A, tau < infinity]. No independence,
    identical distribution, or density is assumed.
- alias: "example_2"
  label: "Example 2"
  grade: "matched"
  back_translation: |
    Two flips, H0 fair and H1 independent 3/4-coins; stop = 1 if the first flip is heads, else 2 (a
    stopping time). For every 3/4 < K < 9/4, restricting to the paths on which BF_2 < K (also with
    BF_2 <= K): P1(selected, BF_stop = 3/2) = 3/16 but (3/2) P0(selected, BF_stop = 3/2) = 3/8. So
    at prior odds 1:1 the posterior odds given the selected data and BF_stop = 3/2 are 3/4, not 3/2.
- alias: "example_3"
  label: "Example 3"
  grade: "matched"
  back_translation: |
    On the same two flips, peek = 1 if the second flip is tails, else 2, is on every path the unique
    maximizer of BF_t over t in {1, 2}. It is not a stopping time, P1(BF_peek = 3/2) = 3/16, and
    (3/2) P0(BF_peek = 3/2) = 3/8.
- alias: "sec_5_replications"
  label: "Section 5, independent replications"
  grade: "repair"
  back_translation: |
    Let nu_i and nu'_i, i < m, be probability laws of the data of replication i under H0 and H1,
    with nu'_i of density L_i >= 0 with respect to nu_i. Then the product of the nu'_i has density
    prod_i L_i(x_i) with respect to the product of the nu_i. The added hypothesis is that the
    replications are independent under a single law nu'_i for H1, a point alternative.
- alias: "sec_5_replications_counterexample"
  label: "Section 5, independent replications"
  grade: "counterexample"
  back_translation: |
    For x in R^m let BF(x) be the integral over mu ~ N(0, 1) of prod_i exp(mu x_i - mu^2/2), the
    Bayes factor of N(mu, 1) observations with common mean mu against mu = 0. Then BF(0) = 1/sqrt 2,
    BF(0, 0) = 1/sqrt 3, and BF(0, 0) != BF(0) * BF(0).
- alias: "eq_10"
  label: "Equation (10)"
  grade: "repair"
  back_translation: |
    For N > 0, delta > 0, K > 0, and real x: K < exp((N/2) delta (2x - delta)) iff (delta/2) sqrt N
    + log K/(delta sqrt N) < sqrt N x.
- alias: "eq_10_counterexample"
  label: "Equation (10)"
  grade: "counterexample"
  back_translation: |
    There are N, delta, K > 0 and x (N = delta = K = 1, x = -1) with (delta/2) sqrt N + log K/(delta
    sqrt N) < |sqrt N x| and exp((N/2) delta (2x - delta)) < K.
- alias: "sec_6_composite"
  label: "Section 6, composite boundary"
  grade: "side result"
  back_translation: |
    For a > 0, K > 0, and real z2: K < exp(z2 a/(2(1 + a)))/sqrt(1 + a) iff ((1 + a)/a)(2 log K +
    log(1 + a)) < z2. The exact boundary; it states no order in n.
- alias: "sec_6_composite_order"
  label: "Section 6, composite boundary"
  grade: "matched"
  back_translation: |
    For fixed V2 > 0 and real K (log K is the Lean logarithm, so K > 0 is the case meant), sqrt(((1
    + n V2)/(n V2)) (2 log K + log(1 + n V2)))/sqrt(log n) tends to 1 as n tends to infinity.
- alias: "sec_6_lil_counterexample"
  label: "Section 6, LIL boundary"
  grade: "counterexample"
  back_translation: |
    Let X_i be independent N(0, 1). For every C > sqrt 2, almost surely C sqrt(log log n) < sqrt n
    |xbar_n| does not hold for infinitely many n.
- alias: "sec_6_lil"
  label: "Section 6, LIL boundary"
  grade: "repair"
  back_translation: |
    Let X_i be independent N(0, 1). For every C < sqrt 2, almost surely C sqrt(log log n) < sqrt n
    |xbar_n| for infinitely many n.
- alias: "sec_6_lil_boundary"
  label: "Section 6, LIL boundary"
  grade: "repair"
  back_translation: |
    Let X_i be independent N(0, 1) under P0 and B a Bayes factor process of a probability law Q
    against P0 along any filtration. Suppose K > 1 and, for every n, sqrt n |xbar_n| > b_n implies
    B_n >= K. Then for every c < sqrt 2, c sqrt(log log n) < b_n for infinitely many n.
- alias: "eq_11"
  label: "Equation (11)"
  grade: "repair"
  back_translation: |
    For real delta and sigma, N_E > 0: delta sigma/sqrt(sigma^2/N_E) = delta sqrt(N_E) (Z with Delta
    = delta sigma substituted).
- alias: "eq_11_printed"
  label: "Equation (11)"
  grade: "side result"
  back_translation: |
    For real delta and sigma, N_E > 0: delta/sqrt(sigma^2/N_E) = (delta
    sigma/sqrt(sigma^2/N_E))/sigma, so the printed expression is Z/sigma.
- alias: "eq_11_counterexample"
  label: "Equation (11)"
  grade: "counterexample"
  back_translation: |
    1/sqrt(2^2/1) != 1*2/sqrt(2^2/1): at delta = 1, sigma = 2, N_E = 1 the printed expression is 1/2
    and Z is 1.
```

## Proof sketches

```yaml
- label: "Equation (1)"
  sketch: |
    `IsBayesFactor.bayes_rule` is `posterior_of_le` and `posterior_null_of_le` at the constant
    stopping time `t`, with the conditioning σ-algebra taken to be all of `ℱ t`. The two posteriors
    are `O/(1 + O)` and `1/(1 + O)` with `O = ρ/(1 − ρ) BF_t`, and their ratio is `O`.
- label: "Example 1"
  sketch: |
    `firstTime S ω ≤ n` holds exactly when some `S t` with `t ≤ n` contains `ω`
    (`firstTime_le_iff`). That is a finite union of events in `ℱ n`, so the first time is a stopping
    time. The minimum with the constant `N` is one as well. No horizon is needed.
- label: "Theorem 1"
  sketch: |
    Cut the event `A ∈ ℱ_τ` along the times `τ = t`. On each piece `BF_τ = BF_t` and the piece lies
    in `ℱ t`, so the likelihood-ratio identity at `t` applies; summing over the countably many `t`
    gives `P₁(A, τ < ∞) = E₀[BF_τ; A, τ < ∞]` (`change_of_measure`). With `τ` finite almost surely
    this makes `BF_τ` the density of `P₁` on `ℱ_τ`, which is `integral_stopped`. For the posterior,
    `posterior_eq` checks the defining property of conditional expectation under the joint law: for
    an event `A` determined by `PostOdds_τ`, both sides integrate to `ρ P₁(A)`, because `ρ BF_τ = (1
    − ρ) PostOdds_τ`. The printed proof does the first step only for the events `{BF_τ = K}` of
    positive probability, which is why it does not cover continuous data.
- label: "Equation (2)"
  sketch: |
    `posterior_odds_eq` divides the two posteriors of `posterior_eq`, `O/(1 + O)` and `1/(1 + O)`
    with `O = PostOdds_τ ≥ 0`. The quotient is `O` almost surely.
- label: "Equation (3)"
  sketch: |
    `eq_bf1` turns the quotient of the two exponentials into the exponential of a difference and
    simplifies the exponent. For the path version, each observation contributes a factor `exp(δx −
    δ²/2)`, the density of `N(δ, 1)` with respect to `N(0, 1)`. By independence the likelihood ratio
    of the first `n` observations is the product (`isLogLRProcess_walk`), which is `exp(n δ(2x̄ −
    δ)/2)`.
- label: "Equation (4)"
  sketch: |
    Write the sample mean as `M` plus the mean of the errors. The errors sum to `N(0, N)` by
    induction, so their mean is `N(0, 1/N)`, and adding the independent `M ~ N(0, s²)` gives `N(0,
    s² + 1/N)`. The Bayes factor of the sample mean is then the ratio of two centered normal
    densities. Combining the constants and exponents gives the closed form (`bfComp_eq`).
- label: "Section 3.2, FDR bound"
  sketch: |
    Apply the change of measure to the rejection event `R = {τ < ∞, PostOdds_τ ≥ K}`. On `R`, `ρ
    BF_τ ≥ (1 − ρ) K`, so `P(H₁, R) ≥ K P(H₀, R)`. Adding `P(H₀, R)` to both sides and dividing
    gives `P(H₀ | R) ≤ 1/(1 + K)`. No finiteness of `τ` is used.
- label: "Equation (5)"
  sketch: |
    `{BF_τ = K}` is an event seen at `τ`, and `BF_τ` is the constant `K` on it. The change of
    measure at `τ` then gives `P₁ = K P₀` for it, and dividing gives the printed ratio when `P₀` is
    not zero.
- label: "Equation (6)"
  sketch: |
    `atom_fixed_eq` applies the likelihood-ratio identity at `t` to `{BF_t = K}`, where `BF_t` is
    constant, as the paper does. `isBayesFactor_density` supplies the identity from densities: for
    `A = {D_t ∈ S}`, integrating `(q/p) p` over `S` gives `∫_S q = P₁(A)`, since `q = 0` where `p =
    0`.
- label: "Equation (7)"
  sketch: |
    `{BF_t = K, τ = t}` lies in `ℱ t` because `τ` is a stopping time, and `BF_τ = BF_t = K` on it.
    The change of measure gives the product identity.
- label: "Equation (8)"
  sketch: |
    On `{τ = t}` the stopped value `BF_τ` is `BF_t`, so the event is the one in Equation (7). Divide
    that identity by the `H₀` probability, assumed not zero.
- label: "Section 4, Important Remark"
  sketch: |
    `change_of_measure` is the first half of the proof of Theorem 1. It uses only that `B t` is the
    likelihood ratio on `ℱ t` for each `t` and that `τ` is a stopping time. Independence, identical
    distribution, and densities never enter, and neither does finiteness of `τ`.
- label: "Example 2"
  sketch: |
    Two flips, fair under `H₀` and `3/4` heads under `H₁`, with the rule `stop` (stop after a first
    heads). For `3/4 < K < 9/4` the only path where the fixed-horizon test failed and `BF_stop =
    3/2` is heads then tails, under either `≥` or `>` rejection. Its masses are `3/16` under `H₁`
    and `1/4` under `H₀`, so the odds are `3/4`, not the reported `3/2`.
- label: "Example 3"
  sketch: |
    On the same coin, `peek` stops after the first flip when the second is tails, which is the
    checkpoint in `{1, 2}` with the largest Bayes factor (`peek_argmax`). It is not a stopping time
    (`peek_not_isStoppingTime`, by `decide`). Enumeration gives `P₁(BF = 3/2) = 3/16` against `(3/2)
    P₀(BF = 3/2) = 3/8`.
- label: "Section 5, independent replications"
  sketch: |
    For a point alternative the data of all replications have product laws under both hypotheses,
    and a product of measures with densities has the product of the densities
    (`TauCeti.pi_withDensity`). For the composite alternative take `μ ~ N(0, 1)` and all
    observations equal to 0. The Bayes factor of `m` of them is `E[exp(−mμ²/2)] = 1/√(1 + m)`, so
    two replications give `1/√3`, not `(1/√2)² = 1/2`. The printed rule fails because the shared `μ`
    makes the replications dependent under `H₁`.
- label: "Equation (10)"
  sketch: |
    `bf1_boundary` takes logarithms and writes the difference between `√N x̄` and the threshold as
    `(log BF − log K)/(δ √N)`, whose sign is that of the numerator when `δ > 0`. The printed
    absolute value fails: at `N = δ = K = 1`, `x̄ = −1` the two-sided condition holds but `BF =
    e^(−3/2) < 1` (`bf1_boundary_abs_false`). The repair drops the absolute value.
- label: "Section 6, composite boundary"
  sketch: |
    `bfComp_boundary` takes logarithms of the closed form and solves for `z²`, giving the threshold
    `(1 + a)/a (2 log K + log(1 + a))` with `a = nV²`. For the order, write `log(1 + nV²) = log n +
    log(1/n + V²)`. The second term converges, `2 log K` is constant, and `(1 + a)/a → 1`, so the
    threshold divided by `log n` tends to 1, and so does its square root.
- label: "Section 6, LIL boundary"
  sketch: |
    The Hartman–Wintner theorem for standard normal sums gives both halves of the law with constant
    `√2`: above it the boundary is crossed only finitely often, which refutes "for any `C`", and
    below it infinitely often. For the boundary of a Bayes test, suppose `b n ≤ c √(log log n)` from
    some `n` on, with `c < √2`. Then the test almost surely rejects at some time under `H₀`. But at
    the first time the Bayes factor reaches `K`, the change of measure gives `1 ≥ P₁(τ < ∞) ≥ K P₀(τ
    < ∞) = K`, a contradiction for `K > 1`. This shows "at least of order", not the printed "larger
    than".
- label: "Equation (11)"
  sketch: |
    `z_formula` simplifies `√(σ²/N_E)` to `σ/√N_E`, so `δσ/√(σ²/N_E) = δ√N_E`. The printed
    `δ/√(σ²/N_E)` is that quantity divided by `σ` (`z_formula_printed`), and at `δ = 1`, `σ = 2`,
    `N_E = 1` the two differ, `1/2` against `1` (`z_formula_counterexample`).
```

## Verification

- Lean: `ExperimentLib.Papers.DengLuChen.Paper` builds, and `scripts/axcheck.sh DengLuChen` passes for
  all 48 aliases (axioms, vacuity probe, witnesses).
- Witnesses apply the theorems to concrete models: normal data in the paper's Section 3.2 design,
  one-sided (`δ = 0.2`, stop at `BF_t ≥ 9` or `N = 100`), and two coin flips for the identities about
  single values of the Bayes factor, where the event has `H₀` probability `1/2`.
- Mirror test: 123 tests pass. The enumerations are exact; the normal formulas, the monitoring
  recursion, and the Robbins boundary are numerical.
- Review (2026-12-24): one reviewer re-derived the findings from the LaTeX and another back-translated
  the Lean. The review led to findings 4 and 5, the general Theorem 1, the marginal law in eq. (4), and
  the limit in Section 6. A separate reader then checked the statements
  written after the review.
