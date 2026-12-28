# Proof check: Dimmery, Bakshy & Sekhon, "Shrinkage Estimators in Online Experiments" (arXiv:1904.12918)

Lean: `ExperimentLib/Papers/DimmeryBakshySekhon/` (namespace
`ExperimentLib.DimmeryBakshySekhon`; the index is
`ExperimentLib.DimmeryBakshySekhon.Paper`). It has no `sorry`. `scripts/axcheck.sh` on every
`Paper.lean` alias shows only `propext`, `Classical.choice`, and `Quot.sound`. The glob
`ExperimentLib.Papers.DimmeryBakshySekhon.+` in `lakefile.toml` builds it. Python mirror:
`tests/test_exact_dimmery_bakshy_sekhon.py` (exact `Fraction` checks of the algebra and of the
examples, plus quadrature and seeded Monte Carlo checks marked numerical). Linear: JRN-681.

Source: arXiv v1 (2019-04-29, the only version; KDD 2019), LaTeX source, arXiv non-exclusive
distribution licence 1.0, so the paper is ineligible for formal-papers. A copy and `SOURCE.md` are
in `~/data/experiment-lib/papers/1904.12918/`. Zotero `I77MMC3Z`. The paper has no
numbered theorems. Its displays are numbered consecutively in the PDF: (1) the estimator, (2) and
(3) variance estimators, then Appendix A's (4) posterior, (5) marginal, (6) empirical Bayes
estimator, and (7) naive variance, and Appendix B's (8) hyperparameter posterior, (9) posterior
variance, (10) and (11) its two terms.

Read from: LaTeX source. The outline backfill read `src/template.tex` (arXiv v1) on 2026-12-24, and
the review and the fixes of the same day used the same file. The original check also read the
LaTeX. Finding 3 also uses the figure file, and Finding 6 the KDD proceedings PDF.

## Summary

The main finding is a wrong symbol in the variance formula the paper recommends (major). Eq. (3)
prints `ξₖ s²/K` as its middle term. The appendix derivation it cites gives `ξₖ σₖ²/K` (Eq. (9)), and
Lean proves that derivation from the hierarchical posterior. The slip changes the interval a reader
computes, in both directions. With four arms, `σ = 1`, and sample means `(−0.1, 0, 0, 0.1)`, Eq. (3)
gives a variance of `1/40` for arm 1 where Eq. (9) gives `27/100`, and `1/200` for a middle arm where
Eq. (9) gives `1/4`. When the cap on `ξ` does not bind, the printed formula is too large instead. In
simulations with `σ = 1` the average coverage of the printed interval stayed at or above 95.7%, so
its usual effect is intervals that are too wide.

The paper's guarantee that Eq. (1) is "more accurate than the naïve estimator" holds in the setting
where it is made (moderate). §2 assumes a common variance and says unequal variances "will not be
addressed here". With a common `σ` and `K ≥ 4`, Lean proves strictly smaller compound MSE than the
sample means for every `μ` (`js_risk_lt`). Eq. (1) is nevertheless printed with an arm-specific `σₖ`
and applied to experiments whose arms differ in size. Read that way it has no guarantee: a 20-arm
instance has compound MSE above `8/5` against `1 + 19·10⁻⁶` for the sample means
(`cx_not_dominate`).

Three minor findings. At `K = 3` Eq. (1) is the sample mean, so §3.1's "so long as there are three
arms" is off by one. Appendix A's `E[(K − 3)/s²] = 1/τ²` and Appendix B's claim that the posterior is
proper both need `K ≥ 4`, which is not stated; at `K = 3` the first reads `0 = 1/τ²` and the second
posterior has infinite mass. §2's consistency argument assumes `(K − 3)/s²` converges to a constant,
which fails when all true means are equal; consistency still holds, by a bound that needs no such
step.

The other displays, Eqs. (2) and (4) to (7), (9) to (11), the mixture view, and the alternative prior,
are proved. The sequential results (§3.2, Thompson sampling) are simulations with no theorem, and the
bandit uses a beta prior fitted to the arm means, not Eq. (1).

## Setting as formalized

- **Data.** `K` arms indexed by a `Fintype ι`; observed means `m : ι → ℝ` (or
  `y : EuclideanSpace ℝ ι`). Squared standard errors `σ2 : ι → ℝ`, known.
- **Estimator.** `mbar`, `s2 = ∑ₖ (mₖ − m̄)²`, `xi σ2 m k = min (σ2 k (K − 3)/s2 m) 1`, and
  `js σ2 m k = m̄ + (1 − ξₖ)(mₖ − m̄)`, exactly Eq. (1). Lean's `x / 0 = 0` makes `ξ = 0` when
  `s² = 0`, where every arm equals `m̄` and `ξ` is irrelevant. Appendix A's estimators have a common
  `σ²`: `ebRaw` is Eq. (6), with `ξ` not capped, and `ebPos` caps it.
- **Sampling model.** `m ~ multivariateGaussian μ (σ² • 1)` for the dominance theorem and
  `multivariateGaussian μ (diagonal σ2)` for the counterexample. Loss is compound squared error
  `∑ₖ (m̂ₖ − μₖ)²`, the paper's "compound mean squared error".
- **Hierarchical posterior.** With `l = τ⁻²`: `l ~ ν`, then `μ | l ~ N(m̄, 1/(K l))` (`muKernel`),
  then `μₖ | μ, l ~ N(μ + (1 − σ²l)(mₖ − μ), (1 − σ²l)σ²)` (`armKernel`). `armPost ν` is the resulting
  law of `μₖ`. `truncGamma` is the Gamma law restricted to `l ≤ 1/σ²`, that is `τ² ≥ σ²`.

## Paper outline

Statements are copied from `src/template.tex` by line range, with comment lines dropped.

```yaml
estimand: "the arm means mu_k = E[y_i(k)], k = 1, ..., K"
settings:
  sampling:
    random: "the arm sample means m_k"
    fixed: "the arm means mu_k, the standard errors sigma_k, and K"
    law: "m_k normal, centered at mu_k, with variance sigma^2 (Section 2); Eq. (1) is printed with sigma_k"
    results: ["Section 2, data", "Section 2, sampling model", "Equation (1)", "Section 2, dominance claim", "Section 2, Stein inadmissibility", "Section 2, consistency", "Section 3.1, three arms"]
  normal_normal:
    random: "mu_k and m_k; given mu and tau^2, m_k is marginally N(mu, tau^2)"
    fixed: "the hyperparameters mu and tau^2 >= sigma^2, and sigma^2"
    law: "mu_k ~ N(mu, tau^2 - sigma^2), m_k given mu_k ~ N(mu_k, sigma^2)"
    results: ["Equation (2)", "Appendix A, Bayesian model", "Equation (4)", "Equation (5)", "Appendix A, unbiased precision", "Equation (6)", "Appendix A, positive part", "Appendix B, mixture view"]
  fully_bayes:
    random: "mu, tau^2, and mu_k (posterior given m)"
    fixed: "the observed m and sigma^2"
    law: "normal-normal model with improper priors p(tau^2) propto 1 (or 1/tau^2) and p(mu given tau^2) propto 1; truncation of tau^2 ignored"
    results: ["Appendix B, priors", "Equation (3)", "Equation (8)", "Equation (9)", "Equation (10)", "Equation (11)", "Appendix B, alternative prior"]
  simulations:
    random: "parametric bootstrap redraws and Thompson sampling assignments"
    fixed: "estimates from seventeen experiments, treated as ground truth"
    law: "normal parametric bootstrap at 20 percent of the sample size; beta priors for Thompson sampling"
    results: ["Section 3, simulations", "Section 3.1, maximum of two normals", "Section 3.2, Thompson sampling"]
results:
  - label: "Section 2, data"
    kind: "definition"
    source: "own"
    statement: |
      Our setting for the remainder of the paper is that of a randomized control trial, performed online or otherwise.
      We consider the experiment in which we observe data from $K$ treatment groups (used interchangeably with `arm').
      Our inferential target will be the average response in each group.
      For each group, we only observe the sample mean, $m_k = \frac{1}{n_k} \sum_{i:d_i=k} y_i$ where $d_i$ is the $i$th unit's treatment assignment, $n_k$ is the number of units assigned to the $k$th treatment group and $y_i$ is the $i$th unit's observed outcome.
      We also observe the standard error of this quantity.
      Since we assume a simple setting with randomization and no interference / spillovers, the sample means are unbiased for our target parameters, $\mu_k = \mathbb{E}[y_i(k)]$ \citep{imbens2015causal}.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 2, sampling model"
    kind: "assumption"
    source: "own"
    statement: |
      To motivate our shrinkage estimator, we assume that the observed sample means $m_k$ are drawn from a normal distribution centered at $\mu_k$ with variation $\sigma^2$.
      That is, we assume that the sampling distribution of $m_k$ is actually normal.
      Of course, this is a fairly weak assumption, as we know that the Central Limit Theorem guarantees that this will be true asymptotically.
      That is, we are simply assuming that our sample size is large enough that the Central Limit Theorem holds.
      Note also that we are assuming homoskedasticity amongst our various $m_k$.
      Similar derivations are straightforward in the case of variances that differ by treatment group, but those will not be addressed here.
    inherits: ["Section 2, data"]
    depends_on: []
    readings: []
  - label: "Equation (1)"
    kind: "definition"
    source: "cited: efron1971 and efron1975, positive-part James-Stein"
    statement: |
      In particular, the estimator we will focus our attention on is the positive-part James-Stein estimator~\citep{efron1971,efron1975}:

      \begin{equation}
      \label{ass:normal}
      m_k^{JS} = \bar{m} + (1 - \xi_k) (m_k - \bar{m})
      \end{equation}

      where $\bar{m}$ is the mean of all $m_k$, $\sigma_k$ is the standard error of the means and where
      $$
      \xi_k = \text{min}\left(\sigma_k^2 \frac{K-3}{s^2}, 1\right)
      $$,

      where $s^2 = \sum_{k=1}^K (m_k - \bar{m})^2$. We replicate a standard derivation of this estimator in appendix~\ref{app:bayes_basic}.
    inherits: ["Section 2, data"]
    depends_on: []
    readings:
      - choice: "whether the sigma_k in xi_k may differ across arms"
        reading: "sigma_k is arm-specific, as printed in Eq. (1); the dominance claim assumes sigma_k = sigma"
        evidence: "line 124 defines sigma_k per arm; lines 104-105 assume homoskedasticity and set the unequal case aside"
  - label: "Section 2, dominance claim"
    kind: "result"
    source: "own"
    statement: |
      Thus, we motivate an improved estimator which is guaranteed to be both consistent and more accurate than the na\"ive estimator.
    inherits: ["Section 2, data", "Section 2, sampling model"]
    depends_on: ["Equation (1)"]
    readings:
      - choice: "the meaning of more accurate"
        reading: "strictly smaller compound mean squared error, sum over k of E (m_k^JS - mu_k)^2, than for m_k, for every mu"
        evidence: "line 108 names compound mean squared error as the aggregate accuracy"
      - choice: "whether the claim covers arm-specific sigma_k"
        reading: "the claim is made under the common variance of lines 104-105, where it holds for K >= 4; the counterexample reads Eq. (1) as printed, with arm-specific sigma_k"
        evidence: "lines 104-105 assume homoskedasticity and say unequal variances 'will not be addressed here'; line 108 cites K > 3; Eq. (1) at lines 121-130 is nevertheless printed with sigma_k"
  - label: "Section 2, Stein inadmissibility"
    kind: "result"
    source: "cited: stein1956"
    statement: |
      The problem of estimating $K$ means, $m_k$, is very familiar to students of statistics.
      \citep{stein1956} shows that the aggregate accuracy (e.g. compound mean squared error) of the $m_k$ for $K > 3$ are inadmissable for estimating the underlying means $\mu_k$ of a set of normally distributed variables.
      That is, there is guaranteed to be a better estimator of $\mu_k$ than the maximum likelihood-based approach.
    inherits: ["Section 2, sampling model"]
    depends_on: []
    readings: []
  - label: "Section 2, consistency"
    kind: "result"
    source: "own"
    statement: |
      With a fixed number of arms, fixed $\mu_k$ and increasing sample size (allocated with nonzero probability to each arm), then $\frac{K-3}{s^2}$ will converge to a constant, while each $\sigma_k^2$ will asymptotically approach zero.
      Thus, $\xi_k$ (the amount of shrinkage) will approach zero by Slutsky's theorem. This implies that the estimator will converge to the same limit as the unbiased MLE.
    inherits: ["Section 2, data", "Section 2, sampling model"]
    depends_on: ["Equation (1)"]
    readings:
      - choice: "the mode of convergence and the limit"
        reading: "m_k^JS converges in probability to mu_k"
        evidence: "line 132 invokes Slutsky and the limit of the unbiased MLE"
  - label: "Equation (2)"
    kind: "result"
    source: "cited: efron2012"
    statement: |
      Typical treatments of James-Stein estimators treat $\bar{m}$ and $\frac{s^2}{K-3}$ as fixed and known a priori~\citep{efron2012}.
      Thus, the most commonly used variance estimator for equation~\ref{ass:normal} would be, simply:

      \begin{equation}
      \label{eq:varbasic}
      \mathbb{V}(m_k^{JS}) = (1-\xi_k) \sigma_k^2
      \end{equation}
    inherits: ["Section 2, sampling model"]
    depends_on: ["Equation (1)"]
    readings:
      - choice: "what variance is meant"
        reading: "the posterior variance of mu_k in Eq. (4) with mu = bar m and tau^2 = s^2/(K - 3) treated as known, when that tau^2 is at least sigma_k^2"
        evidence: "line 135 treats both as fixed and known; Eq. (7) derives the same formula from Eq. (4)"
  - label: "Equation (3)"
    kind: "result"
    source: "own"
    statement: |
      This shows that with a known common mean, as the amount of shrinkage (indicated by $\xi$) increases, the variance mechanically decreases to zero.
      In our setup, however, these quantities are not known, but estimated, so it is extremely undesirable for the variance to converge to zero, as it will lead to strongly anti-conservative inference.
      We can thus construct a variance estimator which incorporates the necessary additional sources of estimation error as follows:

      \begin{equation}
      \label{eq:varbetter}
      \mathbb{V}(m_k^{JS}) \approx (1-\xi_k) \sigma_k^2 + \frac{\xi_k s^2}{K} + \frac{2 \xi_k^2 (m_k - \bar{m})^2}{K-3}
      \end{equation}

      We derive this expression for the variance from Bayesian foundations with uninformative priors in appendix~\ref{app:bayes_full}.
    inherits: ["Section 2, sampling model"]
    depends_on: ["Equation (1)", "Equation (9)"]
    readings:
      - choice: "the target of the approximation"
        reading: "Eq. (9), the posterior variance of mu_k, with sigma_k = sigma"
        evidence: "the text after Eq. (3) says it is derived in Appendix B"
  - label: "Section 3, simulations"
    kind: "result"
    source: "own"
    statement: |
      Our evaluations focus on three dimensions: accuracy (measured by mean squared error), frequentist coverage and sequential decision making (measured by frequency that the best arm is played and regret).

      In the simulations that follow, we will treat the estimates from these experiments as the ground truth.
      Our simulation studies will redraw data from a (Normal) parametric bootstrap downsampled to a significantly smaller sample size (20\%).
      Note, however, that the true distribution of effects will still be non-normal.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 3.1, maximum of two normals"
    kind: "result"
    source: "cited: nadarajah2008"
    statement: |
      For example, it may be readily observed that the expectation of the maximum of two identical Normal distributions is larger than the expectation of either~\citep{nadarajah2008}.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 3.1, three arms"
    kind: "result"
    source: "own"
    statement: |
      Indeed, so long as there are three arms empirical Bayes provides greater accuracy than the MLEs, and by around 10 groups, the gains are nearly as large as they'll ever be.
    inherits: []
    depends_on: ["Equation (1)"]
    readings:
      - choice: "what greater accuracy means"
        reading: "strictly smaller compound mean squared error at K = 3"
        evidence: "lines 243 and 260 measure gains in compound MSE"
  - label: "Section 3.2, Thompson sampling"
    kind: "result"
    source: "own"
    statement: |
      The method we use for sequential experimentation is batch-based Thompson sampling~\citep{scott2010}.
      Thompson sampling is a common means of navigating the exploration-exploitation tradeoff in practice which is both simple and easy to understand: at each step, we assign units proportionally to our posterior that they are the best.
      The process we follow, is to first run a large ``exploration'' experiment with a wide array of different arms (for instance, a large full-factorial experiment).

      In these simulations, because we can't assume that the normality assumption will hold (due to the small conversion rates relative to sample size), we will form our posterior for Thompson Sampling using beta distributions.
      After each batch, that is, we will fit a beta distribution to the set of $m_k$ in the simulation, and add in the estimated shape parameters to the observed successes and failures for each arm (which make up the shape parameters under maximum likelihood estimation).
      We then draw the posterior distribution of optimal arms from these Beta distributions with empirical Bayes priors.
    inherits: []
    depends_on: []
    readings: []
  - label: "Appendix A, Bayesian model"
    kind: "assumption"
    source: "own"
    statement: |
      For all of the following derivations, we wish to estimate $K$ means $\mu_k \in \mathbb{R}$ using $K$ observations $m_k \in \mathbb{R}$ with $m_k \sim \mathcal{N}(\mu_k, \sigma^2)$ where we assume $\sigma^2$ is known.

      The following is standard. We set up the Bayesian model:

      \begin{align*}
      \mu_k \mid \mu, \tau^2 &\sim \mathcal{N}\left(\mu, \tau^2 - \sigma^2\right)\\
      m_k \mid \mu_k, \nu, \tau^2 &\sim \mathcal{N}\left(\mu_k, \sigma^2\right)
      \end{align*}

      with $\mu \in \mathbb{R},\tau^2 \in [\sigma^2,\infty)$ unknown. (The unusual parametrization of $\tau^2$ is convenient below.)
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (4)"
    kind: "result"
    source: "own"
    statement: |
      The posterior distribution of $\mu_k$ (conditional on $\mu$,$\tau^2$) is given by the usual precision-based formulas, which we rewrite in a form more suggestive of shrinkage:
      \begin{align}
      \mu_k \mid m, \mu, \tau^2 &\sim \mathcal{N}\left(\frac{(\tau^2 - \sigma^2)^{-1} \mu + \sigma^{-2} m_k}{(\tau^2-\sigma^2)^{-1}+\sigma^{-2}}, \left[(\tau^2 - \sigma^2)^{-1} + \sigma^{-2}\right]^{-1}\right) \nonumber \\
      &\sim \mathcal{N}\left(\mu + \left(1 - \frac{\sigma^2}{\tau^2}\right)(m_k - \mu), \left(1-\frac{\sigma^2}{\tau^2}\right)\sigma^2\right) \label{eq:posterior_basic}
      \end{align}
    inherits: ["Appendix A, Bayesian model"]
    depends_on: ["Appendix A, Bayesian model"]
    readings:
      - choice: "conditioning on the whole vector m"
        reading: "the arms are independent given mu and tau^2, so the other arms' means are data independent of (mu_k, m_k)"
        evidence: "the displayed posterior depends on m only through m_k, and line 515 multiplies the arms' densities"
  - label: "Equation (5)"
    kind: "assumption"
    source: "own"
    statement: |
      To find unbiased point estimates of $\mu$ and $\tau^{-2}$ we use the marginal distribution of $m$:
      \begin{equation}
      m_k \mid \mu, \tau^2 \sim \mathcal{N}(\mu, \tau^2). \label{eq:marginal_y}
      \end{equation}
      Letting
      \begin{align*}
      \bar{m} &\coloneqq \frac{1}{K} \sum_{k=1}^K m_k &
      s^2 &\coloneqq \sum_{k=1}^K (m_k - \bar{m})^2,
      \end{align*}
    inherits: ["Appendix A, Bayesian model"]
    depends_on: ["Appendix A, Bayesian model"]
    readings: []
  - label: "Appendix A, unbiased precision"
    kind: "result"
    source: "own"
    statement: |
      we have
      \begin{align*}
      \E \bar{m} &= \mu &
      \E\left(\frac{K-3}{s^2}\right) &= \frac{1}{\tau^2}
      \end{align*}
    inherits: ["Appendix A, Bayesian model"]
    depends_on: ["Equation (5)"]
    readings:
      - choice: "the law of m and the range of K"
        reading: "m_k i.i.d. N(mu, tau^2) across k, with K >= 4 so that the expectation is finite"
        evidence: "Eq. (5) gives the marginal law; K >= 4 is not stated and is needed for E(1/s^2) to exist"
  - label: "Equation (6)"
    kind: "definition"
    source: "own"
    statement: |
      Substituting into the posterior mean into \ref{eq:posterior_basic} yields the empirical Bayes estimator

      \begin{align}
      \hat{\mu}_k &= \bar{m} + \left( 1 - \frac{\sigma^2}{s^2 / (K - 3)}\right) (m_k - \bar{m}) \nonumber \\
      &= \bar{y} + (1 - \xi) (m_k - \bar{m}) \label{eq:eb_basic}
      \end{align}
      the James-Stein estimator, where
      $$
      \xi \coloneqq \frac{\sigma^2}{s^2 / (K-3)}
      $$
      roughly the ratio of noise variance to sample variance of the observations (smaller by a factor of $(K-3) / (K - 1)$).
      When $\xi$ is close to one, most of the observed variance is explained by sampling noise, and we have good reason to shrink.
      When $\xi$ is close to zero, the samples are well spread out compared to sampling noise and we have little justification for shrinkage.
    inherits: ["Appendix A, Bayesian model"]
    depends_on: ["Equation (4)", "Appendix A, unbiased precision"]
    readings:
      - choice: "whether xi is truncated at 1 in Eq. (6)"
        reading: "xi = sigma^2 (K - 3) / s^2, not truncated"
        evidence: "lines 468-470 define xi without a minimum; truncation is introduced afterwards at line 475"
      - choice: "the symbol bar y"
        reading: "bar m"
        evidence: "line 464 and the definitions at lines 450-453 use bar m; bar y is never defined"
  - label: "Appendix A, positive part"
    kind: "definition"
    source: "own"
    statement: |
      In practice, we restrict $\xi$ to be no greater than one, so that we don't ``shrink past the mean". The is called the positive-part James-Stein estimator.
    inherits: []
    depends_on: ["Equation (6)"]
    readings:
      - choice: "whether the paragraph asserts a risk improvement"
        reading: "it defines the positive-part estimator and states no risk comparison"
        evidence: "line 475 gives only the restriction, its purpose, and its name"
  - label: "Equation (7)"
    kind: "result"
    source: "own"
    statement: |
      From \ref{eq:posterior_basic}, the na\"ive estimator of posterior variance would be:
      \begin{equation}
      \mathbb{V}(\mu_k\mid m) = (1 - \xi)\sigma^2, \label{eq:naive_var_est}
      \end{equation}

      but this ignores the variability in $\bar{y}$ and $(K-3)/s^2$ as estimators of $\mu$ and $\tau^{-2}$.
    inherits: ["Appendix A, Bayesian model"]
    depends_on: ["Equation (4)", "Equation (6)"]
    readings:
      - choice: "how the estimator is formed"
        reading: "the variance of Eq. (4) with bar m for mu and (K - 3)/s^2 for tau^-2, when xi is at most 1"
        evidence: "the sentence starts from Eq. (4), and Eq. (6) uses the same substitution"
  - label: "Appendix B, priors"
    kind: "assumption"
    source: "own"
    statement: |
      Instead of using point estimates of $\mu$ and $\tau^{-2}$, we assign improper uniform prior densities:
      \begin{align*}
      p(\tau^2) &\propto 1&
      p(\mu\mid \tau^2) &\propto 1.
      \end{align*}
    inherits: ["Appendix A, Bayesian model"]
    depends_on: []
    readings: []
  - label: "Equation (8)"
    kind: "result"
    source: "own"
    statement: |
      We can show that the posterior distribution of $\mu, \tau^2$ is proper, given by
      \begin{align}
      \label{eq:posterior_mu} \mu \mid \tau^2, m &\sim \mathcal{N}\left(\bar{m}, \frac{\tau^2}{K}\right) \\
      \tau^2 | m &\sim \textrm{Inverse-Gamma}\left(\frac{K-3}{2}, \frac{s^2}{2}\right). \nonumber
      \end{align}

      Actually, the posterior distribution of $\tau^2$ is a truncated inverse-gamma because $\tau^2 \in [\sigma^2, \infty)$ rather than $[0, \infty)$. We will ignore this point, using the gamma distribution to compute posterior moments of $\tau^{-2}$.
    inherits: ["Appendix A, Bayesian model", "Appendix B, priors"]
    depends_on: ["Equation (5)", "Appendix B, priors"]
    readings:
      - choice: "what the posterior under an improper prior is"
        reading: "the probability density proportional to the likelihood of (mu, tau^2), on tau^2 > 0"
        evidence: "the display before Eq. (8)'s derivation writes p(mu, tau^2 | m) as proportional to prior times likelihood; the text then ignores the truncation"
  - label: "Equation (9)"
    kind: "result"
    source: "own"
    statement: |
      Taking posterior expectations over $\mu$ and then $\tau^2$ in the posterior mean for $\mu_k$, \ref{eq:posterior_basic} yields \ref{eq:eb_basic}, the James-Stein estimator, now as a fully Bayesian posterior expectation (ignoring the truncation of $\tau^2$). Furthermore, we can compute the posterior variance:

      \begin{equation}
      \mathbb{V}(\mu_k \mid m) \approx \underbrace{(1-\xi) \sigma^2}_{\substack{\text{uncertainty in $\mu_k$}}} + \overbrace{\frac{\xi \sigma^2}{K}}^{\mathclap{\substack{\text{uncertainty in $\mu$}}}}+  \underbrace{\frac{2 \xi^2 (m_k - \bar{m})^2}{K-3}}_{\substack{\text{uncertainty in $\tau^2$}}} \label{eq:var_complete}
      \end{equation}
    inherits: ["Appendix A, Bayesian model", "Appendix B, priors"]
    depends_on: ["Equation (8)", "Equation (10)", "Equation (11)"]
    readings:
      - choice: "what the approximation sign covers"
        reading: "the variance is exact for the posterior with tau^2 >= sigma^2; the approximation replaces the mean and variance of tau^-2 by those of the untruncated Gamma law; xi is not capped"
        evidence: "the paper says it will 'ignore this point, using the gamma distribution to compute posterior moments of tau^-2'"
  - label: "Equation (10)"
    kind: "result"
    source: "own"
    statement: |
      The first term is

      \begin{align}
      \E[\mathbb{V}(\mu_k\mid\mu, \tau^2, m)\mid m] &= \E\left[ \left(1-\frac{\sigma^2}{\tau^2}\right)\sigma^2\mathrel{\Big|} m\right] \nonumber \\
      &\approx (1 - \xi) \sigma^2, \label{eq:first_term}
      \end{align}
    inherits: ["Appendix A, Bayesian model", "Appendix B, priors"]
    depends_on: ["Equation (8)"]
    readings:
      - choice: "what the approximation covers"
        reading: "exact under the untruncated posterior tau^-2 | m ~ Gamma((K-3)/2, rate s^2/2), with xi not truncated"
        evidence: "lines 500 and 532-536 ignore the truncation"
  - label: "Equation (11)"
    kind: "result"
    source: "own"
    statement: |
      the ``na\"ive'' variance, \ref{eq:naive_var_est}. The second term is

      \begin{align}
      \mathbb{V}(\E[\mu_k \mid \mu, \tau^2, m]\mid m) &= \mathbb{V}\left(\mu + \left(1-\frac{\sigma^2}{\tau^2}\right)(m_k - \mu)\mathrel{\Big|} m\right) \nonumber \\
      &= \sigma^4 \mathbb{V}\left(\frac{m_k-\mu}{\tau^2} \mathrel{\Big|} m \right) \nonumber \\
      &= \sigma^4\left[\E\left[\frac{1}{K\tau^2} \mathrel{\Big|} m\right] + \mathbb{V}\left(\frac{m_k - \bar{m}}{\tau^2} \mathrel{\Big|} \right) \right] \tag{using \ref{eq:posterior_mu}} \nonumber \\
      &\approx \frac{\sigma^2\xi}{K} + \frac{2\xi^2(m_k - \bar{m})^2}{K-3}. \label{eq:second_term}
      \end{align}
    inherits: ["Appendix A, Bayesian model", "Appendix B, priors"]
    depends_on: ["Equation (8)"]
    readings:
      - choice: "the law of tau^-2"
        reading: "the untruncated Gamma((K-3)/2, rate s^2/2), under which the first line is an ordinary variance"
        evidence: "the paper ignores the truncation when it computes these moments"
      - choice: "the empty conditioning bar in the variance term"
        reading: "the variance is conditional on m"
        evidence: "line 564 conditions on m"
  - label: "Appendix B, mixture view"
    kind: "result"
    source: "own"
    statement: |
      It is interesting that the Stein estimator looks a lot like a mixture between two posteriors: one looking at the component alone,
      $$
      \mu_k \mid m \sim \mathcal{N}(m_k, \sigma^2),
      $$

      and one treating the entire ensemble as coming from a single mean,
      $$
      \mu_k \mid m \sim \mathcal{N}\left(\bar{m}, \frac{\sigma^2}{K}\right)
      $$

      with mixture weight $\xi$ on the ensemble and $(1-\xi)$ on the component. The expectation of such a mixture is exactly the same as the James-Stein estimator, \ref{eq:eb_basic}, and the variance of such a mixture is
      $$
      (1-\xi)\sigma^2 + \frac{\sigma^2\xi}{K} + \xi (1-\xi)(m_k - \bar{m})^2,
      $$
      which is similar to \ref{eq:var_complete}, but not quite the same.
    inherits: ["Appendix A, Bayesian model"]
    depends_on: ["Equation (6)"]
    readings:
      - choice: "the range of the mixture weight"
        reading: "0 <= xi <= 1"
        evidence: "xi is called a mixture weight"
  - label: "Appendix B, alternative prior"
    kind: "result"
    source: "own"
    statement: |
      We might alternatively set $p(\tau^2) \propto \frac{1}{\tau^2}$,
      an ``uninformative'' choice which can be motivated by a pivot argument (see \citet[p. 54]{gelman2014}, though here $\tau$ is not a pure scale parameter). This prior simply replaces the $K-3$ by a $K-1$: letting
      $$
      \tilde{\xi} \coloneqq \frac{\sigma^2}{s^2 / (K-1)},
      $$
      we have
      \begin{align*}
      \E(\mu_k\mid m) &\approx \bar{y} + (1-\tilde{\xi})(m_k - \bar{m}) \\
      \mathbb{V}(\mu_k \mid m) &\approx (1-\tilde{\xi})\sigma^2 + \frac{\sigma^2\tilde{\xi}}{K} + \frac{2\tilde{\xi}^2(m_k - \bar{m})^2}{K-1}
      \end{align*}
    inherits: ["Appendix A, Bayesian model"]
    depends_on: ["Equation (8)", "Equation (9)"]
    readings: []
symbols:
  - name: "s^2"
    meaning: "sum over k of (m_k - bar m)^2, a sum with no divisor"
  - name: "sigma_k, sigma"
    meaning: "standard error of the arm mean; sigma_k in Section 2, a common known sigma in the appendices"
  - name: "tau^2"
    meaning: "variance of the marginal law of m_k, not of mu_k, which has variance tau^2 - sigma^2"
  - name: "xi_k, xi"
    meaning: "truncated at 1 in Eq. (1); not truncated where defined in Appendix A (lines 468-470)"
  - name: "bar y"
    meaning: "appears in Appendix A and the alternative prior where bar m is meant; never defined"
```

## Findings

### 1. Eq. (3) has `s²` where its derivation has `σ²` (major)

Eq. (3): `V(mₖᴶˢ) ≈ (1 − ξₖ)σₖ² + ξₖ s²/K + 2ξₖ²(mₖ − m̄)²/(K − 3)`. The text says it is derived in
Appendix B, whose Eq. (9) is `(1 − ξ)σ² + ξσ²/K + 2ξ²(mₖ − m̄)²/(K − 3)`. Eq. (11)'s derivation gives
`σ⁴ E[τ⁻²]/K = σ²ξ/K`, so Eq. (9) is the right one. A reviewer reports that the KDD version (page
image, p. 2915) prints the same `s²`; I did not check that page again.

*The difference (Lean).* The two formulas differ by `ξ(s² − σ²)/K` (`varMain_sub_varApp`), so the
error has both signs.

- **Too small when `s² < σ²`** (`varMain_lt_varApp`). For `K = 4`, `σ = 1`, and
  `m = (−1/10, 0, 0, 1/10)`, `s² = 1/50` and `ξ = 1`. Eq. (3) gives `1/40` and Eq. (9) `27/100` for arm
  1; they give `1/200` and `1/4` for arm 2 (`var_collapse_example`). With `ξ = 1`, Eq. (3) is at most
  `s²(1/K + 2/(K − 3))`, so it goes to zero as the sample means come together, while Eq. (9) stays at
  least `σ²/K` (`varMain_capped_le`). §2 introduces Eq. (3) to avoid exactly this: "it is extremely
  undesirable for the variance to converge to zero".
- **Too large when the cap on `ξ` does not bind** and `K ≥ 4`, since then `s² ≥ σ²(K − 3) ≥ σ²`
  (`varApp_le_varMain`). The printed middle term is then `σ²(K − 3)/K`, which does not depend on `s²`
  (`varMain_middle`), and Eq. (3) is at least the unshrunk variance `σ²` whenever `s² ≥ Kσ²`
  (`varMain_ge`). For `K = 10`, `σ² = 1`, `s² = 70`, `mₖ − m̄ = 1`, Eq. (3) gives `1.603` and Eq. (9)
  `0.913` (`var_example`).

*How often each happens (simulation, not Lean).* With `σ = 1`, 400,000 draws per cell, `K` in
`{4, 5, 10, 20}`, and three sets of true means (equal, spread over `[−1, 1]`, spread over `[−4, 4]`),
the average coverage over arms of `mₖᴶˢ ± 1.96 √V` with Eq. (3) was between .957 and 1.000. `s² < 1` had
probability .20 at `K = 4` and .09 at `K = 5` with equal means. The median ratio of the half-widths of
Eq. (3) and Eq. (9) ran from 1.08 (`K = 4`) to 2.07 (`K = 20`), both at equal means. So the
slip usually makes intervals too wide, and the too-small variances did not bring average coverage
below 95% in these cells. Script: `~/data/experiment-lib/logs/jrn-714/batch-6/dbs_eq3_sim.py`; the
mirror test repeats four cells.

*Repair (Lean).* `posterior_mean_variance` proves Eq. (9) from the hierarchical posterior: for the
Gamma law of `τ⁻²` restricted to `τ² ≥ σ²`, the posterior variance of `μₖ` is
`(1 − σ²E τ⁻²)σ² + σ⁴(E τ⁻²/K + (mₖ − m̄)² Var τ⁻²)`, and at the moments of the unrestricted Gamma law,
which the paper uses, this is Eq. (9).

I cannot tell which formula the paper's simulations used. Eq. (3) as printed would push coverage up,
which fits the report that 60% of arms have above-nominal coverage; this is a suspicion, not a
finding.

Severity: major. Eq. (3) is the interval formula the paper recommends, and a reader who implements it
as printed computes a different interval.

### 2. Eq. (1) with arm-specific `σₖ` has no guarantee (moderate)

§2 assumes a common variance: "Note also that we are assuming homoskedasticity amongst our various
`mₖ`. Similar derivations are straightforward in the case of variances that differ by treatment
group, but those will not be addressed here." It cites Stein (1956) for `K > 3`, and two paragraphs
later says: "we motivate an improved estimator which is guaranteed to be both consistent and more
accurate than the naïve estimator."

*In that setting the claim is true (Lean).* `js_risk_lt`: with a common `σ ≠ 0` and `K ≥ 4`,
`E∑ₖ(mₖᴶˢ − μₖ)² < E∑ₖ(mₖ − μₖ)² = Kσ²` for every `μ`.

*Reading of the counterexample.* Eq. (1) is nevertheless printed with `ξₖ = min(σₖ²(K − 3)/s², 1)`,
where `σₖ` "is the standard error of the means", and it is applied to experiments in which, as §3.1
notes, "the sample sizes vary by arm". Read with arm-specific `σₖ`, the claim fails.

*Counterexample under that reading (Lean, `cx_not_dominate`).* Take `K = 20`, arm 0 with `σ₀² = 1` and
`μ₀ = 2`, and arms 1 to 19 with `σₖ² = 10⁻⁶` and `μₖ = 0`. On the event
`G = {(m₀ − 2)² < 9/4, mₖ² < 1/100 for k ≥ 1}`, `s² ≤ ∑ mₖ² < 12.44 < 17 = σ₀²(K − 3)`, so
`ξ₀ = 1` and `m₀ᴶˢ = m̄ < 0.27`, an error above `1.73` (`cx_pointwise`). Chebyshev on each
coordinate gives `P(Gᶜ) ≤ 4/9 + 19·10⁻⁴` (`cx_good_prob`). So Eq. (1)'s compound MSE is at least
`2.9 · 0.5536 > 8/5` (`cx_js_risk_gt`), against `1 + 19·10⁻⁶` for the sample means (`cx_mle_risk`).

The mechanism is general: `ξₖ` compares one arm's noise with a spread `s²` that precise arms keep
small, so a noisy arm is pulled most or all of the way to `m̄` even when its mean is far from the
rest. The failure does not need an extreme ratio of standard errors. In the seeded simulations of
the Python mirror (not Lean), Eq. (1) has about 3 times the sample means' compound MSE at a 10:1
ratio (the same 20 arms with `σₖ = 0.1` for `k ≥ 1`), and about 1.7 times at a 2:1 ratio (ten
arms, one with twice the standard error of the rest and a mean three of its standard errors away:
5.6 against 3.25).

A Stein's-unbiased-risk calculation (by hand, not in Lean; the mirror checks it against a
simulation) gives the excess risk of Eq. (1) without the cap, under unequal `σₖ`, as
`E[(c² + 4c)∑σₖ⁴dₖ²/s⁴ − 2c((K − 1)/K)∑σₖ⁴/s²]` with `c = K − 3` and `dₖ = mₖ − m̄`. The integrand
is positive when one arm's `σₖ` dominates and its deviation carries more than
`2(K − 1)/(K(K + 1))` of `s²`. With equal `σₖ` it reduces to the classical `−(K − 3)²σ⁴E[1/s²]`.

*Proof of the claim in its own setting* (`GrandMean.lean`). Project onto the contrast space
`(span 1)ᗮ`, where `mₖ − m̄` lives and `s² = ‖Pm‖²`; the projection of a standard Gaussian is
standard Gaussian there (TauCeti), and an orthonormal basis turns the problem into positive-part
James–Stein toward zero in dimension `K − 1 ≥ 3`. That canonical result (`PositivePart.lean`,
`jsPlus_risk_lt`) combines PaperLib's Stein risk identity for the ordinary James–Stein estimator
(`jamesStein_mse_lt_ml`) with a new proof that the positive part does not raise the risk (Baranchik
1964): pointwise `‖δ⁺ − θ‖² = ‖δᴶˢ − θ‖² − a²‖y‖² − 2a⟪θ, y⟫` with `a = ((d − 2)/‖y‖² − 1)⁺`, and
`E[a(y)⟪θ, y⟫] ≥ 0` because pairing `y` with `−y` compares the `N(θ, I)` and `N(−θ, I)` densities,
whose difference has the sign of `⟪θ, y⟫` (`integral_mul_inner_nonneg`).

Severity: moderate, verdict conditional. The claim is right where it is made, once `K ≥ 4`. It is
more than a nit because the printed estimator carries `σₖ`, the paper uses it on unequal arms, and it
recommends it as a default. An earlier version of this note called the claim false (major) and cut the
quotation before "but those will not be addressed here"; that was wrong.

### 3. At `K = 3` Eq. (1) is the sample mean (minor)

§3.1: "so long as there are three arms empirical Bayes provides greater accuracy than the MLEs".
With `K = 3`, `ξₖ = min(0/s², 1) = 0` and `mₖᴶˢ = mₖ` for every data vector and every `σₖ`
(`js_eq_self_of_card_three`), so the two estimators have the same compound MSE under any law of the
data (`risk_eq_of_card_three`). Both are proved in Lean. The sentence is off by one, and the paper's
own Figure 4 (change in compound MSE against the number of arms) agrees: every experiment's line
starts at 0% at three arms and falls from four arms on. I read that off the figure file in the arXiv
source (`images/mse_by_num_arms.pdf`). The repair is `js_risk_lt`: a strict gain for `K ≥ 4` with a
common `σ`. For `K ≤ 2`, `ξₖ < 0`, so `1 − ξₖ > 1` and Eq. (1) moves arms away from `m̄`
(`xi_neg_of_card_lt_three`); the paper does not use `K < 3`, so this is a remark.

Not resolved: §3 says the seventeen experiments have "a minimum of 3 treatment groups". A
three-arm experiment would show a change of exactly zero in Figure 3, and no point there sits at
zero without an error bar. I cannot tell from the figures whether a three-arm experiment is among
those plotted.

Severity: minor, a slip in one sentence that the paper's own figure corrects.

### 4. The appendices need `K ≥ 4` and do not say so (minor)

`K = 3` is within the paper's data ("a minimum of 3 treatment groups"), and two appendix claims fail
there. Both failures and both repaired statements are proved in Lean.

- **Appendix A.** `E[(K − 3)/s²] = 1/τ²` holds for `K ≥ 4` (`integral_K3_div_s2`). At `K = 3` the left
  side is `0` (`integral_K3_div_s2_card_three`).
- **Appendix B, Eq. (8).** "We can show that the posterior distribution of `μ, τ²` is proper." For
  `K ≥ 4` and `s² > 0` it is the product of the printed normal and inverse-gamma densities
  (`flat_posterior`). At `K = 3` the marginal density of `τ²` is a constant times `exp(−s²/(2τ²))/τ²`.
  For large `τ²` this is at least a multiple of `1/τ²`, whose integral diverges, so the posterior is
  improper on `τ² > c` for every `c` (`flat_posterior_improper`). Restricting to `τ² ≥ σ²` does not
  help. The alternative prior `1/τ²` needs only `K ≥ 2` (`inv_prior_posterior`).

Eqs. (9) to (11) divide by `K − 3`, so they presuppose `K ≠ 3`.

### 5. The consistency argument has a gap at equal means (minor)

§2: "`(K − 3)/s²` will converge to a constant, while each `σₖ²` will asymptotically approach zero.
Thus, `ξₖ` ... will approach zero by Slutsky's theorem." When all `μₖ` are equal, `s² → 0` too. Write
`mₖ = c + σxₖ`. Then `ξₖ` is the same for every `σ` (`xi_scale_free`), and for `K ≥ 4` and noise `x`
that is not constant across arms it is positive (`xi_pos`), so it does not tend to zero along any
sequence `σₙ` (`not_tendsto_xi_zero`). The conclusion survives: `|mₖᴶˢ − mₖ| ≤ √(σₖ²(K − 3))` for every
data vector (`abs_js_sub_le`), because `ξₖ|mₖ − m̄| ≤ min(σₖ²(K − 3)/s, s)`. Hence if `mₖ → μₖ` in
probability and `σₖ → 0`, then `mₖᴶˢ → μₖ` in probability (`tendstoInMeasure_js`), for any
configuration of means and without the other arms' errors shrinking. All of this is in Lean.

### 6. Remarks and nits

- **Eq. (9) can be a poor approximation, and can be negative (remark).** With `ξ` not capped,
  Eq. (9) is `−5.3` at `K = 10`, `σ² = s² = 1`, `mₖ = m̄` (Lean, `varApp_neg_example`), because the
  unrestricted Gamma law puts mass on `τ² < σ²`, where the conditional variance `(1 − σ²/τ²)σ²` is
  negative. By quadrature (not Lean), at `K = 4`, `σ² = s² = 1`, `mₖ − m̄ = 0.1`, the restricted
  posterior has variance `0.78` and Eq. (9) gives `0.27`; at `K = 10`, `s² = 70`, `mₖ − m̄ = 1` both are
  `0.913`. The paper says it ignores the truncation and gives no error bound.
- **Stein's threshold (remark).** §2 cites Stein (1956) for inadmissibility "for `K > 3`". That
  is true but not sharp: shrinking toward a fixed point already wins at `K = 3` (`jsPlus_risk_lt`, with
  `d = 3`). `K ≥ 4` is what the grand-mean target needs. I did not open Stein (1956).
- **`ȳ` for `m̄` (nit).** Eq. (6) in arXiv v1 (the KDD PDF has `m̄` there), the sentence after Eq. (7),
  and the alternative-prior display (both versions, per the original check and the review).
- **Appendix B refers to itself (nit).** "For full details on this derivation, see Appendix B" is
  inside Appendix B.
- **Notation in the appendices (nit).** A stray `ν` in the conditioning of the model for `mₖ`, a
  missing `| m` on the outer variance before Eq. (10), an empty conditioning bar in Eq. (11), and `∼`
  for `≈` in the display of `E(τ⁻² | m)`.
- **§3.1 (nit).** It says that "85% of arms" and later that "around 90% of arms" improve their MSE.
  Both are simulation results (LaTeX lines 271 and 278) and were not reproduced.

## Checked and correct

In Lean, unless stated:

- Eq. (4): the conditional posterior, by Bayes' rule, and the equality of its two lines
  (`arm_posterior`, `precision_form`).
- Eq. (5): the marginal `N(μ, τ²)` (`marginal_law`).
- Eqs. (2) and (7): the plug-in posterior has variance `(1 − ξ)σ²` (`plugin_posterior`).
- Appendix A: `E m̄ = μ` (`integral_mbar`).
- Appendix A, positive part: the paragraph defines the estimator (`ebPos`) and makes no claim about its
  risk. An earlier version of this note said that it does; that is withdrawn. `jsPlus_risk_le` is a side
  result.
- Eqs. (10) and (11): exact under the unrestricted Gamma law (`posterior_first_term`,
  `second_term_gamma`), the second from its first line.
- Appendix B, mixture view: mean and variance of the two-component normal mixture (`mixPost_mean`,
  `mixPost_variance`).
- Appendix B, alternative prior: `K − 1` replaces `K − 3` in the posterior of `τ²` and in both moments
  (`inv_prior_posterior`, `posterior_mean_variance_alt`).
- By hand: the description of `ξ` as the noise-to-sample-variance ratio "smaller by a factor of
  `(K − 3)/(K − 1)`".

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Section 2, dominance claim | `K ≥ 4` | at `K = 3` the two estimators are equal | not stated with the claim; §2 cites `K > 3` for inadmissibility |
| Section 2, dominance claim | common `σ` | the claim fails otherwise (Finding 2) | stated in §2, dropped in Eq. (1) |
| Dominance, Stein, §3.1 repair | `σ ≠ 0`, arms independent | strict inequality; the joint law | regularity, implied by the setting |
| Section 2, consistency | `K ≥ 3`, `σₖ² ≥ 0`, `σₖ` not random, `mₖ → μₖ` in measure | `ξₖ ≥ 0`; the law of large numbers for each arm | implied by the setting |
| Section 2, consistency, the gap | `K ≥ 4`, noise not constant across arms | otherwise `ξₖ = 0` | side result; holds almost surely under normal noise |
| Equations (2) and (7) | `σₖ²(K − 3)/s² ≤ 1` | otherwise the plug-in `τ²` is below `σ²` and Eq. (4) has no meaning | implied by `τ² ≥ σ²` |
| Equation (4) | `0 < σ² ≤ τ²`; the other arms' data independent of `(μₖ, mₖ)` | a proper likelihood; conditioning on all of `m` | implied by the setting |
| Equation (4), first line | `σ² < τ²` | the display divides by `τ² − σ²` | implied by the display |
| Appendix A, unbiased precision | `K ≥ 4` | false at `K = 3` | not stated (Finding 4) |
| Appendix A, unbiased precision | `τ ≠ 0`, `mₖ` independent | the display divides by `τ²` | implied by the setting |
| Equation (8) | `K ≥ 4` | improper at `K = 3` | not stated (Finding 4) |
| Equation (8), alternative prior | `s² > 0` | positive scale of the inverse-gamma law | holds almost surely |
| Equations (3), (9), (10), (11) | `K > 3`, `s² > 0` | the displays divide by `K − 3` and `s²` | implied by the displays |
| Equation (9) | `σ² > 0`; `τ⁻² | m` is the Gamma law of Eq. (8) restricted to `τ² ≥ σ²` | the conditional variance must be nonnegative | the paper's model; the paper then uses the unrestricted moments |
| Alternative prior | `K ≥ 2` | positive shape | implied by `s² > 0` |
| Mixture view | `0 ≤ ξ ≤ 1` | mixture weights | implied by the word "weight" |

No cited result enters as a hypothesis.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-24-dimmery-review.txt` and
`2026-12-24-dimmery-fixes.txt`.

| Ingredient | Verdict | Where |
|---|---|---|
| Stein's risk identity, James–Stein dominance | present, used | `PaperLib.ProbabilityTheory.jamesStein_mse_lt_ml` (`PaperLib/Statistics/Estimation/JamesStein/SteinRisk.lean`); TauCeti has its own version (`TauCeti/Statistics/Estimation/JamesStein.lean`) |
| `E‖z‖⁻² = 1/(d − 2)` | present, used | `integral_inv_norm_sq_multivariateGaussian_zero` (`.../JamesStein/QuadraticRatioMoments.lean`) |
| Projection of a standard Gaussian | present, used | `Submodule.map_orthogonalProjectionOnto_stdGaussian` (TauCeti) |
| Positive part does not raise the risk | absent | term `Baranchik` finds only this paper's files; the reviewer's `[Pp]ositive.?part James` likewise. Proved here (`jsPlus_risk_le`) |
| Normal-normal posterior | present, used | `TauCeti.posterior_gaussianReal_gaussianReal` (`TauCeti/Statistics/Bayes/Conjugate/NormalNormal.lean`); `posterior_prod_const` adds the other arms' data |
| Law of total variance for a mixture | present, used | `ProbabilityTheory.Kernel.variance_comp` (`TauCeti/Probability/Moments/Mixture.lean`) |
| Gamma mean, variance, and support | present, used | `integral_id_gammaMeasure`, `variance_id_gammaMeasure`, `support_gammaMeasure` (TauCeti) |
| Inverse-gamma density | present, used | `TauCeti.Probability.inverseGammaPDFReal` |
| Posterior under a flat prior on `(μ, τ²)` | absent | terms `improper prior`, `flat prior`: only exponential-family and bandit files of LMLExplore, matched by title and not opened. Proved here (`prior_mul_likelihood`) |
| Dominance with unequal variances (Bock's conditions) | absent | terms `Bock` (the PaperLib hits are another Bock, Bockstein, or Weitzenböck) and `heterosc?k?edastic.{0,40}(shrink\|James)` (no hits) |

## Formalized and not formalized

Formalized: Eq. (1), Eq. (6), its positive part, and their deterministic properties
(`Estimator.lean`); positive-part James–Stein dominance in the canonical problem
(`PositivePart.lean`); dominance of Eq. (1) with a common standard error and the moments of
Appendix A (`GrandMean.lean`); the counterexample with unequal standard errors
(`Heteroscedastic.lean`); Eq. (3) against Eq. (9), and Eq. (10) (`Variance.lean`); Eqs. (4), (5), and
(8) and the alternative prior's posterior (`FlatPrior.lean`); Eqs. (2), (7), (9), and (11), the
alternative prior's moments, and the mixture view (`Posterior.lean`); the consistency witness
(`WitnessApplied.lean`).

Not formalized:

- §3 simulations, including the sequential Thompson-sampling results of §3.2. They have no
  theorem to check, and the bandit uses a beta prior rather than Eq. (1).
- §3.1's cited fact that the expected maximum of two identical normals exceeds either mean.
- A bound on the error of the paper's `≈` in Eq. (9). The paper gives none.
- That the normalized density of Eq. (8), restricted to `τ² ≥ σ²`, is the law `truncGamma` of `τ⁻²` used
  in Eq. (9). This is the change of variables `l = 1/τ²`; TauCeti defines the inverse-gamma law as that
  image of the Gamma law. The two are stated separately.
- A dominance statement for unequal `σₖ` under extra conditions (minimax conditions of the Bock
  type). The counterexample shows some condition is needed; I did not formalize which suffices.

## Statement grades

A fresh-context reviewer back-translated and graded the aliases that existed before 2026-12-24.
The author of the fixes wrote the back-translations of the statements added or changed after that
review (`sec_2_consistency_gap_limit`, `eq_2`, `eq_3_collapse`, `eq_3_collapse_bound`,
`eq_3_too_small`, `eq_3_too_large`, `eq_3_repair`, `sec_3_1_three_arms_risk`, `sec_3_1_repair`,
`eq_4`, `eq_4_precision`, `eq_5`, `app_A_precision_card_three`, `app_A_mean`, `eq_6`,
`app_A_positive_part_def`, `app_A_positive_part_eq_1`, `app_A_positive_part_example`, `eq_7`,
`eq_8`, `eq_8_card_three`, `eq_11`, `eq_9`, `eq_9_exact`, `eq_9_negative`, `app_B_mixture_mean`,
`app_B_mixture_var`, `app_B_alternative_prior`, `app_B_alternative_moments`), and graded every
alias against the final verdicts. Changed from the reviewer's grades for an unchanged statement:
`sec_2_dominance_counterexample` (counterexample to side result) and `sec_2_dominance_repair`
(repair to extra hypothesis), because the claim is now read in its own equal-variance setting;
`app_A_precision` (weaker to extra hypothesis), because `E m̄ = μ` is now proved beside it. A separate reader (2026-12-24)
checked the new grades and agreed with each; `eq_3_example` was then regraded a counterexample, as
that reader suggested.

```yaml
- alias: "eq_1"
  label: "Equation (1)"
  grade: "matched"
  back_translation: |
    A definition, not a theorem.
    Setting: K = |I| arms (I a finite type); data m in R^I; numbers sigma2_k (squared standard errors, fixed and
    arbitrary unless stated). mbar = (sum_k m_k)/K, s2 = sum_k (m_k - mbar)^2, xi_k = min(sigma2_k (K-3)/s2, 1)
    with x/0 = 0 (so xi_k = 0 when s2 = 0; no lower clip), js_k = mbar + (1 - xi_k)(m_k - mbar).
- alias: "eq_1_card_three"
  label: "Equation (1)"
  grade: "side result"
  back_translation: |
    Setting: K = |I| arms (I a finite type); data m in R^I; numbers sigma2_k (squared standard errors, fixed and
    arbitrary unless stated). mbar = (sum_k m_k)/K, s2 = sum_k (m_k - mbar)^2, xi_k = min(sigma2_k (K-3)/s2, 1)
    with x/0 = 0 (so xi_k = 0 when s2 = 0; no lower clip), js_k = mbar + (1 - xi_k)(m_k - mbar).
    If K = 3, then for all sigma2, m, k: js_k = m_k.
- alias: "eq_1_card_lt_three"
  label: "Equation (1)"
  grade: "side result"
  back_translation: |
    Setting: K = |I| arms (I a finite type); data m in R^I; sigma2 in R^I the squared standard errors.
    mbar = (sum_k m_k)/K, s2 = sum_k (m_k - mbar)^2, xi_k = min(sigma2_k (K-3)/s2, 1) with x/0 = 0,
    js_k = mbar + (1 - xi_k)(m_k - mbar).
    If K is at most 2, sigma2_k > 0 and s2(m) > 0, then xi_k is negative.
- alias: "sec_2_dominance_repair"
  label: "Section 2, dominance claim"
  grade: "extra hypothesis"
  back_translation: |
    Setting: K = |I| arms (I a finite type); data m in R^I; numbers sigma2_k (squared standard errors, fixed and
    arbitrary unless stated). mbar = (sum_k m_k)/K, s2 = sum_k (m_k - mbar)^2, xi_k = min(sigma2_k (K-3)/s2, 1)
    with x/0 = 0 (so xi_k = 0 when s2 = 0; no lower clip), js_k = mbar + (1 - xi_k)(m_k - mbar).
    For K >= 4, every mu in R^K and every real sigma != 0, with y ~ N(mu, sigma^2 I_K) and sigma2_k = sigma^2 for
    all k: E sum_k (js_k(y) - mu_k)^2 < E sum_k (y_k - mu_k)^2.
- alias: "sec_2_dominance_counterexample"
  label: "Section 2, dominance claim"
  grade: "side result"
  back_translation: |
    K = 20, arms indexed 0..19; true means mu = (2, 0, ..., 0); known variances sigma2 = (1, 1e-6, ..., 1e-6); y ~
    N(mu, diag sigma2). js is Eq. (1) with these arm-specific sigma2.
    E sum_k (y_k - mu_k)^2 < E sum_k (js_k(y) - mu_k)^2.
- alias: "sec_2_dominance_cx_js"
  label: "Section 2, dominance claim"
  grade: "side result"
  back_translation: |
    K = 20, arms indexed 0..19; true means mu = (2, 0, ..., 0); known variances sigma2 = (1, 1e-6, ..., 1e-6); y ~
    N(mu, diag sigma2). js is Eq. (1) with these arm-specific sigma2.
    E sum_k (js_k(y) - mu_k)^2 > 8/5.
- alias: "sec_2_dominance_cx_mle"
  label: "Section 2, dominance claim"
  grade: "side result"
  back_translation: |
    K = 20, arms indexed 0..19; true means mu = (2, 0, ..., 0); known variances sigma2 = (1, 1e-6, ..., 1e-6); y ~
    N(mu, diag sigma2).
    E sum_k (y_k - mu_k)^2 = 1 + 19e-6.
- alias: "sec_2_dominance_mle"
  label: "Section 2, dominance claim"
  grade: "side result"
  back_translation: |
    For any finite I, mu in R^K and real sigma, with y ~ N(mu, sigma^2 I_K): E sum_k (y_k - mu_k)^2 = K sigma^2.
- alias: "sec_2_dominance_canonical"
  label: "Section 2, dominance claim"
  grade: "side result"
  back_translation: |
    For d >= 3, every theta in R^d, y ~ N(theta, I_d), delta+(y) = max(0, 1 - (d-2)/||y||^2) y (delta+(0) = 0): E
    ||delta+(y) - theta||^2 < d.
- alias: "sec_2_stein"
  label: "Section 2, Stein inadmissibility"
  grade: "regularity"
  back_translation: |
    Setting: K = |I| arms (I a finite type); data m in R^I; numbers sigma2_k (squared standard errors, fixed and
    arbitrary unless stated). mbar = (sum_k m_k)/K, s2 = sum_k (m_k - mbar)^2, xi_k = min(sigma2_k (K-3)/s2, 1)
    with x/0 = 0 (so xi_k = 0 when s2 = 0; no lower clip), js_k = mbar + (1 - xi_k)(m_k - mbar).
    For K >= 4, every mu in R^K and every real sigma != 0, with y ~ N(mu, sigma^2 I_K) and sigma2_k = sigma^2 for
    all k: E sum_k (js_k(y) - mu_k)^2 < E sum_k (y_k - mu_k)^2.
    (Same declaration as sec_2_dominance_repair.)
    Arms are independent Gaussians (covariance sigma^2 I).
- alias: "sec_2_consistency"
  label: "Section 2, consistency"
  grade: "regularity"
  back_translation: |
    Setting: K = |I| arms (I a finite type); data m in R^I; numbers sigma2_k (squared standard errors, fixed and
    arbitrary unless stated). mbar = (sum_k m_k)/K, s2 = sum_k (m_k - mbar)^2, xi_k = min(sigma2_k (K-3)/s2, 1)
    with x/0 = 0 (so xi_k = 0 when s2 = 0; no lower clip), js_k = mbar + (1 - xi_k)(m_k - mbar).
    Let K >= 3, (Omega, P) any measure space, M_n(omega) in R^I random data, sigma2_n deterministic with
    sigma2_{n,j} >= 0 for all n, j. Fix arm k and a real mu_k. If sigma2_{n,k} -> 0 and M_{n,k} -> mu_k in
    P-measure, then js_k(sigma2_n, M_n) -> mu_k in P-measure. No condition on the other arms beyond nonnegative
    variances; no measurability, distributional or independence assumptions.
- alias: "sec_2_consistency_bound"
  label: "Section 2, consistency"
  grade: "side result"
  back_translation: |
    Setting: K = |I| arms (I a finite type); data m in R^I; numbers sigma2_k (squared standard errors, fixed and
    arbitrary unless stated). mbar = (sum_k m_k)/K, s2 = sum_k (m_k - mbar)^2, xi_k = min(sigma2_k (K-3)/s2, 1)
    with x/0 = 0 (so xi_k = 0 when s2 = 0; no lower clip), js_k = mbar + (1 - xi_k)(m_k - mbar).
    If K >= 3 and sigma2_k >= 0, then for every data vector m: |js_k - m_k| <= sqrt(sigma2_k (K-3)).
- alias: "sec_2_consistency_gap"
  label: "Section 2, consistency"
  grade: "side result"
  back_translation: |
    Setting: K = |I| arms (I a finite type); data m in R^I; numbers sigma2_k (squared standard errors, fixed and
    arbitrary unless stated). mbar = (sum_k m_k)/K, s2 = sum_k (m_k - mbar)^2, xi_k = min(sigma2_k (K-3)/s2, 1)
    with x/0 = 0 (so xi_k = 0 when s2 = 0; no lower clip), js_k = mbar + (1 - xi_k)(m_k - mbar).
    For I nonempty, any real c, sigma != 0, x in R^I and k: xi_k computed with all variances sigma^2 on data c +
    sigma x equals xi_k computed with all variances 1 on data x.
    No x with xi != 0 is exhibited (xi = 0 when K = 3 or x is constant); no limit or sampling law appears.
- alias: "sec_2_consistency_gap_limit"
  label: "Section 2, consistency"
  grade: "side result"
  back_translation: |
    Setting: K = |I| arms (I a finite type); data m in R^I; sigma2 in R^I the squared standard errors.
    mbar = (sum_k m_k)/K, s2 = sum_k (m_k - mbar)^2, xi_k = min(sigma2_k (K-3)/s2, 1) with x/0 = 0,
    js_k = mbar + (1 - xi_k)(m_k - mbar).
    Let K >= 4, c real, sigma_n a real sequence with every sigma_n != 0, and x in R^I with s2(x) > 0. For
    each k, xi_k computed with all variances sigma_n^2 on the data c + sigma_n x does not converge to 0
    as n goes to infinity.
- alias: "eq_2"
  label: "Equation (2)"
  grade: "regularity"
  back_translation: |
    Setting: K = |I| arms (I a finite type); data m in R^I; sigma2 in R^I the squared standard errors.
    mbar = (sum_k m_k)/K, s2 = sum_k (m_k - mbar)^2, xi_k = min(sigma2_k (K-3)/s2, 1) with x/0 = 0,
    js_k = mbar + (1 - xi_k)(m_k - mbar).
    If sigma2_k (K-3)/s2 <= 1, then the normal law N(mu + (1 - sigma2_k l)(m_k - mu),
    max((1 - sigma2_k l) sigma2_k, 0)) at mu = mbar and l = (K-3)/s2 is
    N(js_k, max((1 - xi_k) sigma2_k, 0)).
- alias: "eq_3_vs_eq_9"
  label: "Equation (3)"
  grade: "side result"
  back_translation: |
    Define varApp(sigma2,K,xi,d) = (1-xi) sigma2 + xi sigma2/K + 2 xi^2 d^2/(K-3) and varMain(sigma2,K,xi,s2,d) =
    (1-xi) sigma2 + xi s2/K + 2 xi^2 d^2/(K-3).
    For all real sigma2, K, xi, s2, d: varMain - varApp = xi (s2 - sigma2)/K.
- alias: "eq_3_collapse"
  label: "Equation (3)"
  grade: "side result"
  back_translation: |
    Data m = (-1/10, 0, 0, 1/10), K = 4, unit variances; mbar, s2, xi (capped at 1) computed from m.
    varApp(sigma2,K,xi,d) = (1-xi) sigma2 + xi sigma2/K + 2 xi^2 d^2/(K-3);
    varMain(sigma2,K,xi,s2,d) = (1-xi) sigma2 + xi s2/K + 2 xi^2 d^2/(K-3).
    At arm 1, varMain = 1/40 and varApp = 27/100; at arm 2, varMain = 1/200 and varApp = 1/4.
- alias: "eq_3_collapse_bound"
  label: "Equation (3)"
  grade: "side result"
  back_translation: |
    varApp(sigma2,K,xi,d) = (1-xi) sigma2 + xi sigma2/K + 2 xi^2 d^2/(K-3);
    varMain(sigma2,K,xi,s2,d) = (1-xi) sigma2 + xi s2/K + 2 xi^2 d^2/(K-3).
    If K > 3 and s2 >= d^2, then at xi = 1, s2 (1/K + 2/(K-3)) >= varMain and varApp >= sigma2/K.
- alias: "eq_3_too_small"
  label: "Equation (3)"
  grade: "side result"
  back_translation: |
    varApp(sigma2,K,xi,d) = (1-xi) sigma2 + xi sigma2/K + 2 xi^2 d^2/(K-3);
    varMain(sigma2,K,xi,s2,d) = (1-xi) sigma2 + xi s2/K + 2 xi^2 d^2/(K-3).
    If K > 0, xi > 0, and sigma2 > s2, then varApp > varMain, for every d.
- alias: "eq_3_too_large"
  label: "Equation (3)"
  grade: "side result"
  back_translation: |
    varApp(sigma2,K,xi,d) = (1-xi) sigma2 + xi sigma2/K + 2 xi^2 d^2/(K-3);
    varMain(sigma2,K,xi,s2,d) = (1-xi) sigma2 + xi s2/K + 2 xi^2 d^2/(K-3).
    If K >= 4, sigma2 >= 0, s2 > 0, sigma2 (K-3) <= s2, and xi = sigma2 (K-3)/s2, then varApp <= varMain,
    for every d.
- alias: "eq_3_middle"
  label: "Equation (3)"
  grade: "side result"
  back_translation: |
    With the unclipped xi = sigma2 (K-3)/s2: For real sigma2, K, s2 with s2 != 0: (sigma2 (K-3)/s2) s2 / K = sigma2 (K-3)/K.
- alias: "eq_3_ge"
  label: "Equation (3)"
  grade: "side result"
  back_translation: |
    For real K > 3, sigma2 >= 0, s2 >= K sigma2, s2 > 0 and any d, with xi = sigma2 (K-3)/s2: sigma2 <=
    varMain(sigma2,K,xi,s2,d) = (1-xi) sigma2 + xi s2/K + 2 xi^2 d^2/(K-3).
- alias: "eq_3_example"
  label: "Equation (3)"
  grade: "counterexample"
  back_translation: |
    varMain(1,10,1/10,70,1) = 561/350 and varApp(1,10,1/10,1) = 639/700.
- alias: "eq_3_repair"
  label: "Equation (3)"
  grade: "repair"
  back_translation: |
    Hierarchy, with l = 1/tau^2: l ~ nu; mu | l ~ N(mbar, 1/(K l)); and mu_k | mu, l ~
    N(mu + (1 - sigma2 l)(m_k - mu), max((1 - sigma2 l) sigma2, 0)). Pi(nu) is the resulting law of mu_k.
    Let sigma2 > 0, K > 3, s2 > 0, and mbar, m_k real. Let G = Gamma(shape (K-3)/2, rate s2/2) and T = G
    conditioned on l <= 1/sigma2. For a law nu of l put V(nu) = (1 - sigma2 E l) sigma2 +
    sigma2^2 (E l / K + (m_k - mbar)^2 Var l). Then:
    (1) E Pi(T) = m_k - sigma2 (m_k - mbar) E_T l, and Var Pi(T) = V(T);
    (2) m_k - sigma2 (m_k - mbar) E_G l = mbar + (1 - xi)(m_k - mbar), and V(G) = (1-xi) sigma2 +
    xi sigma2/K + 2 xi^2 (m_k - mbar)^2/(K-3), with xi = sigma2 (K-3)/s2, not capped.
    (Same declaration as eq_9.)
- alias: "sec_3_1_three_arms_risk"
  label: "Section 3.1, three arms"
  grade: "counterexample"
  back_translation: |
    Setting: K = |I| arms (I a finite type); data m in R^I; sigma2 in R^I the squared standard errors.
    mbar = (sum_k m_k)/K, s2 = sum_k (m_k - mbar)^2, xi_k = min(sigma2_k (K-3)/s2, 1) with x/0 = 0,
    js_k = mbar + (1 - xi_k)(m_k - mbar).
    If K = 3, then for any measure space (Omega, P), any function M from Omega to R^I, and any sigma2 and mu
    in R^I: the integral of sum_k (js_k(M) - mu_k)^2 equals the integral of sum_k (M_k - mu_k)^2.
- alias: "sec_3_1_three_arms"
  label: "Section 3.1, three arms"
  grade: "side result"
  back_translation: |
    Setting: K = |I| arms (I a finite type); data m in R^I; sigma2 in R^I the squared standard errors.
    mbar = (sum_k m_k)/K, s2 = sum_k (m_k - mbar)^2, xi_k = min(sigma2_k (K-3)/s2, 1) with x/0 = 0,
    js_k = mbar + (1 - xi_k)(m_k - mbar).
    If K = 3, then for all sigma2, m, k: js_k = m_k. (Same declaration as eq_1_card_three.)
- alias: "sec_3_1_repair"
  label: "Section 3.1, three arms"
  grade: "repair"
  back_translation: |
    Setting: K = |I| arms (I a finite type); data m in R^I; sigma2 in R^I the squared standard errors.
    mbar = (sum_k m_k)/K, s2 = sum_k (m_k - mbar)^2, xi_k = min(sigma2_k (K-3)/s2, 1) with x/0 = 0,
    js_k = mbar + (1 - xi_k)(m_k - mbar).
    For K >= 4, every mu in R^K, and every real sigma != 0, with y ~ N(mu, sigma^2 I_K) and
    sigma2_k = sigma^2 for all k: E sum_k (js_k(y) - mu_k)^2 < E sum_k (y_k - mu_k)^2. (Same declaration as
    sec_2_dominance_repair.)
- alias: "eq_4"
  label: "Equation (4)"
  grade: "regularity"
  back_translation: |
    Let mu be real, 0 < sigma2 <= tau2. Let theta ~ N(mu, tau2 - sigma2); given theta, let x ~ N(theta, sigma2)
    and, independently, y ~ rho, where rho is any probability law that does not depend on theta. For almost
    every (x, y) under their joint marginal law, the posterior of theta given (x, y) is
    N(mu + (1 - sigma2/tau2)(x - mu), (1 - sigma2/tau2) sigma2). (In Lean x is a vector of length one.)
- alias: "eq_4_precision"
  label: "Equation (4)"
  grade: "regularity"
  back_translation: |
    For real mu, m_k and 0 < sigma2 < tau2:
    (mu/(tau2 - sigma2) + m_k/sigma2) / (1/(tau2 - sigma2) + 1/sigma2) = mu + (1 - sigma2/tau2)(m_k - mu), and
    1/(1/(tau2 - sigma2) + 1/sigma2) = (1 - sigma2/tau2) sigma2.
- alias: "eq_5"
  label: "Equation (5)"
  grade: "matched"
  back_translation: |
    For real mu and 0 <= sigma2 <= tau2, the convolution of N(mu, tau2 - sigma2) and N(0, sigma2) is
    N(mu, tau2).
- alias: "app_A_precision"
  label: "Appendix A, unbiased precision"
  grade: "extra hypothesis"
  back_translation: |
    For K >= 4, any real c and tau != 0, with y ~ N(c 1, tau^2 I_K) (i.i.d. N(c, tau^2) coordinates):
    E[(K-3)/s2(y)] = 1/tau^2.
- alias: "app_A_precision_card_three"
  label: "Appendix A, unbiased precision"
  grade: "side result"
  back_translation: |
    If K = 3, c is real, tau != 0, and y ~ N(c 1, tau^2 I_3), then E[(K-3)/s2(y)] = 0, and 0 != 1/tau^2.
- alias: "app_A_mean"
  label: "Appendix A, unbiased precision"
  grade: "regularity"
  back_translation: |
    For a nonempty set of K arms, real c and tau, and y ~ N(c 1, tau^2 I_K): E mbar(y) = c.
- alias: "eq_6"
  label: "Equation (6)"
  grade: "matched"
  back_translation: |
    A definition, not a theorem. For real sigma2 and data m in R^I: mbar + (1 - xi)(m_k - mbar), where
    xi = sigma2 (K-3)/s2(m), not capped, with x/0 = 0.
- alias: "app_A_positive_part_def"
  label: "Appendix A, positive part"
  grade: "matched"
  back_translation: |
    A definition, not a theorem. For real sigma2 and data m in R^I: mbar + (1 - min(xi, 1))(m_k - mbar), where
    xi = sigma2 (K-3)/s2(m), with x/0 = 0.
- alias: "app_A_positive_part_eq_1"
  label: "Appendix A, positive part"
  grade: "side result"
  back_translation: |
    For real sigma2, data m, and arm k: the estimator of app_A_positive_part_def equals js_k of eq_1 with
    all variances sigma2.
- alias: "app_A_positive_part_example"
  label: "Appendix A, positive part"
  grade: "side result"
  back_translation: |
    Data m = (-1/10, 0, 0, 1/10), K = 4, unit variances; mbar, s2, xi (capped at 1) computed from m.
    The estimator of eq_6 at arm 1 is 49/10, and that of app_A_positive_part_def is 0.
- alias: "app_A_positive_part"
  label: "Appendix A, positive part"
  grade: "side result"
  back_translation: |
    For d >= 3, theta in R^d, y ~ N(theta, I_d), delta+(y) = max(0, 1 - (d-2)/||y||^2) y and deltaJS(y) = (1 -
    (d-2)/||y||^2) y: E||delta+ - theta||^2 <= E||deltaJS - theta||^2.
- alias: "eq_7"
  label: "Equation (7)"
  grade: "regularity"
  back_translation: |
    Setting: K = |I| arms (I a finite type); data m in R^I; sigma2 in R^I the squared standard errors.
    mbar = (sum_k m_k)/K, s2 = sum_k (m_k - mbar)^2, xi_k = min(sigma2_k (K-3)/s2, 1) with x/0 = 0,
    js_k = mbar + (1 - xi_k)(m_k - mbar).
    If sigma2_k (K-3)/s2 <= 1, then the normal law N(mu + (1 - sigma2_k l)(m_k - mu),
    max((1 - sigma2_k l) sigma2_k, 0)) at mu = mbar and l = (K-3)/s2 is
    N(js_k, max((1 - xi_k) sigma2_k, 0)). (Same declaration as eq_2; Eq. (7) is the case of equal sigma2_k.)
- alias: "eq_8"
  label: "Equation (8)"
  grade: "extra hypothesis"
  back_translation: |
    Let K >= 4 and m in R^I with s2(m) > 0. Let L(mu, t) be the product over k of the N(mu, t) density at m_k.
    There is c > 0 such that for all real mu and all t > 0, L(mu, t) = c * (N(mbar, t/K) density at mu) *
    (Inverse-Gamma(shape (K-3)/2, scale s2/2) density at t).
- alias: "eq_8_card_three"
  label: "Equation (8)"
  grade: "side result"
  back_translation: |
    Let K = 3 and m in R^I. With L as in eq_8, for every real c the function t -> integral of L(mu, t) over mu
    is not integrable on (c, infinity).
- alias: "eq_10"
  label: "Equation (10)"
  grade: "regularity"
  back_translation: |
    For real sigma2, K > 3, s2 > 0, G = Gamma(shape (K-3)/2, rate s2/2): int (1 - sigma2 l) sigma2 dG(l) = (1 -
    sigma2 (K-3)/s2) sigma2.
- alias: "eq_11"
  label: "Equation (11)"
  grade: "regularity"
  back_translation: |
    Let K > 3, s2 > 0, and sigma2, mbar, m_k real. Let l ~ Gamma(shape (K-3)/2, rate s2/2) and
    mu | l ~ N(mbar, 1/(K l)). Then Var(mu + (1 - sigma2 l)(m_k - mu)) = sigma2 xi/K +
    2 xi^2 (m_k - mbar)^2/(K-3), with xi = sigma2 (K-3)/s2, not capped.
- alias: "eq_9"
  label: "Equation (9)"
  grade: "regularity"
  back_translation: |
    Hierarchy, with l = 1/tau^2: l ~ nu; mu | l ~ N(mbar, 1/(K l)); and mu_k | mu, l ~
    N(mu + (1 - sigma2 l)(m_k - mu), max((1 - sigma2 l) sigma2, 0)). Pi(nu) is the resulting law of mu_k.
    Let sigma2 > 0, K > 3, s2 > 0, and mbar, m_k real. Let G = Gamma(shape (K-3)/2, rate s2/2) and T = G
    conditioned on l <= 1/sigma2. For a law nu of l put V(nu) = (1 - sigma2 E l) sigma2 +
    sigma2^2 (E l / K + (m_k - mbar)^2 Var l). Then:
    (1) E Pi(T) = m_k - sigma2 (m_k - mbar) E_T l, and Var Pi(T) = V(T);
    (2) m_k - sigma2 (m_k - mbar) E_G l = mbar + (1 - xi)(m_k - mbar), and V(G) = (1-xi) sigma2 +
    xi sigma2/K + 2 xi^2 (m_k - mbar)^2/(K-3), with xi = sigma2 (K-3)/s2, not capped.
- alias: "eq_9_exact"
  label: "Equation (9)"
  grade: "side result"
  back_translation: |
    Hierarchy, with l = 1/tau^2: l ~ nu; mu | l ~ N(mbar, 1/(K l)); and mu_k | mu, l ~
    N(mu + (1 - sigma2 l)(m_k - mu), max((1 - sigma2 l) sigma2, 0)). Pi(nu) is the resulting law of mu_k.
    Let nu be a probability law on the reals with finite second moment, l > 0 and sigma2 l <= 1 almost surely,
    K > 0, sigma2 >= 0. Then Var Pi(nu) = (1 - sigma2 E l) sigma2 + sigma2^2 (E l / K + (m_k - mbar)^2 Var l).
- alias: "eq_9_negative"
  label: "Equation (9)"
  grade: "side result"
  back_translation: |
    varApp(sigma2,K,xi,d) = (1-xi) sigma2 + xi sigma2/K + 2 xi^2 d^2/(K-3);
    varMain(sigma2,K,xi,s2,d) = (1-xi) sigma2 + xi s2/K + 2 xi^2 d^2/(K-3).
    varApp(1, 10, 7, 0) = -53/10.
- alias: "app_B_mixture_mean"
  label: "Appendix B, mixture view"
  grade: "regularity"
  back_translation: |
    For xi in [0, 1] and real sigma2, K, mbar, m_k: the measure (1-xi) N(m_k, max(sigma2, 0)) +
    xi N(mbar, max(sigma2/K, 0)) has mean mbar + (1-xi)(m_k - mbar).
- alias: "app_B_mixture_var"
  label: "Appendix B, mixture view"
  grade: "regularity"
  back_translation: |
    For xi in [0, 1], sigma2 >= 0, K > 0, and real mbar, m_k: the measure (1-xi) N(m_k, sigma2) +
    xi N(mbar, sigma2/K) has variance (1-xi) sigma2 + sigma2 xi/K + xi (1-xi)(m_k - mbar)^2.
- alias: "app_B_alternative_prior"
  label: "Appendix B, alternative prior"
  grade: "regularity"
  back_translation: |
    Let K >= 2 and m in R^I with s2(m) > 0. With L as in eq_8, there is c > 0 such that for all real mu and all
    t > 0, (1/t) L(mu, t) = c * (N(mbar, t/K) density at mu) * (Inverse-Gamma(shape (K-1)/2, scale s2/2)
    density at t).
- alias: "app_B_alternative_moments"
  label: "Appendix B, alternative prior"
  grade: "regularity"
  back_translation: |
    Hierarchy, with l = 1/tau^2: l ~ nu; mu | l ~ N(mbar, 1/(K l)); and mu_k | mu, l ~
    N(mu + (1 - sigma2 l)(m_k - mu), max((1 - sigma2 l) sigma2, 0)). Pi(nu) is the resulting law of mu_k.
    Let sigma2 > 0, K > 1, s2 > 0, and mbar, m_k real. Let G = Gamma(shape (K-1)/2, rate s2/2) and T = G
    conditioned on l <= 1/sigma2. For a law nu of l put V(nu) = (1 - sigma2 E l) sigma2 +
    sigma2^2 (E l / K + (m_k - mbar)^2 Var l). Then:
    (1) E Pi(T) = m_k - sigma2 (m_k - mbar) E_T l, and Var Pi(T) = V(T);
    (2) m_k - sigma2 (m_k - mbar) E_G l = mbar + (1 - xi)(m_k - mbar), and V(G) = (1-xi) sigma2 +
    xi sigma2/K + 2 xi^2 (m_k - mbar)^2/(K-1), with xi = sigma2 (K-1)/s2, not capped.
```

## Proof sketches

```yaml
- label: "Equation (1)"
  sketch: |
    Eq. (1) is the definition `js`, with `mbar`, `s2` and `xi` (capped at 1, and 0 when `s2 = 0`
    because Lean sets x/0 = 0). At K = 3 the factor K - 3 is zero, so `xi` is 0 and the estimate is
    the sample mean (`js_eq_self_of_card_three`). For K at most 2 with positive variance and spread,
    the ratio inside the minimum is negative, so `xi` is negative (`xi_neg_of_card_lt_three`).
- label: "Section 2, dominance claim"
  sketch: |
    Common sigma, K at least 4 (`js_risk_lt`): m_k - mbar is the projection of m onto the contrast space
    orthogonal to (1, ..., 1), which carries a standard Gaussian in dimension K - 1, so the excess loss
    over the sample means is, after an orthonormal change of basis, the excess of positive-part
    James-Stein toward zero in that dimension (`phi_comp_symm`). There `jsPlus_risk_lt` combines
    PaperLib's `jamesStein_mse_lt_ml` with `jsPlus_risk_le`. The counterexample `cx_not_dominate` reads
    Eq. (1) with arm-specific sigma_k, outside the paper's equal-variance setting: K = 20, one noisy arm
    with mean 2 and 19 precise arms with mean 0. On an event of probability above 0.55 (Chebyshev) the
    noisy arm is set to the grand mean and has squared error at least 2.9, so the risk exceeds 8/5
    against 1 + 19e-6 for the sample means.
- label: "Section 2, Stein inadmissibility"
  sketch: |
    This is `js_risk_lt`: for a common known sigma and K at least 4, Eq. (1) has strictly smaller compound
    risk than the sample means at every mu, which exhibits the better estimator. The route projects onto
    the (K - 1)-dimensional contrast space and applies positive-part James-Stein dominance there
    (`jsPlus_risk_lt`). The same lemma with d = 3 shows that shrinking toward a fixed point already works
    at K = 3.
- label: "Section 2, consistency"
  sketch: |
    Since xi_k is at most sigma_k^2 (K - 3)/s^2 and also at most 1, and (m_k - mbar)^2 is at most s^2, the
    step |m_k^JS - m_k| is at most sqrt(sigma_k^2 (K - 3)) for every data vector (`abs_js_sub_le`). The
    triangle inequality and convergence of m_k in measure then give `tendstoInMeasure_js`. This avoids
    the paper's claim that (K - 3)/s^2 converges, which fails at equal means: there xi_k is unchanged when
    the noise scale shrinks (`xi_scale_free`) and is positive for K at least 4 (`xi_pos`), so it does not
    tend to zero (`not_tendsto_xi_zero`).
- label: "Equation (2)"
  sketch: |
    Substitute mu = mbar and 1/tau^2 = (K - 3)/s^2 in the normal law of Eq. (4) (`armKernel`). When
    sigma^2 (K - 3)/s^2 is at most 1, the cap in `xi` does not bind, so the mean is Eq. (1) and the
    variance is (1 - xi) sigma^2 by definition (`plugin_posterior`).
- label: "Equation (3)"
  sketch: |
    Subtracting Eq. (9) from Eq. (3) leaves xi (s^2 - sigma^2)/K (`varMain_sub_varApp`), so Eq. (3) is too
    small when s^2 < sigma^2 and too large when the cap on xi does not bind (`varMain_lt_varApp`,
    `varApp_le_varMain`). `var_collapse_example` evaluates both at four nearly equal sample means: 1/40
    against 27/100. The step that fails is the copy from the appendix, where the uncertainty in mu
    contributes sigma^4 E[1/tau^2]/K = xi sigma^2/K. The repair `posterior_mean_variance` derives Eq. (9)
    from the hierarchical posterior, as in the sketch of Eq. (9).
- label: "Section 3.1, three arms"
  sketch: |
    At K = 3 the factor K - 3 vanishes, so xi_k = 0 and Eq. (1) returns m_k for every data vector and every
    sigma_k (`js_eq_self_of_card_three`). The losses are then equal in every sample, and so are their
    integrals under any law (`risk_eq_of_card_three`). The repair is `js_risk_lt`: with a common sigma the
    gain is strict from K = 4 on, because the contrast space then has dimension at least 3.
- label: "Equation (4)"
  sketch: |
    TauCeti's normal-normal update (`TauCeti.posterior_gaussianReal_gaussianReal`) with one observation
    gives the posterior given the arm's own mean. `posterior_prod_const` shows that adding data whose law
    does not depend on the parameter changes nothing: both sides integrate every nonnegative function of
    (data, parameter) to the same value, by Tonelli and `compProd_posterior_eq_map_swap`. Rewriting the
    weights gives the shrinkage form (`arm_posterior`). The precision form is algebra (`precision_form`).
- label: "Equation (5)"
  sketch: |
    The sum of independent normals is normal with added means and variances
    (`gaussianReal_conv_gaussianReal`), and (tau^2 - sigma^2) + sigma^2 = tau^2 (`marginal_law`).
- label: "Appendix A, unbiased precision"
  sketch: |
    For K at least 4, write m = c 1 + tau x with x standard Gaussian. Then s^2 is tau^2 times the squared
    norm of the projection of x onto the contrast space, a standard Gaussian in dimension K - 1
    (`integral_K3_div_s2`). PaperLib's inverse second moment 1/(d - 2) at d = K - 1 gives
    E[(K - 3)/s^2] = 1/tau^2. At K = 3 the integrand is zero (`integral_K3_div_s2_card_three`). The mean of
    mbar is the average of the coordinate means (`integral_mbar`).
- label: "Equation (6)"
  sketch: |
    A definition, `ebRaw`: the shrinkage estimator with a common sigma and xi = sigma^2 (K - 3)/s^2, not
    capped at 1. It agrees with the positive part when xi is at most 1 (`ebRaw_eq_ebPos`).
- label: "Appendix A, positive part"
  sketch: |
    A definition, `ebPos`: Eq. (6) with xi replaced by min(xi, 1). It is Eq. (1) with equal standard errors,
    by unfolding (`ebPos_eq_js`). `ebRaw_ne_ebPos_example` evaluates both on four nearly equal sample means.
    The side result `jsPlus_risk_le` concerns the canonical problem y ~ N(theta, I_d): the positive part's
    loss is the James-Stein loss minus a^2 |y|^2 minus 2 a (theta . y), with
    a = ((d - 2)/|y|^2 - 1)^+ (`norm_jsPlus_sub_sq`), and E[a (theta . y)] is nonnegative because a is even
    (`integral_mul_inner_nonneg`).
- label: "Equation (7)"
  sketch: |
    Substitute mu = mbar and 1/tau^2 = (K - 3)/s^2 in the normal law of Eq. (4) (`armKernel`). When
    sigma^2 (K - 3)/s^2 is at most 1, the cap in `xi` does not bind, so the mean is Eq. (1) and the
    variance is (1 - xi) sigma^2 by definition (`plugin_posterior`).
    Eq. (7) is the case of a common sigma.
- label: "Equation (8)"
  sketch: |
    Splitting sum_k (m_k - mu)^2 into s^2 + K (mu - mbar)^2 factors the likelihood into a constant, the power
    t^(-(K-1)/2), exp(-s^2/(2t)), and the N(mbar, t/K) density at mu (`likelihood_factor`). The middle two
    are the inverse-gamma density with shape (K - 3)/2, up to a constant, when that shape is positive
    (`flat_posterior`). At K = 3 the integral over mu is a constant times exp(-s^2/(2t))/t, which for
    large t is at least a multiple of 1/t, and 1/t is not integrable at infinity
    (`flat_posterior_improper`).
- label: "Equation (10)"
  sketch: |
    Under the stipulated law 1/tau^2 ~ Gamma((K - 3)/2, rate s^2/2), linearity reduces the integral
    of (1 - sigma^2 l) sigma^2 to the Gamma mean (K - 3)/s^2, from TauCeti
    (`posterior_first_term`).
- label: "Equation (11)"
  sketch: |
    Given l = 1/tau^2, the conditional mean is affine in mu, so its first two moments under N(mbar, 1/(K l))
    are polynomials in l (`integral_armMean_sq_muKernel`). Integrating over l and subtracting the squared
    mean gives sigma^4 (E l/K + d^2 Var l) for any law of l with two moments (`variance_armMean`), which is
    the paper's total-variance step in one computation. TauCeti's Gamma mean (K - 3)/s^2 and variance
    2 (K - 3)/s^4 finish the proof (`second_term_gamma`).
- label: "Equation (9)"
  sketch: |
    The posterior of mu_k is built as a mixture over (l, mu), with l = 1/tau^2 restricted to l <= 1/sigma^2 so
    that the conditional variance is nonnegative. The law of total variance (`Kernel.variance_comp`) splits
    its variance into the mean of (1 - sigma^2 l) sigma^2 and the variance of the conditional mean, which
    is `variance_armMean`; this gives `armPost_variance` for any such law of l. The paper then replaces the
    restricted moments of l by the Gamma ones, and `hierVar_gamma` evaluates the formula there
    (`posterior_mean_variance`). The size of that replacement is not bounded, in the paper or here.
- label: "Appendix B, mixture view"
  sketch: |
    The integral of a function under the mixture is the weighted sum of its integrals under the two normal
    laws (`integral_mixPost`). With the function x this gives the mean (`mixPost_mean`), and with x^2, using
    the normal second moment v + m^2, it gives the second moment, from which the squared mean is
    subtracted (`mixPost_variance`).
- label: "Appendix B, alternative prior"
  sketch: |
    The factor 1/t raises the shape in `prior_mul_likelihood` by one, from (K - 3)/2 to (K - 1)/2
    (`inv_prior_posterior`). The moments of mu_k follow from the same argument as Eq. (9), which is proved
    for a Gamma law of shape N/2 with any N > 0 (`armPost_truncGamma`), at N = K - 1
    (`posterior_mean_variance_alt`).
```
