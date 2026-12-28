# Proof check: Deng, Li & Lu, "On Post-Selection Inference in A/B Tests" (arXiv:1910.03788)

Lean: `ExperimentLib/Papers/DengLiLu/` (namespace `ExperimentLib.DengLiLu`).
Sorry-free; `#print axioms` on every alias in `Paper.lean` shows only `propext`,
`Classical.choice` and `Quot.sound`. Built by the `ExperimentLib.Papers.DengLiLu.+` glob
in `lakefile.toml`. Python mirror: `tests/test_exact_deng_li_lu.py` (exact `Fraction` arithmetic
for the conjugate-Gaussian quantities and the counterexamples, quadrature for everything with a
Gaussian tail integral; 79 tests pass). Linear: JRN-681. Zotero: `R4SAFACD`.

Source: arXiv v2 (30 May 2021, the latest on 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/1910.03788/src/preprint.tex`, licence arXiv
non-exclusive distribution 1.0 (so `formalPapers := .ineligible`). I also read three files of the
authors' released R code (`github.com/lycbest1-yicheng/ghidorah`, commit `851227c`, MIT licence;
copies in `~/data/experiment-lib/papers/1910.03788/code/`): `methods/BFBound/bfbound.R`,
`methods/EBmle/ebmle.R` and `methods/MixturePrior/mixture.R`.

Read from: LaTeX source. This outline backfill read `src/preprint.tex` on 2026-12-24. The original
check also read the LaTeX source, as the paragraph above records.

The paper has no numbered theorems and no proofs. Its mathematical content is the numbered
displays, eqs. (1)–(14), Remark 1, and unnumbered claims in Sections 1.2, 2.2, 3.2 and 4.1–4.3:
(1) the conditional-MLE equation, (2) Tweedie's formula, (3) the James–Stein posterior mean,
(4)–(8) the Laplace-prior posterior mean and variance, (9)–(10) the Ghidorah mixture posterior,
(11) the adjusted p-value, (12)–(13) the cold-start bounds on the posterior mean and variance, and
(14) the bound on the posterior odds. So the check is of formulas, not of proofs.

## Summary

The formulas behind the methods the paper recommends are right. Tweedie's formula (2) holds for
every finite prior, and I prove it in that generality. The James–Stein mean (3), the Laplace
posterior mean and variance (4)–(5) with their asymptotes (Section 3.2), the Ghidorah mixture rule (9)–(10), the two
experiment-splitting identities (Sections 2.2 and 4.1), the selection-bias formula behind eq. (1)
and Remark 1, and the variance-reduction claim of Section 4.2 all check out.

There are six minor errors, five in Section 4.3 (the cold-start method) and one in Section 3.4. The
authors' R code has the first two right:

- **Finding 1. Eq. (14) is upside down (minor).** As printed, the posterior odds of `H₁` are at most the
  prior odds times `−e z log z`. That factor is at most one for every `z`, so no data could raise
  the odds of an effect, and for `z < 1/e` a more significant result would lower them. The bound of
  Sellke, Bayarri, and Berger (2001) goes the other way: the posterior odds of `H₁` are at most the
  prior odds divided by `−e z log z`. Lean counterexample (`postOdds_gt_printed_sbb_bound`); the R
  code divides.
- **Finding 2. Eq. (13)'s bound has `P(H₁ | Δ)³` where `P(H₁ | Δ)` belongs (minor).** The printed
  expression is not an upper bound. Lean counterexample and repair (`printedVarBound_counterexample`,
  `postVar_symmetric_mixture_le`); the R code computes the repaired bound.
- **Finding 3. "Because of log-concavity, `E(μ | Δ, H₁) ≤ Δ`" is false, and so is the inequality of eq. (12)
  that rests on it (minor).** The alternative `Normal(2, 1)` is log-concave and has posterior mean
  `3/2` at `v = Δ = 1`. Lean counterexamples (`logConcave_mean_counterexample`,
  `eq12_counterexample`). Both hold for alternatives that are log-concave and symmetric about zero
  (`postMean_mem_of_symmetric`, `postMean_symmetric_mixture_le`).
- **Finding 4. Plugging the bound on `P(H₁ | Δ)` into eq. (13) does not bound the variance (minor).** The
  right side of eq. (13), even repaired, is not monotone in `P(H₁ | Δ)`. Lean counterexample with
  the Sellke–Bayarri–Berger value itself (`plugIn_counterexample`): the variance is above 2.8 and
  the plug-in value below 1.3. The R code shares this one.
- **Finding 6. Eq. (14), right way up, is still not a bound over the alternatives the text describes
  (minor).** A smooth symmetric log-concave density, unimodal at zero with decaying tails, beats it
  by 1% at `z = 0.01`, and a uniform one by 2%. Numerical (quadrature), not Lean. The paper defers
  the exact assumption to a source I have not read.
- **Finding 10. Section 3.4: more movement correlation, or less noise correlation, need not make a related
  metric more informative (minor).** In the unit-variance normal case the gain is
  `(r − ρ)²/(8 − 2(r + ρ)²)`. Lean counterexamples to both halves
  (`relatedMetrics_counterexample`).

One remark and three nits, none of them an error in a result the paper relies on:

- **Finding 5. The adjusted p-value (11) can exceed one (remark).** Under a prior with a point mass at
  zero, which Ghidorah and the cold-start prior both have, the mass at zero is counted in both
  `P(μ ≥ 0 | Δ)` and `P(μ ≤ 0 | Δ)`. Proved in Lean (`adjP_ge`, `adjP_gt_one`).
- **Finding 7. Eq. (1) writes `σ` for the standard deviation of `Δ`, which is `σ/√N` everywhere else
  (nit).**
- **Finding 8. The Bernstein–von Mises justification for the interval `E(μ | Δ) ± 1.96 √Var(μ | Δ)` does not
  apply to a prior with a point mass at zero (nit).** Argued by hand, not formalized.
- **Finding 9. Section 4.2 writes `Var(μ | X)` for `Var(μ | Δ)` (nit).**

What I verified and how: findings 1 to 5 and 10 have Lean proofs. Finding 10 takes the
conditional-variance formula for jointly normal variables as the definition of `Var(μ₁ | Δ₁, Δ₂)`.
Finding 6 is numerical only. Finding 8 is a hand argument. Findings 7 and 9 are readings of the
source. I did not read Sellke, Bayarri, and Berger (2001), which is not in the Zotero library: the
direction of their bound in finding 1 rests on the Lean counterexample to the printed direction, on
the authors' code, and on numerical Bayes factors for normal, Laplace, and uniform alternatives.

## Paper outline

Backfilled on 2026-12-24, after the Lean was written. Statements are copied from the LaTeX by line
range, with the paper's macros unexpanded (`\e` is the expectation, `\var` the variance).

```yaml
estimand: "the treatment effect mu, through its posterior mean E(mu | Delta) and variance Var(mu | Delta) given the observed difference Delta"
settings:
  frequentist:
    random: "the estimate Delta"
    fixed: "the effect mu and the variance sigma^2/N"
    law: "Delta ~ Normal(mu, sigma^2/N), by the central limit theorem"
    results: ["Section 1.2, selection bias", "Equation (1)", "Remark 1"]
  splitting:
    random: "mu, Delta_A, and Delta_B"
    fixed: "the split sample sizes"
    law: "Delta_B = mu + epsilon_B with epsilon_B independent of split A and mu"
    results: ["Section 2.2, experiment splitting", "Section 4.1, second moment"]
  bayes:
    random: "mu and Delta"
    fixed: "the noise variance sigma^2/N and the prior"
    law: "mu ~ pi and Delta given mu ~ Normal(mu, sigma^2/N); pi is general, Gaussian, Laplace, the Ghidorah mixture, or a zero and log-concave mixture"
    results: ["Equation (2)", "Equation (3)", "Equation (4)", "Equation (5)", "Equation (6)", "Equation (7)", "Equation (8)", "Section 3.2, bounded bias correction", "Equation (9)", "Equation (10)", "Section 3.4, related metrics", "Equation (11)", "Section 4.2, variance reduction", "Section 4.3, log-concave mean bound", "Equation (12)", "Equation (13)", "Equation (14)", "Section 4.3, plug-in of the odds bound"]
results:
  - label: "Section 1.2, setup"
    kind: "assumption"
    source: "own"
    statement: |
      We consider a standard A/B test with a treatment and a control group of sample sizes $N_T$ and $N_C$ and metric values $Y_T$ and $Y_C$, respectively. A metric could be in the form of an average across i.i.d. samples, but is not limited to it.
      The central limit theorem entails that when sample sizes are large enough, the estimated treatment effect
      $
      \Delta = Y_T-Y_C
      $
      approximately follows a Gaussian distribution with mean $\mu$ and variance
      $
      \sigma_T^2/N_T+\sigma_C^2/N_C.
      $
      With i.i.d. observations, $\sigma_T^2$ and $\sigma_C^2$ are sample variances of the respective groups. With non i.i.d. observations, we need to leverage more advanced methods (e.g., the Delta method \citep{Deng:2017}) to properly calculate the sample variances. We define the effective sample size and pooled variance as
      \begin{equation*}
      N = \left (\frac{1}{N_T}+\frac{1}{N_C}\right)^{-1},
      \quad
      \sigma^2 = N \left( \frac{\sigma_T^2}{N_T} + \frac{\sigma^2_C}{N_C} \right).
      \end{equation*}
      Consequently,
      $
      \Delta \sim \text{Normal}(\mu,\sigma^2/N).
      $
      Our goal is to infer the average treatment effect $\mu$, and $\Delta$ is an unbiased estimator of $\mu$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 1.2, selection bias"
    kind: "result"
    source: "own"
    statement: |
      However, if we repeatedly sample many times, and only report if $\Delta>\mu+1.65\sigma/\sqrt{N}$,\footnote{$\mu$ is unknown in reality. This example is just for illustration. } then by the tail probability, 5\% of the cases would meet this criterion, all of which would over-estimate $\mu$.
    inherits: ["Section 1.2, setup"]
    depends_on: []
    readings: []
  - label: "Equation (1)"
    kind: "result"
    source: "own"
    statement: |
      A conditional maximum likelihood estimate (CMLE) is a traditional maximum likelihood inference conducted under some selection criterion. More specifically, the distribution under the null hypothesis is conditioned on the action of selection and the inference is conducted accordingly. \citet{reid2017post} studied the inference of a Gaussian mean $\mu$ with known variance $\sigma^2,$ under the selection criteria $|\Delta| \ge K,$ a setup close to A/B testing. In this case, the CMLE is a solution of $\mu$ to the following equation
      \begin{equation}\label{eq:cmle}
          \Delta - \mu = \sigma \frac{\phi\left(\frac{K-\mu}{\sigma}\right) - \phi\left (\frac{-K-\mu}{\sigma}\right)}{\Phi\left(\frac{-K-\mu}{\sigma}\right)+1-\Phi\left(\frac{K-\mu}{\sigma}\right)}\ .
      \end{equation}
      This CMLE has an intuitive explanation of iterative bias correction. If we know $\mu$, then the expected selection bias $\e (\Delta - \mu | |\Delta|>K)$ is the right hand side of \eqref{eq:cmle}. Because we don't know $\mu$, we equate the expected bias to the observed bias $\Delta - \mu$ and obtain \eqref{eq:cmle}, by means of an iterative procedure.
    inherits: ["Section 1.2, setup"]
    depends_on: []
    readings:
      - choice: "The scale sigma in Eq. (1)."
        reading: "sigma is the standard deviation of Delta (sigma/sqrt(N) in the notation of Section 1.2)."
        evidence: "The sentence before the display takes a Gaussian mean mu with known variance sigma^2, observed through Delta."
      - choice: "Selection |Delta| >= K in the text, |Delta| > K in the expectation."
        reading: "The two events are used interchangeably."
        evidence: "They differ by a null set, since Delta has a Gaussian density."
  - label: "Remark 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{remark}
      \citet{lee2018winner} applied expected bias correction to A/B testing, focusing on the marginal expectation
      $
      \e [(\Delta - \mu) \mathds{1}_{|\Delta|>K}]
      $
      instead of the conditional expectation, and stopping at the first iteration. Consequently, their correction can be applied to a compound estimation of a group of estimates, not to each individual.
      \end{remark}
    inherits: ["Section 1.2, setup"]
    depends_on: ["Equation (1)"]
    readings:
      - choice: "The remark names the marginal expectation but states no value for it."
        reading: "The quantity is E[(Delta - mu) 1{|Delta| > K}] under Delta ~ Normal(mu, v); any closed form is supplied by the formalization."
        evidence: "The display in the remark."
  - label: "Section 2.2, pseudo-replication"
    kind: "assumption"
    source: "own"
    statement: |
      An attainable alternative to assess post-selection bias is through replication. For a given post-selected estimate, if we re-run the exact same experiment and conduct the same analysis without selection for the replication, the new estimate should be unbiased. By comparing the two estimates, we can assess the bias. In practice, a pseudo-replication pair can be formed by randomly splitting the experiment traffic into two splits $A$ and $B$ \citep{coey2019improving}, where split $A$ is treated as the first run, and split $B$ is its replication.
      If both $\Delta_A$ and $\Delta_B$ are unbiased with independent noises, the observations should be along the reference line $\Delta_B=\Delta_A$.
    inherits: ["Section 1.2, setup"]
    depends_on: []
    readings: []
  - label: "Section 2.2, experiment splitting"
    kind: "result"
    source: "own"
    statement: |
      \citet{coey2019improving} pointed out that we could leverage the data points in Figure~\ref{fig:illust} (including those not passing the selection criterion) to train a regression model to predict $\Delta_B$ by $\Delta_A$. Because
      $$
      \e (\Delta_B|\Delta_A)
      =
      \e (\mu|\Delta_A),
      $$
      we immediately obtain a predictive model of $\mu$ given $\Delta_A.$
    inherits: ["Section 2.2, pseudo-replication"]
    depends_on: []
    readings:
      - choice: "What makes E(Delta_B | Delta_A) equal E(mu | Delta_A)."
        reading: "Delta_B = mu + epsilon_B with epsilon_B of mean zero given Delta_A."
        evidence: "Section 1.2 takes Delta unbiased for mu, the introduction takes independent noises across splits, and Section 4.1 states the noise is independent of split A and mu."
  - label: "Section 2.3, prior and sampling model"
    kind: "assumption"
    source: "own"
    statement: |
      Bayesian methods are known to be immune to post-selection bias, by conditioning on the observations \citep{efron2010large,efron2011tweedie,senn2008note,Lu:2016,Deng:2016a}. Consider a prior distribution
      $
      \mu\sim \pi
      $
      and the subsequent data-generating process
      $
      \Delta \mid \mu \sim \text{Normal}(\mu, \sigma^2/N).
      $
      We can compute the posterior mean
      $
      \e (\mu|\Delta)
      $
      by the classic Tweedie's formula \citep{efron2011tweedie}. To be specific, let $l$ be the marginal log-likelihood of $\Delta$ (with fixed sample size $N$),
    inherits: ["Section 1.2, setup"]
    depends_on: []
    readings:
      - choice: "Which priors pi are allowed."
        reading: "Any prior distribution on mu."
        evidence: "The text places no restriction before Eq. (2)."
  - label: "Equation (2)"
    kind: "result"
    source: "own"
    statement: |
      \begin{equation}
      \label{eq:tweedie}
      \e (\mu|\Delta)
      =
      \Delta + \frac{\sigma^2}{N} l^\prime (\Delta),
      \quad
      \var (\mu|\Delta)
      =
      \frac{\sigma^2}{N}
      \left\{
      1+\frac{\sigma^2}{N} l''(\Delta)
      \right\}.
      \end{equation}
    inherits: ["Section 2.3, prior and sampling model"]
    depends_on: []
    readings:
      - choice: "The meaning of l."
        reading: "l is the log of the marginal density of Delta under the prior, and primes are derivatives in Delta."
        evidence: "The sentence before the display (marginal log-likelihood of Delta with fixed N)."
  - label: "Equation (3)"
    kind: "result"
    source: "own"
    statement: |
      In particular, if
      $
      \mu \sim \textrm{Normal}(0, \tau^2),
      $
      then
      $
      l'(\Delta)
      $
      is a linear function of $\Delta$ with the posterior mean
      \begin{equation}
      \label{eq:js}
      \e (\mu|\Delta)
      =
      \frac{\tau^2}{\sigma^2/N+\tau^2}\Delta.
      \end{equation}
    inherits: ["Section 2.3, prior and sampling model"]
    depends_on: ["Equation (2)"]
    readings:
      - choice: "The second argument of Normal(0, tau^2)."
        reading: "tau^2 is the prior variance."
        evidence: "The shrinkage factor tau^2 / (sigma^2/N + tau^2) in Eq. (3)."
  - label: "Section 3.2, Laplace prior"
    kind: "assumption"
    source: "own"
    statement: |
      While the Gaussian prior satisfies the thin-tailed scenario, we choose the Laplace prior with mean 0 and variance $\nu^2$ to cover the heavy-tailed one, which is also an important component of another new method proposed in the next section.
    inherits: ["Section 2.3, prior and sampling model"]
    depends_on: []
    readings: []
  - label: "Equation (4)"
    kind: "result"
    source: "own"
    statement: |
      Not only does the Laplace prior yield a closed form posterior mean and variance under Gaussian noise, i.e.,
      \begin{align}\label{eq:lapreg}
          \e (\mu|\Delta) &= w(\Delta)(\Delta+b) + (1-w(\Delta))(\Delta - b),\\
      \end{align}
    inherits: ["Section 3.2, Laplace prior"]
    depends_on: ["Equation (6)", "Equation (7)"]
    readings: []
  - label: "Equation (5)"
    kind: "result"
    source: "own"
    statement: |
      \begin{align}\label{eq:lapreg}
      \var(\mu|\Delta) &=  \frac{\sigma^2}{N} - \frac{4\sigma^4}{N^2\nu^2}\frac{(F(\Delta)+F(-\Delta))f(\Delta)-2F(\Delta)F(-\Delta)}{(F(\Delta)+F(-\Delta))^2},
      \end{align}
    inherits: ["Section 3.2, Laplace prior"]
    depends_on: ["Equation (6)", "Equation (7)", "Equation (8)"]
    readings: []
  - label: "Equation (6)"
    kind: "definition"
    source: "own"
    statement: |
      where
      \begin{align}
          b &= \frac{\sigma^2\sqrt{2}}{N\nu} \ , \quad  w(\Delta) = F(\Delta)/(F(\Delta)+F(-\Delta)), \\
      \end{align}
    inherits: ["Section 3.2, Laplace prior"]
    depends_on: []
    readings: []
  - label: "Equation (7)"
    kind: "definition"
    source: "own"
    statement: |
      \begin{align}
      F(\Delta) &= \exp \left(\frac{\sqrt{2}\Delta}{\nu}\right) \Phi\left( \frac{\sqrt{N}}{\sigma}(-\Delta-b) \right), \ \Phi - \text{Gaussian CDF},\\
      \end{align}
    inherits: ["Section 3.2, Laplace prior"]
    depends_on: ["Equation (6)"]
    readings: []
  - label: "Equation (8)"
    kind: "definition"
    source: "own"
    statement: |
      \begin{align}
      f(\Delta) &= \frac{\nu\sqrt{N}}{\sigma\sqrt{2}}\exp \left(\frac{\sqrt{2}\Delta}{\nu}\right) \phi\left( \frac{\sqrt{N}}{\sigma}(-\Delta-b) \right), \ \phi - \text{Gaussian PDF},\
      \end{align}
    inherits: ["Section 3.2, Laplace prior"]
    depends_on: []
    readings: []
  - label: "Section 3.2, bounded bias correction"
    kind: "result"
    source: "own"
    statement: |
      it generates \emph{bounded bias correction}, i.e., for large positive $\Delta$, the regression prediction will move close to
      $
      \Delta - \sqrt{2}\sigma^2 / (N\nu)
      $
      and for negative $\Delta$, the asymptote is
      $
      \Delta + \sqrt{2}\sigma^2 / (N\nu)
      $

      , which fits well with the observation made from Figure \ref{fig:illust}. In contrast, the linear multiplier correction property from a Gaussian prior yields a correction that grows as $|\Delta|$ increases boundlessly.
    inherits: ["Section 3.2, Laplace prior"]
    depends_on: ["Equation (3)", "Equation (4)", "Equation (6)"]
    readings:
      - choice: "What bounded bias correction asserts."
        reading: "E(mu | Delta) - Delta tends to -sqrt(2) sigma^2/(N nu) as Delta grows and to +sqrt(2) sigma^2/(N nu) as Delta falls, so the correction stays bounded."
        evidence: "The two asymptotes stated, and the contrast with the unbounded Gaussian correction."
  - label: "Section 3.3, Ghidorah prior"
    kind: "assumption"
    source: "own"
    statement: |
      As the name indicates, the \emph{Ghidorah}\footnote{See \url{https://en.wikipedia.org/wiki/King\_Ghidorah}} prior is a mixture of three components -- the first is zero representing practically negligible effect, the second attends to a Gaussian prior for incremental effects, and the third has a Laplace prior watching out for potential breakthrough, heavier-than-Gaussian-tailed, effects.
      We chose a mixture prior for its simple posterior mean and variance form. Let $\hat{\mu}_G(\Delta)$ and $\hat{\mu}_L(\Delta)$ be the respective posterior means of the Gaussian and Laplace component, $p_G(\Delta)$ and $p_L(\Delta)$ the respective posterior probabilities of the two components being active (the rest is $0$ component), and $\var_G(\Delta)$ and $\var_L(\Delta)$ the respective posterior variances.
    inherits: ["Section 2.3, prior and sampling model"]
    depends_on: []
    readings: []
  - label: "Equation (9)"
    kind: "result"
    source: "own"
    statement: |
      \begin{align}
          \e (\mu|\Delta)  = & p_G(\Delta)\hat{\mu}_G(\Delta) + p_L(\Delta)\hat{\mu}_L(\Delta) \\
      \end{align}
    inherits: ["Section 3.3, Ghidorah prior"]
    depends_on: []
    readings: []
  - label: "Equation (10)"
    kind: "result"
    source: "own"
    statement: |
      \begin{align}
      \var (\mu|\Delta)  = & p_G(\Delta)\var_G(\Delta) + p_L(\Delta)\var_L(\Delta) \notag \\
          + & p_G(\Delta)\hat{\mu}_G(\Delta)^2 + p_L(\Delta)\hat{\mu}_L(\Delta)^2 - \e (\mu|\Delta)^2 \label{eq:ghidorahvar}
      \end{align}
    inherits: ["Section 3.3, Ghidorah prior"]
    depends_on: ["Equation (9)"]
    readings: []
  - label: "Section 3.4, related metrics"
    kind: "result"
    source: "own"
    statement: |
      Another enhancement to TARwES is to go beyond the target metric and include observations or EB predictions of other metrics as features. Consider
      $$
      (\mu_1,\mu_2)\sim \pi \quad (\Delta_1,\Delta_2)\sim \text{Normal}\big((\mu_1,\mu_2),\Sigma \big) \ .
      $$
      The information $\Delta_2$ has for $\mu_1$ is greater if 1) the correlation between the underlying movement $\mu_1$ and $\mu_2$ is larger, or 2) the correlation between the noises in $\Sigma$ is lower.
    inherits: ["Section 2.3, prior and sampling model"]
    depends_on: []
    readings:
      - choice: "What the information Delta_2 has for mu_1 is."
        reading: "What Delta_2 adds to Delta_1: the reduction in Var(mu_1 | Delta_1) from also observing Delta_2."
        evidence: "The next sentences say Delta_2 is not helpful when Delta_1 = Delta_2, which is about adding Delta_2 to Delta_1, and speak of the practical benefit of adding extra metrics."
      - choice: "What is held fixed when a correlation changes."
        reading: "The variances and the other correlation."
        evidence: "The two conditions are listed separately, as alternatives."
  - label: "Section 4.1, split-B noise"
    kind: "assumption"
    source: "own"
    statement: |
      Let $\Delta_B = \mu + \epsilon_B$ where $\epsilon_B$ is a noise independent of split A and $\mu$,
    inherits: ["Section 2.2, pseudo-replication"]
    depends_on: []
    readings:
      - choice: "Mean and variance of epsilon_B."
        reading: "E(epsilon_B) = 0 and E(epsilon_B^2) = sigma^2/N_B."
        evidence: "Delta_B is unbiased for mu (Section 2.2), and the display replaces E(epsilon_B^2 | Delta_A) by sigma^2/N_B."
  - label: "Section 4.1, second moment"
    kind: "result"
    source: "own"
    statement: |
      \begin{align*}
      \e (\Delta_B^2|\Delta_A) & = \e(\mu^2|\Delta_A) + 2\e(\mu\epsilon_B|\Delta_A) + \e(\epsilon_B^2|\Delta_A) \\ & = \e(\mu^2|\Delta_A) + \sigma^2/N_B \ .
      \end{align*}
      Therefore, $\e(\mu^2|\Delta_A) = \e (\Delta_B^2|\Delta_A) - \sigma^2/N_B$ can be used to predict the second moment and the variance.
    inherits: ["Section 4.1, split-B noise"]
    depends_on: []
    readings: []
  - label: "Equation (11)"
    kind: "definition"
    source: "own"
    statement: |
      $p-$value can be defined as the smallest $\alpha$ such that the two sided $1-\alpha$ symmetric confidence interval excludes $0$.
      We define adjusted $p-$value as
      \begin{equation}2\times \min\{P(\mu \ge 0|\Delta),P(\mu\le 0|\Delta)\} \ .
      \end{equation}\label{eq:adjp}
    inherits: ["Section 2.3, prior and sampling model"]
    depends_on: []
    readings:
      - choice: "Whether the value is capped at one."
        reading: "No cap, as printed."
        evidence: "The display is 2 min of the two posterior probabilities with nothing else."
  - label: "Section 4.2, variance reduction"
    kind: "result"
    source: "own"
    statement: |
      Tweedie's formula for the posterior variance \eqref{eq:tweedie} shows
      $$
      \var(\mu|X) = \frac{\sigma^2}{N}\{1+ \frac{\sigma^2}{N}\times l''(\Delta)\} \ .
      $$
      Posterior variance is smaller than $\frac{\sigma^2}{N}$ when $l''(\Delta)<0$. Thus, uncertainty reduction is guaranteed if the marginal likelihood is log-concave, because the marginal likelihood of $\Delta$ is a convolution of the prior density and a Gaussian density of noise. It can be shown that the convolution of two log-concave densities is log-concave. It is easy to see Gaussian is log-concave. Therefore if our prior is log-concave, the empirical Bayes confidence interval will be narrower than the standard unadjusted $\sigma^2/N$.
    inherits: ["Section 2.3, prior and sampling model"]
    depends_on: ["Equation (2)"]
    readings:
      - choice: "Var(mu | X) in the display."
        reading: "Var(mu | Delta)."
        evidence: "The display is Eq. (2) and its right side is a function of Delta."
      - choice: "What a log-concave prior is, and whether narrower is strict."
        reading: "The prior has a log-concave density, and the claim is Var(mu | Delta) <= sigma^2/N."
        evidence: "The argument convolves the prior density with the noise density, and log-concavity gives only l'' <= 0."
  - label: "Section 4.3, cold-start prior"
    kind: "assumption"
    source: "own"
    statement: |
      We postulate a prior for the effect $\mu$ that is a mixture of $0$ with probability $p$ and a log-concave distribution with probability $1-p$. In statistical null hypothesis testing, the $0$ component is the null hypothesis $H_0$ and the alternative part is the alternative $H_1$.
    inherits: ["Section 2.3, prior and sampling model"]
    depends_on: []
    readings: []
  - label: "Section 4.3, log-concave mean bound"
    kind: "result"
    source: "own"
    statement: |
      Because of log-concavity, for positive $\Delta$,
      $$
      \e (\mu|\Delta,H_1)\le \Delta , \quad \var(\mu|\Delta,H_1)\le \sigma^2/N\ .
      $$
    inherits: ["Section 4.3, cold-start prior"]
    depends_on: ["Section 4.2, variance reduction"]
    readings:
      - choice: "Where the log-concave alternative is centred."
        reading: "No centring is assumed for this sentence."
        evidence: "Centring at 0 appears only later, with the Sellke, Bayarri and Berger bound for Eq. (14)."
  - label: "Equation (12)"
    kind: "result"
    source: "own"
    statement: |
      We can bound the posterior mean by
      \begin{equation}
      \label{eq:meanub}
      \e (\mu|\Delta)
      = P(H_1|\Delta) \e(\mu|\Delta,H_1) \le P(H_1|\Delta) \Delta
      \end{equation}
    inherits: ["Section 4.3, cold-start prior"]
    depends_on: ["Section 4.3, log-concave mean bound"]
    readings:
      - choice: "The null component of the mixture."
        reading: "Under H_0, mu = 0, so E(mu | Delta, H_0) = 0."
        evidence: "The prior is a mixture of 0 and the alternative."
  - label: "Equation (13)"
    kind: "result"
    source: "own"
    statement: |
      and the posterior variance by
      \begin{align}
      \var(\mu|\Delta)
      & = P(H_1|\Delta) \var(\mu|\Delta,H_1) + P(H_1|\Delta)\left\{ 1- P(H_1|\Delta) \right\} \e(\mu|\Delta,H_1)^2 \notag \\
      & \le P(H_1|\Delta) \sigma^2 /N + P(H_1|\Delta)^3\left\{ 1-P(H_1|\Delta) \right\}\Delta^2 \label{eq:varub}
      \end{align}
    inherits: ["Section 4.3, cold-start prior"]
    depends_on: ["Section 4.3, log-concave mean bound", "Equation (12)"]
    readings: []
  - label: "Section 4.3, local alternative"
    kind: "assumption"
    source: "cited: sellke2001calibration"
    statement: |
      \citet{sellke2001calibration} derived a bound for $P(H_1|\Delta)$ when the distribution of $\mu$ under $H_1$ is assumed to be ``local,'' which is a uni-modal distribution centered at 0 with both decaying tails\footnote{See \cite{sellke2001calibration} for the exact technical assumption. This is not so important in our context, as we will be focusing on the empirical performance of the method, and not so much on its theoretical properties.}
    inherits: ["Section 4.3, cold-start prior"]
    depends_on: []
    readings: []
  - label: "Equation (14)"
    kind: "result"
    source: "cited: sellke2001calibration"
    statement: |
      \citet{sellke2001calibration} derived a bound for $P(H_1|\Delta)$ when the distribution of $\mu$ under $H_1$ is assumed to be ``local,'' which is a uni-modal distribution centered at 0 with both decaying tails\footnote{See \cite{sellke2001calibration} for the exact technical assumption. This is not so important in our context, as we will be focusing on the empirical performance of the method, and not so much on its theoretical properties.}
      \begin{equation}\label{ref:localh1b}
          \frac{P(H_1|\Delta)}{P(H_0|\Delta)}\le \frac{p}{1-p} \times\left (-e z \log (z)\right) \ ,
      \end{equation}
      where $z$ is the $p$-value of the two-sided hypothesis test.
    inherits: ["Section 4.3, cold-start prior", "Section 4.3, local alternative"]
    depends_on: []
    readings:
      - choice: "Which component has probability p."
        reading: "p = P(H_0), so p/(1-p) is the prior odds of H_0."
        evidence: "The cold-start prior is a mixture of 0 with probability p."
  - label: "Section 4.3, plug-in of the odds bound"
    kind: "result"
    source: "own"
    statement: |
      For any given prior odds $p/(1-p)$, \eqref{ref:localh1b} bounds the posterior odds, and hence the posterior $P(H_1|\Delta)$. We then use this to bound both posterior mean and variance in \eqref{eq:meanub} and \eqref{eq:varub}. For negative $\Delta$, we get the lower bound for posterior mean and upper bound for posterior variance. We use these bounds as if they are the posterior mean and variance themselves.
    inherits: ["Section 4.3, cold-start prior"]
    depends_on: ["Equation (12)", "Equation (13)", "Equation (14)"]
    readings:
      - choice: "Whether the plug-in values are claimed to be bounds."
        reading: "The text calls them bounds on both the posterior mean and the variance."
        evidence: "The sentence says to use (14) to bound both in (12) and (13)."
symbols:
  - name: "sigma^2/N"
    meaning: "noise variance of Delta, with N = (1/N_T + 1/N_C)^{-1}; the Lean writes v"
  - name: "sigma (Eq. (1))"
    meaning: "standard deviation of Delta there, not sigma as in Section 1.2"
  - name: "p (Section 4.3)"
    meaning: "prior probability of the null, mu = 0"
  - name: "z (Eq. (14))"
    meaning: "two-sided p-value"
  - name: "phi, Phi"
    meaning: "standard Gaussian density and CDF"
  - name: "f(Delta), F(Delta)"
    meaning: "auxiliary functions of Eqs. (7) and (8), not a density and its CDF"
```

## Setting as formalized

- `v : ℝ≥0` is the noise variance `σ²/N`, and `like v μ Δ = φ(Δ; μ, v)` is Mathlib's
  `gaussianPDFReal μ v Δ`. The prior `P` is any finite non-zero measure on `ℝ`
  (`[IsFiniteMeasure P] [NeZero P]`); the paper's priors are probability measures, with or without
  a density.
- The posterior is defined by Bayes' rule: `marg P v Δ = ∫ φ(Δ; μ, v) dP(μ)`,
  `postE P v h Δ = ∫ h(μ) φ(Δ; μ, v) dP(μ) / marg P v Δ`, and `postMean`, `postVar` from it. I did
  not derive these from a joint law of `(μ, Δ)` with Mathlib's conditional expectation. The two
  splitting identities are the exception: they are stated on an abstract probability space with
  `condExp`.
- `τ : ℝ≥0` is the prior variance, the paper's `τ²`. `postMeanG m₀ τ v Δ = (τΔ + v m₀)/(τ + v)` and
  `postVarG τ v = τv/(τ + v)`.
- A zero-inflated prior is `a • δ₀ + b • P₁` with `a, b : ℝ≥0` and `a + b > 0`; the weights need
  not sum to one, since the posterior does not change when the prior is rescaled.
  `postWeight a b δ₀ P₁ v Δ` is `P(H₁ | Δ)`.
- Selection: `selProb v μ S = ∫_S φ`, `selBiasMarg v μ S = ∫_S (Δ − μ) φ` and
  `selBias = selBiasMarg/selProb`, Lebesgue integrals over the selection set `S`.
- Laplace prior: `lapPrior ν` is TauCeti's `laplaceMeasure 0 (ν/√2)`, with mean 0 and variance `ν²`
  (`lapPrior_mean_variance`). `lapB`, `lapWeight`, `lapCdfF`, and `lapDensF` are the printed `b`,
  `w`, `F`, and `f` of eqs. (6) to (8), with Mathlib's standard Gaussian distribution function and
  density. `lapW`, `lapMean`, and `lapF` are the same formulas for an arbitrary `F` or `Φ`.
- The two-sided p-value is `twoSidedP v Δ = P(|X| ≥ |Δ|)` for `X ~ Normal(0, v)`.
- A symmetric prior is `[P.IsNegInvariant]`: the law of `−μ` is the law of `μ`.
- The adjusted p-value is `adjP P v Δ = 2 min{postE 1_{[0, ∞)}, postE 1_{(−∞, 0]}}`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §1.2 | 5% of draws have `Δ > μ + 1.65σ/√N`, and all of them overestimate `μ` | correct (4.947%); general threshold and the maximum beside it | `selection_illustration`, `selBias_Ioi`, `integral_sup'_ge` |
| Eq. (1) | right side is `E(Δ − μ ∣ ∣Δ∣ > K)`; the CMLE solves it | correct, with `σ` read as the standard deviation of `Δ` (finding 7) | `cmle_equation`, `selBias_abs_gt_eq`, `selBias_abs_gt_pos_iff` |
| Remark 1 | marginal bias `E[(Δ − μ) 1{∣Δ∣ > K}]` | correct | `selBiasMarg_abs_gt_eq` |
| §2.2 | `E(Δ_B ∣ Δ_A) = E(μ ∣ Δ_A)` | correct | `split_mean` |
| Eq. (2) | Tweedie's formula, mean and variance | correct, for every finite prior | `tweedie_mean`, `tweedie_var` |
| Eq. (3) | James–Stein posterior mean | correct; the full conjugate posterior beside it | `postMean_gaussianReal`, `postMean_gauss`, `postVar_gauss`, `marg_gauss` |
| Eq. (4) | Laplace posterior mean | correct | `postMean_laplace`, `lap_cancel`, `lapMean_odd` |
| Eq. (5) | Laplace posterior variance | correct | `postVar_laplace` |
| Eqs. (6)–(8) | `b`, `w(Δ)`, `F(Δ)`, `f(Δ)` | definitions | `lapB`, `lapWeight`, `lapCdfF`, `lapDensF` |
| §3.2 | bounded bias correction, asymptotes `Δ ∓ b` | correct; the Gaussian contrast too | `postMean_laplace_correction`, `lapWeight_le`, `abs_gauss_correction`, `gauss_correction_unbounded` |
| Eqs. (9)–(10) | Ghidorah posterior mean and variance | correct, for any two non-zero heads | `postMean_and_postVar_ghidorah` |
| §3.4 | a related metric is more informative with more movement correlation or less noise correlation | false (finding 10) | `relatedMetrics_counterexample`, `infoGain_eq` |
| §4.1 | `E(Δ_B² ∣ Δ_A) = E(μ² ∣ Δ_A) + σ²/N_B` | correct | `split_second_moment` |
| Eq. (11) | adjusted p-value | a definition; exceeds one under a zero-inflated prior (finding 5) | `adjP`, `adjP_ge`, `adjP_gt_one` |
| §4.2 | log-concave prior gives `Var(μ ∣ Δ) ≤ σ²/N` | correct; Prékopa's step proved from TauCeti's Prékopa–Leindler inequality (JRN-689) | `postVar_le_of_logConcave`, `postVar_lt_of_deriv2_neg`, `logConcave_marg`, `postVar_le_of_logConcavePrior`, `postVar_le_of_isLogConcaveMeasure` |
| §4.3 | `E(μ ∣ Δ, H₁) ≤ Δ` and `Var(μ ∣ Δ, H₁) ≤ σ²/N` by log-concavity | the mean half is false, repaired for symmetric log-concave alternatives (finding 3); the variance half is correct | `logConcave_mean_counterexample`, `postMean_mem_of_symmetric`, `postMean_le_iff_deriv_nonpos`, `postMean_le_of_centred`, `postVar_le_of_isLogConcaveMeasure` |
| Eq. (12) | `E(μ ∣ Δ) = P(H₁ ∣ Δ) E(μ ∣ Δ, H₁) ≤ P(H₁ ∣ Δ) Δ` | equality correct; inequality false under the stated prior, repaired for symmetric log-concave alternatives (finding 3) | `postMean_null_mixture`, `eq12_counterexample`, `postMean_symmetric_mixture_le`, `postMean_null_mixture_le` |
| Eq. (13) | variance identity and bound | identity correct; bound wrong, repaired (finding 2) | `postVar_null_mixture`, `postVar_symmetric_mixture_le`, `postVar_null_mixture_le`, `printedVarBound_counterexample` |
| Eq. (14) | bound on the posterior odds | inverted (finding 1); turned over, still not a bound for every alternative the text describes (finding 6) | `postOdds_gt_printed_sbb_bound`, `neg_e_mul_log_le_one` |
| §4.3 | (14) into (12) and (13) bounds mean and variance | mean yes, given eq. (12); variance no (finding 4) | `plugIn_counterexample`, `varBound_not_mono` |

## Findings

### 1. Eq. (14) is inverted (minor)

The paper prints

`P(H₁ | Δ)/P(H₀ | Δ) ≤ p/(1 − p) × (−e z log z)`,

with `z` the two-sided p-value. Since `−e z log z ≤ 1` for every `z ≥ 0`
(`neg_e_mul_log_le_one`, with equality at `z = 1/e`), this says the data can never raise the odds
of `H₁` above the prior odds, and that the bound falls to zero as `z → 0`. Lean counterexample
(`postOdds_gt_printed_sbb_bound`): with equal prior odds, the alternative `Normal(0, 3)`, `v = 1` and `Δ = 4`,
the posterior odds of `H₁` are `e⁶/2 ≈ 202`, above the printed bound for every `z ≥ 0`.

The display is right if its left side is turned over and the inequality reversed. Section 4.3
defines the prior as "a mixture of 0 with probability `p`", so `p = P(H₀)` and `p/(1 − p)` is the
prior odds of `H₀`. Then `P(H₀ | Δ)/P(H₁ | Δ) ≥ p/(1 − p) × (−e z log z)` is the usual reading of
the Sellke–Bayarri–Berger calibration, a lower bound on the Bayes factor of `H₀` against `H₁`. The
sentence after the display calls `p/(1 − p)` "prior odds" without saying of which hypothesis, and
uses it to bound the odds of `H₁`. The inversion of the Bayes factor is an error under either
reading, since the Lean counterexample has equal prior odds.

The authors' code has the right direction: `pvalBFBound` returns `1/(−e p log p)`, called `BF1v0`,
and `postOdds = BF1v0 * priorOdds` with `priorOdds = ph1/ph0`. For `p > 1/e` it returns `e⁻¹/p`
instead, which is below one for `p` near 1, while a concentrated alternative has a Bayes factor near
one, so it is not an upper bound there; the code's comment calls these cases uninteresting
(`test_r_code_large_p_branch_is_not_a_bound`). In the example above the right
direction gives odds of at most 601, which `e⁶/2` satisfies
(`test_eq_14_inverted`, `test_r_code_uses_corrected_displays`). I rate the error minor: it is an
inverted ratio in one display, and the released code is right. Lean does not prove the bound in its right direction.

### 2. Eq. (13): `P(H₁ | Δ)³` should be `P(H₁ | Δ)` (minor)

Write `w = P(H₁ | Δ)`, `m₁ = E(μ | Δ, H₁)` and `V₁ = Var(μ | Δ, H₁)`. The first line of eq. (13),
`Var(μ | Δ) = w V₁ + w(1 − w) m₁²`, is the law of total variance with a null component at zero and
is correct for every alternative (`postVar_null_mixture`). The second line bounds it by
`w σ²/N + w³(1 − w) Δ²`. From `V₁ ≤ σ²/N` and `m₁² ≤ Δ²` the bound is `w σ²/N + w(1 − w) Δ²`
(`postVar_null_mixture_le`), and both conditions hold for an alternative that is log-concave and
symmetric about zero (`postVar_symmetric_mixture_le`). The extra `w²` is what one gets by substituting the bound `wΔ` on the overall
mean `E(μ | Δ)` from eq. (12) for the conditional mean `m₁`.

Lean counterexample (`printedVarBound_counterexample`): alternative `Normal(0, 3)`, `v = 1`, `Δ = 4`, and
prior weights chosen so that `w = 1/2`. Then `m₁ = 3 ≤ Δ` and `V₁ = 3/4 ≤ v`, so the hypotheses
hold, and `Var(μ | Δ) = 21/8`. The printed bound is `3/2`; the repaired bound is `9/2`. The Python
mirror also finds violations of the printed bound at the paper's own prior odds of 1:7
(`test_eq_13_printed_bound_fails_at_paper_prior_odds`).

The R code computes `pMove/n + pMove y² − pMove² y²`, which is the repaired bound, then caps it at
`1/n`. So the paper's empirical results do not depend on the printed exponent.

### 3. The mean bound, and eq. (12), need more than log-concavity (minor)

Section 4.3 takes the alternative to be "a log-concave distribution" and says "because of
log-concavity, for positive `Δ`, `E(μ | Δ, H₁) ≤ Δ`, `Var(μ | Δ, H₁) ≤ σ²/N`". The variance half
does follow from log-concavity (`postVar_le_of_isLogConcaveMeasure`). The mean half does not. The
log-concave alternative `Normal(2, 1)` with `v = 1` and `Δ = 1` has `E(μ | Δ, H₁) = 3/2 > Δ`
(`logConcave_mean_counterexample`); a Laplace prior centred at 2 does the same
(`test_mean_bound_needs_centring`, quadrature).

Eq. (12) inherits the error. Its equality `E(μ | Δ) = P(H₁ | Δ) E(μ | Δ, H₁)` is right for every
alternative (`postMean_null_mixture`). Its inequality fails for the same alternative, whatever the
prior weights: `E(μ | Δ) = (3/2) P(H₁ | Δ) > P(H₁ | Δ) Δ` (`eq12_counterexample`,
`test_eq_12_counterexample`).

By Tweedie's formula `E(μ | Δ) = Δ + v l′(Δ)`, so `E(μ | Δ) ≤ Δ` holds exactly when `l′(Δ) ≤ 0`
(`postMean_le_iff_deriv_nonpos`). The repair is symmetry about zero. If the alternative is
log-concave and symmetric, the marginal is even and log-concave, so `l′(0) = 0` and `l′(Δ) ≤ 0` for
`Δ ≥ 0`. Then `0 ≤ E(μ | Δ, H₁) ≤ Δ` and `Var(μ | Δ, H₁) ≤ σ²/N` (`postMean_mem_of_symmetric`),
which gives eq. (12) (`postMean_symmetric_mixture_le`) and the repaired eq. (13), with no condition
on the posterior. The lower bound `0 ≤ E(μ | Δ, H₁)` is what lets eq. (13) pass from `m₁ ≤ Δ` to
`m₁² ≤ Δ²`.

Two sentences later the paper restricts to alternatives "centered at 0" for eq. (14), so this is a
hypothesis stated late, not a flaw in the method, which is why it is minor. All of this finding rests
on Lean except the Laplace example.

### 4. The plug-in variance is not a bound (minor)

After eq. (14) the paper says that it bounds the posterior odds "and hence the posterior
`P(H₁ | Δ)`. We then use this to bound both posterior mean and variance in (12) and (13)". For
the mean this is fine: `wΔ` is increasing in `w` when `Δ > 0`. For the variance it fails: the
repaired right side `g(w) = w v + w(1 − w) Δ²` increases up to `w = 1/2 + v/(2Δ²)` and decreases
after it, so `w ≤ w̄` does not give `g(w) ≤ g(w̄)`. (The printed right side is not monotone
either.)

Lean counterexample with the value the paper uses (`plugIn_counterexample`): alternative
`Normal(0, 999999)`, which is log-concave, unimodal, and centred at zero, `v = 1`, `Δ = 4`, prior
odds 1, and `z` the two-sided p-value. The bound on the odds holds here, and
`Var(μ | Δ) > 2.8`, but the plug-in value is below 1.3 in all four versions: eq. (13) repaired or as
printed, at the weight implied by eq. (14) the right way up or as printed. In numbers
(`test_plug_in_variance_is_not_a_bound`), the Bayes factor for `H₁` is 2.98, so `w = 0.749` and
`Var(μ | Δ) = 3.76`; the bound on the Bayes factor is 601, so `w̄ = 0.998` and `g(w̄) = 1.02`, about a
quarter of the variance. The alternative is very diffuse; I chose it to make the gap large, not as a
realistic prior. `varBound_not_mono` is the simpler fact that even the trivial bound `w̄ = 1` fails in
the example of finding 2.

The paper goes on to say "we use these bounds as if they are the posterior mean and variance
themselves", and the code caps the variance at `σ²/N`, so the method is a heuristic and the paper
says so. The finding is that the variance it reports is not an upper bound on the posterior
variance under the model, and can be well below it when the evidence is moderate. I did not check
whether this explains any of the coverage numbers in the empirical tables.

### 5. The adjusted p-value can exceed one (remark)

Eq. (11) defines the adjusted p-value as `2 min{P(μ ≥ 0 | Δ), P(μ ≤ 0 | Δ)}`. If the posterior has
mass `P(H₀ | Δ)` at zero, both probabilities include it, so the adjusted p-value is at least
`2 P(H₀ | Δ)` (`adjP_ge`) and exceeds one whenever `P(H₀ | Δ) > 1/2`. Example (`adjP_gt_one`):
prior `½ δ₀ + ½ Normal(0, 3)`, `v = 1`, `Δ = 0`; then `P(H₁ | Δ) = 1/3` and the adjusted p-value
is at least `4/3`. Its exact value is `5/3`, checked in the Python mirror by `Fraction` arithmetic
and quadrature. The definition in words
("the smallest `α` such that the two sided `1 − α` symmetric confidence interval excludes 0") gives
1 in that case, since no interval with `α < 1` excludes zero; the display gives more than 1.
Capping at one repairs it. The paper's Ghidorah and cold-start priors both have the point mass. I found no adjusted p-value in the three R files I
read.

### 6. Eq. (14), turned over, is not a bound for every alternative the text describes (minor)

The paper describes the alternatives eq. (14) covers as "a uni-modal distribution centered at 0 with
both decaying tails"; Section 4.3's own prior is "a log-concave distribution". Take the density
proportional to `exp(−|μ/3.6|²⁰)`, which is smooth, positive everywhere, symmetric, log-concave,
unimodal at zero, and decaying in both tails, so it meets every condition the text states. At
`z = 0.01` its Bayes factor of `H₀` against `H₁` is 0.1239, below `−e z log z = 0.1252`
(`test_sbb_calibration_fails_for_a_smooth_local_alternative`, 20-digit quadrature). A
`Uniform(−K, K)` alternative goes a little lower, 0.1229 at `K ≈ 3.6`
(`test_sbb_calibration_is_not_a_bound_for_uniform_alternatives`); the gap grows to 4% at `z = 0.001`
and 5% at `z = 10⁻⁴`, and at `z = 0.05` I found no violation. Normal and Laplace alternatives
respect the bound at every `z` I tried.

So the bound on `P(H₁ | Δ)` fails, by a few percent, inside the class the text describes. The paper
defers to Sellke, Bayarri, and Berger (2001) "for the exact technical assumption" and says it is "not
so important in our context". I have not read that source, so this is an error in the paper's
description of when the bound holds, not a claim about their theorem. A repair needs a condition on
the law of the p-value under `H₁`, not only on the shape of the prior; I have not worked one out.
Numerical only, not in Lean.

### 10. Related metrics: the two correlation claims are false in general (minor)

Section 3.4 (TARwES+) takes `(μ₁, μ₂) ~ π` and `(Δ₁, Δ₂) ~ Normal((μ₁, μ₂), Σ)` and says: "The
information `Δ₂` has for `μ₁` is greater if 1) the correlation between the underlying movement `μ₁`
and `μ₂` is larger, or 2) the correlation between the noises in `Σ` is lower." Let `π` be jointly
normal with unit variances and correlation `r`, and let the noises have unit variances and
correlation `ρ`. The reduction in `Var(μ₁ | Δ₁)` from also seeing `Δ₂` is
`(r − ρ)²/(8 − 2(r + ρ)²)` (`infoGain_eq`), which is zero at `r = ρ`. Both halves fail
(`relatedMetrics_counterexample`, and `test_related_metrics` in exact arithmetic):

- at `ρ = 1/2`, raising `r` from 0 to 1/2 lowers the gain from 1/30 to 0;
- at `r = 0`, lowering `ρ` from 9/10 to 0 lowers it from 81/638 to 0. With `r = 0` the second metric
  is a control variate: it says nothing about `μ₁` directly, but it reveals the noise in `Δ₁`.

Both halves hold in this equal-variance normal case while `r > ρ` (by hand, from the signs of the
partial derivatives; checked exactly on a grid). The paper's examples, `μ₁ = μ₂` with uncorrelated
noises and metrics "derived from similar signals", are consistent with that case, so the finding is
minor: the sentence needs the condition that the movement correlation exceeds the noise correlation.

Lean takes the usual formula for the conditional variance of jointly normal variables as its
definition of `Var(μ₁ | Δ₁, Δ₂)` and does not derive it from a joint law.
`postVarBoth_isLeast` shows that it is the smallest mean squared error of a linear predictor of `μ₁`
from `(Δ₁, Δ₂)` under these second moments.

### 7–9. Nits

- Eq. (1) is written for "a Gaussian mean `μ` with known variance `σ²`", so its `σ` is the
  standard deviation of `Δ`. Everywhere else in the paper that standard deviation is `σ/√N`.
  `cmle_equation` uses `√v`. Eq. (1) is the score equation of the likelihood of `Δ` given `|Δ| > K`
  (`hasDerivAt_log_condLike`), and its right side is `E(Δ − μ | |Δ| > K)`, positive exactly when `μ > 0` (`selBias_abs_gt_pos_iff`).
- Section 4.1 justifies the interval `E(μ | Δ) ± 1.96 √Var(μ | Δ)` by saying the posterior is
  asymptotically normal by the Bernstein–von Mises theorem. That theorem needs a prior with a
  continuous positive density at the true value. Under a prior with a point mass at zero and
  true `μ = 0`, the null marginal `φ(Δ; 0, v)` is of order `1/√v` while the alternative marginal
  stays bounded, so `P(H₀ | Δ) → 1` and the posterior concentrates on the atom. More to the point,
  the correction matters when `N` is not large, and there the posterior can be a half-and-half
  mixture of an atom and a normal (finding 2's example). The paper says it judges the interval by
  its empirical coverage, so nothing downstream depends on this.
- Section 4.2's display has `Var(μ | X)` for `Var(μ | Δ)`. Section 1.2's "5% of the cases" is
  `P(Z > 1.65) = 4.947%`, which is right at the printed precision. The label of eq. (11) sits after `\end{equation}` in the source.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| All posterior results | `v ≠ 0` | The Gaussian density and the posterior are undefined at zero noise variance | Implied by the setting |
| All posterior results | Prior a finite nonzero measure | The posterior is a ratio of integrals | Implied: the paper's priors are probability distributions |
| Section 1.2 maximum (`integral_sup'_ge`) | Each estimate and the maximum integrable | Expectations must exist | Side result, not in the paper |
| Eq. (1), Remark 1 | `K ≥ 0` (`K > 0` for the sign) | The two tails are disjoint | Implied: `K` is a threshold for `∣Δ∣` |
| Eq. (1) (`cmle_equation`) | `μ` a local maximizer of the conditional likelihood | Defines the CMLE; existence and uniqueness are not proved | The paper's own definition |
| Section 2.2 (`split_mean`) | `ε_B` independent of `Δ_A`, with mean zero | `E(ε_B ∣ Δ_A) = 0` | Independence stated; mean zero implied, since `Δ_B` is unbiased |
| Section 2.2, Section 4.1 | Integrability of `μ`, `ε_B`, `μ²`, `ε_B²`, `μ ε_B` | Conditional expectations must exist | Regularity |
| Section 4.1 (`split_second_moment`) | `ε_B` independent of `(μ, Δ_A)`, mean zero; `E ε_B²` stands for `σ²/N_B` | The cross term vanishes | Independence stated; mean zero implied |
| Eqs. (4), (5), Section 3.2 | `ν > 0` | `ν²` is the prior variance | Implied |
| Eqs. (9), (10), (12), (13) | Prior weights `≥ 0`, not all zero | The prior is nonzero | Implied |
| Section 4.2 | `≤`, not `<`, for a log-concave prior density | The paper says "narrower". Its argument gives `l″ ≤ 0`; I believe the strict form holds for a proper log-concave density but did not prove it. `postVar_lt_of_deriv2_neg` is strict when `l″ < 0` | Reading, in the outline |
| Section 4.3, eqs. (12), (13), repairs | Alternative symmetric about zero | Gives `0 ≤ E(μ ∣ Δ, H₁) ≤ Δ` | Omitted by the paper (finding 3) |
| Eq. (12) (`postMean_null_mixture_le`) | `E(μ ∣ Δ, H₁) ≤ Δ` | The step finding 3 shows to be false in general | Discharged for symmetric log-concave alternatives |
| Eq. (13) (`postVar_null_mixture_le`) | `V₁ ≤ v`, `m₁² ≤ Δ²` | The two halves of the bound | Discharged for symmetric log-concave alternatives |
| Section 3.4 (`infoGain_eq`) | Joint normality, unit variances, `(r + ρ)² < 4`; the conditional-variance formula as definition | A counterexample needs one case; the condition makes `Cov(Δ)` invertible | An instance of the paper's setting |

## What is formalized

- **Selection bias (Sections 1.2 and 2.1).** The truncated first moment
  `∫_{Δ > c} (Δ − μ) φ = v φ(c; μ, v)` (`integral_Ioi_sub_mul_like`) and its lower-tail twin give
  `E(Δ − μ | Δ > c) = v φ(c)/P(Δ > c) > 0` for every threshold (`selBias_Ioi`), Remark 1 and the
  right side of eq. (1). `cmle_equation` (`Cmle.lean`) differentiates the likelihood of `Δ` given
  `|Δ| > K`: its stationary points are the solutions of eq. (1), so the CMLE solves it. The 5% tail
  probability is `selection_illustration`. `integral_sup'_ge` is the winner's curse for a maximum,
  `E[maxⱼ Δⱼ] ≥ maxⱼ E Δⱼ`, for any integrable estimates. The paper does not state the maximum
  version; the triage note listed it, so it is included.
- **Tweedie's formula (Section 2.3).** For any finite prior, `marg` is twice differentiable with
  derivatives given by differentiating under the integral (`hasDerivAt_marg`,
  `hasDerivAt_margD1`), because `φ(Δ; μ, v)` and its first two `Δ`-derivatives are bounded
  uniformly in `μ` and `Δ`. Then `tweedie_mean` and `tweedie_var`. Corollaries:
  `postVar_le_of_logConcave` (Section 4.2) and `postMean_le_iff_deriv_nonpos` (Section 4.3).
- **Prékopa's step (Section 4.2, `Prekopa.lean`).** A log-concave prior density gives a
  log-concave marginal, so `l″ ≤ 0` everywhere and `Var(μ | Δ) ≤ σ²/N` with no hypothesis on the
  marginal. See "Upstream: Prékopa's theorem (JRN-689)" below.
- **Gaussian prior.** The joint density factors (`gauss_factor`), so every posterior expectation
  is a Gaussian integral (`postE_gauss`); marginal, mean and variance follow, and eq. (3). The
  correction `Δ − E(μ | Δ) = v/(τ + v) Δ` is unbounded (`gauss_correction_unbounded`).
- **Laplace prior (`LaplacePosterior.lean`).** Completing the square on each side of zero gives
  `marg(Δ) = C (F(Δ) + F(−Δ))` (`marg_laplace`). Since `F′ = (√2/ν)(F − f)` and `f` is even
  (`lapDensF_neg`, from `lap_cancel`), the density terms cancel in `l′`, and Tweedie's formula gives
  eqs. (4) and (5) (`postMean_laplace`, `postVar_laplace`). The tail bound
  `w(Δ) ≤ exp(−(Δ − b)²/(2v))` for `Δ ≥ b` (`lapWeight_le`) gives the asymptotes `Δ ∓ b`.
- **Mixture priors (Sections 3.3 and 4.3).** The mixture rule `postE_mix`, then eqs. (9)–(10)
  (`postMean_and_postVar_ghidorah`, by applying the rule twice), eq. (12), eq. (13) with its repair and counterexample,
  the eq. (14) counterexample, the plug-in counterexample (`PlugIn.lean`), and the adjusted p-value.
  `Symmetric.lean` proves the repairs of the mean bound, eq. (12), and eq. (13) for alternatives that
  are log-concave and symmetric about zero, and the counterexample to eq. (12).
- **Related metrics (Section 3.4, `RelatedMetrics.lean`).** The information gain in closed form and
  the counterexamples of finding 10.
- **Experiment splitting (Sections 2.2 and 4.1).** `split_mean` needs only that the split-B noise
  is independent of `Δ_A` with mean zero. `split_second_moment` needs independence of
  `(μ, Δ_A)`, for the cross term, as the paper assumes.

## What is not formalized, and why

- **The Sellke–Bayarri–Berger bound** in its right direction, cited; see findings 1 and 6.
- **Existence and uniqueness of the CMLE.** `cmle_equation` says that a maximizer solves eq. (1).
  The paper cites Reid, Taylor, and Tibshirani (2017) and makes no claim about existence.
- **Finding 6**: a numerical counterexample. A Lean proof would need interval bounds on `Φ` to four
  digits at `Φ⁻¹(0.995)`; not attempted.
- **Strict variance reduction for a log-concave prior** (Section 4.2): see the ledger.
- **Finding 8** (Bernstein–von Mises): a hand argument about a claim the paper does not rely on.
- **The definitions `N = (1/N_T + 1/N_C)⁻¹` and `σ² = N(σ_T²/N_T + σ_C²/N_C)`** of Section 1.2:
  `σ²/N = σ_T²/N_T + σ_C²/N_C` is immediate.
- **TARwES, TARwES+ (apart from finding 10), fitting Ghidorah by SURE and EM, the comparison with
  NEST, and Sections 5
  and 6** (simulations and data): procedures and empirical results, not mathematical claims.

## Upstream search

Searched on 2026-12-24 with `scripts/find-upstream.py`; logs
`2026-12-24-deng-li-lu-rederivation.txt` (the reviewer's) and `2026-12-24-deng-li-lu-fixes.txt` in
`~/data/experiment-lib/logs/upstream-search/`.

- **Tweedie's formula: present.** `tweedie` and `tweedie_covariance`
  (`TauCeti/Probability/DenoisingDiffusion/Tweedie.lean`), for `cX + sZ` in `EuclideanSpace`, as
  almost-sure identities of conditional expectations with `X` integrable, and the pointwise
  `noisyScore_eq_denoiser` (`TauCeti/Probability/ScoreBasedDiffusion/Denoiser.lean`). The local
  `tweedie_mean` and `tweedie_var` were written without them. They hold at every `Δ`, on `ℝ`, for any
  finite prior, with no integrability condition, and in terms of `deriv (log marg)`, which every later
  file uses. Deriving them from TauCeti needs a bridge from `EuclideanSpace ℝ (Fin 1)` to `ℝ`; not
  done.
- **Gaussian distribution function: present and used.** `cdf_gaussianReal_eq_cdf_zero_one`,
  `hasDerivAt_cdf_gaussianReal`, `one_sub_cdf_gaussianReal_le_exp_div_two`,
  `measureReal_gaussianReal_abs_sub_ge_le`, and the power series bounds
  `mul_sum_range_two_mul_le_cdf_gaussianReal_sub_half` and
  `cdf_gaussianReal_sub_half_le_mul_sum_range_two_mul_add_one`
  (`TauCeti/Probability/Distributions/Gaussian/Cdf.lean`).
- **Laplace law: present and used.** `laplaceMeasure`, `integral_laplaceMeasure_eq`, and
  `variance_id_laplaceMeasure` (`TauCeti/Probability/Distributions/Laplace/Basic.lean`).
- **Posterior under a Laplace prior, eqs. (4) and (5): partial.** The pieces above, plus truncated
  normal moments (`TauCeti/Probability/Distributions/TruncatedNormal/Basic.lean`,
  `PaperLib/Probability/Distributions/GaussianMillsRatio.lean`). No Laplace-prior posterior was found.
- **Log-concave Gaussian measures: present and used.** `isLogConcaveMeasure_gaussianReal`
  (`PaperLib/Statistics/Survival/LogConcaveOrder.lean`). Prékopa's step: next section.
- **Conditional covariance of jointly normal variables: present, not used.** `gaussianCondCov`
  (`TauCeti/Probability/Distributions/Gaussian/Conditional/`) for block covariance matrices.
  `postVarBoth` is the two-observation formula written out; a bridge would connect finding 10 to a
  joint law.
- **Sellke–Bayarri–Berger bound: partial.** `powerPToECalibrator`
  (`PaperLib/Statistics/Sequential/Calibrator.lean`) has the calibrators `κ u^(κ−1)`; the bound is
  their supremum over `κ`, which was not found.
- **Conditional likelihood after selection: absent** in the sense needed (search terms `conditional
  likelihood`, `selective inference|post.?selection`, `winner.?s curse`; the hits outside this folder
  are about other subjects, judged by file titles).
- **Bernstein–von Mises: absent** (search term `Bernstein.?von.?Mises`; one incidental hit in the
  reviewer's log).

## Upstream: Prékopa's theorem (JRN-689)

Before JRN-689, "Section 4.2, variance reduction" was `partialProof`: `postVar_le_of_logConcave`
proves `Var(μ | Δ) ≤ v` from `l″(Δ) ≤ 0`, and the paper's step "a log-concave prior gives a
log-concave marginal" (line 509 of the LaTeX: the marginal is the convolution of the prior density
with a Gaussian, and a convolution of log-concave densities is log-concave) was cited.

The upstream map pointed to PaperLib's `IsLogConcaveMeasure.conv`
(`PaperLib/InformationTheory/Renyi/LogConcave.lean`). It concerns the convolution of two
log-concave *measures*, while Tweedie's formula needs log-concavity of the marginal *density*
`marg P v`, so using it would need a density bridge for the convolution. I used the inequality
behind it instead, which avoids the bridge. TauCeti's `Measure.HasPrekopaLeindler θ`
(`TauCeti/MeasureTheory/Integral/PrekopaLeindler/Basic.lean`) says that for measurable
`f, g, h : E → ℝ≥0∞` with `f(x)^{1−θ} g(y)^θ ≤ h((1−θ)x + θy)` for all `x, y`,
`(∫⁻ f)^{1−θ} (∫⁻ g)^θ ≤ ∫⁻ h`. Lebesgue measure on `ℝ` has it at every `θ ∈ [0, 1]`
(`TauCeti.Real.hasPrekopaLeindler_volume`), and `HasPrekopaLeindler.withDensity` carries it to
`volume.withDensity p` for measurable log-concave `p`.

The proof (`Prekopa.lean`):

1. `logConcave_like`: `(μ, Δ) ↦ φ(Δ; μ, v)` is log-concave on `ℝ × ℝ`, as `c₀` times
   `exp(−‖L(μ, Δ)‖²/(2v))` with `L(μ, Δ) = Δ − μ` linear (TauCeti's
   `logConcave_ofReal_exp_neg_mul_sq_norm`, `LogConcave.comp_linearMap`, `LogConcave.mul`).
2. `logConcave_marg`: for `x, y` and weights `1 − θ, θ`, apply the prior's Prékopa–Leindler
   property to `f = φ(x; ·, v)`, `g = φ(y; ·, v)`, `h = φ((1−θ)x + θy; ·, v)`. Step 1 gives the
   pointwise hypothesis. `ofReal_integral_eq_lintegral_ofReal` turns `∫⁻` into `marg`, since `φ`
   is bounded and the prior finite.
3. `concaveOn_log_marg`: `marg > 0` for a nonzero prior, so `log ∘ marg` is concave
   (`TauCeti.logConcave_ofReal_exp_iff`).
4. `deriv2_log_marg_nonpos`: `log ∘ marg` is differentiable (`hasDerivAt_marg`), so its derivative
   is antitone (`ConcaveOn.antitoneOn_deriv`) and `l″(Δ) ≤ 0` (`Antitone.deriv_nonpos`).
5. `postVar_le_of_prekopa`, then the two instances `postVar_le_of_logConcavePrior` (prior
   `p(μ) dμ`, `p` measurable and log-concave, the measure finite and nonzero) and
   `postVar_le_of_isLogConcaveMeasure` (PaperLib's `IsLogConcaveMeasure`, a probability measure
   `volume.withDensity p` with `p` measurable and log-concave; bridge
   `hasPrekopaLeindler_of_isLogConcaveMeasure`).

How the hypotheses match. The paper's "log-concave prior" means a log-concave density, which is
`TauCeti.LogConcave p` for `p : ℝ → ℝ≥0∞`. Dimension one: the prior is on `ℝ`, and Lebesgue
measure there has the property. Measurability: `p` measurable, the kernel continuous. Finiteness:
the existing `IsFiniteMeasure` and `NeZero` instances of `Tweedie.lean`. No step uses the convolution
or a density of the marginal measure, so the measure-versus-density gap of the upstream map does
not arise. The general form `postVar_le_of_prekopa` also covers priors without a density that have
the property, such as a point mass (`hasPrekopaLeindler_dirac`). It does not cover Ghidorah's
mixture prior, which the paper says need not be log-concave (line 511).

Tag changes in `Paper.lean`: "Section 4.2, variance reduction" goes from `partialProof` to
`asStated` (severity unchanged, `none`) for the existing alias `sec_4_2` and three new ones,
`sec_4_2_prekopa := logConcave_marg`, `sec_4_2_logConcavePrior := postVar_le_of_logConcavePrior`
and `sec_4_2_isLogConcaveMeasure := postVar_le_of_isLogConcaveMeasure`. No alias was removed or
renamed. Section 4.3's "`Var(μ | Δ, H₁) ≤ σ²/N`" for a
log-concave alternative is the same theorem, tagged there as `sec_4_3_variance`.

## Statement grades

The first back-translation (2026-12-24, a reviewer who read only the Lean) covered the 38 aliases of
the earlier version. The entries for the new and changed statements were written by the agent who
wrote the Lean, and a separate reader (2026-12-24) checked them and changed four grades (`sec_4_2_strict`,
`sec_4_3_variance`, `eq_12_identity`, and `eq_12_upper`): `sec_1_2_illustration`,
`eq_1_cmle`, `eq_4`, `eq_5`, `eq_6`, `eq_6_b`, `eq_7`, `eq_8`, `sec_3_2_bounded`,
`sec_3_2_gauss_linear`, `sec_3_4_counterexample`, `sec_3_4_gain`, `sec_4_2_strict`,
`sec_4_3_counterexample`, `sec_4_3_symmetric`, `sec_4_3_variance`, `eq_12_counterexample`,
`eq_12_symmetric`, `eq_13_symmetric`, and `sec_4_3_plug_in`.

```yaml
- alias: sec_1_2_illustration
  label: "Section 1.2, selection bias"
  grade: "matched"
  back_translation: |
    For every v != 0 and every real mu, with c = mu + 1.65 sqrt(v) and D ~ N(mu, v):
    (i) P(D > c) is greater than 0.0494 and less than 0.0495;
    (ii) every x > c satisfies x > mu; and
    (iii) E(D - mu | D > c) > 0.
- alias: sec_1_2_threshold
  label: "Section 1.2, selection bias"
  grade: "side result"
  back_translation: |
    For every v != 0 and all real mu, c:
    bias((c, inf)) = v phi(c; mu, v) / S((c, inf)), and bias((c, inf)) > 0.
    D ~ N(mu, v) with mu a fixed number (no prior).
- alias: sec_1_2_max
  label: "Section 1.2, selection bias"
  grade: "side result"
  back_translation: |
    Let (Omega, P) be any measure space (P need not be a probability measure), s a nonempty finite
    index set, and X_j : Omega -> R integrable for j in s, with max_{j in s} X_j integrable. Then
    max_{j in s} integral X_j dP <= integral max_{j in s} X_j dP.
- alias: eq_1_cmle
  label: "Equation (1)"
  grade: "regularity"
  back_translation: |
    For every v != 0, K >= 0, and real D, mu, with phi and Phi the standard normal density and
    distribution function, rhs(mu) = s (phi((K - mu)/s) - phi((-K - mu)/s)) / (Phi((-K - mu)/s) + 1 - Phi((K - mu)/s)), s = sqrt(v), and L(m) = phi(D; m, v)/P_m(|X| > K), where X ~ N(m, v) under P_m:
    (i) E(X - mu | |X| > K) = rhs(mu) for X ~ N(mu, v);
    (ii) the derivative of log L at mu is zero if and only if D - mu = rhs(mu);
    (iii) if mu is a local maximizer of L, then D - mu = rhs(mu).
- alias: eq_1_sign
  label: "Equation (1)"
  grade: "side result"
  back_translation: |
    For every v != 0, real mu and K > 0, with A = {x : |x| > K}:
    bias(A) > 0 if and only if mu > 0.
- alias: remark_1_marginal
  label: "Remark 1"
  grade: "regularity"
  back_translation: |
    For every v != 0, real mu and K >= 0:
    integral over {|x| > K} of (x - mu) phi(x; mu, v) dx = v (phi(K; mu, v) - phi(-K; mu, v)),
    that is, E[(D - mu) 1{|D| > K}] with D ~ N(mu, v), not divided by the selection probability.
- alias: sec_2_2_split
  label: "Section 2.2, experiment splitting"
  grade: "regularity"
  back_translation: |
    Let (Omega, P) be a probability space and mu, D_A, eps : Omega -> R, with mu and eps integrable,
    eps and D_A measurable, sigma(eps) independent of sigma(D_A), and E eps = 0. Then almost surely
    E(mu + eps | sigma(D_A)) = E(mu | sigma(D_A)).
- alias: eq_2_mean
  label: "Equation (2)"
  grade: "matched"
  back_translation: |
    For every finite, nonzero measure P on R (the prior; need not be a probability measure), every
    v != 0 and every real x:
    M_P(x) = x + v l'(x), where l(y) = log marg_P(y).
- alias: eq_2_var
  label: "Equation (2)"
  grade: "matched"
  back_translation: |
    For every finite, nonzero measure P on R, every v != 0 and every real x:
    V_P(x) = v (1 + v l''(x)), with l = log marg_P.
- alias: eq_3_js
  label: "Equation (3)"
  grade: "matched"
  back_translation: |
    For all variances tau != 0, v != 0 and real D, with prior N(0, tau):
    E(mu | D) = (tau / (v + tau)) D.
- alias: eq_3_mean
  label: "Equation (3)"
  grade: "matched"
  back_translation: |
    For all tau != 0, v != 0 and real m0, D, with prior N(m0, tau):
    E(mu | D) = (tau D + v m0) / (tau + v).
- alias: eq_3_var
  label: "Equation (3)"
  grade: "side result"
  back_translation: |
    For all tau != 0, v != 0 and real m0, D, with prior N(m0, tau):
    Var(mu | D) = tau v / (tau + v).
- alias: eq_4
  label: "Equation (4)"
  grade: "matched"
  back_translation: |
    For every v != 0, nu > 0, and real D, let the prior be the Laplace law with location 0 and scale
    nu/sqrt(2). With b = sqrt(2) v/nu, F(x) = exp(sqrt(2) x/nu) Phi((-x - b)/sqrt(v)), Phi the standard
    normal distribution function, and w = F(D)/(F(D) + F(-D)):
    E(mu | D) = w (D + b) + (1 - w)(D - b).
- alias: eq_4_cancel
  label: "Equation (4)"
  grade: "side result"
  back_translation: |
    For all real lambda, D and s != 0:
    exp(lambda D) exp(-((D + lambda s^2)/s)^2 / 2) = exp(-lambda D) exp(-((D - lambda s^2)/s)^2 / 2).
- alias: eq_4_odd
  label: "Equation (4)"
  grade: "side result"
  back_translation: |
    For every function F : R -> R with F > 0 everywhere and all real b, D, define
    W(D) = F(D)/(F(D) + F(-D)) and m(D) = W(D)(D + b) + (1 - W(D))(D - b). Then m(-D) = -m(D).
- alias: eq_5
  label: "Equation (5)"
  grade: "matched"
  back_translation: |
    For the same prior, v != 0, nu > 0, and real D, with F as in Eq. (4) and
    f(x) = nu/(sqrt(v) sqrt(2)) exp(sqrt(2) x/nu) phi((-x - b)/sqrt(v)), phi the standard normal density:
    Var(mu | D) = v - (4 v^2/nu^2) [ (F(D) + F(-D)) f(D) - 2 F(D) F(-D) ] / (F(D) + F(-D))^2.
- alias: eq_6
  label: "Equation (6)"
  grade: "matched"
  back_translation: |
    Not a proposition. It is an alias of a definition: w(D) = F(D)/(F(D) + F(-D)), with
    F(x) = exp(sqrt(2) x/nu) Phi((-x - b)/sqrt(v)), b = sqrt(2) v/nu, and Phi the standard normal
    distribution function.
- alias: eq_6_b
  label: "Equation (6)"
  grade: "matched"
  back_translation: |
    Not a proposition. It is an alias of a definition: b = sqrt(2) v/nu.
- alias: eq_7
  label: "Equation (7)"
  grade: "matched"
  back_translation: |
    Not a proposition. It is an alias of a definition:
    F(D) = exp(sqrt(2) D/nu) Phi((-D - b)/sqrt(v)), with b = sqrt(2) v/nu and Phi the standard normal
    distribution function.
- alias: eq_8
  label: "Equation (8)"
  grade: "matched"
  back_translation: |
    Not a proposition. It is an alias of a definition:
    f(D) = nu/(sqrt(v) sqrt(2)) exp(sqrt(2) D/nu) phi((-D - b)/sqrt(v)), with b = sqrt(2) v/nu and phi
    the standard normal density.
- alias: sec_3_2_bounded
  label: "Section 3.2, bounded bias correction"
  grade: "matched"
  back_translation: |
    For every v != 0 and nu > 0, under the Laplace prior with location 0 and scale nu/sqrt(2), and
    b = sqrt(2) v/nu:
    (i) |E(mu | D) - D| <= b for every real D;
    (ii) E(mu | D) - (D - b) -> 0 as D -> infinity;
    (iii) E(mu | D) - (D + b) -> 0 as D -> -infinity.
- alias: sec_3_2_gauss_linear
  label: "Section 3.2, bounded bias correction"
  grade: "matched"
  back_translation: |
    For all tau != 0, v != 0, and real D, under the prior N(0, tau):
    |E(mu | D) - D| = v/(v + tau) |D|, and v/(v + tau) > 0.
- alias: sec_3_2_gauss_unbounded
  label: "Section 3.2, bounded bias correction"
  grade: "side result"
  back_translation: |
    For all tau != 0, v != 0 and every real B, there exists D with B < D - E(mu | D), where the
    posterior is under the prior N(0, tau). That is, the correction D - E(mu | D) is unbounded above.
- alias: eq_9
  label: "Equation (9)"
  grade: "matched"
  back_translation: |
    Let P_G, P_L be any finite nonzero measures on R, v != 0, and a, b, c, d >= 0 with a + b > 0 and
    c + d > 0, and D real. Let Q = c P_G + d P_L and P = a delta0 + b Q. Let w be the posterior weight
    of Q in P, and u = d marg_{P_L}(D) / (c marg_{P_G}(D) + d marg_{P_L}(D)). Then both:
    (i) M_P(D) = w(1-u) M_{P_G}(D) + w u M_{P_L}(D);
    (ii) V_P(D) = w(1-u) V_{P_G}(D) + w u V_{P_L}(D) + w(1-u) M_{P_G}(D)^2 + w u M_{P_L}(D)^2 - M_P(D)^2.
- alias: eq_10
  label: "Equation (10)"
  grade: "matched"
  back_translation: |
    Let P_G, P_L be any finite nonzero measures on R, v != 0, and a, b, c, d >= 0 with a + b > 0 and
    c + d > 0, and D real. Let Q = c P_G + d P_L and P = a delta0 + b Q. Let w be the posterior weight
    of Q in P, and u = d marg_{P_L}(D) / (c marg_{P_G}(D) + d marg_{P_L}(D)). Then both:
    (i) M_P(D) = w(1-u) M_{P_G}(D) + w u M_{P_L}(D);
    (ii) V_P(D) = w(1-u) V_{P_G}(D) + w u V_{P_L}(D) + w(1-u) M_{P_G}(D)^2 + w u M_{P_L}(D)^2 - M_P(D)^2.
- alias: sec_3_4_counterexample
  label: "Section 3.4, related metrics"
  grade: "counterexample"
  back_translation: |
    Let gain(r, rho) = 1/2 - V(r, rho), where V(r, rho) = 1 - c^T S^{-1} c with c = (1, r) and
    S = [[2, r + rho], [r + rho, 2]]. Then gain(0, 1/2) = 1/30, gain(1/2, 1/2) = 0,
    gain(1/2, 1/2) < gain(0, 1/2), gain(0, 9/10) = 81/638, gain(0, 0) = 0, and
    gain(0, 0) < gain(0, 9/10). No joint law is mentioned: V is the formula for Var(mu1 | D1, D2) when
    (mu1, mu2) and the noises are jointly normal with unit variances and correlations r and rho.
- alias: sec_3_4_gain
  label: "Section 3.4, related metrics"
  grade: "side result"
  back_translation: |
    For all real r, rho with (r + rho)^2 < 4, with gain as in sec_3_4_counterexample:
    gain(r, rho) = (r - rho)^2 / (8 - 2 (r + rho)^2).
- alias: eq_11
  label: "Equation (11)"
  grade: "matched"
  back_translation: |
    Not a proposition. It is an alias of a definition: for a measure P, variance v and real D,
    adjP(P, v, D) = 2 min( E_P[1{mu >= 0} | D], E_P[1{mu <= 0} | D] ).
- alias: eq_11_lower
  label: "Equation (11)"
  grade: "side result"
  back_translation: |
    For every finite nonzero P1, v != 0, a, b >= 0 with a + b > 0 and every D, with
    P = a delta0 + b P1 and w the posterior weight of P1:
    2 (1 - w) <= adjP(P, v, D).
- alias: eq_11_exceeds_one
  label: "Equation (11)"
  grade: "side result"
  back_translation: |
    With prior P = (1/2) delta0 + (1/2) N(0, 3), v = 1 and D = 0: the posterior weight of N(0, 3)
    equals 1/3, and adjP(P, 1, 0) >= 4/3.
- alias: sec_4_1_second_moment
  label: "Section 4.1, second moment"
  grade: "regularity"
  back_translation: |
    Let (Omega, P) be a probability space, mu, D_A, eps measurable, with mu^2, eps^2, eps and mu eps
    integrable, sigma(eps) independent of sigma((mu, D_A)), and E eps = 0. Then almost surely
    E((mu + eps)^2 | sigma(D_A)) = E(mu^2 | sigma(D_A)) + E[eps^2].
- alias: sec_4_2
  label: "Section 4.2, variance reduction"
  grade: "side result"
  back_translation: |
    For every finite nonzero prior P, v != 0 and real x: if the second derivative of
    l = log marg_P at x is <= 0, then V_P(x) <= v.
- alias: sec_4_2_strict
  label: "Section 4.2, variance reduction"
  grade: "matched"
  back_translation: |
    For every finite nonzero prior P, v != 0, and real x: if the second derivative of
    l = log marg_P at x is < 0, then V_P(x) < v.
- alias: sec_4_2_prekopa
  label: "Section 4.2, variance reduction"
  grade: "side result"
  back_translation: |
    Let P be a finite measure on R such that for every theta in [0, 1], P has the Prekopa-Leindler
    property: for all measurable f, g, h from R to [0, infinity] with
    f(x)^(1-theta) g(y)^theta <= h((1-theta)x + theta y) for all x, y, one has
    (int f dP)^(1-theta) (int g dP)^theta <= int h dP.
    Then for every v, the function marg_P is log-concave on R:
    marg(x)^a marg(y)^b <= marg(a x + b y) for nonnegative a, b with a + b = 1.
- alias: sec_4_2_logConcavePrior
  label: "Section 4.2, variance reduction"
  grade: "matched"
  back_translation: |
    Let p : R -> [0, inf] be measurable and log-concave, such that the measure p(mu) d mu is finite and
    nonzero. Then for every v != 0 and every x, V_P(x) <= v, where P = p(mu) d mu.
- alias: sec_4_2_isLogConcaveMeasure
  label: "Section 4.2, variance reduction"
  grade: "matched"
  back_translation: |
    Let Q be a probability measure on R with a measurable log-concave Lebesgue density. Then for
    every v != 0 and every x, V_Q(x) <= v.
- alias: sec_4_3_counterexample
  label: "Section 4.3, log-concave mean bound"
  grade: "counterexample"
  back_translation: |
    N(2, 1) is a log-concave probability measure (it has a measurable log-concave Lebesgue density), and
    with prior N(2, 1), v = 1, and D = 1: E(mu | D) = 3/2 and 1 < E(mu | D).
- alias: sec_4_3_symmetric
  label: "Section 4.3, log-concave mean bound"
  grade: "repair"
  back_translation: |
    Let Q be a probability measure on R with a measurable log-concave Lebesgue density, invariant under
    mu -> -mu. Then for every v != 0 and every D >= 0:
    0 <= M_Q(D), M_Q(D) <= D, and V_Q(D) <= v.
- alias: sec_4_3_repair
  label: "Section 4.3, log-concave mean bound"
  grade: "repair"
  back_translation: |
    For every finite nonzero prior P, v != 0 and real x:
    M_P(x) <= x if and only if l'(x) <= 0, where l = log marg_P.
- alias: sec_4_3_variance
  label: "Section 4.3, log-concave mean bound"
  grade: "matched"
  back_translation: |
    Let Q be a probability measure on R with a measurable log-concave Lebesgue density. Then for
    every v != 0 and every x, V_Q(x) <= v.
- alias: sec_4_3_centred
  label: "Section 4.3, log-concave mean bound"
  grade: "side result"
  back_translation: |
    For all tau != 0, v != 0 and D >= 0, with prior N(0, tau):
    0 <= E(mu | D) <= D.
- alias: eq_12_identity
  label: "Equation (12)"
  grade: "matched"
  back_translation: |
    Let P1 be a finite nonzero measure, v != 0, a, b >= 0 with a + b > 0, D real, P = a delta0 + b P1, and w the posterior weight of P1.
    Then M_P(D) = w M_{P1}(D).
- alias: eq_12_counterexample
  label: "Equation (12)"
  grade: "counterexample"
  back_translation: |
    Let a >= 0, b > 0, and P = a delta0 + b N(2, 1), with v = 1 and D = 1, and w the posterior weight of
    N(2, 1). Then N(2, 1) is a log-concave probability measure, M_P(1) = (3/2) w, and w * 1 < M_P(1).
- alias: eq_12_symmetric
  label: "Equation (12)"
  grade: "repair"
  back_translation: |
    Let Q be a probability measure on R with a measurable log-concave Lebesgue density, invariant under
    mu -> -mu, v != 0, a, b >= 0 with a + b > 0, D >= 0, P = a delta0 + b Q, and w the posterior weight
    of Q. Then M_P(D) <= w D.
- alias: eq_12_upper
  label: "Equation (12)"
  grade: "side result"
  back_translation: |
    Let P1 be a finite nonzero measure, v != 0, a, b >= 0 with a + b > 0, D real, P = a delta0 + b P1, and w the posterior weight of P1.
    If M_{P1}(D) <= D, then M_P(D) <= w D.
- alias: eq_13_identity
  label: "Equation (13)"
  grade: "side result"
  back_translation: |
    Let P1 be a finite nonzero measure, v != 0, a, b >= 0 with a + b > 0, D real, P = a delta0 + b P1, and w the posterior weight of P1.
    Then V_P(D) = w V_{P1}(D) + w(1 - w) M_{P1}(D)^2.
- alias: eq_13_symmetric
  label: "Equation (13)"
  grade: "repair"
  back_translation: |
    Let Q be a probability measure on R with a measurable log-concave Lebesgue density, invariant under
    mu -> -mu, v != 0, a, b >= 0 with a + b > 0, D >= 0, P = a delta0 + b Q, and w the posterior weight
    of Q. Then V_P(D) <= w v + w(1 - w) D^2.
- alias: eq_13_repair
  label: "Equation (13)"
  grade: "repair"
  back_translation: |
    Let P1 be a finite nonzero measure, v != 0, a, b >= 0 with a + b > 0, D real, P = a delta0 + b P1, and w the posterior weight of P1.
    If V_{P1}(D) <= v and M_{P1}(D)^2 <= D^2, then
    V_P(D) <= w v + w(1 - w) D^2.
- alias: eq_13_printed_fails
  label: "Equation (13)"
  grade: "counterexample"
  back_translation: |
    Fix v = 1, D = 4, H1 = N(0, 3). Let m0 = marg_delta0(4), m1 = marg_H1(4), wNull = m1/(m0+m1),
    wAlt = m0/(m0+m1), and P = wNull delta0 + wAlt H1. Define printed(w, v, D) = w v + w^3 (1-w) D^2.
    Then all of: M_H1 = 3; V_H1 = 3/4; the posterior weight of H1 is 1/2; V_P = 21/8;
    printed(1/2, 1, 4) = 3/2; printed(1/2, 1, 4) < V_P; and
    V_P <= (1/2)(1) + (1/2)(1/2)(4^2) = 9/2.
- alias: eq_14_counterexample
  label: "Equation (14)"
  grade: "counterexample"
  back_translation: |
    Fix the prior (1/2) delta0 + (1/2) N(0, 3), v = 1, D = 4, and let w be the posterior weight of
    N(0, 3). For every real z >= 0: w/(1-w) = exp(6)/2, and
    [(1/2)/(1 - 1/2)] * ( -(e z log z) ) < w/(1-w).
- alias: sec_4_3_plug_in
  label: "Section 4.3, plug-in of the odds bound"
  grade: "counterexample"
  back_translation: |
    Fix v = 1, D = 4, H1 = N(0, 999999), P = (1/2) delta0 + (1/2) H1, w the posterior weight of H1,
    z = P(|X| >= 4) for X ~ N(0, 1), and q = -e z log z. Define bound(u) = u v + u(1 - u) D^2,
    printed(u) = u v + u^3 (1 - u) D^2, and prob(r) = r/(1 + r). Then H1 is a log-concave probability
    measure, w/(1 - w) <= 1/q, w <= prob(1/q), V_P(4) is greater than 2.8, and each of bound(prob(1/q)),
    printed(prob(1/q)), bound(prob(q)), and printed(prob(q)) is less than 1.3.
```

## Proof sketches

```yaml
- label: "Section 1.2, selection bias"
  sketch: |
    Since the derivative of the Gaussian density in the observation is -(Δ - μ)/v times the
    density, the fundamental theorem of calculus on (c, ∞) gives the truncated first moment ∫_{Δ>c}
    (Δ - μ) φ = v φ(c; μ, v) (`integral_Ioi_sub_mul_like`). Dividing by the positive selection
    probability gives E(Δ - μ | Δ > c) = v φ(c; μ, v)/P(Δ > c) > 0 (`selBias_Ioi`), and the paper's
    illustration is the case c = μ + 1.65 √v. The maximum version, which the paper does not state,
    is monotonicity of the integral applied to each index (`integral_sup'_ge`). The tail
    probability is 1 - Φ(1.65), which TauCeti's alternating power series bounds on Φ place between
    0.0494 and 0.0495 (`selection_illustration`).
- label: "Equation (1)"
  sketch: |
    Split {|Δ| > K} into the two tails. The upper tail has first moment v φ(K; μ, v) and the lower
    one -v φ(-K; μ, v) (`integral_Ioi_sub_mul_like`, `integral_Iio_sub_mul_like`); dividing by
    P(|Δ| > K) and standardizing gives the printed right side (`selBias_eq_cmleRhs`). For the CMLE,
    write the selection probability with Φ and differentiate the log of φ(Δ; μ, v)/P(|Δ| > K) in μ:
    the derivative is (Δ - μ - right side)/v (`hasDerivAt_log_condLike`). It is zero exactly at the
    solutions of eq. (1), and at any local maximizer. The sign of the bias is that of φ(K; μ, v) -
    φ(-K; μ, v), which is positive exactly when μ > 0.
- label: "Remark 1"
  sketch: |
    The marginal bias is the sum of the truncated first moments on the two tails, v φ(K; μ, v) from
    (K, ∞) and -v φ(-K; μ, v) from (-∞, -K) (`integral_Ioi_sub_mul_like`,
    `integral_Iio_sub_mul_like`). The paper names this quantity and gives no formula.
- label: "Section 2.2, experiment splitting"
  sketch: |
    The noise is independent of Δ_A, so its conditional expectation given Δ_A is its mean, zero
    (`condExp_indep_eq`). Linearity of conditional expectation then gives E(μ + ε | Δ_A) = E(μ |
    Δ_A).
- label: "Equation (2)"
  sketch: |
    The Gaussian density and its first two derivatives in Δ are bounded uniformly in μ, so the
    marginal under any finite prior can be differentiated twice under the integral
    (`hasDerivAt_marg`, `hasDerivAt_margD1`). The first derivative of the log marginal is (E(μ | Δ)
    - Δ)/v, which gives the mean formula. The quotient rule applied once more and the identity Var
    = E μ² - (E μ)² give the variance formula.
- label: "Equation (3)"
  sketch: |
    Completing the square factors the joint density into a Normal(m₀, τ + v) density in Δ times a
    Normal((τΔ + v m₀)/(τ + v), τv/(τ + v)) density in μ (`gauss_factor`). So every posterior
    expectation is an integral against the second factor (`postE_gauss`), and Mathlib's Gaussian
    mean and variance finish. Eq. (3) is the case m₀ = 0. The paper reaches it through Tweedie's
    formula instead.
- label: "Equation (4)"
  sketch: |
    Completing the square on each side of zero turns the marginal under the Laplace prior into a
    constant times G(Δ) = F(Δ) + F(-Δ) (`marg_laplace`). The derivative of F is (√2/ν)(F - f), and
    f is even because the exponents in e^{λΔ} e^{-((Δ+b)/s)²/2} and e^{-λΔ} e^{-((Δ-b)/s)²/2} agree
    (`lap_cancel`), so the density terms cancel and the derivative of log G is (√2/ν)(2w - 1).
    Tweedie's formula (`tweedie_mean`) then gives Δ + b(2w - 1), which is eq. (4)
    (`postMean_laplace`). The paper gives no derivation.
- label: "Equation (5)"
  sketch: |
    Start from the derivative of the log marginal found for eq. (4), (√2/ν)(F(Δ) - F(-Δ))/(F(Δ) +
    F(-Δ)). Differentiate once more with the quotient rule, F' = (√2/ν)(F - f), and the evenness of
    f, and substitute in Tweedie's variance formula (`tweedie_var`). Since (√2/ν)² = 2/ν², the
    result simplifies to the printed expression (`postVar_laplace`).
- label: "Equation (6)"
  sketch: |
    These are definitions with nothing to prove: `lapB` is √2 v/ν with v = σ²/N, and `lapWeight` is
    F(Δ)/(F(Δ) + F(-Δ)) with the F of eq. (7).
- label: "Equation (7)"
  sketch: |
    This is a definition with nothing to prove: `lapCdfF` is exp(√2Δ/ν) Φ((-Δ - b)/√v), with Φ
    Mathlib's distribution function of the standard Gaussian law and √v = σ/√N.
- label: "Equation (8)"
  sketch: |
    This is a definition with nothing to prove: `lapDensF` is ν/(√v √2) exp(√2Δ/ν) φ((-Δ - b)/√v),
    with φ Mathlib's standard Gaussian density and √v = σ/√N.
- label: "Section 3.2, bounded bias correction"
  sketch: |
    By eq. (4) the posterior mean is Δ + b(2w(Δ) - 1) with w in (0, 1), so it is within b of Δ
    (`postMean_laplace_bounded`). For Δ ≥ b, F(-Δ) ≥ e^{-λΔ}/2 since Φ is at least 1/2 on the
    positive axis, and the Gaussian tail bound on F(Δ) gives w(Δ) ≤ exp(-(Δ - b)²/(2v))
    (`lapWeight_le`). So w → 0 and the mean approaches Δ - b as Δ → ∞; the other asymptote follows
    because the formula is odd (`lapMean_odd`). For the Gaussian prior the mean is τΔ/(v + τ), so
    the correction has size v|Δ|/(v + τ).
- label: "Equation (9)"
  sketch: |
    Under a two-component prior a P₀ + b P₁, every posterior expectation is the average of the
    component posterior expectations with the posterior component probabilities as weights
    (`postE_mix`). Apply this to the point mass at zero against the non-zero part, then to the two
    non-zero heads; the point mass contributes zero. The result holds for any two finite non-zero
    heads, not only Gaussian and Laplace ones.
- label: "Equation (10)"
  sketch: |
    Apply the same two-step mixture rule (`postE_mix`) to μ², to get the posterior second moment.
    Subtract the square of the mean from eq. (9) and rewrite each head's second moment as its
    variance plus its squared mean (`postVar_eq`).
- label: "Section 3.4, related metrics"
  sketch: |
    For unit prior and noise variances, invert the 2 by 2 covariance matrix of (Δ₁, Δ₂) in the
    normal conditional-variance formula; the reduction in Var(μ₁ | Δ₁) from adding Δ₂ is (r -
    ρ)²/(8 - 2(r + ρ)²) (`infoGain_eq`). It vanishes at r = ρ, so it is not monotone in either
    correlation. At ρ = 1/2 it falls from 1/30 to 0 as r rises from 0 to 1/2, and at r = 0 it rises
    from 0 to 81/638 as ρ rises from 0 to 9/10. The paper argues from the case μ₁ = μ₂, where the
    movement correlation is at least the noise correlation, and that is where its two statements
    hold.
- label: "Equation (11)"
  sketch: |
    Under a zero-inflated prior, both {μ ≥ 0} and {μ ≤ 0} contain the atom at zero, so each has
    posterior probability at least P(H₀ | Δ) (`postE_mix`), and the adjusted p-value is at least 2
    P(H₀ | Δ). For the prior ½ δ₀ + ½ Normal(0, 3) with v = 1 and Δ = 0, the marginal under the
    alternative is half that under the null, so P(H₀ | Δ) = 2/3 and the adjusted p-value is at
    least 4/3.
- label: "Section 4.1, second moment"
  sketch: |
    Expand (μ + ε)² into μ², 2με, and ε². The noise is independent of Δ_A, so E(ε² | Δ_A) = E ε².
    For the cross term, condition first on (μ, Δ_A), pull out μ, use that the noise has mean zero
    and is independent of the pair, and apply the tower property.
- label: "Section 4.2, variance reduction"
  sketch: |
    By Tweedie's variance formula, l''(Δ) ≤ 0 gives Var(μ | Δ) ≤ v (`postVar_le_of_logConcave`),
    strictly when l''(Δ) < 0. To obtain l'' ≤ 0, the kernel (μ, Δ) → φ(Δ; μ, v) is jointly
    log-concave, and a prior with the Prékopa-Leindler property then has a log-concave marginal
    (`logConcave_marg`), so log of the marginal is concave. A log-concave prior density has that
    property by TauCeti's `hasPrekopaLeindler_volume` and `HasPrekopaLeindler.withDensity`. The
    paper argues through convolution of log-concave densities, and for a log-concave prior Lean
    proves the weak inequality only.
- label: "Section 4.3, log-concave mean bound"
  sketch: |
    The alternative Normal(2, 1) is log-concave, and with v = 1 and Δ = 1 the conjugate formula
    gives E(μ | Δ) = 3/2 > Δ, so the printed step from log-concavity to the mean bound fails.
    Tweedie's formula shows that E(μ | Δ) ≤ Δ holds exactly when the derivative of the log marginal
    at Δ is at most zero (`postMean_le_iff_deriv_nonpos`). If the alternative is also symmetric
    about zero, the log marginal is concave (`concaveOn_log_marg`) and even, so its derivative is
    zero at 0 and nonpositive for Δ ≥ 0, which repairs the bound. Pairing μ with -μ in the
    numerator gives E(μ | Δ) ≥ 0 (`postMean_nonneg_of_symmetric`), and the variance half is the
    Section 4.2 result, true for every log-concave alternative.
- label: "Equation (12)"
  sketch: |
    The mixture rule (`postE_mix`) with the point mass at zero, whose conditional mean is zero,
    gives E(μ | Δ) = P(H₁ | Δ) E(μ | Δ, H₁). For the log-concave alternative Normal(2, 1) with v =
    Δ = 1 this is (3/2) P(H₁ | Δ), above the printed bound P(H₁ | Δ) Δ for every prior weight
    (`eq12_counterexample`). The step that fails is E(μ | Δ, H₁) ≤ Δ. It holds for a symmetric
    log-concave alternative (`postMean_mem_of_symmetric`), which gives the repair.
- label: "Equation (13)"
  sketch: |
    The mixture rule applied to μ² and to μ gives Var(μ | Δ) = w V₁ + w(1-w) m₁². For a symmetric
    log-concave alternative and Δ ≥ 0, V₁ ≤ v and 0 ≤ m₁ ≤ Δ (`postMean_mem_of_symmetric`), which
    gives the repaired bound w v + w(1-w) Δ². The printed bound has w³ in place of w, as if the
    bound wΔ on the overall mean had been used for m₁. It fails for the alternative Normal(0, 3)
    with v = 1, Δ = 4, and prior weights making w = 1/2: the variance is 21/8 and the printed bound
    3/2.
- label: "Equation (14)"
  sketch: |
    With equal prior odds, the alternative Normal(0, 3), v = 1, and Δ = 4, the posterior odds of H₁
    are the ratio of the two marginal densities, e⁶/2. The elementary inequality log x ≤ x - 1
    gives -e z log z ≤ 1 for every z ≥ 0, so the printed upper bound is at most 1 and fails. The
    bound in the other direction is cited and not proved in Lean.
- label: "Section 4.3, plug-in of the odds bound"
  sketch: |
    The repaired bound w v + w(1-w) Δ² decreases in w once w is above 1/2 + v/(2Δ²), so an upper
    bound on w does not give an upper bound on it. Take the alternative Normal(0, 999999), equal
    prior odds, v = 1, and Δ = 4. The Bayes factor is e^{8 - 8/10⁶}/1000, between 1.04 and 2.99
    (`bayesFactor_wide`), so w(1-w) ≥ 0.18 and the variance exceeds 2.8. The two-sided p-value is
    at most e^{-8} by TauCeti's Gaussian tail bound, so q = -e z log z is below 1/100
    (`calibration_four`), and the weights implied by odds 1/q and q both have w(1-w) ≤ q, which
    puts every plug-in value below 1.3.
```

## Verification

- Lean: `scripts/lake-locked.sh build ExperimentLib.Papers.DengLiLu.Paper` succeeds, and
  `scripts/axcheck.sh DengLiLu` passes for all 51 aliases (standard axioms only, none
  flagged vacuous).
- Mirror test: `tests/test_exact_deng_li_lu.py`, 79 tests pass.
- Review: an independent re-derivation from the LaTeX source and a back-translation of the Lean, both
  on 2026-12-24. Their findings are applied above: eq. (12) and finding 10 are new, finding 6 went
  from remark to minor, and the drift in eqs. (6), (7), and the plug-in counterexample was fixed.
