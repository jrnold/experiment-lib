# Proof check: Deng, Xu, Kohavi & Walker, "Improving the sensitivity of online controlled experiments by utilizing pre-experiment data" (WSDM 2013)

Lean: `ExperimentLib/Papers/DengXuKohaviWalker/` (namespace `ExperimentLib.DengXuKohaviWalker`):

- `Population.lean` (equations (1), (3) to (8), §2.1, §3.2.2, and §4.3) and `PopulationStrata.lean`
  (§3.1.1 and eq. (2)), for square-integrable variables on any probability space;
- `Witness.lean`, concrete samples to which those theorems apply;
- `Sampling.lean`, the two counterexamples to §3.2.2;
- `Stratification.lean`, Appendix A, and the finite-design versions of §3.1.1 and eq. (2);
- `ControlVariate.lean`, the finite-design version of eq. (8)'s last step; `Deprecated.lean`, old
  names; and `Paper.lean`, the index.

The sampling model and the control-variate theorems for a sample and for a delta, which other papers
use too, are in `ExperimentLib/Statistics/Regression/ControlVariatePopulation.lean`. Finite-design
CUPED estimators are in `ExperimentLib/Statistics/Regression/ControlVariateSampling.lean`. No `sorry`; `scripts/axcheck.sh`
finds only `propext`, `Classical.choice`, and `Quot.sound` in the 31 result aliases and 3 witnesses.
Built by the `ExperimentLib.Papers.DengXuKohaviWalker.+` glob in `lakefile.toml`. Python mirror:
`tests/test_exact_deng_xu_kohavi_walker.py` (exact `Fraction` enumeration of independent samples
from small populations; 72 tests).

Source: the WSDM 2013 paper (DOI 10.1145/2433396.2433413), in the version headed "To appear in WSDM
2013", from the PDF in Zotero (`4R65GSPX`). It was not compared with the published ACM text. A copy,
page images, and extracted text are in
`~/data/experiment-lib/papers/cuped-2013/`. There is no arXiv version. The paper is under
ACM copyright, so `formalPapers := .ineligible`, and the metadata has `arxiv := ""`,
`arxivVersion := 0`. Numbered displays are equations (1)–(8); there are no numbered theorems, so
unnumbered claims are labelled by section.

Read from: PDF text extraction (the nearest allowed value; there is no LaTeX source). In fact the
page images `page-01.png` to `page-10.png` of that PDF were read on 2026-12-23, not `text.md`; the
outline below is transcribed from them, and every finding that depends on a printed symbol was
checked against them. Whether the original check read the extracted text or the page images is
unrecorded.

## Summary

The mathematics of CUPED is correct and elementary. For any fixed `θ`, the control-variate mean
(3) and the CUPED delta (7) are unbiased when the covariate is unaffected by treatment. If treatment
moves the covariate's mean, the bias is exactly `−θ(E X₁ − E X₀)`, as §4.3 warns. The optimal
`θ = cov(Y, X)/var X` (4), the factor `1 − ρ²` for one sample (5), the optimality of `E(Y | X)`
among nonlinear adjustments (6), the decomposition of §3.1.1, and the variance of the stratified
mean (2) are proved in Lean for square-integrable variables on any probability space. The
Appendix A identity between indicator control variates and post-stratification is exact in every
sample.

There is one minor error and there are three remarks:

1. **The two-sample factor `1 − ρ²` of §3.2.2 is not exact in general (minor).** Lean. It holds when
   treatment leaves the second moments of `(Y, X)` unchanged, and, with equal arm sizes, for any
   second moments if `ρ` comes from the within-arm moments averaged over the arms. With unbalanced
   arms it can fail for the per-arm and the pooled `ρ`, and the pooled `θ` the paper suggests can
   raise the variance above that of the unadjusted delta.
2. **Post-stratification (§3.1.2) has eq. (2)'s variance only asymptotically (remark).** Exact
   computation. At a finite `n` its variance can be larger or smaller.
3. **Appendix A's identity needs per-arm coefficients, but §3.2.2 asks for one `θ` (remark).** Lean
   for the identity, exact computation for the difference.
4. **Appendix B's linearization is asymptotic (remark).** Only its exact steps are formalized.

## Paper outline

Backfilled on 2026-12-23, after the Lean was written. Statements are transcribed from the page
images of the PDF; locations are page and column (the PDF has no printed page numbers, so these
are PDF pages). Only the location comment above each statement is not the paper's text.

```yaml
estimand: "The shift in the mean, $\\delta = \\mathbb{E}(\\Delta)$ with $\\Delta = \\overline{Y}^{(t)} - \\overline{Y}^{(c)}$; for one sample, $\\mathbb{E}(Y)$."
settings:
  one-sample:
    random: "n independent draws of Y, or of pairs (Y, X)"
    fixed: "the weights w_k, the mean E(X), and the coefficient theta or function f"
    law: "i.i.d. sampling from the distribution of (Y, X)"
    results: ["Equation (3)", "Section 3.2.1, variance display", "Equation (4)", "Equation (5)", "Section 3.2.1, R² display", "Equation (6)", "Appendix A"]
  stratified:
    random: "the draws within each stratum (eq. (2)), or all n draws with the counts n_k (section 3.1.2)"
    fixed: "the strata, their weights w_k, and in eq. (2) the counts n_k = n w_k"
    law: "n_k points sampled from the kth stratum; in section 3.1.2, strata formed after the data are collected"
    results: ["Section 3.1.1, variance decomposition", "Equation (2)", "Section 3.1.2, post-stratification"]
  two-sample:
    random: "the observed metric and covariate values of users in treatment and control"
    fixed: "theta, the same in both arms"
    law: "independent realizations of (Y^(t), X^(t)) and (Y^(c), X^(c))"
    results: ["Equation (1)", "Section 2.1, variance of the delta", "Equation (7)", "Section 3.2.2, variance factor 1 − ρ²", "Section 4.3, covariates unaffected by treatment", "Section 4.2, missing pre-experiment data"]
  ratio-metrics:
    random: "user-level totals of clicks and page-views, i.i.d. across users"
    fixed: "the number of users n"
    law: "i.i.d. users; asymptotic in n"
    results: ["Equation (8)"]
results:
  - label: "Section 2.1, two-sample setup"
    kind: "assumption"
    source: "own"
    statement: |
      % p. 2, right column, section 2.1
      Suppose we are interested in some metric $Y$ (e.g. Queries per user). To apply the t-test, we
      assume the observed values of the metric for users in the treatment and control are independent
      realizations of random variables $Y^{(t)}$ and $Y^{(c)}$. The null hypothesis is that $Y^{(t)}$
      and $Y^{(c)}$ have the same mean and the alternative is that they do not.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (1)"
    kind: "result"
    source: "own"
    statement: |
      % p. 2, right column, to p. 3, left column
      The t-test is based on the t-statistic:
      $$\frac{\overline{Y}^{(t)} - \overline{Y}^{(c)}}{\sqrt{\mathrm{var}\left(\overline{Y}^{(t)} - \overline{Y}^{(c)}\right)}}, \quad (1)$$
      where $\Delta = \overline{Y}^{(t)} - \overline{Y}^{(c)}$ is an unbiased estimator for the shift
      of the mean and the t-statistic is a normalized version of that estimator.
    inherits: ["Section 2.1, two-sample setup"]
    depends_on: []
    readings:
      - choice: "eq. (1) itself is a definition of the t-statistic, not a claim"
        reading: "the label's result is the sentence after it, that Delta is unbiased for the shift of the mean"
        evidence: "it is the only claim attached to the display"
  - label: "Section 2.1, variance of the delta"
    kind: "result"
    source: "own"
    statement: |
      % p. 3, left column
      Because the samples are independent,
      $$\mathrm{var}(\Delta) = \mathrm{var}\left(\overline{Y}^{(t)} - \overline{Y}^{(c)}\right) = \mathrm{var}\left(\overline{Y}^{(t)}\right) + \mathrm{var}\left(\overline{Y}^{(c)}\right).$$
    inherits: ["Section 2.1, two-sample setup"]
    depends_on: []
    readings: []
  - label: "Section 3.1.1, stratified sampling"
    kind: "definition"
    source: "own"
    statement: |
      % p. 3, right column, section 3.1.1
      Mathematically, we want to estimate $\mathbb{E}(Y)$, the expected value of $Y$, where $Y$ is the
      variable of interest. The standard Monte Carlo approach is to first simulate $n$ independent
      samples $Y_i, i = 1, \ldots, n$, and then use the sample average $\overline{Y}$ as the estimator
      of $\mathbb{E}(Y)$. $\overline{Y}$ is unbiased and $\mathrm{var}(\overline{Y}) = \mathrm{var}(Y)/n$.
      Let's consider a more strategic sampling scheme. Assume we can divide the sampling region of $Y$
      into $K$ subregions (strata) with $w_k$ the probability that $Y$ falls into the $k$th stratum,
      $k = 1, \ldots, K$. If we fix the number of points sampled from the $k$th stratum to be
      $n_k = n \cdot w_k$, we can define a stratified average to be
    inherits: []
    depends_on: []
    readings:
      - choice: "whether n w_k must be an integer, and whether draws within a stratum are independent"
        reading: "n_k = n w_k is an integer and the n_k points are independent draws from the conditional law of stratum k"
        evidence: "n_k counts sampled points, and the variance formula of section 3.1.1 needs independence"
  - label: "Equation (2)"
    kind: "result"
    source: "own"
    statement: |
      % p. 3, right column, to p. 4, left column
      $$\widehat{Y}_{strat} = \sum_{k=1}^{K} w_k \overline{Y}_k, \quad (2)$$
      where $\overline{Y}_k$ is the average within the $k$th stratum.
      The stratified average $\widehat{Y}_{strat}$ and the standard average $\overline{Y}$ have the
      same expected value but the former gives a smaller variance when the means are different across
      the strata.
    inherits: ["Section 3.1.1, stratified sampling"]
    depends_on: ["Section 3.1.1, variance decomposition"]
    readings: []
  - label: "Section 3.1.1, variance decomposition"
    kind: "result"
    source: "cited: Asmussen and Glynn (2008), no number given"
    statement: |
      % p. 4, left column
      The intuition is that the variance of $\overline{Y}$ can be decomposed into the within-strata
      variance and the between-strata variance, and the latter is removed through stratification.
      $$\mathrm{var}(\overline{Y}) = \sum_{k=1}^{K} \frac{w_k}{n}\sigma_k^2 + \sum_{k=1}^{K} \frac{w_k}{n}(\mu_k - \mu)^2
      \ge \sum_{k=1}^{K} \frac{w_k}{n}\sigma_k^2 = \mathrm{var}(\widehat{Y}_{strat})$$
      where $(\mu_k, \sigma_k^2)$ denote the mean and variance for users in the $k$th stratum. More
      detailed proof can be found in standard Monte Carlo books (e.g. Asmussen and Glynn (2008)).
    inherits: ["Section 3.1.1, stratified sampling"]
    depends_on: []
    readings:
      - choice: "mu is not defined in the display"
        reading: "mu = E(Y)"
        evidence: "it is the between-strata centre of the decomposition"
  - label: "Section 3.1.2, post-stratification"
    kind: "result"
    source: "cited: Asmussen and Glynn (2008), p. 153"
    statement: |
      % p. 4, left column, section 3.1.2
      However, we can still utilize pre-experiment variables to construct strata after all the data
      are collected (for theoretical justification see Asmussen and Glynn (2008, Page 153)). [...]
      The stratified average in (2) can then be computed by grouping $Y$ according to the value of $X$,
      $$\widehat{Y}_{strat} = \sum_{k=1}^{K} w_k \overline{Y}_k = \sum_{k=1}^{K} w_k \left(\frac{1}{n_k}\sum_{i: X_i = k} Y_i\right).$$
      Using superscripts to denote treatment and control groups, the stratified delta
      $$\Delta_{strat} = \widehat{Y}_{strat}^{(t)} - \widehat{Y}_{strat}^{(c)} = \sum_{k=1}^{K} w_k (\overline{Y}_k^{(t)} - \overline{Y}_k^{(c)})$$
      enjoys the same variance reduction as the stratified average in Eq. (2). It is important to note
      that by using only the pre-experiment information, the stratification variable $X$ is
      independent of the experiment effect. This ensures that the stratified delta is unbiased.
    inherits: ["Section 2.1, two-sample setup"]
    depends_on: ["Equation (2)"]
    readings:
      - choice: "exact or asymptotic 'same variance reduction' with random counts n_k"
        reading: "asymptotic"
        evidence: "the cited justification is asymptotic, and the exact claim fails at finite n (finding 2)"
  - label: "Section 3.2.1, control variate setup"
    kind: "assumption"
    source: "own"
    statement: |
      % p. 4, right column, section 3.2.1
      Assume we can simulate another random variable $X$ in addition to $Y$ with known expectation
      $\mathbb{E}(X)$. In other words, we have independent pairs of $(Y_i, X_i), i = 1, \ldots, n$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (3)"
    kind: "result"
    source: "own"
    statement: |
      % p. 4, right column
      Define
      $$\widehat{Y}_{cv} = \overline{Y} - \theta\overline{X} + \theta\mathbb{E}X, \quad (3)$$
      where $\theta$ is any constant. $\widehat{Y}_{cv}$ is an unbiased estimator of $\mathbb{E}(Y)$
      since $-\theta\mathbb{E}(\overline{X}) + \theta\mathbb{E}(X) = 0$.
    inherits: ["Section 3.2.1, control variate setup"]
    depends_on: []
    readings: []
  - label: "Section 3.2.1, variance display"
    kind: "result"
    source: "own"
    statement: |
      % p. 4, right column
      The variance of $\widehat{Y}_{cv}$ is
      $$\mathrm{var}(\widehat{Y}_{cv}) = \mathrm{var}(\overline{Y} - \theta\overline{X}) = \mathrm{var}(Y - \theta X)/n
      = \frac{1}{n}(\mathrm{var}(Y) + \theta^2\mathrm{var}(X) - 2\theta\mathrm{cov}(Y, X)).$$
    inherits: ["Section 3.2.1, control variate setup"]
    depends_on: ["Equation (3)"]
    readings: []
  - label: "Equation (4)"
    kind: "result"
    source: "own"
    statement: |
      % p. 4, right column
      Note that $\mathrm{var}(\widehat{Y}_{cv})$ is minimized when we choose
      $$\theta = \mathrm{cov}(Y, X)/\mathrm{var}(X) \quad (4)$$
    inherits: ["Section 3.2.1, control variate setup"]
    depends_on: ["Section 3.2.1, variance display"]
    readings:
      - choice: "var(X) = 0 is not excluded"
        reading: "var(X) is positive"
        evidence: "the display divides by var(X)"
  - label: "Equation (5)"
    kind: "result"
    source: "own"
    statement: |
      % p. 4, right column
      and with this optimal choice of $\theta$, we have
      $$\mathrm{var}(\widehat{Y}_{cv}) = \mathrm{var}(\overline{Y})(1 - \rho^2), \quad (5)$$
      where $\rho = \mathrm{cor}(Y, X)$ is the correlation between $Y$ and $X$. Compare (5) to the
      variance of $\overline{Y}$, the variance is reduced by a factor of $\rho^2$.
    inherits: ["Section 3.2.1, control variate setup"]
    depends_on: ["Equation (4)"]
    readings: []
  - label: "Section 3.2.1, R² display"
    kind: "result"
    source: "own"
    statement: |
      % p. 4, right column
      The optimal $\boldsymbol{\theta}$ turns out to be the ordinary least square (OLS) solution of
      regressing (centered) $Y$ on (centered) $X$, which gives variance
      $$\mathrm{var}(\widehat{Y}_{cv}) = \mathrm{var}(\overline{Y})(1 - R^2),$$
      with $R^2$ being the proportion of variance explained coefficient from the linear regression.
    inherits: ["Section 3.2.1, control variate setup"]
    depends_on: ["Equation (4)"]
    readings: []
  - label: "Equation (6)"
    kind: "result"
    source: "own"
    statement: |
      % p. 4, right column
      Define
      $$\widehat{Y}_{cv} = \overline{Y} - \overline{f(X)} + \mathbb{E}(f(X)), \quad (6)$$
      and then try to minimize the variance of (6). It can be shown that the regression function
      $\mathbb{E}(Y|X)$ gives the optimal $f(X)$.
    inherits: ["Section 3.2.1, control variate setup"]
    depends_on: []
    readings: []
  - label: "Section 3.2.2, pre-experiment covariate"
    kind: "assumption"
    source: "own"
    statement: |
      % p. 4, right column, section 3.2.2
      By using only information from before the launch of the experiment to construct the control
      variate, the randomization between treatment and control ensures that we have
      $\mathbb{E}X^{(t)} = \mathbb{E}X^{(c)}$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (7)"
    kind: "result"
    source: "own"
    statement: |
      % p. 4, right column, to p. 5, left column
      Given $\mathbb{E}X^{(t)} - \mathbb{E}X^{(c)} = 0$, it is easy to see the delta
      $$\Delta_{cv} = \widehat{Y}_{cv}^{(t)} - \widehat{Y}_{cv}^{(c)} \quad (7)$$
      is an unbiased estimator of $\delta = \mathbb{E}(\Delta)$. Notice how $\Delta_{cv}$ does not
      depend on the unknown $\mathbb{E}(X^{(t)})$ and $\mathbb{E}(X^{(c)})$ at all as they cancel each
      other.
    inherits: ["Section 2.1, two-sample setup", "Section 3.2.2, pre-experiment covariate"]
    depends_on: ["Equation (3)"]
    readings:
      - choice: "whether the two arms use the same theta, and whether theta is estimated"
        reading: "one fixed theta in both arms"
        evidence: "p. 5 says the same theta has to be used for Delta_cv to be unbiased, and the cancellation needs it"
  - label: "Section 3.2.2, variance factor 1 − ρ²"
    kind: "result"
    source: "own"
    statement: |
      % p. 5, left column
      With the optimal choice of $\theta$ from Eq (4), we have that $\Delta_{cv}$ reduces variance by
      a factor of $\rho^2$ compared to $\Delta$, i.e.
      $$\mathrm{var}(\Delta_{cv}) = \mathrm{var}(\Delta)(1 - \rho^2).$$
      [...] There is a slight subtlety that's worth pointing out. The pair $(Y, X)$ may have different
      distributions in treatment and control when there is an experiment effect. For $\Delta_{cv}$ to
      be unbiased, the same $\theta$ has to be used for both control and treatment. The simplest way to
      estimate it is from the pooled population of control and treatment. The impact on variance
      reduction will likely be negligible.
    inherits: ["Section 2.1, two-sample setup", "Section 3.2.2, pre-experiment covariate"]
    depends_on: ["Equation (4)", "Equation (7)"]
    readings:
      - choice: "which distribution rho and theta are computed in when the arms differ"
        reading: "two readings are checked: rho = cor(Y, X) within an arm, as in (5), and theta and rho from the pooled population of the two arms"
        evidence: "the paper does not settle it; it writes rho without saying which law and suggests estimating theta from the pooled population. Per arm, the formula holds when treatment leaves the second moments unchanged. Averaged within arms, it holds for any second moments when nt = nc. With unbalanced arms it can fail under both readings (finding 1)"
  - label: "Appendix A"
    kind: "result"
    source: "own"
    statement: |
      % p. 10, left column; the claim is announced in section 3.3, p. 5, left column
      Here we show that when the covariates are categorical, stratification and control variates
      produce identical results. For clarity and simplicity, we assume $X$ is binary with values 1
      and 0. Let $w = \mathbb{E}(X)$. The two estimates are
      $$\widehat{Y}_{strat} = w\overline{Y}_1 + (1 - w)\overline{Y}_0, \quad
      \widehat{Y}_{cv} = \overline{Y} - \hat{\theta}\,\overline{X} + \hat{\theta}w,$$
      where $\overline{Y}_1$ denotes the average of $Y$ in the $\{X = 1\}$ stratum and
      $\hat{\theta} = \widehat{\mathrm{cov}}(Y, X)/\widehat{\mathrm{var}}(X) = \overline{Y}_1 - \overline{Y}_0$.
      Plugging in the expression for $\hat{\theta}$, we have
      $$\widehat{Y}_{cv} = \overline{Y} - (\overline{Y}_1 - \overline{Y}_0)\overline{X} + (\overline{Y}_1 - \overline{Y}_0)w
      = (1 - \overline{X})\overline{Y}_0 + \overline{Y}_0\overline{X} + (\overline{Y}_1 - \overline{Y}_0)w
      = w\overline{Y}_1 + (1 - w)\overline{Y}_0 = \widehat{Y}_{strat},$$
      where the second equality follows from the fact that
      $\overline{Y} = \overline{X}\,\overline{Y}_1 + (1 - \overline{X})\overline{Y}_0$.
      To prove for the case with $K > 2$, we construct $K - 1$ indicator variables as control variates.
      With the observation that the coefficients $\hat{\theta}_k = \overline{Y}_k - \overline{Y}_0$,
      the proof follows the same steps as the binary case outlined above.
    inherits: ["Section 3.1.1, stratified sampling", "Section 3.2.1, control variate setup"]
    depends_on: ["Equation (2)", "Equation (3)"]
    readings:
      - choice: "empty strata"
        reading: "both strata are non-empty in the sample"
        evidence: "the stratum averages and the variance of X in the denominator need it"
  - label: "Section 4.2, missing pre-experiment data"
    kind: "result"
    source: "own"
    statement: |
      % p. 5, right column, section 4.2
      One way to address this is to define another covariate that indicates whether or not a user
      appeared in the pre-experiment period. With this additional binary covariate, we can set the
      missing covariate values to be any constant we like. Intuitively, this is equivalent to first
      splitting users into two strata: those that appeared in the pre-experiment period and those that
      did not. Note that for the stratum of users with pre-experiment data, their pre-experiment
      covariates are well-defined so further variance reduction based on these covariates is possible.
      In addition, the stratification by presence in the pre-period is a further source of variance
      reduction.
    inherits: ["Section 3.2.2, pre-experiment covariate"]
    depends_on: []
    readings: []
  - label: "Section 4.3, covariates unaffected by treatment"
    kind: "result"
    source: "own"
    statement: |
      % p. 5, right column, to p. 6, left column
      In Eq. (7), the delta $\Delta_{cv}$ is computed assuming $\mathbb{E}(X^{(t)}) = \mathbb{E}(X^{(c)})$.
      If there is truly a difference between control and treatment in terms of $X$ and this equality
      does not hold, $\Delta_{cv}$ will be biased. [...] All that is required is that the covariate
      $X$ is not affected by the experiment's treatment.
    inherits: ["Section 2.1, two-sample setup"]
    depends_on: ["Equation (7)"]
    readings:
      - choice: "theta = 0 leaves Delta_cv unbiased whatever X does"
        reading: "theta is nonzero"
        evidence: "with theta = 0 the covariate does not enter the estimator"
  - label: "Appendix B, ratio metrics"
    kind: "definition"
    source: "own"
    statement: |
      % p. 10, left column
      Let $n$ be the number of users (non-random). Denote $Y_{i,j}$ the number of clicks on user $i$'s
      $j$th page-view during the experiment and $X_{i,k}$ the number of clicks on user $i$'s $k$th
      page-view during the pre-experiment period. Let $N_i$ and $M_i$ be the numbers of page-views
      from user $i$ during the experiment and pre-experiment respectively. The estimate for CTR in
      Eq. (3) using $X_{i,j}$ as the control variate becomes
      $$\widehat{Y}_{cv} = \frac{\sum_{i,j} Y_{i,j}}{\sum_{i,j} 1} - \theta\frac{\sum_{i,k} X_{i,k}}{\sum_{i,k} 1} + \theta\mathbb{E}(X_{i,k})
      = \frac{\sum_i Y_{i,+}}{\sum_i N_i} - \theta\frac{\sum_i X_{i,+}}{\sum_i M_i} + \theta\mathbb{E}(X_{i,j}),$$
      where $Y_{i,+} = \sum_j Y_{i,j}$ is the total number of clicks from user $i$. Similar notation
      applies to $X_{i,+}$.
    inherits: []
    depends_on: ["Equation (3)"]
    readings: []
  - label: "Equation (8)"
    kind: "result"
    source: "own"
    statement: |
      % p. 10, right column
      Following the same derivation as in Section 3.2.1, we know $\mathrm{var}(\widehat{Y}_{cv})$ is
      minimized at
      $$\begin{aligned}
      \theta &= \mathrm{cov}\left(\frac{\sum_i Y_{i,+}}{\sum_i N_i}, \frac{\sum_i X_{i,+}}{\sum_i M_i}\right)/\mathrm{var}\left(\frac{\sum_i X_{i,+}}{\sum_i M_i}\right) \\
      &\doteq \mathrm{cov}\left(\frac{\overline{Y}}{\mu_N} - \frac{\mu_Y\overline{N}}{\mu_N^2} - \frac{\mu_Y}{\mu_N}, \frac{\overline{X}}{\mu_M} - \frac{\mu_X\overline{M}}{\mu_M^2} - \frac{\mu_X}{\mu_M}\right)
      /\mathrm{var}\left(\frac{\overline{X}}{\mu_M} - \frac{\mu_X\overline{M}}{\mu_M^2} - \frac{\mu_X}{\mu_M}\right) \\
      &= \mathrm{cov}\left(\frac{\overline{Y}}{\mu_N} - \frac{\mu_Y\overline{N}}{\mu_N^2}, \frac{\overline{X}}{\mu_M} - \frac{\mu_X\overline{M}}{\mu_M^2}\right)
      /\mathrm{var}\left(\frac{\overline{X}}{\mu_M} - \frac{\mu_X\overline{M}}{\mu_M^2}\right)
      \end{aligned} \quad (8)$$
      where the second equality follows from using Taylor expansion to linearize the ratios and
      $\overline{Y} = \frac{1}{n}\sum_i Y_{i,+}$ with $\mu_Y = \mathbb{E}(\overline{Y})$ (similarly for
      $\mu_X$, $\mu_N$ and $\mu_M$). Because the user is the randomization unit and user level
      observations are i.i.d., we have
      $$\sqrt{n}\left(\overline{Y}, \overline{N}, \overline{X}, \overline{M}\right) \Rightarrow N(\mu, \Sigma),$$
      following a multivariate normal distribution with mean vector $\mu$ and covariance matrix
      $\Sigma$ easily estimated from the i.i.d. samples. It is now straight forward to estimate
      $\theta$ in Eq. 8 using
      $$\theta = (\beta_1^T\Sigma\beta_2)/(\beta_2^T\Sigma\beta_2),$$
      where $\beta_1 = (1/\mu_N, -\mu_Y/\mu_N^2, 0, 0)^T$ and
      $\beta_2 = (0, 0, 1/\mu_M, -\mu_X/\mu_M^2)^T$ are the coefficients in Eq. 8.
    inherits: ["Appendix B, ratio metrics"]
    depends_on: ["Equation (4)"]
    readings:
      - choice: "the CLT is printed without centering"
        reading: "sqrt(n) times the vector minus mu converges to N(0, Sigma)"
        evidence: "Sigma is called the covariance matrix and mu the mean vector"
symbols:
  - name: "$\\rho$"
    meaning: "cor(Y, X) for one user (section 3.2.1); section 3.2.2 reuses it for the two-arm delta without saying which arm's law"
  - name: "$\\overline{Y}$"
    meaning: "the sample average of n draws; in Appendix B, the average over users of the click totals Y_{i,+}"
  - name: "$\\sigma_k^2$, $\\mu_k$"
    meaning: "variance and mean of Y within stratum k (section 3.1.1)"
  - name: "$\\theta$"
    meaning: "any constant in eq. (3), the optimal coefficient in eq. (4), one coefficient shared by both arms in section 3.2.2"
  - name: "$X$"
    meaning: "a control variate; a categorical stratum label in sections 3.1.2 and 3.3; binary in Appendix A"
```

## Setting as formalized

- **Population and samples.** Population variables `Y`, `X` (or `Y₁, X₁, Y₀, X₀`) live on any
  probability space. `IsSample` says that observations on another probability space each have the
  population law and are pairwise independent, which is weaker than the paper's independence.
  `IsTwoArmSample` is a treatment sample and a control sample, independent of each other. Outcomes
  may be continuous and unbounded. Means need integrable variables; variances need square-integrable
  ones.
- **`θ` is fixed**, not estimated, in every unbiasedness and variance statement. §3.2.2 (p. 5) says
  that a shared `θ` is needed for unbiasedness and suggests the pooled estimate. A shared estimated
  `θ̂` does not give exact unbiasedness. Exact computation: for `X` uniform on `{−1, 0, 2}`,
  `Y₁ = X²`, `Y₀ = 0`, two users per arm, and `θ̂ = 0` when all four covariate values agree, the bias
  is `−9608/13851` against `δ = 5/3` (`test_estimated_common_theta_is_biased`). The paper states
  necessity, not sufficiency, so this is a caveat, not an error.
- **Stratified sampling** (eq. (2)) is `IsStratSample`: `nₖ` observations from the conditional law
  `ν[· | S = k]` of each stratum, all pairwise independent.
- **Appendix A** is stated for an arbitrary finite distribution `D`. A sample is always finite, so
  its moments are the special case where `D` is the uniform design on the sample
  (`Statistics.DesignBased.uniformDesign`); nothing is lost.
- **The counterexamples** use finite populations, which are instances of the paper's setting.

## Results

Names without a path are in `Population.lean` or `PopulationStrata.lean`, namespace
`ExperimentLib.DengXuKohaviWalker.Population`, or in
`ExperimentLib/Statistics/Regression/ControlVariatePopulation.lean`, namespace
`ExperimentLib.Statistics.Regression.Population`.

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (1) | `Δ` unbiased | correct | `integral_delta` |
| §2.1 | `var Δ = var Ȳ⁽ᵗ⁾ + var Ȳ⁽ᶜ⁾` | correct | `variance_delta` |
| §3.1.1 display | `var Ȳ = ∑(wₖ/n)σₖ² + ∑(wₖ/n)(μₖ − μ)² ≥ var Ŷstrat` | correct | `variance_eq_within_add_between`, `variance_avg_strata` |
| Eq. (2) | same mean as `Ȳ`, smaller variance when stratum means differ | correct (proportional allocation) | `integral_stratMean`, `stratMean_vs_avg`, `variance_stratMean`, `variance_stratMean_prop` |
| §3.1.2 | post-stratification "enjoys the same variance reduction" | asymptotic only (finding 2) | Python only |
| Eq. (3) | `Ŷcv` unbiased | correct | `integral_cvMean` |
| §3.2.1 | `var Ŷcv = var(Y − θX)/n`, expanded | correct | `variance_cvMean`, `variance_sub_mul`, `variance_sub_mul_lt_iff` |
| Eq. (4) | `θ* = cov(Y,X)/var X` minimizes | correct; unique when `var X > 0` | `variance_cvMean_le`, `variance_cvMean_eq_iff` |
| Eq. (5) | `var Ŷcv = var Ȳ (1 − ρ²)` | correct | `variance_cvMean_cvCoef`, `variance_sub_cvCoef` |
| §3.2.1, `1 − R²` | several control variates | not formalized | none |
| Eq. (6) | `E(Y \| X)` is the optimal `f(X)` | correct | `adjMean_optimal`, `variance_sub_comp_eq` |
| Eq. (7) | `Δcv` unbiased | correct for every fixed `θ` | `deltaCv_unbiased`, `variance_deltaCv` |
| §3.2.2 | `var Δcv = var Δ (1 − ρ²)` | corrected (finding 1) | counterexamples `common_theta_counterexample`, `pooled_theta_counterexample` (`Sampling.lean`); repairs `variance_deltaCv_opt`, `cvCoef_delta`, `variance_deltaCv_equal`, `variance_deltaCv_balanced` |
| §3.3, App. A | indicator control variates reproduce `Ŷstrat` | correct per sample (finding 3) | `appA_cv_eq_strat`, `appA_normal_eqs`, `appA_binary_theta` (`Stratification.lean`) |
| §4.2 | missing pre-period data | no precise claim | none |
| §4.3, §5.3 | covariate must be unaffected by treatment | correct; bias `−θ(E X₁ − E X₀)` | `integral_deltaCv` |
| Eq. (8), App. B | `θ = β₁ᵀΣβ₂/β₂ᵀΣβ₂` | exact steps only (finding 4) | `cvCoef_linear_comb` |
| §5 | empirical results | not formalized | none |

## Findings

### 1. The two-sample factor `1 − ρ²` is not exact in general (minor)

**Rests on Lean**, with an exact enumeration of both examples in Python.

§3.2.2 (p. 5, left column) says that "With the optimal choice of θ from Eq (4), we have that Δcv
reduces variance by a factor of ρ² compared to Δ, i.e. var(Δcv) = var(Δ)(1 − ρ²)." It then says that
the same `θ` must be used in both arms, that the "simplest way to estimate it is from the pooled
population of control and treatment", and that the "impact on variance reduction will likely be
negligible". It does not say which law `ρ` is computed in when the arms differ.

**What holds.** With a common `θ` and independent arms,
`var Δcv = var(Y₁ − θX₁)/nt + var(Y₀ − θX₀)/nc` (`variance_deltaCv`). The best common `θ` is
`(cov(Y₁,X₁)/nt + cov(Y₀,X₀)/nc)/(var X₁/nt + var X₀/nc)` (`cvCoef_delta`), and the minimum is
`var Δ (1 − ρ_Δ²)`, where `ρ_Δ = cor(Δ, Δ_X)` is the correlation of the outcome delta with the
covariate delta (`variance_deltaCv_opt`). This is the printed formula in two cases:

- *Per-arm `ρ`.* When both arms have the same `var Y`, `var X`, and `cov(Y, X)`, for example under an
  additive effect, for any arm sizes (`variance_deltaCv_equal`).
- *Within-arm moments averaged over the arms.* When `nt = nc`, for any second moments, with
  `θ = c̄/v̄_X` and `ρ² = c̄²/(v̄_Y v̄_X)` (`variance_deltaCv_balanced`). If `E X₁ = E X₀`, the pooled
  population has this same `θ`, so at `nt = nc` the pooled `θ` is optimal. Its own `ρ²` also counts
  the difference in means, `c̄²/((v̄_Y + δ²/4) v̄_X)`, so it is exact only when `δ = 0` or `c̄ = 0`
  (derived by hand, and checked exactly on random populations in
  `test_balanced_arms_within_arm_rho`).

**Per-arm reading fails** (`common_theta_counterexample`). `X = ±1` with probability `1/2` each,
`Y₀ = X`, `Y₁ = 2X`, one user per arm. Each arm has `ρ² = 1`, so the formula gives `0`, but the
per-arm optima are `θ = 2` and `θ = 1`, and `var Δcv = (2 − θ)² + (1 − θ)² ≥ 1/2` for every common
`θ`, against `var Δ = 5`. This example does not refute the pooled reading: the pooled `θ = 3/2` and
`ρ² = 9/10` give `5(1 − 9/10) = 1/2`, the true minimum.

**Both readings fail with unbalanced arms** (`pooled_theta_counterexample`). The same `X`, with
`Y₀ = X`, `Y₁ = 5X`, `nt = 9`, and `nc = 1`. The pooled population has `θ = 23/5` and
`ρ² = 529/565`. At that `θ`, `var Δcv = 584/45`, above `var Δ = 34/9`: the adjustment raises the
variance by a factor of about 3.4. Even the best common `θ = 7/5` leaves `8/5`, while the formula
gives `136/565` with the pooled `ρ²` and `0` with the per-arm `ρ² = 1`.

The reason is the weights. For a covariate with the same variance in both arms, the best common `θ`
gives each arm's coefficient the *other* arm's share of the users, because the smaller arm contributes
more variance; a regression on the pooled data gives each arm its own share. The two agree when
`nt = nc` or when the arms have the same coefficient.

Both examples are extreme on purpose. When the effect barely changes the second moments, the
shortfall is small, which is the paper's "likely negligible" (a continuity argument, not
quantified here). The finding is minor because what is missing is a hypothesis, the paper raises the
issue in words, and the conclusion survives for small effects.

### 2. Post-stratification has eq. (2)'s variance only asymptotically (remark)

**Rests on exact computation**; nothing is proved in Lean.

§3.1.2 (p. 4) builds the strata after the data arrive, so the counts `nₖ` are random, and says that
the resulting delta "enjoys the same variance reduction as the stratified average in Eq. (2)". It
cites Asmussen and Glynn (2008, p. 153), which was not consulted. At a finite `n` the post-stratified
mean is undefined when a stratum is empty, which has positive probability. Given that every stratum
is non-empty, it is unbiased, and its variance `∑ₖ wₖ²σₖ² E[1/nₖ | all nₖ > 0]` differs from
`∑ₖ wₖσₖ²/n` in general:

- *It can be larger.* Two strata of weight `1/2`: equal at `n = 2`, where the counts are forced to
  `(1, 1)`, and strictly larger at `n = 3, 4, 6` (`test_post_stratification_is_only_asymptotic`).
  With `K` equal weights it is never smaller, by symmetry and Jensen's inequality (by hand).
- *It can be smaller.* For `w = (1/4, 3/4)`, `σ = (1, 0)`, and `n = 2`, the counts are again forced to
  `(1, 1)`, and the variance is `1/16` against `1/8`
  (`test_post_stratified_variance_can_be_smaller`).

An earlier version of this note said that the conditional variance always exceeds `∑ₖ wₖσₖ²/n` once
the counts can vary. That was wrong, as the second example shows.

### 3. Appendix A's identity is per sample; a delta needs per-arm coefficients (remark)

**Rests on Lean** for the identity and **exact computation** for the example where it fails.

Appendix A shows that with stratum indicators as control variates, `θ̂ = ĉov(Y, X)/v̂ar(X)`, and
the known weight `w = E X`, the control-variate mean equals the post-stratified mean. This is
exact (`appA_cv_eq_strat`, `appA_binary_theta`); the coefficients `θₖ = Ȳₖ − Ȳ₀` solve the
normal equations (`appA_normal_eqs`); and the identity holds for any weights summing to one, with
no condition on the stratum counts (`Ȳₖ` is taken as `0` for an empty stratum on both sides).

For a delta, the identity gives `Δcv = Δstrat` only if `θ̂` is computed separately in each arm.
§3.2.2 tells the reader to use the same `θ` in both arms, estimated from pooled data, and with a
pooled `θ̂` the two estimators can differ. `test_appendix_a_pooled_theta_differs` gives a six-user
example where they differ and where per-arm coefficients reproduce `Δstrat`. §3.3's statement
that the two approaches "produce identical estimates" is about one sample, so this is a caveat,
not an error. For the same reason, §3.1.2's remark that the control-variate form needs no estimated
weights holds for `Δcv` with a shared `θ`, which is not `Δstrat`; the per-arm form that reproduces
`Δstrat` depends on the weights (by hand).

### 4. Appendix B is asymptotic (remark)

**The exact steps rest on Lean; the points about the display are by hand**, from the image of p. 10.

Appendix B linearizes the ratio metrics `∑Y/∑N` and `∑X/∑M` by a first-order Taylor expansion and
then applies the scalar result to linear combinations of the user-level means
`Z = (Ȳ, N̄, X̄, M̄)`. The steps after the expansion are exact and are proved for any
square-integrable vector `Z`: the constants drop out, the optimal coefficient is
`β₁ᵀΣβ₂/β₂ᵀΣβ₂`, and it minimizes the variance of the linearized estimator (`cvCoef_linear_comb`).
The `≐` step and the CLT are not formalized. Small points about the text, none of which affects `θ`:

- The first display's `θE(X_{i,k})` is not the mean of the ratio `∑X/∑M` at finite `n`; it cancels in
  the delta.
- Line 2 of eq. (8) prints the constants `−μ_Y/μ_N` and `−μ_X/μ_M`. The first-order expansion of the
  ratio has `+`, and that of the centred ratio has no constant (nit).
- The CLT is printed without centring (nit).
- The `β` vectors are correct.

## Checked and correct, with no finding

- The §3.1.1 display is the law of total variance divided by `n`. The sentence after eq. (2), that the
  variance is smaller when the stratum means differ, is proved as a strict inequality
  (`stratMean_vs_avg`).
- Eq. (2) under proportional allocation `nₖ = n wₖ` has variance `∑ₖ (wₖ/n)σₖ²`
  (`variance_stratMean_prop`); for a general fixed allocation it is `∑ₖ wₖ²σₖ²/nₖ`
  (`variance_stratMean`), which the paper does not state.
- The variance display after eq. (3) is correct. The adjustment helps exactly when `θ` lies strictly
  between `0` and `2θ*` (`variance_sub_mul_lt_iff`), a fact the paper does not state.
- Eq. (5) is printed with `var(Ȳ)` (p. 4, right column) and is correct as printed. An earlier version
  of this note said that it drops a factor `1/n`; that was wrong.
- Eq. (6): `var(Y − f(X)) = var(Y − E(Y|X)) + var(E(Y|X) − f(X))` for every `f(X)` in `L²`
  (`variance_sub_comp_eq`), so `E(Y | X)` is optimal, and optimal up to an additive constant only.
- p. 2, left column, says that sensitivity "is inversely proportional to the number of users
  squared". The example that follows it (100 times the users for a tenth of the effect) shows what is
  meant: the number of users needed is inversely proportional to the square of the effect. A nit in
  the introduction, not a numbered result.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Eqs. (1), (3), (7), §4.3 | integrable variables; non-empty arms | the means exist; `Ȳ` divides by the arm size | implied: the paper takes their expectations |
| All variance statements | square-integrable variables | the variances and covariances exist | implied: the paper takes their variances |
| All sampling statements | pairwise independent observations with the population law | variance of a sum | weaker than the paper's independent realizations |
| Eq. (2), §3.1.1 | `nₖ = n wₖ` for natural numbers `nₖ`; `nₖ > 0` for unbiasedness | the allocation the paper fixes | the paper's `nₖ = n · wₖ`, read as an integer |
| Eq. (2), §3.1.1 | finitely many strata, `S` measurable | `K` strata with probabilities `wₖ` | implied |
| Eqs. (4), (5) | `var X > 0` | `θ*` divides by `var X` | implied by the display |
| Eq. (6) | `X` and `f` measurable; `f(X)` square-integrable | `f(X)` is a random variable with a variance | implied; `X` may take values in any measurable space |
| §4.3, "will be biased" | `θ ≠ 0` | with `θ = 0` the covariate does not enter | added; the reading is in the outline |
| §3.2.2, per-arm repair | equal `var Y`, `var X`, and `cov(Y, X)` in the two arms | false without it (finding 1) | **added; the paper omits it** |
| §3.2.2, balanced repair | `nt = nc`; `ρ` from averaged within-arm moments; positive averaged variances | false without `nt = nc` (finding 1) | **added; the paper omits it** |
| §3.2.2, general repair | `var Δ_X > 0` | the best `θ` divides by it | regularity |
| Appendix A, binary | both strata non-empty in the sample | the stratum averages and `v̂ar(X)` | implied |
| Eq. (8), exact steps | `β₂ᵀΣβ₂ > 0` | the ratio divides by it | implied by the display |

`Witness.lean` applies the general theorems to concrete samples: normal covariates with any positive
sample sizes, and two strata with one draw each.

## Upstream search

Searched with `scripts/find-upstream.py`; logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-23-dxkw-rereview.txt` and `2026-12-23-dxkw-fixes.txt`. PaperLib paths are relative to
`.lake/packages/PaperLib/PaperLib/`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Variance of a weighted sum of pairwise independent variables | present, used | `ProbabilityTheory.IndepFun.variance_sum_mul` (`ExperimentLib/ForMathlib/Probability/Moments/VarianceSum.lean`), from Mathlib's `IndepFun.variance_sum` |
| Law of total variance given `X` (eq. (6)) | present, used | Mathlib's `ProbabilityTheory.integral_condVar_add_variance_condExp` (`Probability/CondVar.lean`) |
| A measurable version of `E(Y \| X)` as a function of `X` | present, used | Mathlib's `Measurable.exists_eq_measurable_comp` (`MeasureTheory/Function/FactorsThrough.lean`) |
| Splitting a law over finitely many strata | present, used | Mathlib's `ProbabilityTheory.sum_meas_smul_cond_fiber` (`Probability/ConditionalProbability.lean`) |
| Correlation, and Cauchy–Schwarz for covariances | present, used | `ProbabilityTheory.pearsonCorr`, `covariance_sq_le_variance_mul` (`Statistics/Dependence/Correlation.lean`) |
| Optimal control variate, eqs. (4) and (5) | partial, not used | `ProbabilityTheory.variance_affineMix_optimalMixWeight_le` and `variance_affineMix_optimalMixWeight_eq_sub` (`Probability/MonteCarlo/ControlVariate.lean`) treat `αX + (1 − α)Y`. The substitution to `Y − θX` is longer than completing the square, and `1 − ρ²` is not stated |
| Variance of a sample mean | present in a special case, not used | `variance_finiteMean_pi` (TauCeti, `Probability/Moments/Sample/Mean.lean`), for coordinates of a product measure; the statements here are for any sample |
| Stratified sampling, eq. (2) | partial | `PaperLib.Quadrature.variance_stratifiedMCEstimator` (`NumericalAnalysis/Quadrature/Stochastic/Basic.lean`), for uniform draws from sets of positive volume. It lacks general conditional laws and the comparison with `Ȳ` |
| `1 − R²` for several control variates | partial | `isMinOn_olsObjective_iff_eq_multipleOlsEstimate` (`Statistics/LinearModel/MultipleOLS.lean`) solves least squares in a sample; `olsProjR2` (`Statistics/LinearModel/ConfoundingInterval.lean`) is an uncentred sample `R²`; `olsR2` (`Statistics/LinearModel/SimpleOLS.lean`) has one regressor. None gives the variance of the adjusted mean under a population law |
| Post-stratification with random counts | absent | terms `post.?stratif(ication\|ied)`, `post.?stratif`, `random (counts\|sample sizes?)`: no match outside this library. In this library, `postStrat` (`Papers/SuDuan/BiasCorrection.lean`) combines independent stratum means and has no random counts |
| Delta method and multivariate CLT (Appendix B) | present, not used | `tendstoInDistribution_smul_fderiv_multivariateGaussian` (`Statistics/Asymptotic/DeltaMethod.lean`), `tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian` (`Probability/CentralLimitTheorem/MultivariateDelta.lean`); in this library, `ratio_clt` (`Papers/DengKnoblichLu/Asymptotic.lean`) for one ratio |

## Not formalized

- The `1 − R²` display for several control variates. Upstream has sample least squares but not the
  variance identity ("Upstream search").
- §3.1.2, post-stratification with random counts (finding 2; Python only). It needs the conditional
  law of the counts given that no stratum is empty, and the paper makes no exact claim.
- §4.2, which describes a construction (a presence indicator plus a constant fill-in) without a
  precise claim.
- Appendix B's Taylor step and the CLT. The tools are upstream; this was left out by choice.
- §5's empirical results.

## Statement grades

The first back-translation (2026-12-23) was written by a reviewer who read only the Lean. It graded
14 aliases `weaker`, because they were proved only on finite populations. Those aliases now point to
the general theorems in `Population.lean`, `PopulationStrata.lean`, and
`Statistics/Regression/ControlVariatePopulation.lean`. The entries for the three
Appendix A aliases and `sec_3_2_2_counterexample` are the reviewer's; the entries for all the others
were rewritten by the author of the general theorems; a separate reader (2026-12-23) checked them
and agreed with each grade.

Notation: `(Ω', ν)` is a population probability space; a sample of size `n` from a variable on it is
pairwise independent observations on `(Ω, μ)`, each with the variable's law. `mt`, `mc` are the means
over the `nt` treatment and `nc` control observations; the two samples are independent of each
other. `Δ = mt(Y) − mc(Y)`, `Δ_X = mt(X) − mc(X)`, and `Δcv(θ) = Δ − θΔ_X`. For strata `S = k`,
`wₖ = ν(S = k)`, and `μₖ`, `σₖ²` are the mean and variance of `Y` under `ν[· | S = k]`.

```yaml
- alias: eq_1_unbiased
  label: "Equation (1)"
  grade: matched
  back_translation: |
    Let nt, nc > 0, let Y1 and Y0 be integrable population variables, and let the two arms be
    independent samples of them. Then E[Δ] = E Y1 − E Y0.
- alias: sec_2_1_var
  label: "Section 2.1, variance of the delta"
  grade: matched
  back_translation: |
    For independent samples of square-integrable Y1 and Y0, Var Δ = Var mt(Y) + Var mc(Y), and
    Var Δ = Var Y1/nt + Var Y0/nc.
- alias: sec_3_1_1_display
  label: "Section 3.1.1, variance decomposition"
  grade: regularity
  back_translation: |
    Let Y be square-integrable and S measurable with finitely many values. Let Ȳ be the mean of a
    sample of size n from Y, and Ŷstrat = Σ wₖ Ȳₖ from a stratified sample with natural numbers
    nₖ = n wₖ. Then Var Ȳ = Σ (wₖ/n)σₖ² + Σ (wₖ/n)(μₖ − E Y)², this is at least Σ (wₖ/n)σₖ², and
    Var Ŷstrat = Σ (wₖ/n)σₖ².
- alias: sec_3_1_1_total
  label: "Section 3.1.1, variance decomposition"
  grade: side result
  back_translation: |
    For square-integrable Y and finitely many strata, Var Y = Σ wₖσₖ² + Σ wₖ(μₖ − E Y)².
- alias: eq_2_unbiased
  label: "Equation (2)"
  grade: matched
  back_translation: |
    For integrable Y and a stratified sample with every nₖ > 0 (any allocation), E Ŷstrat = E Y.
- alias: eq_2_compare
  label: "Equation (2)"
  grade: regularity
  back_translation: |
    Let n > 0, nₖ = n wₖ > 0 natural numbers, and Y square-integrable. The stratified mean and the
    mean of a sample of size n have the same expectation; and if μₖ ≠ μₗ for some k and l, then
    Var Ŷstrat < Var Ȳ.
- alias: eq_2_var
  label: "Equation (2)"
  grade: side result
  back_translation: |
    For square-integrable Y and any natural numbers nₖ, Var Ŷstrat = Σ wₖ²σₖ²/nₖ, where a stratum
    with nₖ = 0 contributes 0 to the estimator and to the sum.
- alias: eq_2_var_prop
  label: "Equation (2)"
  grade: side result
  back_translation: |
    For square-integrable Y and natural numbers nₖ = n wₖ, Var Ŷstrat = Σ (wₖ/n)σₖ².
- alias: eq_3_unbiased
  label: "Equation (3)"
  grade: matched
  back_translation: |
    Let n > 0 and let (Yᵢ, Xᵢ) be a sample of the integrable pair (Y, X). For every constant θ,
    E[Ȳ − θX̄ + θ E X] = E Y.
- alias: sec_3_2_1_var
  label: "Section 3.2.1, variance display"
  grade: matched
  back_translation: |
    For a sample of a square-integrable pair (Y, X), every θ, and every constant m,
    Var[Ȳ − θX̄ + θm] equals Var[Ȳ − θX̄], equals Var(Y − θX)/n, and equals
    (1/n)(Var Y + θ² Var X − 2θ Cov(Y, X)).
- alias: sec_3_2_1_expand
  label: "Section 3.2.1, variance display"
  grade: side result
  back_translation: |
    For square-integrable Y and X on a probability space and every θ,
    Var(Y − θX) = Var Y + θ² Var X − 2θ Cov(Y, X).
- alias: sec_3_2_1_helps
  label: "Section 3.2.1, variance display"
  grade: side result
  back_translation: |
    For square-integrable Y and X and every θ, Var(Y − θX) < Var Y if and only if
    θ(θ Var X − 2 Cov(Y, X)) < 0.
- alias: eq_4
  label: "Equation (4)"
  grade: regularity
  back_translation: |
    For a sample of a square-integrable pair with Var X > 0, every θ, and every constant m, the
    variance of Ȳ − θ*X̄ + θ*m with θ* = Cov(Y, X)/Var X is at most that of Ȳ − θX̄ + θm.
- alias: eq_4_unique
  label: "Equation (4)"
  grade: side result
  back_translation: |
    In the setting of eq_4 with n > 0, the two variances are equal if and only if θ = θ*.
- alias: eq_5
  label: "Equation (5)"
  grade: regularity
  back_translation: |
    For a sample of a square-integrable pair with Var X > 0,
    Var[Ȳ − θ*X̄ + θ*m] = Var[Ȳ](1 − ρ²), where θ* = Cov(Y, X)/Var X and ρ = cor(Y, X) in the
    population (ρ = 0 when Var Y = 0).
- alias: eq_5_single
  label: "Equation (5)"
  grade: side result
  back_translation: |
    For square-integrable Y and X with Var X > 0, Var(Y − θ*X) = Var Y (1 − ρ²).
- alias: eq_6
  label: "Equation (6)"
  grade: regularity
  back_translation: |
    Let (Yᵢ, Xᵢ) be a sample of (Y, X), with Y square-integrable and X a measurable map to any
    measurable space. There is a measurable g with g(X) = E(Y | σ(X)) almost surely. For every such
    g and every measurable f with f(X) square-integrable, the variance of
    Ȳ − avg g(Xᵢ) + E g(X) is at most that of Ȳ − avg f(Xᵢ) + E f(X).
- alias: eq_6_pythagoras
  label: "Equation (6)"
  grade: side result
  back_translation: |
    With g(X) = E(Y | σ(X)) almost surely, f measurable, and Y, f(X) square-integrable,
    Var(Y − f(X)) = Var(Y − g(X)) + Var(g(X) − f(X)).
- alias: eq_7
  label: "Equation (7)"
  grade: matched
  back_translation: |
    Let nt, nc > 0, let the arms be independent samples of the integrable pairs (Y1, X1) and
    (Y0, X0), and let E X1 = E X0. For every constant θ, the difference of the two arms'
    control-variate means, each with its own E X, is Δcv(θ), and E Δcv(θ) = E Y1 − E Y0.
- alias: eq_7_var
  label: "Equation (7)"
  grade: side result
  back_translation: |
    For independent samples of square-integrable pairs and every θ,
    Var Δcv(θ) = Var(Y1 − θX1)/nt + Var(Y0 − θX0)/nc.
- alias: sec_3_2_2_counterexample
  label: "Section 3.2.2, variance factor 1 − ρ²"
  grade: counterexample
  back_translation: |
    Take the fair coin on two points, X = +1 or -1, Y0 = X, Y1 = 2X, X1 = X0 = X, nt = nc = 1.
    Then corr(Y1,X)^2 = 1, corr(X,X)^2 = 1, theta*(Y1,X) = 2, theta*(X,X) = 1, Var Δcv(0) = 5, and
    for every real theta, Var Δcv(theta) = (2-theta)^2 + (1-theta)^2 >= 1/2.
    The correlation is computed separately within each arm; nothing is said about the correlation
    in the pooled population of the two arms.
- alias: sec_3_2_2_unbalanced
  label: "Section 3.2.2, variance factor 1 − ρ²"
  grade: counterexample
  back_translation: |
    Take the fair coin X = ±1, Y0 = X, Y1 = 5X, X1 = X0 = X, nt = 9, nc = 1. In the pooled population,
    where a user is treated with probability 9/10 independently of X and shows 5X if treated and X
    if not, Cov(Y, X)/Var X = 23/5 and corr(Y, X)² = 529/565. Within each arm the squared
    correlation is 1. Var Δcv(0) = 34/9 and Var Δcv(23/5) = 584/45, which is larger. For every real
    θ, Var Δcv(θ) ≥ 8/5, and Var Δcv(θ) is strictly above Var Δcv(0)(1 − ρ²) both for the pooled
    ρ² and for ρ² = 1.
- alias: sec_3_2_2_repair
  label: "Section 3.2.2, variance factor 1 − ρ²"
  grade: repair
  back_translation: |
    For independent samples of square-integrable pairs with Var Δ_X > 0, let
    θ* = Cov(Δ, Δ_X)/Var Δ_X and ρ_Δ = cor(Δ, Δ_X). Then Var Δcv(θ*) = Var Δ (1 − ρ_Δ²), and
    Var Δcv(θ*) ≤ Var Δcv(θ) for every θ.
- alias: sec_3_2_2_theta
  label: "Section 3.2.2, variance factor 1 − ρ²"
  grade: repair
  back_translation: |
    In the same setting, Cov(Δ, Δ_X)/Var Δ_X =
    (Cov(Y1, X1)/nt + Cov(Y0, X0)/nc)/(Var X1/nt + Var X0/nc).
- alias: sec_3_2_2_equal
  label: "Section 3.2.2, variance factor 1 − ρ²"
  grade: repair
  back_translation: |
    If also Var Y1 = Var Y0, Var X1 = Var X0 > 0, and Cov(Y1, X1) = Cov(Y0, X0), then with
    θ* = Cov(Y0, X0)/Var X0 and ρ = cor(Y0, X0), Var Δcv(θ*) = Var Δ (1 − ρ²), and no θ gives a
    smaller variance. The arm sizes are arbitrary.
- alias: sec_3_2_2_balanced
  label: "Section 3.2.2, variance factor 1 − ρ²"
  grade: repair
  back_translation: |
    Let nt = nc, and let c, vY, vX be the averages over the two arms of Cov(Y, X), Var Y, and Var X,
    with vY, vX > 0. Then Var Δcv(c/vX) = Var Δ (1 − c²/(vY vX)), and no θ gives a smaller variance.
- alias: app_a
  label: "Appendix A"
  grade: matched
  back_translation: |
    For any finite distribution D (e.g. an empirical distribution), S: Omega -> K, Y, any real
    weights w'_k with sum_k w'_k = 1, and any base stratum k0, set theta_k = mu_k - mu_k0. Then
      E Y - sum_k theta_k (Pr(S=k) - w'_k) = sum_k w'_k mu_k.
- alias: app_a_ols
  label: "Appendix A"
  grade: side result
  back_translation: |
    For any D, S, Y and k0, with theta_k = mu_k - mu_k0:
    (a) for every z, mu_k0 + sum_k theta_k 1{S z = k} = mu_{S z};
    (b) E[Y - mu_S] = 0;
    (c) for every k, E[(Y - mu_S) 1{S=k}] = 0.
- alias: app_a_binary
  label: "Appendix A"
  grade: matched
  back_translation: |
    Let S: Omega -> {true,false} with Pr(S=true) != 0 and Pr(S=false) != 0, and X = 1{S = true}. Then
      Cov(Y,X)/Var X = mu_true - mu_false.
- alias: sec_4_3_bias
  label: "Section 4.3, covariates unaffected by treatment"
  grade: matched
  back_translation: |
    Let nt, nc > 0 and let the arms be independent samples of the integrable pairs (Y1, X1) and
    (Y0, X0). For every θ, E Δcv(θ) = (E Y1 − E Y0) − θ(E X1 − E X0). If θ ≠ 0 and E X1 ≠ E X0, then
    E Δcv(θ) ≠ E Y1 − E Y0.
- alias: eq_8
  label: "Equation (8)"
  grade: weaker
  back_translation: |
    Let Zᵢ be finitely many square-integrable variables with covariance matrix Σ, A = β1ᵀZ + a,
    B = β2ᵀZ + b, and β2ᵀΣβ2 > 0. Then Cov(A, B)/Var B = β1ᵀΣβ2/β2ᵀΣβ2, and this coefficient
    minimizes Var(A − θB). Nothing about ratios or their linearization is stated.
```

## Proof sketches

```yaml
- label: "Equation (1)"
  sketch: |
    `integral_delta` splits the delta into two sample means by linearity. Each sample mean has the
    population mean, because every observation has the population law (`integral_avg`).
    Independence is not used.
- label: "Section 2.1, variance of the delta"
  sketch: |
    The covariance of the two sample means is a double sum of covariances of observations from
    different arms, which are independent, so it is zero, and the variance of the difference is the
    sum of the variances (`variance_delta`). Within an arm, `variance_avg` applies
    `IndepFun.variance_sum_mul` with weights `1/n` and gives `var Y/n`.
- label: "Section 3.1.1, variance decomposition"
  sketch: |
    Mathlib's `sum_meas_smul_cond_fiber` writes the population law as the mixture `∑ₖ wₖ ν[· | S = k]`,
    so `var Y = ∑ₖ wₖ E[(Y − μ)² | S = k]`. In each stratum of positive weight
    `E[(Y − μ)² | S = k] = σₖ² + (μₖ − μ)²` (`variance_eq_within_add_between`). Dividing by `n`
    (`variance_avg`) gives the display. The between-strata term is nonnegative, and the within term
    is `var(Ŷstrat)` by `variance_stratMean_prop`.
- label: "Equation (2)"
  sketch: |
    Unbiasedness is linearity, the mean `μₖ` of each stratum average, and `E Y = ∑ₖ wₖμₖ`
    (`integral_eq_sum_strata`). For the variance, `Ŷstrat` is a weighted sum of pairwise independent
    observations with weights `wₖ/nₖ`, so `IndepFun.variance_sum_mul` gives `∑ₖ wₖ²σₖ²/nₖ`, which at
    `nₖ = n wₖ` is `∑ₖ (wₖ/n)σₖ²`. For the comparison with `Ȳ`, the difference of the two variances is
    the between-strata term. If two stratum means differ, some `μₖ ≠ μ`, and its positive weight
    makes the term positive (`stratMean_vs_avg`).
- label: "Equation (3)"
  sketch: |
    `integral_cvMean` takes expectations term by term. Both sample means are unbiased
    (`integral_avg`), so `−θE X̄` and `+θE X` cancel, as in the paper.
- label: "Section 3.2.1, variance display"
  sketch: |
    `Ŷcv` is the sample mean of `Y − θX` plus a constant (`avg_sub_mul`), and `Yᵢ − θXᵢ` is again a
    sample, so its variance is `var(Y − θX)/n` (`variance_avg`). `variance_sub_mul` expands
    `var(Y − θX)` by bilinearity; `variance_sub_mul_lt_iff` rearranges that expansion.
- label: "Equation (4)"
  sketch: |
    Completing the square gives `var(Y − θX) = var X (θ − θ*)² + var(Y − θ*X)`
    (`variance_sub_mul_eq_sq`). Since `var X > 0`, `θ*` is a minimizer (`variance_cvMean_le`) and the
    only one (`variance_cvMean_eq_iff`); dividing by `n` transfers both to `Ŷcv`.
- label: "Equation (5)"
  sketch: |
    At `θ*` the variance expansion leaves `var Y − cov(Y, X)²/var X`. By PaperLib's
    `covariance_sq_le_variance_mul`, `ρ² var Y var X = cov(Y, X)²` even when `var Y = 0`
    (`pearsonCorr_sq_mul`), so this is `var Y (1 − ρ²)` (`variance_sub_cvCoef`). Dividing by `n` gives
    `var(Ȳ)(1 − ρ²)`.
- label: "Equation (6)"
  sketch: |
    A measurable `g` with `g(X) = E(Y | X)` exists because the conditional expectation is measurable
    with respect to `X` (`Measurable.exists_eq_measurable_comp`). Apply Mathlib's law of total
    variance (`integral_condVar_add_variance_condExp`) to `W = Y − f(X)`: its conditional mean is
    `g(X) − f(X)` and its residual is `Y − g(X)`, so `var(Y − f(X)) = var(Y − g(X)) + var(g(X) − f(X))`
    (`variance_sub_comp_eq`). Dropping the last term and dividing by `n` (`variance_adjMean`) gives
    `adjMean_optimal`. The paper only asserts the result.
- label: "Equation (7)"
  sketch: |
    With equal covariate means, the two `θE X` terms cancel pointwise, which leaves `Δcv`.
    `integral_deltaCv` gives `E Δcv = δ − θ(E X₁ − E X₀)`, whose last term is zero
    (`deltaCv_unbiased`). The variance alias applies `variance_delta` to `Y − θX`.
- label: "Section 3.2.2, variance factor 1 − ρ²"
  sketch: |
    Both counterexamples take a fair `X = ±1` and `Y₀ = X`, and compute `var Δcv` for every `θ` from
    `Var_deltaCV`. With `Y₁ = 2X` and one user per arm, each arm has `ρ² = 1`, yet
    `var Δcv = (2 − θ)² + (1 − θ)² ≥ 1/2`. With `Y₁ = 5X`, `nt = 9`, and `nc = 1`,
    `var Δcv = (5 − θ)²/9 + (1 − θ)² ≥ 8/5`, above the formula for the per-arm and the pooled `ρ`, and
    the pooled `θ = 23/5` gives `584/45 > 34/9 = var Δ`. The printed step that fails is carrying
    eq. (5) over to a difference of two arms whose laws differ. The repair writes
    `Δcv = Δ − θΔ_X` and applies the one-variable optimum to the two deltas (`variance_deltaCv_opt`);
    `cvCoef_delta` gets `cov(Δ, Δ_X)` by comparing the variance formula at `θ = 1` with its expansion.
    With equal second moments (`variance_deltaCv_equal`), or with `nt = nc` and averaged moments
    (`variance_deltaCv_balanced`), `var Δcv` is a constant times a single quadratic in `θ`, and
    completing its square gives the printed factor.
- label: "Appendix A"
  sketch: |
    Write `Ȳ = ∑ₖ p̂ₖȲₖ`, substitute `θₖ = Ȳₖ − Ȳ_{k₀}`, and use that both sets of weights sum to
    one; the terms in `Ȳ_{k₀}` cancel (`appA_cv_eq_strat`). The normal equations are the
    orthogonality of the within-stratum residual to the stratum indicators (`E_resid`,
    `E_resid_mul`). For a binary covariate, the covariance and variance are computed directly from
    the two stratum weights and means (`appA_binary_theta`). The paper does the binary case and says
    that `K > 2` is the same; the Lean proves general `K` directly.
- label: "Section 4.3, covariates unaffected by treatment"
  sketch: |
    `Δcv` is the plain delta of `Y − θX`, so `integral_delta` and linearity give
    `E Δcv = δ − θ(E X₁ − E X₀)` (`integral_deltaCv`). The last term is a product, so it is nonzero
    when `θ ≠ 0` and the covariate means differ.
- label: "Equation (8)"
  sketch: |
    `cvCoef_linear_comb` drops the additive constants, expands `cov(β₁ᵀZ, β₂ᵀZ)` and `var(β₂ᵀZ)` by
    bilinearity (`covariance_fun_sum_fun_sum`), and completes the square for optimality. Only these
    exact steps are proved; the paper's Taylor linearization of the two ratios is not.
```
