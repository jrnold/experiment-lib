# Proof check: Kerman, Wang, and Vaver, "Estimating Ad Effectiveness using Geo Experiments in a Time-Based Regression Framework" (Google technical report, 2017)

Lean: `ExperimentLib/Papers/KermanWangVaver/` (namespace `ExperimentLib.KermanWangVaver`):
`Basic.lean` (the cumulative effect of Equation (2) and the Appendix formulas (3) to (8)),
`Asymptotics.lean` (Equations (10) to (12)), `Design.lean` (Section 4: the paired assignment,
the circular pseudo data sets, the ad spend scaling, the worked example, and Section 9.6),
`Simulation.lean` (Section 5.1), `Posterior.lean` (the moment claim of Section 9.1),
`Paper.lean`. Shared code:
`ExperimentLib/Statistics/Regression/SimpleRegression.lean` (the design matrix of a simple
linear regression, the closed form of `(X'X)⁻¹`, the prediction-variance identity, and how
`(X'X)⁻¹` and the least-squares fit change when `x` or `y` is rescaled). Python mirror:
`tests/test_exact_kerman_wang_vaver_2017.py`.

Source: Google Inc. technical report, March 2017, 22 pages, PDF created March 22, 2017
(`~/data/experiment-lib/papers/kerman-wang-vaver-2017/45950.pdf`, Google Research publication
45950; page images at 150 dpi in `pages/`; Zotero item `SJFV52VD`). Not on arXiv; no DOI.
Licence: none. The PDF carries no copyright or licence notice, and there is no open licence, so
`formalPapers := .ineligible`.

Read from: PDF text extraction. Every statement in the outline was transcribed from the page
images: Equation (1) (p. 4), the counterfactual and `Δ(t)` (p. 6), Section 3.4 (p. 8),
Section 4.1 (pp. 10 and 11), Sections 4.2 and 4.3 (pp. 11 and 12), Section 5.1 (pp. 12 and 13),
Section 5.2 (pp. 14 and 15), and the Appendix, Equations (2) to (12) and Sections 9.1 to 9.7
(pp. 16 to 19). Every finding below was checked against those pages.

## Summary

The Appendix algebra is right: Equations (4) to (9) hold, and so do Equation (10) and the limit
(11) (all proved in Lean). The scaling arguments of Sections 4.2 and 9.6 are right, and so is the
arithmetic of the worked example in Section 4.3. What is off:

1. **Section 9.5, growth rate** (moderate, verified in Lean). After Equation (12) the paper says
   that "for large T, the scale of the posterior of iROAS grows proportional to √T". It grows
   proportional to `T`. Write `Q_T = v_α + 2 x̄_T v_{αβ} + v_β x̄_T²`; by Equation (9),
   `Q_T = (1/n)(1 + (x̄_T - x̄_n)²/Var(x)) ≥ 1/n > 0`, so (12) equals
   `(s √T / C) (1 + T Q_T)^{1/2}`, and `(12)/T → (s/C) √Q > 0` whenever `x̄_T → x̄`
   (`eq12_div_T_tendsto`). The ratio `(12)/√T` tends to infinity (`eq12_not_sqrt_rate`).
   The `√T` rate holds only while `T Q_T` is small, roughly while `T` is small next to the
   pretest length `n`; for the paper's own example (8 pretest weeks, 5 weeks of test and
   cooldown) `T Q_T ≥ 5/8` is not small. The conclusion the section draws, that the interval
   widens over the cooldown period, is unaffected.
2. **Section 5.1, coefficient of variation** (minor, verified in Lean). The simulation draws
   `y_it = m_i (0.5 W_t + 0.5 Z_it)` with `W_t`, `Z_it` of mean 1 and standard deviations `c_w`,
   `c_z`, and calls `c = (c_w² + c_z²)^{1/2}` "the total coefficient of variation". The
   coefficient of variation of `y_it` is `c/2` (`cv_y_eq_half`): the mean is `m_i`, the standard
   deviation is `m_i c / 2`. The facets labelled "cv: 0.15, 0.25, 0.5" in Figures 6 to 8 are
   series with coefficients of variation 0.075, 0.125, and 0.25, so the noisiest scenario is half
   as volatile as the 50% the section sets out to represent (p. 13: "These ratios may be as high
   as 50%").
3. **Section 5.1, correlation** (remark, verified in Lean). `Cor(y_it, y_jt) = c_w²/(c_w² + c_z²)`
   holds when `Z_it`, `Z_jt`, and `W_t` are uncorrelated (`cor_y_eq`); the paper does not state
   this, though it is the natural reading of a common seasonal term plus geo noise.
4. **Sections 9.3 and 4.2, rate in n** (remark, verified in Lean). The paper says the CI
   half-width "decreases at a rate of 1/√n" as the pretest length grows, while approaching
   `σ_0/(c̄√T)`. At fixed `T` and `s`, the part of (8) due to the uncertainty in `(α, β)` lies
   above its floor by at most `(s/c̄) √T (1 + (x̄_T - x̄_n)²/Var(x)) / (2n)`
   (`eq10_excess_le`), a `1/n` rate. The `1/√n` rate describes the posterior standard
   deviations of `α` and `β`, and the sampling error of `s` around `σ_0`, not a decrease of the
   half-width.
5. **Equation (2)** (nit, verified). `Σ_t (y_t - y_t^*)` is printed as
   `Σ_t (y_t - (α + β x_t) + ε_t^*)`; with `y_t^* = α + β x_t + ε_t^*` (p. 6) the sign of
   `ε_t^*` is minus. The `ε_t^*` are symmetric with mean zero, so (3) to (6) are unaffected.
6. **Section 4.1, step 3** (remark, verified in Lean). The `T` circular windows are distinct as
   ordered data sets (they start on different days), as the paper says. As sets of days they
   all coincide once `N_exp ≥ T`: every window then holds every day.
7. **Section 4.3** (nit). `$18,273 · 0.62 = 11,329.26`, printed as `11,329`; the "only 3%"
   (`11,329.26/11,000 = 1.0299`) is right.

## Paper outline

```yaml
estimand: "the cumulative causal effect Delta(T) of a geo experiment on the treatment group's response, and iROAS(T) = Delta_resp(T)/Delta_cost(T), from a regression of the treatment time series on the control time series"
settings:
  tbr-posterior:
    random: "the parameters (alpha, beta, sigma) under their posterior, and the new errors epsilon_t^* of the test period"
    fixed: "the pretest series (x_t, y_t), t = 1..n, the test-period series x_t, y_t, t = 1..T, the cost increments c_t"
    law: "y_t = alpha + beta x_t + epsilon_t with independent N(0, sigma^2) errors; prior uniform on (alpha, beta, log sigma); given sigma, (alpha, beta) ~ N(V X'y, sigma^2 V), V = (X'X)^{-1}; epsilon_t^* independent N(0, sigma^2), independent of (alpha, beta)"
    results: ["Equation (1)", "Equation (2)", "Equations (3) and (4)", "Equation (5)", "Equation (6)", "Section 9.1, posterior", "Equation (7)", "Equation (8)", "Equation (9)", "Equation (10)", "Equation (11)", "Equation (12)", "Section 9.6, control group volume", "Section 9.6, treatment group volume", "Section 9.7, TBR-OR"]
  design:
    random: "the assignment of geos to groups; the pseudo data sets"
    fixed: "the geos sorted by pretest volume; the historical series of T days; the experiment length N_exp"
    law: "within each adjacent pair of sorted geos, one chosen uniformly at random for treatment"
    results: ["Section 4.1, step 1", "Section 4.1, step 3", "Section 4.2, ad spend intensity", "Section 4.3"]
  simulation:
    random: "the seasonal component W_t and the geo noise Z_it"
    fixed: "the baselines m_i with sum 1"
    law: "W_t and Z_it with mean 1 and standard deviations c_w and c_z"
    results: ["Section 5.1, correlation", "Section 5.1, coefficient of variation", "Section 5.2"]
results:
  - label: "Equation (1)"
    kind: definition
    source: own
    statement: |
      The simplest possible relationship is given by the regression model,
      y_t = \alpha + \beta x_t + \epsilon_t,   t in pretest period,   (1)
      where \epsilon_t are independent Normal errors with standard deviation \sigma.
      [p. 16] Let X be the n x 2 matrix with the first column constant and second column as the
      time series x_t from the pretest period (see Equation 1). y denotes the corresponding
      vector with the treatment time series y_t.
    inherits: []
    depends_on: []
    readings:
      - choice: "the constant column"
        reading: "a column of ones"
        evidence: "Equation (9) is (X'X)^{-1} for a column of ones"
  - label: "Section 9.1, posterior"
    kind: result
    source: "cited: gelman2013 Section 14.2"
    statement: |
      Following Gelman et al. (2013), we assume a standard noninformative prior distribution,
      uniform on the joint distribution of (\alpha, \beta, \log\sigma). The conditional posterior
      distribution of (\alpha, \beta), given \sigma, is then Normal with the mean vector V X'y and
      covariance matrix \sigma^2 V, where V = (X'X)^{-1} is the unscaled covariance matrix. With
      this chosen prior, these quantities are conveniently equivalent to the classical point
      estimates of (\alpha, \beta) and their covariance matrix.
      To obtain the marginal posterior distribution of (\alpha, \beta), we integrate over \sigma to
      obtain a scaled and shifted bivariate t-distribution for (\alpha, \beta) with n - 2 degrees
      of freedom ... a location equal to the mean of the conditional posterior (V X'y) and a
      squared scale matrix s^2 V, where s^2 is the classical point estimate of the residual
      variance. ... Standard deviation is also undefined for the case of n <= 4.
    inherits: ["Equation (1)"]
    depends_on: ["Equation (1)"]
    readings:
      - choice: "s^2"
        reading: "the residual sum of squares over n - 2"
        evidence: "the classical point estimate, and the n - 2 degrees of freedom"
  - label: "Equation (2)"
    kind: definition
    source: own
    statement: |
      [p. 6] y_t^* = \alpha + \beta x_t + \epsilon_t^*,  t in the test period
      \phi_t = y_t - y_t^*,  t in the test period.
      [p. 17] Let T be an integer corresponding the Tth time point within the test period (that
      is, day T or week T). Then,
      \Delta(T) \equiv \sum_t^T \phi_t = \sum_t^T (y_t - y_t^*) = \sum_t^T (y_t - (\alpha + \beta x_t) + \epsilon_t^*).   (2)
    inherits: ["Equation (1)"]
    depends_on: ["Equation (1)"]
    readings:
      - choice: "the sign of epsilon_t^* in the last expression"
        reading: "minus, as y_t - y_t^* requires; the printed plus is a typo"
        evidence: "the definition of y_t^* on p. 6"
  - label: "Equations (3) and (4)"
    kind: result
    source: own
    statement: |
      Taking the expectation,
      E(\Delta(T)) = \sum_t y_t - (T E(\alpha) + (\sum_t^T x_t) E(\beta))   (3)
                   = T (\bar y_T - E(\alpha) - \bar x_T E(\beta))   (4)
      where (E(\alpha), E(\beta)) are the components of the mean vector V X'y, and
      \bar x_T := (1/T) \sum_{t=1}^T x_t, and similarly \bar y_T are averages over the test
      period. Averaging over \sigma does not change the median estimate of \Delta(T).
    inherits: ["Equation (2)"]
    depends_on: ["Equation (2)"]
    readings:
      - choice: "the expectation"
        reading: "under the conditional posterior given sigma, with E(epsilon_t^*) = 0"
        evidence: "the new errors have mean zero"
  - label: "Equation (5)"
    kind: result
    source: own
    statement: |
      Still working with the conditional joint distribution of (\alpha, \beta) given \sigma, we
      apply the variance operator to (2),
      Var(\Delta(T)|\sigma) = T^2 Var(\alpha) + Var(\beta) (\sum_t^T x_t)^2 + 2T Cov(\alpha, \beta) (\sum_t^T x_t) + T\sigma^2,   (5)
      where Var(\alpha), Var(\beta) and Cov(\alpha, \beta) are the equal to the corresponding
      entries in the covariance matrix \sigma^2 V.
    inherits: ["Equation (2)"]
    depends_on: ["Equation (2)"]
    readings:
      - choice: "the joint law of (alpha, beta) and epsilon^*"
        reading: "epsilon_t^* pairwise uncorrelated with variance sigma^2, uncorrelated with alpha and beta"
        evidence: "new, unobserved errors of the model (1)"
  - label: "Equation (6)"
    kind: result
    source: own
    statement: |
      Integrating over \sigma yields a scaled and shifted t-distribution with n - 2 degrees of
      freedom. The scale of the t-distribution equals the square root of (5), with \sigma
      replaced by s, the classical point estimate for the residual standard deviation.
      Rearranging terms,
      T s (v_\alpha + 2 \bar x_T v_{\alpha,\beta} + v_\beta \bar x_T^2 + 1/T)^{1/2}   (6)
      where v_\alpha, v_\beta and v_{\alpha,\beta} are the entries in the unscaled covariance
      matrix V = (v_\alpha, v_{\alpha,\beta}; v_{\alpha,\beta}, v_\beta).
    inherits: ["Equation (5)"]
    depends_on: ["Equation (5)", "Section 9.1, posterior"]
    readings: []
  - label: "Equation (7)"
    kind: result
    source: own
    statement: |
      The cumulative cost is \Delta_{cost}(T) = \sum_{t=1}^T c_t = \bar c T, where c_t are the
      daily or weekly increments and \bar c is the average cost increment. The mean estimator of
      iROAS(T) is then equal to the mean estimator of \Delta(T) divided by \bar c T:
      E(iROAS(T)) = E(\Delta(T))/(\bar c T) = (1/\bar c)(\bar y_T - E(\alpha) - \bar x_T E(\beta)).   (7)
    inherits: ["Equations (3) and (4)"]
    depends_on: ["Equations (3) and (4)"]
    readings:
      - choice: "iROAS"
        reading: "iROAS(T) = Delta_resp(T)/Delta_cost(T) (Section 3.4), with the cost a known constant"
        evidence: "Section 9.2: we assume that the total cost ... is a known constant"
  - label: "Equation (8)"
    kind: result
    source: own
    statement: |
      The scale of the posterior of iROAS is then equal to (6) divided by \bar c T, yielding,
      (s/\bar c)(v_\alpha + 2 \bar x_T v_{\alpha,\beta} + v_\beta \bar x_T^2 + 1/T)^{1/2}.   (8)
    inherits: ["Equation (6)"]
    depends_on: ["Equation (6)"]
    readings: []
  - label: "Equation (9)"
    kind: result
    source: own
    statement: |
      The unscaled covariance matrix V can be written as,
      V = (1/n) (1/Var(x)) ( (1/n)\sum^n x_i^2, -\bar x_n ; -\bar x_n, 1 )   (9)
      where Var(x) := (1/n)\sum_i^n x_i^2 - \bar x_n^2 and \bar x_n := (1/n)\sum_i x_i (x_i in
      the pretest period), showing that all entries decrease to 0 as n increases, assuming that
      Var(x) approaches a nonzero constant.
    inherits: ["Equation (1)"]
    depends_on: ["Equation (1)"]
    readings: []
  - label: "Equation (10)"
    kind: result
    source: own
    statement: |
      Increasing the pretest period length n will increase the precision of the parameters
      (\alpha, \beta, \sigma), making the uncertainty of the parameters go to zero at a rate of
      1/\sqrt n. However, the uncertainty of iROAS(T), for a fixed T and \bar c will not reach
      zero:
      s/(\bar c \sqrt T) (1 + O(1/n))^{1/2}.   (10)
      Hence the width of the posterior interval decreases at a rate of 1/\sqrt n but approaches
      \sigma_0/(\bar c \sqrt T), where \sigma_0 denotes the true residual standard deviation.
      [Section 4.2, p. 11] As shown in Section 9.3, the CI half-width of the iROAS estimate
      decreases at a rate of 1/\sqrt n, where n is the number of data points included in the
      pretest period. However, it is not possible to reduce the CI half-width without bound.
    inherits: ["Equation (8)", "Equation (9)"]
    depends_on: ["Equation (8)", "Equation (9)"]
    readings:
      - choice: "O(1/n)"
        reading: "for fixed T, with Var(x) bounded away from 0 and \\bar x_T - \\bar x_n bounded"
        evidence: "the sentence after (9) assumes Var(x) approaches a nonzero constant"
  - label: "Equation (11)"
    kind: result
    source: own
    statement: |
      Equation 8 shows that if T increases while the average ad spend intensity \bar c is kept
      constant (and s and \bar x_T do not change), the only change in the scale of the posterior
      of iROAS(T) is due to the term 1/T inside the square root. Eventually, this scale
      approaches,
      (s/\bar c)(v_\alpha + 2 \bar x v_{\alpha,\beta} + v_\beta \bar x^2)^{1/2},   (11)
      where \bar x is the limit of (1/T)\sum_t^T x_t.
    inherits: ["Equation (8)"]
    depends_on: ["Equation (8)"]
    readings: []
  - label: "Equation (12)"
    kind: result
    source: own
    statement: |
      Increasing the length of the cooldown period decreases the ad spend intensity \bar c,
      since the overall spend change stays the same while the length of the analysis period
      increases. As a result, the width of the credible interval grows across the cooldown
      period. This can be seen by replacing \bar c in Equation (8) with C/T, where C is the
      fixed, total amount of ad spend change:
      (sT/C)(v_\alpha + 2 \bar x_T v_{\alpha,\beta} + v_\beta \bar x_T^2 + 1/T)^{1/2}.   (12)
      Therefore, for large T, the scale of the posterior of iROAS grows proportional to \sqrt T.
    inherits: ["Equation (8)"]
    depends_on: ["Equation (8)", "Equation (9)"]
    readings:
      - choice: "grows proportional to sqrt T"
        reading: "(12)/sqrt T tends to a positive constant as T grows, with n and the limit of \\bar x_T fixed"
        evidence: "for large T"
  - label: "Section 9.6, control group volume"
    kind: result
    source: own
    statement: |
      Change in control group volume. Suppose that x_t is multiplied by a factor of \kappa_x, a
      fixed positive quantity, due to omitting or adding geos to the control group. From
      Equation (9) we see that v_\alpha stays unchanged, v_\beta is scaled by 1/\kappa_x^2, and
      v_{\alpha,\beta} is scaled by 1/\kappa_x. However, \bar x_T is scaled by a factor of
      \kappa_x, hence none of the terms inside the square root of Equation 8 changes. Residuals
      do not change, therefore neither does residual standard deviation, s. So, the scale of the
      uncertainty of the iROAS estimate (8) does not change in this situation.
    inherits: ["Equation (8)", "Equation (9)"]
    depends_on: ["Equation (8)", "Equation (9)"]
    readings:
      - choice: "x_t is multiplied"
        reading: "every x_t, pretest and test period, by the same kappa_x > 0"
        evidence: "a change in the control group's volume"
  - label: "Section 9.6, treatment group volume"
    kind: result
    source: own
    statement: |
      Change in treatment group volume. Multiplying y_t by a factor of, say \kappa_y, will
      change the residual standard deviation s by a factor of \kappa_y. The terms under the
      square root in Equation (8) stay unchanged as they are all functions of x_t only. Hence
      the scale of the uncertainty of the iROAS estimate is changed by a factor of \kappa_y.
      [Section 4.2, p. 11] For example, reducing the treatment group volume by 50% by reducing
      the number of geos in the treatment group (and keeping the ad spend intensity fixed), we
      can expect that the uncertainty in the estimate is halved.
    inherits: ["Equation (8)"]
    depends_on: ["Equation (8)"]
    readings:
      - choice: "kappa_y"
        reading: "kappa_y > 0, the cost fixed"
        evidence: "a volume factor; Section 4.2 keeps the ad spend intensity fixed"
  - label: "Section 9.7, TBR-OR"
    kind: result
    source: "cited: fuller1987 Equation 1.3.7"
    statement: |
      The error-in-variables model, which we call TBR-OR, attempts to find the best fit to
      y_t = \alpha + \beta x_t, but the covariate x_t is modeled as x_t = x'_t + \eta_t ... if
      there is little or no seasonality in the data, TBR-OR will produce extremely unstable
      estimates, resulting in unreliable predictions. This can be seen in the estimator of
      \beta (Fuller, 1987, Equation 1.3.7), which has the point estimate of the correlation
      between y and x in the denominator.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 4.1, step 1"
    kind: definition
    source: own
    statement: |
      This is accomplished by sorting the geos by their response metric volume across a set of
      pretest period data. For each adjacent and non-overlapping pair of geos, one is randomly
      assigned to test, and the other to control.
    inherits: []
    depends_on: []
    readings:
      - choice: "randomly"
        reading: "uniformly and independently across pairs"
        evidence: "the design is a randomized experiment"
  - label: "Section 4.1, step 3"
    kind: result
    source: own
    statement: |
      Let t = 1, ..., T index each available date in the historical time series. We extract a
      data set D_i, indexed similarly by i = 1, ..., T, starting from a date t = i onward
      consisting of N_exp days. When the end date of the pseudo-geo experiment extends beyond
      date T, complement the time series by adding dates starting from t = 1, thus "recycling"
      data points as necessary. For example, assuming daily data, a data set D_{T-1} contains
      data from days {T - 1, T, 1, 2, 3, ..., N_exp - 2}. Each of the data sets i is assigned a
      new, consecutive range of dates. Thus we obtain T unique data sets in total.
    inherits: []
    depends_on: []
    readings:
      - choice: "unique"
        reading: "distinct as ordered sequences of days"
        evidence: "each data set is a consecutive range of dates with its own start"
  - label: "Section 4.2, ad spend intensity"
    kind: result
    source: own
    statement: |
      Increasing the intensity of ad spend change ... by a factor of f, while keeping other
      design parameters constant, reduces the CI half-width by a factor of 1/f. Thus doubling
      the spend will halve the uncertainty. This is straightforward to see from the definition
      of iROAS: consider its cumulative posterior distribution,
      Pr(\Delta_{resp}/\Delta_{cost} < u | y) = \alpha for some fixed quantile u and probability
      \alpha (y represents all fixed and observed quantities). Then multiplying the cost by a
      factor of f yields a scaled quantile u/f, since
      Pr(\Delta_{resp}/(f\Delta_{cost}) < u/f | y) = \alpha.
    inherits: []
    depends_on: []
    readings:
      - choice: "reduces by a factor of 1/f"
        reading: "the half-width is multiplied by 1/f, for f > 0"
        evidence: "doubling the spend will halve the uncertainty"
  - label: "Section 4.3"
    kind: result
    source: own
    statement: |
      The geos were assigned to groups and the power analysis was run to obtain the estimate for
      the required spend, which was $22,000. ... Since this figure was over the budget of
      $20,000 ... The expected CI half-width was calculated directly without further
      simulations by rescaling, yielding 0.5 · $22,000/$20,000 = 0.55.
      In the end, the four-week experiment was executed with the total spend of $18,273 that
      yielded a precision of 0.62, slightly over the target of 0.55.
      ... The predicted cost for a unit CI half-width was $20,000 · 0.55 = $11,000; however the
      actual cost for a unit CI half-width was $18,273 · 0.62 = 11,329, Hence the difference of
      the predicted cost and that of the actual precision was only 3%.
    inherits: ["Section 4.2, ad spend intensity"]
    depends_on: ["Section 4.2, ad spend intensity"]
    readings:
      - choice: "0.5"
        reading: "the target CI half-width at the $22,000 spend"
        evidence: "rescaling by the spend ratio, Section 4.2"
  - label: "Section 5.1, correlation"
    kind: result
    source: own
    statement: |
      The time series for simulated sales has two components: one that contains the seasonal
      pattern, W_t, that is common to all geos, and one that contains the noise, Z_it, for geo i
      at time t. These variables have a mean of one and standard deviations of c_w and c_z,
      respectively. They are combined to form the actual time series:
      y_it = m_i (0.5 · W_t + 0.5 · Z_it),
      such that at any time point t, the expected value of y_it is m_i.
      The correlation between geos i and j is \rho = Cor(y_it, y_jt) = c_w^2/(c_w^2 + c_z^2).
    inherits: []
    depends_on: []
    readings:
      - choice: "the joint law of W_t, Z_it, Z_jt"
        reading: "pairwise uncorrelated"
        evidence: "a common seasonal pattern and geo-specific noise; the formula requires it"
  - label: "Section 5.1, coefficient of variation"
    kind: result
    source: own
    statement: |
      We define the total coefficient of variation, c to be c^2 = c_w^2 + c_z^2. Thus, we have
      c_w^2 = \rho c^2 and c_z^2 = (1 - \rho) c^2. We generate sets of simulated data using one
      of three different values for \rho \in [0, 1) and one of three different values for
      c \in [0.15, 0.5].
      [p. 13, before] It is also not uncommon to observe very high ratios of standard deviation
      to mean. These ratios may be as high as 50%, indicating high volatility in the response
      metric.
    inherits: ["Section 5.1, correlation"]
    depends_on: ["Section 5.1, correlation"]
    readings:
      - choice: "total coefficient of variation"
        reading: "the coefficient of variation (standard deviation over mean) of the simulated y_it"
        evidence: "the preceding paragraph motivates the noise levels by the ratio of standard deviation to mean of the response metric"
  - label: "Section 5.2"
    kind: result
    source: own
    statement: |
      These plots show that TBR achieves nominal coverage regardless of the level of noise,
      correlation, or of the number of time points in the pretest period ... posterior intervals
      obtained from the binomial-Beta conjugate model Beta(1/3 + y, 1/3 + n - y) ... For another
      point of view, we calculated the proportion of (squared) bias of the mean squared error
      (MSE), that is, (E[\hat\theta - \theta_{True}])^2 / E[(\hat\theta - \theta_{True})^2]. Over
      all scenarios, this proportion was 0.04% with standard deviation 0.06%.
    inherits: ["Section 5.1, correlation"]
    depends_on: ["Section 5.1, correlation"]
    readings: []
symbols:
  - name: "T"
    meaning: "a time point of the test period (Section 9.1), or the last day of the cooldown period (Section 3.4); in Section 4.1 the length of the historical series"
  - name: "n"
    meaning: "the number of time points in the pretest period"
  - name: "v_alpha, v_beta, v_{alpha,beta}"
    meaning: "the entries of V = (X'X)^{-1}"
  - name: "s"
    meaning: "the classical estimate of the residual standard deviation, sqrt(RSS/(n - 2))"
  - name: "\\bar c"
    meaning: "the average cost increment Delta_cost(T)/T"
  - name: "c"
    meaning: "in Section 5.1, (c_w^2 + c_z^2)^{1/2}; not the cost"
```

## Findings

### 1. Section 9.5: the scale in (12) grows like `T`, not `√T` (moderate)

Verified in Lean (`eq12_div_T_tendsto`, `eq12_not_sqrt_rate`) and in the mirror. By the
prediction-variance identity (`quadForm_inv_gram_simpleDesign`, from Equation (9)),

`Q_T := v_α + 2 x̄_T v_{αβ} + v_β x̄_T² = (1/n) (1 + (x̄_T - x̄_n)² / Var(x)) ≥ 1/n`,

so (12) is `(sT/C) (Q_T + 1/T)^{1/2} = (s √T / C) (1 + T Q_T)^{1/2}`. If `x̄_T → x̄`, then
`Q_T → Q ≥ 1/n > 0`, `(12)/T → (s/C) √Q`, and `(12)/√T → ∞`. The paper's `√T` is the growth
of the term with `1/T` alone, which dominates only while `T Q_T ≪ 1`, about `T ≪ n`. With the
paper's own example (8 pretest weeks and a 4 + 1 week analysis period, Section 4.3)
`T Q_T ≥ 5/8`. Graded moderate: a rate is wrong; the qualitative conclusion (wider intervals
over a longer cooldown) survives, and is stronger.

### 2. Section 5.1: `c` is twice the coefficient of variation of the simulated series (minor)

Verified in Lean (`mean_y_eq`, `variance_y_eq`, `cv_y_eq_half`) and in the mirror. With
`E W_t = E Z_it = 1`, `Var W_t = c_w²`, `Var Z_it = c_z²` and `Cov(W_t, Z_it) = 0`,
`E y_it = m_i` and `Var y_it = m_i² (c_w² + c_z²)/4`, so `sd(y_it)/E(y_it) = c/2` for `m_i > 0`.
The 0.5 weights halve the noise that `c` describes. The scenarios labelled `cv` 0.15, 0.25, and
0.5 therefore have coefficients of variation 0.075, 0.125, and 0.25. The paper motivates its
noise levels by "ratios of standard deviation to mean ... as high as 50%", which none of its
scenarios reaches. The correlation `ρ` is unaffected (the 0.5 weights cancel), and so are
`c_w² = ρ c²` and `c_z² = (1 - ρ) c²`. Graded minor: a mislabelled simulation parameter, which
changes how a reader would read the noise axis of Figures 6 to 8, not the method.

### 3. Section 5.1: the correlation formula needs uncorrelated components (remark)

Verified in Lean (`cov_y_eq`, `cor_y_eq`). `Cov(y_it, y_jt) = m_i m_j c_w²/4` and the
correlation is `c_w²/(c_w² + c_z²)` when `W_t`, `Z_it`, `Z_jt` are pairwise uncorrelated, which
the paper does not state.

### 4. Sections 9.3 and 4.2: the half-width does not decrease at rate `1/√n` (remark)

Verified in Lean (`eq10_identity`, `eq10_excess_le`). By the identity of finding 1, (8) equals
`(s/(c̄ √T)) (1 + (T/n)(1 + (x̄_T - x̄_n)²/Var(x)))^{1/2}`, which is Equation (10) with the
`O(1/n)` term explicit. Since `√(a + b) - √a ≤ b/(2√a)`, at fixed `s` the excess of (8) over its
floor `s/(c̄ √T)` is at most `(s/c̄) √T (1 + (x̄_T - x̄_n)²/Var(x)) / (2n)`: a `1/n` rate. The
`1/√n` rate is that of the posterior standard deviations of `α` and `β`, and of the sampling
error of `s` around `σ_0`, which moves the width up or down. Equation (10) itself is right.

### 5. Equation (2): sign of `ε_t^*` (nit)

Verified in Lean (`eq2_sum_sub`, `eq2_printed_counterexample`). The last expression of (2)
should read `y_t - (α + β x_t) - ε_t^*`. Equations (3) to (6) use only the mean and variance of
`ε_t^*`, so they are unaffected.

### 6. Section 4.1, step 3: uniqueness of the circular data sets (remark)

Verified in Lean (`window_injective`, `window_T_sub_one`, `window_image_eq_univ`). With days
indexed `0, ..., T - 1`, data set `i` is the sequence `k ↦ (i + k) mod T`, `k < N_exp`. These
`T` sequences are distinct when `N_exp ≥ 1`, and `D_{T-1}` is
`{T - 1, T, 1, ..., N_exp - 2}` in the paper's 1-based days, as printed (for `N_exp ≤ T + 2`).
As sets of days the windows all equal the whole series once `N_exp ≥ T`, so "unique" holds for
the ordered data sets, not for their day sets. In practice `N_exp < T`, and the point is moot.

### 7. Section 4.3: rounding (nit)

`18,273 · 0.62 = 11,329.26` (printed `11,329`); `11,329.26/11,000 = 1.0299`, the "3%". The
rescaled half-width `0.5 · 22,000/20,000 = 0.55` and `20,000 · 0.55 = 11,000` are exact.
Verified in Lean (`section43_*`).

### Checked and correct

- Equations (3) and (4), with `E ε_t^* = 0` (`eq34`), in Lean as integrals.
- Equation (5) under the reading of the outline (`eq5`), via the covariance of a linear map of a
  random vector.
- Equation (6) as the square root of (5) with `σ` replaced by `s` (`eq6`).
- Equations (7) and (8) (`eq7`, `eq8`).
- Equation (9) (`inv_gram_simpleDesign`), with `n Var(x) ≠ 0`.
- Equation (11) (`eq11_tendsto`), for any `x̄_T → x̄`. At fixed `s`, `c̄`, and `x̄_T`, the scale
  is also decreasing in `T` (`eq8_antitone_T`), as Section 9.4 implies.
- Section 9.6: the entries of `V` under `x ↦ κ x`, the invariance of (8), the invariance of the
  least-squares fitted values and residuals under `x ↦ κ x`, and their scaling under
  `y ↦ κ y`, so that `s` scales by `κ_y` for `κ_y > 0` (`section96_*`).
- Section 4.2: the event `Δ_resp/(f Δ_cost) < u/f` equals `Δ_resp/Δ_cost < u` for `f > 0`,
  so quantiles and the half-width scale by `1/f` (`section42_*`).
- Section 9.1: a t distribution with `n - 2` degrees of freedom has a finite second moment
  exactly when `n > 4` (`sq_integrable_studentT_iff`, from TauCeti), so "standard deviation is
  undefined for `n ≤ 4`" is right.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Eq. (4) | `α`, `β`, `ε_t^*` integrable, `E ε_t^* = 0` | the expectation | implied by the posterior |
| Eq. (5) | `α`, `β`, `ε_t^*` square-integrable; `ε_t^*` pairwise uncorrelated with variance `σ²`, uncorrelated with `α`, `β`; `Cov(α, β)` entries `σ² V` | the variance | the reading of the posterior (implied) |
| Eq. (6), (8) | `T > 0`, `σ ≥ 0` (`s ≥ 0`), `c̄ > 0` | the square root and the division | implied |
| Eq. (9) | `n ≠ 0`, `Var(x) ≠ 0` | `(X'X)⁻¹` | stated after (9) ("approaches a nonzero constant") |
| Eq. (11) | `x̄_T → x̄` | the limit | stated ("the limit of ...") |
| Eq. (12) | `x̄_T → x̄`, `s, C > 0`, `Var(x) ≠ 0` | the growth rate | implied |
| Section 9.6 | `κ_x ≠ 0`, `κ_y > 0` | rescaling | stated ("a fixed positive quantity") |
| Section 4.2 | `f > 0` | the event equality | implied ("a factor of f") |
| Section 5.1 | `W_t`, `Z_it`, `Z_jt` square-integrable and pairwise uncorrelated | the covariance | not stated; reading |
| Section 5.1 | `m_i > 0`, `c_w² + c_z² > 0` | the correlation and the CV | implied |

## What is formalized

| Label | Lean | Verdict | Severity |
|---|---|---|---|
| Equation (1) | `simpleDesign`, `simpleDesign_mulVec` | asStated | none |
| Section 9.1, posterior | `sq_integrable_studentT_iff` | partialProof | none |
| Equation (2) | `eq2_sum_sub`, `eq2_printed_counterexample` | corrected | nit |
| Equations (3) and (4) | `eq34` | asStated | none |
| Equation (5) | `eq5` | asStated | none |
| Equation (6) | `eq6` | asStated | none |
| Equation (7) | `eq7` | asStated | none |
| Equation (8) | `eq8` | asStated | none |
| Equation (9) | `inv_gram_simpleDesign` | asStated | none |
| Equation (10) | `eq10_identity`, `eq10_excess_le` | asStated | remark |
| Equation (11) | `eq11_tendsto`, `eq8_antitone_T` | asStated | none |
| Equation (12) | `eq12_eq_scaleIROAS`, `eq12_identity`, `eq12_div_T_tendsto`, `eq12_not_sqrt_rate`, `eq12_no_sqrt_limit`, `tbrQuad_pretestV_pos` | corrected | moderate |
| Section 9.6, control group volume | `section96_v_alpha`, `section96_v_alpha_beta`, `section96_v_beta`, `section96_quad`, `section96_resid`, `section96_control` | asStated | none |
| Section 9.6, treatment group volume | `section96_residSD_smul`, `section96_treatment` | asStated | none |
| Section 4.1, step 1 | `card_pair_choices_mem` | asStated | none |
| Section 4.1, step 3 | `window_injective`, `window_T_sub_one`, `window_image_eq_univ` | asStated | remark |
| Section 4.2, ad spend intensity | `section42_event`, `section42_measure`, `section42_halfWidth` | asStated | none |
| Section 4.3 | `section43_rescaled`, `section43_predicted`, `section43_actual`, `section43_three_percent` | asStated | nit |
| Section 5.1, correlation | `cov_y_eq`, `cor_y_eq` | conditional | remark |
| Section 5.1, coefficient of variation | `cv_y_eq_half`, `mean_y_eq`, `variance_y_eq`, `rho_mul_csq` | corrected | minor |

Two modelling choices: the posterior law of `(α, β, ε^*)` in Equations (4) and (5) is any
probability measure with the stated first and second moments (the normal posterior is one), and
the scale `s` in Section 9.6 is `residSD`, the square root of the residual sum of squares over
`n - 2`, computed from the least-squares fit `olsFitted`.

## What is not formalized, and why

- **Section 9.1, posterior** (partly): the normal and t posteriors under the flat prior on
  `(α, β, log σ)` (Gelman et al. 2013). PaperLib has the conjugate normal-inverse-gamma
  regression (partial, see "Upstream search"), not the flat-prior limit, and it is not built
  here. The statement that `V X'y` and `σ² V` are the OLS estimate and its covariance is
  `cov_wlsEstimate` with unit weights (shared code from Vaver and Koehler 2011). Only the moment
  claim is tagged.
- **Section 9.7, TBR-OR**: a qualitative remark about Deming regression (Fuller 1987, Equation
  1.3.7); its slope has the sample covariance of `x` and `y` in the denominator, as the paper
  says (checked by hand against the textbook formula), but no claim is precise enough to
  formalize.
- **Section 5.2**: empirical coverage and bias from simulation.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-15-kerman-wang-vaver-2017.txt` (terms
`simple (linear )?regression`, `posterior predictive`, `student.?t`, `Deming`,
`orthogonal regression`, `errors.in.variables`, `Gelman`, `Fuller`, `noninformative`,
`prediction (variance|interval)`, `inv_fin_two`, `coefficient of variation`, `equicorrelat`,
`cyclic shift`, `time.?based regression`) and `2026-12-15-kerman-wang-vaver-2017-fit.txt`
(`hat matrix`, `reparametri[sz]`, `affine.?predictor`, `olsResidual`, `fitted values`,
`quantile`, `circular`, `Gram matrix`).

- **Moments of the t law** (Section 9.1): present, used.
  `TauCeti.Probability.integrable_sq_studentTMeasure_iff` (TauCeti,
  `Probability/Distributions/StudentT/Moments.lean`).
- **Flat-prior normal and t posteriors for regression** (Section 9.1): partial.
  `PaperLib.Statistics.Bayesian.ConjugateLinearRegression` gives the conjugate
  normal-inverse-gamma posterior, not the improper flat prior on `(α, β, log σ)`, and is not
  built here; TauCeti's `MultivariateT/Marginal.lean` has linear marginals of multivariate t laws,
  which would give the t law of `Δ(T)`. Not formalized.
- **Closed form of `(X'X)⁻¹` for a simple regression** (Equation (9)): absent as a matrix
  identity (`inv_fin_two`, `simple (linear )?regression`, `Gram matrix`). New,
  `inv_gram_simpleDesign`, from `Matrix.inv_eq_left_inv`.
- **Prediction-variance identity** (Equations (10) and (12)): partial.
  `ProbabilityTheory.olsPredSE` (PaperLib, `Statistics/LinearModel/SimpleOLS.lean`) defines the
  prediction standard error by the formula `1/n + (t - x̄)²/(n Var(x))`, without relating it to
  `(X'X)⁻¹`. New, `quadForm_inv_gram_simpleDesign`.
- **OLS residuals under rescaling of the predictor** (Section 9.6): present, not imported.
  `ProbabilityTheory.olsResidual_affine_predictor` (PaperLib, `SimpleOLS.lean`). The module does
  not build in this project: its import `PaperLib.Statistics.Nonparametric.HigherMoments` fails
  the `numericProjections` linter of our Mathlib (tried 2026-12-15). `olsFitted_mul_of_isUnit`
  proves the matrix form (any invertible reparameterization of the design) in a few lines instead;
  replace it by the PaperLib theorem once that module builds.
- **Covariance of a linear map of a random vector** (Equations (5) and Section 5.1): present in
  this repo, `cov_mulVec_eq` (`Statistics/Regression/WeightedLeastSquares.lean`), used.
- **Deming regression, errors in variables** (Section 9.7): absent (`Deming`,
  `orthogonal regression`, `errors.in.variables`); PaperLib's total least squares
  (`NumericalAnalysis/LinearAlgebra/TotalLeastSquares`) is the numerical problem, not Fuller's
  estimator.
- **Coefficient of variation** (Section 5.1): PaperLib's
  `Probability/Moments/SobolSensitivity/BhatiaDavis.lean` defines it; not needed for a ratio of
  two computed moments.
- **Circular windows, quantile scaling** (Section 4): absent as such (`cyclic shift`,
  `circular`, `quantile` find unrelated or general results); the Lean proofs are a few lines.

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.KermanWangVaver.Paper`: builds, no
  `sorry`, no warnings.
- `scripts/axcheck.sh KermanWangVaver`: 46 of 46 aliases use only `propext`,
  `Classical.choice`, and `Quot.sound`.
- `scripts/check-outline-coverage.py --require`: every outline label is tagged.
- `tests/test_exact_kerman_wang_vaver_2017.py` (12 tests, exact `Fraction` arithmetic where no
  square root is needed): Equation (9) and the prediction-variance identity on random series;
  Equations (3) to (5) by enumeration of a discrete posterior; the rearrangement to (6); the
  sign in (2); the `1/n` bound of Equation (10); the linear growth of (12) and `T Q_T = 5/8` in
  the paper's example; Section 9.6 on random series; the moments, correlation, and coefficient of
  variation of Section 5.1 under independent two-point laws; the circular windows; the quantile
  scaling of Section 4.2; and the Section 4.3 arithmetic.
- Review (step 9): not yet done.

## Upstream results used

- Mathlib: `Matrix.inv_eq_left_inv`, `Matrix.mul_inv_rev`, `Matrix.mul_nonsing_inv`,
  `Matrix.nonsing_inv_mul`, `ProbabilityTheory.covariance_self`,
  `ProbabilityTheory.variance_const_sub`, `MeasureTheory.integral_finsetSum`,
  `tendsto_one_div_atTop_nhds_zero_nat`, `Real.tendsto_sqrt_atTop`,
  `not_tendsto_nhds_of_tendsto_atTop`.
- TauCeti: `TauCeti.Probability.integrable_sq_studentTMeasure_iff`.
- This repo: `cov_mulVec_eq` (`Statistics/Regression/WeightedLeastSquares.lean`) and
  `card_rankGroup_choices_mem` (`Statistics/GeoExperiments/Basic.lean`), both from Vaver and
  Koehler (2011).
