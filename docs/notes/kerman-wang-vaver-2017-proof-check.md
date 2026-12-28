# Proof check: Kerman, Wang, and Vaver, "Estimating Ad Effectiveness using Geo Experiments in a Time-Based Regression Framework" (Google technical report, 2017)

Lean: `ExperimentLib/Papers/KermanWangVaver/` (namespace `ExperimentLib.KermanWangVaver`):
`Basic.lean` (the cumulative effect of Equation (2) and the Appendix formulas (3) to (8)),
`Asymptotics.lean` (Equations (10) to (12)), `Design.lean` (Section 4: the paired assignment,
the circular pseudo data sets, the ad spend scaling, the worked example, and Section 9.6),
`Deming.lean` (the slope of Section 9.7), `Simulation.lean` (Section 5.1), `Posterior.lean` (the moment claim of Section 9.1),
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
(11) (all proved in Lean). The scaling results of Sections 4.2 and 9.6 are right, and so is the
arithmetic of the worked example in Section 4.3. What is off:

1. **Section 9.5, growth rate** (moderate, verified in Lean). After Equation (12) the paper says
   that "for large T, the scale of the posterior of iROAS grows proportional to √T". It grows
   proportional to `T`. Write `Q_T = v_α + 2 x̄_T v_{αβ} + v_β x̄_T²`; by Equation (9),
   `Q_T = (1/n)(1 + (x̄_T - x̄_n)²/Var(x)) ≥ 1/n > 0`, so (12) equals
   `(s √T / C) (1 + T Q_T)^{1/2}`, and `(12)/T → (s/C) √Q > 0` whenever `x̄_T → x̄`
   (`eq12_div_T_tendsto`). The ratio `(12)/√T` tends to infinity (`eq12_not_sqrt_rate`).
   The `√T` rate holds only while `T Q_T` is small, roughly while `T` is small next to the
   pretest length `n`; for the paper's own example (8 pretest weeks, 5 weeks of test and
   cooldown) `T Q_T ≥ 5/8` is not small. The section's qualitative conclusion, that the interval
   widens over the cooldown period, holds for large `T`, or when `x̄_T` stays fixed, but not in
   general while `x̄_T` moves (Finding 1).
2. **Section 9.7, TBR-OR** (moderate, verified in Lean; the slope formula was
   checked by deriving it as the errors-in-variables maximum likelihood estimator, and Fuller 1987
   was not consulted). The paper says that orthogonal regression is
   extremely unstable without seasonality because its slope "has the point estimate of the
   correlation between y and x in the denominator". The paper estimates the variance ratio by
   `Var(y)/Var(x)`, and with that choice the correlation cancels: the slope is
   `±(Var(y)/Var(x))^{1/2}`, with the sign of the sample covariance (`demingSlope_varRatio`). A
   correlation near 0 does not make the slope large; it makes its sign unreliable. The advice not
   to use TBR-OR at low correlation still stands, for that reason.
3. **Section 9.6, treatment group volume** (minor, verified in Lean). The paragraph ends:
   "Although increasing the size of the treatment group helps to lower uncertainty, it also
   (proportionally) increases the cost of the experiment." The paragraph has just shown the
   opposite: multiplying `y_t` by `κ_y > 1` multiplies the scale (8) by `κ_y` at fixed cost
   (`section96_treatment_lt`). If the cost grows in proportion, the scale does not change
   (`section96_treatment_cost`). It also contradicts Section 4.2, where halving the treatment
   volume halves the uncertainty.
4. **Section 5.1, coefficient of variation** (minor, verified in Lean). The simulation draws
   `y_it = m_i (0.5 W_t + 0.5 Z_it)` with `W_t`, `Z_it` of mean 1 and standard deviations `c_w`,
   `c_z`, and calls `c = (c_w² + c_z²)^{1/2}` "the total coefficient of variation". The
   coefficient of variation of `y_it` is `c/2` (`cv_y_eq_half`): the mean is `m_i`, the standard
   deviation is `m_i c / 2`. The facets labelled "cv: 0.15, 0.25, 0.5" in Figures 6 to 8 are
   series with coefficients of variation 0.075, 0.125, and 0.25, so the noisiest scenario is half
   as volatile as the 50% the section sets out to represent (p. 13: "These ratios may be as high
   as 50%").
5. **Sections 9.3 and 4.2, rate in n and the limit of the width** (nit, verified in Lean). The
   paper says that the width of the interval "decreases at a rate of `1/√n` but approaches
   `σ_0/(c̄√T)`". That limit is the limit of the scale; the width is the scale times twice a t
   quantile, so it tends to `2 z σ_0/(c̄√T)`, with `z` the normal quantile. As to the rate, at
   fixed `T` and `s` the scale (8) lies above its floor by at most
   `(s/c̄) √T (1 + (x̄_T - x̄_n)²/Var(x)) / (2n)` (`eq10_excess_le`), a `1/n` rate. The `1/√n` rate
   describes the posterior standard deviations of `α` and `β`, and the sampling error of `s`
   around `σ_0`. The verdict `asStated` for Equation (10) reads "decreases at a rate of `1/√n`"
   as an upper bound, and "width" as the scale.
6. **Equation (2)** (nit, verified). `Σ_t (y_t - y_t^*)` is printed as
   `Σ_t (y_t - (α + β x_t) + ε_t^*)`; with `y_t^* = α + β x_t + ε_t^*` (p. 6) the sign of
   `ε_t^*` is minus. The `ε_t^*` are symmetric with mean zero, so (3) to (6) are unaffected.
7. **Section 5.1, correlation** (remark, verified in Lean). `Cor(y_it, y_jt) = c_w²/(c_w² + c_z²)`
   holds when `Z_it`, `Z_jt`, and `W_t` are uncorrelated (`cor_y_eq`); the paper does not state
   this, though it is the natural reading of a common seasonal term plus geo noise.
8. **Section 4.2, ad spend intensity** (remark, verified in Lean). The printed argument keeps
   `Δ_resp` the same when the spend is multiplied by `f`. A new experiment with more spend also
   shifts `Δ_resp`, so its quantile is not `u/f`. The claim about the half-width survives: for a
   known cost it follows from (8), which is divided by `f` whatever the location
   (`section42_scale`).
9. **Section 4.1, step 3** (remark, verified in Lean). The `T` circular windows are distinct as
   ordered data sets (they start on different days), as the paper says. As sets of days they
   all coincide once `N_exp ≥ T`: every window then holds every day.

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
      Although increasing the size of the treatment group helps to lower uncertainty, it also
      (proportionally) increases the cost of the experiment.
      [Section 4.2, p. 11] For example, reducing the treatment group volume by 50% by reducing
      the number of geos in the treatment group (and keeping the ad spend intensity fixed), we
      can expect that the uncertainty in the estimate is halved.
    inherits: ["Equation (8)"]
    depends_on: ["Equation (8)"]
    readings:
      - choice: "kappa_y"
        reading: "kappa_y > 0, the cost fixed"
        evidence: "a volume factor; Section 4.2 keeps the ad spend intensity fixed"
      - choice: "helps to lower uncertainty"
        reading: "kappa_y > 1 lowers the scale (8), with the cost fixed; and with the cost multiplied by kappa_y the scale is compared again"
        evidence: "the sentence closes the paragraph on multiplying y_t by kappa_y; Section 4.2 (p. 12) also says that few geos give a worse fit, but Section 9.6 does not model that"
  - label: "Section 9.7, TBR-OR"
    kind: result
    source: "cited: fuller1987 Equation 1.3.7"
    statement: |
      The error-in-variables model, which we call TBR-OR, attempts to find the best fit to
      y_t = \alpha + \beta x_t, but the covariate x_t is modeled as x_t = x'_t + \eta_t, where
      \eta_t are independent error terms with an unknown variance \sigma_x^2.
      For the purposes of model fitting, the ratio of the variance of y_t (say, \sigma_y^2) and
      that of x_t (\sigma_x^2) is assumed to be known. ... We estimate this ratio using the
      empirical point estimate of the ratio Var(y)/Var(x), where y_t and x_t are in the pretest
      period.
      ... if there is little or no seasonality in the data, TBR-OR will produce extremely
      unstable estimates, resulting in unreliable predictions. This can be seen in the estimator
      of \beta (Fuller, 1987, Equation 1.3.7), which has the point estimate of the correlation
      between y and x in the denominator. It follows that TBR-OR should not be used at all when
      the correlation between y and x is near zero.
    inherits: []
    depends_on: []
    readings:
      - choice: "the estimator of beta"
        reading: "(s_yy - d s_xx + ((s_yy - d s_xx)^2 + 4 d s_xy^2)^{1/2})/(2 s_xy), with d the ratio of the error variances of y and x"
        evidence: "the maximum likelihood slope of the errors-in-variables model with known ratio d, derived in review; Fuller (1987) was not consulted"
      - choice: "the ratio d"
        reading: "d = s_yy/s_xx"
        evidence: "'We estimate this ratio using the empirical point estimate of the ratio Var(y)/Var(x)'"
      - choice: "'This can be seen in'"
        reading: "the slope is unstable because its denominator is near zero when the correlation is"
        evidence: "the sentence that follows"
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
`T Q_T ≥ 5/8`. Graded moderate: a rate is wrong.

The qualitative conclusion, "the width of the credible interval grows across the cooldown period",
holds with `x̄_T` fixed, and for large `T` when `x̄_T` converges, where the growth is faster than
the paper says. It does not hold for every `T`. By hand and in the mirror: `(C/s)² (12)²` is
`T² Q_T + T`, and with `n = 8`, `x̄_n = 100`, `Var(x) = 1`, and test-period values 110 and 90 it is
13.625 at `T = 1` and 2.5 at `T = 2`, so the interval narrows. The same qualifier applies to
"Increasing the length of the test period will improve the precision" (Section 4.2), which
Section 9.4 states for `x̄_T` unchanged.

### 2. Section 9.7: the correlation is not what makes the TBR-OR slope unstable (moderate)

Verified in Lean (`demingSlope_varRatio`, `abs_demingSlope_varRatio`) and in the mirror. With the
sample variances `s_xx`, `s_yy`, the sample covariance `s_xy`, and the ratio `d` of the error
variances, the Deming slope is

`[s_yy - d s_xx + ((s_yy - d s_xx)² + 4 d s_xy²)^{1/2}] / (2 s_xy)`.

The paper estimates `d` by `Var(y)/Var(x) = s_yy/s_xx`. Then `s_yy - d s_xx = 0`, the root is
`2 √d |s_xy|`, and the slope is `sign(s_xy) (s_yy/s_xx)^{1/2}`. The covariance in the denominator
cancels, so the size of the slope is the ratio of standard deviations whatever the correlation.
What is unstable is the sign, which flips when `s_xy` crosses 0. The least-squares slope, by
contrast, is the correlation times that ratio and shrinks to 0. So the paper's advice, not to use
TBR-OR when the correlation is near zero, stands, but its reason does not. Graded moderate: the
stated mechanism is wrong; the conclusion survives. The slope formula is the
errors-in-variables maximum likelihood estimator with `d` the ratio of the error variance of `y` to
that of `x` (derived and checked numerically in review); Fuller (1987) was not consulted.

### 3. Section 9.6: a larger treatment group does not lower uncertainty (minor)

Verified in Lean (`section96_treatment_lt`, `section96_treatment_cost`) and in the mirror; the
sentence was read on the image of p. 19. By the paragraph's own result, `y ↦ κ y` multiplies the
scale (8) by `κ`. With the cost fixed, `κ > 1` therefore raises the scale. With the cost multiplied
by `κ` as well, the scale is unchanged. In neither case does it fall. Section 4.2 says the same
thing the right way round (p. 11: halving the treatment volume halves the uncertainty). The
sentence could be true in a model where the residual standard deviation grows more slowly than
the volume, for example with independent noise across geos, or a better fit with more geos
(p. 12), but Section 9.6 does not use one. Graded minor: one sentence, with the correct result
beside it.

### 4. Section 5.1: `c` is twice the coefficient of variation of the simulated series (minor)

Verified in Lean (`mean_y_eq`, `variance_y_eq`, `cv_y_eq_half`) and in the mirror. With
`E W_t = E Z_it = 1`, `Var W_t = c_w²`, `Var Z_it = c_z²` and `Cov(W_t, Z_it) = 0`,
`E y_it = m_i` and `Var y_it = m_i² (c_w² + c_z²)/4`, so `sd(y_it)/E(y_it) = c/2` for `m_i > 0`.
The 0.5 weights halve the noise that `c` describes. The scenarios labelled `cv` 0.15, 0.25, and
0.5 therefore have coefficients of variation 0.075, 0.125, and 0.25. No other reading of the joint
law rescues the label: under any dependence `Var(0.5 W + 0.5 Z) ≤ (c_w + c_z)²/4 ≤ c²/2`, so the
coefficient of variation is at most `c/√2 < c` (by hand). The paper motivates its
noise levels by "ratios of standard deviation to mean ... as high as 50%", which none of its
scenarios reaches. The correlation `ρ` is unaffected (the 0.5 weights cancel), and so are
`c_w² = ρ c²` and `c_z² = (1 - ρ) c²`. Graded minor: a mislabelled simulation parameter, which
changes how a reader would read the noise axis of Figures 6 to 8, not the method.

### 5. Sections 9.3 and 4.2: the rate in `n`, and the limit of the width (nit)

Verified in Lean (`eq10_identity`, `eq10_excess_le`). By the identity of finding 1, (8) equals
`(s/(c̄ √T)) (1 + (T/n)(1 + (x̄_T - x̄_n)²/Var(x)))^{1/2}`, which is Equation (10) with the
`O(1/n)` term explicit. Since `√(a + b) - √a ≤ b/(2√a)`, at fixed `s` the excess of (8) over its
floor `s/(c̄ √T)` is at most `(s/c̄) √T (1 + (x̄_T - x̄_n)²/Var(x)) / (2n)`: a `1/n` rate. The
`1/√n` rate is that of the posterior standard deviations of `α` and `β`, and of the sampling
error of `s` around `σ_0`, which moves the scale up or down.

`σ_0/(c̄ √T)` is the limit of the scale. The paper says it is the limit of the interval's width
(p. 18), which by p. 17 is twice the scale times a t quantile and so tends to
`2 z_{(1+p)/2} σ_0/(c̄ √T)` for a level `p` interval.

Equation (10) itself is right, and its label is `asStated` with these readings: "decreases at a
rate of `1/√n`" is an upper bound (an excess of order `1/n` is also `O(1/√n)`), and "width" means
the scale. Graded nit for the dropped quantile.

### 6. Equation (2): sign of `ε_t^*` (nit)

Verified in Lean (`eq2_sum_sub`, `eq2_printed_counterexample`). The last expression of (2)
should read `y_t - (α + β x_t) - ε_t^*`. Equations (3) to (6) use only the mean and variance of
`ε_t^*`, so they are unaffected.

### 7. Section 5.1: the correlation formula needs uncorrelated components (remark)

Verified in Lean (`cov_y_eq`, `cor_y_eq`). `Cov(y_it, y_jt) = m_i m_j c_w²/4` and the
correlation is `c_w²/(c_w² + c_z²)` when `W_t`, `Z_it`, `Z_jt` are pairwise uncorrelated, which
the paper does not state.

### 8. Section 4.2: the printed argument holds `Δ_resp` fixed (remark)

The step `Pr(Δ_resp/(f Δ_cost) < u/f | y) = α` is right for the same `Δ_resp`
(`section42_measure`). But an experiment with `f` times the spend has a different response, so its
`α`-quantile is not `u/f`. The half-width claim does not need this: a shift of location does not
change a width, and by (8) the scale with cost intensity `f c̄` is the scale with `c̄` divided by
`f`, at the same `s` and `x̄_T` (`section42_scale`, verified in Lean).

### 9. Section 4.1, step 3: uniqueness of the circular data sets (remark)

Verified in Lean (`window_injective`, `window_T_sub_one`, `window_image_eq_univ`). With days
indexed `0, ..., T - 1`, data set `i` is the sequence `k ↦ (i + k) mod T`, `k < N_exp`. These
`T` sequences are distinct when `N_exp ≥ 1`, and `D_{T-1}` is
`{T - 1, T, 1, ..., N_exp - 2}` in the paper's 1-based days, as printed (for `T ≥ 2` and
`N_exp ≤ T + 2`). As sets of days the windows all equal the whole series once `N_exp ≥ T`, so
"unique" holds for the ordered data sets, not for their day sets. In practice `N_exp < T`, and the
point is moot.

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
- Section 4.2: the event `Δ_resp/(f Δ_cost) < u/f` equals `Δ_resp/Δ_cost < u` for `f > 0`
  (`section42_event`), and the scale (8) is divided by `f` (`section42_scale`).
- Section 4.3 (`section43_*`): `0.5 · 22,000/20,000 = 0.55` and `20,000 · 0.55 = 11,000` are
  exact, `18,273 · 0.62 = 11,329.26` is printed rounded to `11,329`, and
  `11,329.26/11,000 = 1.0299` is the "3%".
- Section 9.1: a t distribution with `n - 2` degrees of freedom has a finite second moment
  exactly when `n > 4` (`sq_integrable_studentT_iff`, from TauCeti), so "standard deviation is
  undefined for `n ≤ 4`" is right.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Eq. (3), (4), (7) | `T ≥ 1` | the averages `x̄_T`, `ȳ_T` | implied (a test period) |
| Eq. (3), (4), (7) | `α`, `β`, `ε_t^*` integrable, `E ε_t^* = 0` | the expectation | implied by the posterior |
| Eq. (5) | `α`, `β`, `ε_t^*` square-integrable; `ε_t^*` pairwise uncorrelated with variance `σ²`, uncorrelated with `α`, `β`; `Cov(α, β)` entries `σ² V` | the variance | the reading of the posterior (implied) |
| Eq. (6), (8) | `T > 0`, `σ ≥ 0` (`s ≥ 0`), `c̄ > 0` | the square root and the division | implied |
| Eq. (9) | `n ≠ 0`, `Var(x) ≠ 0` | `(X'X)⁻¹` | stated after (9) ("approaches a nonzero constant") |
| Eq. (10) | `n ≠ 0`, `Var(x) ≠ 0`, `T > 0` | (9), and the factor `1/√T` | stated or implied |
| Eq. (10), the `1/n` bound (`eq10_excess_le`) | `Var(x) > 0`, `s ≥ 0`, `c̄ > 0` | the direction of the inequality | implied |
| Eq. (11), decrease in `T` (`eq8_antitone_T`) | `s/c̄ ≥ 0`, `T > 0` | the direction of the inequality | implied |
| Eq. (11) | `x̄_T → x̄` | the limit | stated ("the limit of ...") |
| Eq. (12) | `x̄_T → x̄`, `s, C > 0`, `Var(x) ≠ 0` | the growth rate | implied |
| Section 9.6 | `κ_x ≠ 0`, `κ_y ≥ 0` | rescaling | stated ("a fixed positive quantity") |
| Section 9.6, larger treatment group | `κ_y > 1`, the scale positive | a strict increase | the case the sentence is about |
| Section 9.7 | `s_xx > 0`, `s_xy ≠ 0` | the ratio `d` and the slope are defined | implied |
| Section 4.1, step 3 | `N_exp ≥ 1` | distinct data sets | implied (a nonempty experiment) |
| Section 4.1, step 3, `D_{T-1}` | `T ≥ 2`, `N_exp ≤ T + 2` | day `T - 1` exists, and the series is recycled once | implied by the printed list |
| Section 4.2 | `f > 0` | the event equality | implied ("a factor of f") |
| Section 5.1, correlation | `W_t`, `Z_it`, `Z_jt` square-integrable and pairwise uncorrelated, `Z_it` and `Z_jt` with the same variance | the covariance | not stated (uncorrelated); reading |
| Section 5.1, coefficient of variation | `W_t`, `Z_it` square-integrable and uncorrelated (no second geo) | the variance | not stated; reading |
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
| Equation (10) | `eq10_identity`, `eq10_excess_le` | asStated | nit |
| Equation (11) | `eq11_tendsto`, `eq8_antitone_T` | asStated | none |
| Equation (12) | `eq12_eq_scaleIROAS`, `eq12_identity`, `eq12_div_T_tendsto`, `eq12_not_sqrt_rate`, `eq12_no_sqrt_limit`, `tbrQuad_pretestV_pos` | corrected | moderate |
| Section 9.6, control group volume | `section96_v_alpha`, `section96_v_alpha_beta`, `section96_v_beta`, `section96_quad`, `section96_resid`, `section96_control` | asStated | none |
| Section 9.6, treatment group volume | `section96_residSD_smul`, `section96_treatment`, `section96_treatment_lt`, `section96_treatment_cost` | corrected | minor |
| Section 9.7, TBR-OR | `demingSlope_varRatio`, `abs_demingSlope_varRatio` | corrected | moderate |
| Section 4.1, step 1 | `card_pair_choices_mem` | asStated | none |
| Section 4.1, step 3 | `window_injective`, `window_T_sub_one`, `window_image_eq_univ` | asStated | remark |
| Section 4.2, ad spend intensity | `section42_event`, `section42_measure`, `section42_halfWidth`, `section42_scale` | asStated | remark |
| Section 4.3 | `section43_rescaled`, `section43_predicted`, `section43_actual`, `section43_three_percent` | asStated | none |
| Section 5.1, correlation | `cov_y_eq`, `cor_y_eq` | conditional | remark |
| Section 5.1, coefficient of variation | `cv_y_eq_half`, `mean_y_eq`, `variance_y_eq`, `rho_mul_csq` | corrected | minor |

Equation (1) and Section 4.1, step 1 are tagged with scope `definition`, Section 4.3 `numerical`,
and Section 5.2 `noClaim`. Equations (11) and (12) have witnesses that apply the theorems to the
pretest series `0, 1, 2`.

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
- **Clauses inside labels tagged `asStated`.** Three sentences next to the displayed formulas are
  not proved; each looks right by hand.
  - Equations (3) and (4): "Averaging over `σ` does not change the median estimate of `Δ(T)`". The
    conditional law given `σ` is symmetric about a centre that does not depend on `σ`, so the
    mixture is too.
  - Equation (6): the marginal posterior of `Δ(T)` is a t law with `n - 2` degrees of freedom, and
    likewise for iROAS after (8). `eq6` is the algebra for its scale only.
  - Equation (9): "all entries decrease to 0 as n increases". For a fixed pretest series that is
    extended, with `Var(x)` converging to a nonzero constant, the entries tend to 0: `x̄_n` can
    grow at most like `log n` (Cauchy-Schwarz on its increments), and the entries are of order
    `(1 + x̄_n²)/n`. "Decrease" has to mean "tend to", since the decrease need not be monotone.
- **Section 9.7, beyond the slope**: that TBR-OR gives "extremely unstable estimates" and
  "unreliable predictions" without seasonality is qualitative; only the slope formula offered as
  its reason is formalized.
- **Section 5.2**: empirical coverage and bias from simulation (scope `noClaim`).

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-15-kerman-wang-vaver-2017.txt` (terms
`simple (linear )?regression`, `posterior predictive`, `student.?t`, `Deming`,
`orthogonal regression`, `errors.in.variables`, `Gelman`, `Fuller`, `noninformative`,
`prediction (variance|interval)`, `inv_fin_two`, `coefficient of variation`, `equicorrelat`,
`cyclic shift`, `time.?based regression`) and `2026-12-15-kerman-wang-vaver-2017-fit.txt`
(`hat matrix`, `reparametri[sz]`, `affine.?predictor`, `olsResidual`, `fitted values`,
`quantile`, `circular`, `Gram matrix`), and, on PaperLib's v4.37.0 release,
`2026-12-28-kerman-wang-vaver-2017-deming.txt` (`Deming`, `reduced major axis`,
`geometric mean regression`, `orthogonal regression`, `errors.in.variables`, `flat.?prior`,
`total least squares`).

- **Moments of the t law** (Section 9.1): present, used.
  `TauCeti.Probability.integrable_sq_studentTMeasure_iff` (TauCeti,
  `Probability/Distributions/StudentT/Moments.lean`).
- **Flat-prior normal and t posteriors for regression** (Section 9.1): partial.
  `PaperLib.Statistics.Bayesian.ConjugateLinearRegression` gives the conjugate
  normal-inverse-gamma posterior, not the improper flat prior on `(α, β, log σ)`, and is not
  built here; TauCeti's `MultivariateT/Marginal.lean` has linear marginals of multivariate t laws,
  which would give the t law of `Δ(T)`. The nearest flat-prior result is this repo's
  `flat_posterior` (`Papers/DimmeryBakshySekhon/FlatPrior.lean`), for a normal mean and variance
  rather than a regression. Not formalized.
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
- **Deming regression** (Section 9.7): partial, not used. PaperLib's
  `InnerProductSpace.tlsStep` (`NumericalAnalysis/LinearAlgebra/TotalLeastSquares/Rayleigh.lean`)
  is the one-dimensional total least squares slope, the case `d = 1` of the Deming slope for
  centred data, with no ratio of error variances. The cancellation at `d = s_yy/s_xx` is a few
  lines of algebra. `Deming`, `reduced major axis`, `geometric mean regression`, and
  `errors.in.variables` have no hits outside this folder.
- **Coefficient of variation** (Section 5.1): PaperLib's
  `Probability/Moments/SobolSensitivity/BhatiaDavis.lean` defines it; not needed for a ratio of
  two computed moments.
- **Circular windows, quantile scaling** (Section 4): absent as such (`cyclic shift`,
  `circular`, `quantile` find unrelated or general results); the Lean proofs are a few lines.

## Statement grades

Back-translated from the Lean alone (step 9), then compared with the Paper outline. The entries for
`sec_4_2_scale`, `sec_5_1_cv`, `sec_5_1_variance`, `sec_9_6_treatment_larger`,
`sec_9_6_treatment_cost`, `sec_9_7_slope`, and `sec_9_7_slope_abs` were written on 2026-12-28 by the
agent that added or changed those statements, and were checked by an independent reader the same day.

```yaml
- alias: eq_1_design
  label: Equation (1)
  grade: matched
  back_translation: |
    For any index type n and x : n -> R, the design matrix is the n x 2 matrix with row i equal to (1, x_i).
    This is a definition; no hypotheses.
- alias: eq_1_mean
  label: Equation (1)
  grade: matched
  back_translation: |
    For every x : n -> R, b in R^2 and index i, (X b)_i = b_0 + b_1 x_i, with X the design above.
- alias: sec_9_1_sd_defined_iff
  label: Section 9.1, posterior
  grade: weaker
  back_translation: |
    For every natural number n > 2, the function x^2 is integrable under the standard Student t law with n - 2 degrees of freedom if and only if n > 4.
    Only the moment claim: nothing is said about a prior, a posterior, or a location and scale.
- alias: eq_2_corrected
  label: Equation (2)
  grade: repair
  back_translation: |
    Let tau be a finite set, y, x, eps : tau -> R and alpha, beta real. Define Delta = sum_t (y_t - (alpha + beta x_t + eps_t)).
    Then Delta = sum_t (y_t - (alpha + beta x_t) - eps_t). Nothing is random.
- alias: eq_2_printed_counterexample
  label: Equation (2)
  grade: counterexample
  back_translation: |
    With one time point, y = 0, x = 0, alpha = beta = 0 and eps = 1, the sum Delta = sum_t (y_t - (alpha + beta x_t + eps_t)) differs from sum_t (y_t - (alpha + beta x_t) + eps_t) (it is -1 against 1).
- alias: eq_3_4
  label: Equations (3) and (4)
  grade: regularity
  back_translation: |
    Let tau be a finite nonempty set with T elements, y, x fixed, and alpha, beta, eps_t integrable random variables on a probability space with E eps_t = 0.
    With Delta = sum_t (y_t - (alpha + beta x_t + eps_t)): E Delta = sum_t y_t - (T E alpha + (sum_t x_t) E beta), and E Delta = T (ybar - E alpha - xbar E beta), where the bars are averages over tau.
    The law of (alpha, beta) is otherwise arbitrary; it is not identified with the least-squares posterior.
- alias: eq_5
  label: Equation (5)
  grade: regularity
  back_translation: |
    Let alpha, beta, eps_t (t in a finite set of T points) be square-integrable, with Cov(eps_t, eps_t') equal to a number sigma2 if t = t' and 0 otherwise, and Cov(alpha, eps_t) = Cov(beta, eps_t) = 0.
    Then Var(sum_t (y_t - (alpha + beta x_t + eps_t))) = T^2 Var alpha + Var beta (sum x_t)^2 + 2 T Cov(alpha, beta) (sum x_t) + T sigma2.
- alias: eq_6
  label: Equation (6)
  grade: regularity
  back_translation: |
    For any real 2 x 2 matrix V, T > 0, sigma >= 0 and any real a:
    sqrt(T^2 sigma^2 V00 + sigma^2 V11 (T a)^2 + 2 T sigma^2 V01 (T a) + T sigma^2) = T sigma sqrt(V00 + 2 a V01 + V11 a^2 + 1/T).
    An algebraic identity; the t law of the marginal posterior is not part of it.
- alias: eq_7
  label: Equation (7)
  grade: regularity
  back_translation: |
    Under the hypotheses of the statement for (3) and (4), for every real c:
    (E Delta) / (c T) = (1/c) (ybar - E alpha - xbar E beta). (At c = 0 both sides are 0 by the division convention.)
- alias: eq_8
  label: Equation (8)
  grade: regularity
  back_translation: |
    Define scale(V, s, c, T, a) = (s/c) sqrt(V00 + 2 a V01 + V11 a^2 + 1/T).
    For T different from 0: T s sqrt(Q(a) + 1/T) / (c T) = scale(V, s, c, T, a), where Q(a) = V00 + 2 a V01 + V11 a^2.
- alias: eq_9
  label: Equation (9)
  grade: regularity
  back_translation: |
    For x on a finite set of n points with n different from 0 and Var(x) = (1/n) sum x_i^2 - xbar^2 different from 0, and X the design with rows (1, x_i):
    (X'X)^{-1} = (1/n)(1/Var x) [[(1/n) sum x_i^2, -xbar], [-xbar, 1]].
    The limit of the entries as n grows is not stated.
- alias: eq_10_identity
  label: Equation (10)
  grade: regularity
  back_translation: |
    With V = (X'X)^{-1}, n different from 0, Var x different from 0, T > 0, and any s, c, a:
    scale(V, s, c, T, a) = (s / (c sqrt T)) sqrt(1 + (T/n)(1 + (a - xbar)^2 / Var x)).
- alias: eq_10_excess_le
  label: Equation (10)
  grade: side result
  back_translation: |
    With V = (X'X)^{-1}, n different from 0, Var x > 0, s >= 0, c > 0, T > 0:
    scale(V, s, c, T, a) - s/(c sqrt T) <= (s/c) sqrt T (1 + (a - xbar)^2 / Var x) / (2 n).
    An upper bound only.
- alias: eq_11
  label: Equation (11)
  grade: matched
  back_translation: |
    For any 2 x 2 matrix V, reals s, c, and a sequence a_T converging to a limit A: scale(V, s, c, T, a_T) tends to (s/c) sqrt(Q(A)) as the integer T goes to infinity.
- alias: eq_11_antitone
  label: Equation (11)
  grade: side result
  back_translation: |
    For any V, s, c, a with s/c >= 0 and 0 < T1 <= T2: scale(V, s, c, T2, a) <= scale(V, s, c, T1, a).
- alias: eq_12
  label: Equation (12)
  grade: matched
  back_translation: |
    For all reals (no hypotheses), scale(V, s, C/T, T, a) = scale12(V, s, C, T, a), where scale12 = (s T / C) sqrt(Q(a) + 1/T).
- alias: eq_12_identity
  label: Equation (12)
  grade: side result
  back_translation: |
    For T > 0: scale12(V, s, C, T, a) = (s sqrt T / C) sqrt(1 + T Q(a)).
- alias: eq_12_linear
  label: Equation (12)
  grade: repair
  back_translation: |
    For any V, s, C and a sequence a_T converging to A: scale12(V, s, C, T, a_T) / T tends to (s/C) sqrt(Q(A)).
    No sign conditions, so the limit is not asserted to be positive.
- alias: eq_12_not_sqrt
  label: Equation (12)
  grade: counterexample
  back_translation: |
    For any V, s > 0, C > 0 and a sequence a_T converging to A with Q(A) > 0: scale12(V, s, C, T, a_T) / sqrt T tends to plus infinity.
- alias: eq_12_no_sqrt_limit
  label: Equation (12)
  grade: counterexample
  back_translation: |
    Under the same hypotheses (s > 0, C > 0, a_T -> A, Q(A) > 0) there is no real number that scale12(V, s, C, T, a_T) / sqrt T converges to.
- alias: eq_12_quad_pos
  label: Equation (12)
  grade: side result
  back_translation: |
    For V = (X'X)^{-1} with n different from 0 and Var x > 0, Q(a) > 0 for every real a.
- alias: sec_9_6_v_alpha
  label: Section 9.6, control group volume
  grade: matched
  back_translation: |
    For V(x) = (X'X)^{-1} and any k different from 0: V(k x)_00 = V(x)_00. (Singular X'X has inverse 0 by convention.)
- alias: sec_9_6_v_alpha_beta
  label: Section 9.6, control group volume
  grade: matched
  back_translation: |
    For any k different from 0: V(k x)_01 = V(x)_01 / k.
- alias: sec_9_6_v_beta
  label: Section 9.6, control group volume
  grade: matched
  back_translation: |
    For any k different from 0: V(k x)_11 = V(x)_11 / k^2.
- alias: sec_9_6_quad
  label: Section 9.6, control group volume
  grade: matched
  back_translation: |
    For any k different from 0 and real a: Q_{V(k x)}(k a) = Q_{V(x)}(a), where Q_V(a) = V00 + 2 a V01 + V11 a^2.
- alias: sec_9_6_resid
  label: Section 9.6, control group volume
  grade: matched
  back_translation: |
    For any k different from 0 and y: the residual vector y - X (X'X)^{-1} X' y is the same for the designs built from k x and from x.
- alias: sec_9_6_control
  label: Section 9.6, control group volume
  grade: matched
  back_translation: |
    Let s(X, y) = sqrt(sum of squared residuals / (n - 2)) and S(x, y, c, T, a) = scale((X'X)^{-1}, s(X, y), c, T, a).
    For any k different from 0: S(k x, y, c, T, k a) = S(x, y, c, T, a).
- alias: sec_9_6_residSD
  label: Section 9.6, treatment group volume
  grade: matched
  back_translation: |
    For any n x 2 design X, vector y and k >= 0: s(X, k y) = k s(X, y).
- alias: sec_9_6_treatment
  label: Section 9.6, treatment group volume
  grade: matched
  back_translation: |
    For any x, y, c, T, a and k >= 0: S(x, k y, c, T, a) = k S(x, y, c, T, a).
- alias: sec_9_6_treatment_larger
  label: Section 9.6, treatment group volume
  grade: counterexample
  back_translation: |
    For any x, y, c, T, a with S(x, y, c, T, a) > 0 and any k > 1: S(x, y, c, T, a) < S(x, k y, c, T, a). A larger treatment series with the same cost has a strictly larger scale.
- alias: sec_9_6_treatment_cost
  label: Section 9.6, treatment group volume
  grade: repair
  back_translation: |
    For any x, y, c, T, a and k > 0: S(x, k y, k c, T, a) = S(x, y, c, T, a). Multiplying the treatment series and the cost by the same factor leaves the scale unchanged.
- alias: sec_9_7_slope
  label: Section 9.7, TBR-OR
  grade: repair
  back_translation: |
    For reals sxx > 0, syy, and sxy different from 0, let d = syy/sxx and b = (syy - d sxx + sqrt((syy - d sxx)^2 + 4 d sxy^2)) / (2 sxy). Then b = (|sxy|/sxy) sqrt(syy/sxx).
    The inputs are arbitrary reals; nothing says that they are sample moments.
- alias: sec_9_7_slope_abs
  label: Section 9.7, TBR-OR
  grade: counterexample
  back_translation: |
    Under the same hypotheses, |b| = sqrt(syy/sxx), whatever the value of sxy. So a small sxy in the denominator does not make the slope large.
- alias: sec_4_1_pairs
  label: Section 4.1, step 1
  grade: matched
  back_translation: |
    Geos are pairs (k, r) with k in a finite set of K pairs and r in {0, 1}. A choice c picks one r = c(k) in each pair, and the treated set is {(k, c(k))}.
    For every geo (k, r), twice the number of choices that treat it equals 2^K. A counting statement; no probability measure appears.
- alias: sec_4_1_window_injective
  label: Section 4.1, step 3
  grade: regularity
  back_translation: |
    For T >= 1 days indexed from 0 to T-1, and N >= 1, let data set i be the sequence k -> (i + k) mod T for k below N. The map i -> data set i is injective, so the T sequences are distinct.
- alias: sec_4_1_window_example
  label: Section 4.1, step 3
  grade: side result
  back_translation: |
    For T >= 2, any N and any k < N with k < T + 2: day k of data set T - 2 (0-based), plus 1, equals T - 1 if k = 0, T if k = 1, and k - 1 otherwise.
- alias: sec_4_1_window_univ
  label: Section 4.1, step 3
  grade: side result
  back_translation: |
    For T >= 1 and N >= T, every data set i, as a set of days, is the whole set of T days.
- alias: sec_4_2_event
  label: Section 4.2, ad spend intensity
  grade: side result
  back_translation: |
    For functions R, C on a set, any u and f > 0: the set where R/(f C) < u/f equals the set where R/C < u.
- alias: sec_4_2_measure
  label: Section 4.2, ad spend intensity
  grade: regularity
  back_translation: |
    For any measure mu, functions R, C, real u and f > 0: mu{R/(f C) < u/f} = mu{R/C < u}.
- alias: sec_4_2_halfWidth
  label: Section 4.2, ad spend intensity
  grade: side result
  back_translation: |
    For all reals q1, q2, f: (q2/f - q1/f)/2 = (1/f) (q2 - q1)/2. Pure algebra; it takes as built in that both interval ends are divided by f.
- alias: sec_4_2_scale
  label: Section 4.2, ad spend intensity
  grade: matched
  back_translation: |
    For any 2 x 2 matrix V and reals s, f, c, T, a: scale(V, s, f c, T, a) = scale(V, s, c, T, a) / f.
- alias: sec_4_3_rescaled
  label: Section 4.3
  grade: matched
  back_translation: |
    0.5 * 22000 / 20000 = 0.55.
- alias: sec_4_3_predicted
  label: Section 4.3
  grade: matched
  back_translation: |
    20000 * 0.55 = 11000.
- alias: sec_4_3_actual
  label: Section 4.3
  grade: matched
  back_translation: |
    18273 * 0.62 = 11329.26.
- alias: sec_4_3_three_percent
  label: Section 4.3
  grade: matched
  back_translation: |
    1.029 < (18273 * 0.62) / (20000 * 0.55) < 1.03.
- alias: sec_5_1_cov
  label: Section 5.1, correlation
  grade: side result
  back_translation: |
    On a probability space let W, Z1, Z2 be square-integrable with Var W = vw, Var Z1 = Var Z2 = vz and pairwise zero covariances, and y_i = m_i (0.5 W + 0.5 Z_i) with any reals m1, m2.
    Then Cov(y_1, y_2) = m1 m2 vw / 4.
- alias: sec_5_1_cor
  label: Section 5.1, correlation
  grade: extra hypothesis
  back_translation: |
    With W, Z1, Z2 square-integrable, Var W = cw^2, Var Z_i = cz^2, pairwise zero covariances, m1, m2 > 0 and cw^2 + cz^2 > 0:
    Cov(y_1, y_2) / (sqrt(Var y_1) sqrt(Var y_2)) = cw^2 / (cw^2 + cz^2).
    The pairwise uncorrelatedness is not stated by the paper.
- alias: sec_5_1_cv
  label: Section 5.1, coefficient of variation
  grade: repair
  back_translation: |
    With W, Z square-integrable, E W = E Z = 1, Var W = cw^2, Var Z = cz^2, Cov(W, Z) = 0 and m > 0, let y = m (0.5 W + 0.5 Z).
    Then sd(y)/E y = sqrt(cw^2 + cz^2)/2, and if cw^2 + cz^2 > 0 it differs from sqrt(cw^2 + cz^2).
- alias: sec_5_1_mean
  label: Section 5.1, coefficient of variation
  grade: side result
  back_translation: |
    For W, Z integrable on a probability space with E W = E Z = 1, E[m (0.5 W + 0.5 Z)] = m.
- alias: sec_5_1_variance
  label: Section 5.1, coefficient of variation
  grade: side result
  back_translation: |
    With W, Z square-integrable, Var W = vw, Var Z = vz and Cov(W, Z) = 0, and any real m: Var(m (0.5 W + 0.5 Z)) = m^2 (vw + vz)/4.
- alias: sec_5_1_rho
  label: Section 5.1, coefficient of variation
  grade: regularity
  back_translation: |
    For reals vw, vz with vw + vz different from 0, and rho = vw/(vw + vz): vw = rho (vw + vz) and vz = (1 - rho)(vw + vz).
```

## Proof sketches

```yaml
- label: "Equation (1)"
  sketch: |
    `simpleDesign x` is the matrix with rows `(1, x_i)`, and `simpleDesign_mulVec` unfolds the
    matrix-vector product over `Fin 2` to give `(Xb)_i = b₀ + b₁ x_i`. The independent normal
    errors of the model are not part of either declaration.
- label: "Section 9.1, posterior"
  sketch: |
    Only the moment claim is proved. `sq_integrable_studentT_iff` applies TauCeti's
    `integrable_sq_studentTMeasure_iff` (a standard t law with `ν > 0` degrees of freedom has an
    integrable square exactly when `ν > 2`) with `ν = n - 2`, then casts `4 < n` between the
    reals and the naturals. The normal and t posteriors under the flat prior are not derived.
- label: "Equation (2)"
  sketch: |
    `cumEffect` is `Σ_t (y_t - (α + β x_t + ε_t))`, and `eq2_sum_sub` regroups each summand by
    `ring`, giving a minus sign on `ε_t`. `eq2_printed_counterexample` takes one test point with
    all data zero and `ε = 1`: the sum is `-1` while the printed expression is `1`.
- label: "Equations (3) and (4)"
  sketch: |
    `eq34` integrates the finite sum term by term (`integral_finsetSum`), using integrability of
    `α`, `β`, and each `ε_t` and `E ε_t = 0`, which gives `Σ y_t - (T E α + (Σ x_t) E β)`.
    Dividing and multiplying by `T ≠ 0` gives the form in the test-period means. `E α` and `E β`
    are left as integrals; their value `V X'y` and the remark on the median are not used.
- label: "Equation (5)"
  sketch: |
    `eq5` writes `Δ(T)` as `Σ y_t` minus the linear map `(T, Σ x_t, 1, …, 1)` of the random
    vector `(α, β, ε)`. The constant drops out (`variance_const_sub`), and `cov_mulVec_eq` gives
    the variance as `A C Aᵀ`, with `C` the full covariance matrix. Expanding over
    `Fin 2 ⊕ τ`, the cross terms between `(α, β)` and `ε` vanish and the `ε` block contributes
    `T σ²`.
- label: "Equation (6)"
  sketch: |
    `eq6` is algebra: substituting `σ²V` for the covariances and `T x̄_T` for `Σ x_t` in (5)
    gives `(Tσ)² (v_α + 2 x̄_T v_{αβ} + v_β x̄_T² + 1/T)`, and `Real.sqrt_mul` takes `Tσ ≥ 0`
    out of the root. The t law obtained by integrating over `σ` is not formalized.
- label: "Equation (7)"
  sketch: |
    `eq7` rewrites the numerator with the second equality of `eq34` and cancels `T ≠ 0`. The
    case `c̄ = 0` is handled separately and is trivial under Lean's division by zero.
- label: "Equation (8)"
  sketch: |
    `scaleIROAS` is the definition `(s/c̄) (Q(x̄_T) + 1/T)^{1/2}`, with `Q = tbrQuad V`. `eq8`
    checks that `T s (Q + 1/T)^{1/2} / (c̄ T)` equals it by cancelling `T ≠ 0`.
- label: "Equation (9)"
  sketch: |
    `inv_gram_simpleDesign` computes `XᵀX` as `[[n, Σx], [Σx, Σx²]]`, rewrites the sums as `n`
    times the mean and mean square, and verifies entrywise that the claimed matrix is a left
    inverse (`Matrix.inv_eq_left_inv`), using `n ≠ 0` and `Var(x) ≠ 0`. The remark that the
    entries vanish as `n` grows is not formalized.
- label: "Equation (10)"
  sketch: |
    The prediction-variance identity `quadForm_inv_gram_simpleDesign` turns the quadratic form
    into `(1/n)(1 + (x̄_T - x̄_n)²/Var(x))`, and `eq10_identity` factors `1/T` out of the root,
    which makes the `O(1/n)` term explicit. `eq10_excess_le` applies
    `√(a+b) - √a ≤ b/(2√a)` (`sqrt_add_sub_sqrt_le`) with `a = 1/T` and `b` the quadratic form,
    so at fixed `s` the scale exceeds its floor by `O(1/n)`, not `O(1/√n)`.
- label: "Equation (11)"
  sketch: |
    `eq11_tendsto` uses `x̄_T → x̄` and `1/T → 0` inside the quadratic form, then continuity of
    the square root. `eq8_antitone_T` is a side result: at a fixed test-period mean, the scale
    decreases in `T` because `1/T` does.
- label: "Equation (12)"
  sketch: |
    Substituting `c̄ = C/T` in (8) gives (12) (`eq12_eq_scaleIROAS`), and factoring `1/T` gives
    `(s√T/C)(1 + T Q_T)^{1/2}` (`eq12_identity`). Dividing (12) by `T` leaves (8) with `c̄ = C`,
    so `eq11_tendsto` gives the limit `(s/C) √Q(x̄)` (`eq12_div_T_tendsto`), and
    `tbrQuad_pretestV_pos` shows `Q ≥ 1/n > 0`. Hence (12)/`√T` is eventually at least
    `(s/C) √(Q/2) √T` and diverges (`eq12_not_sqrt_rate`, `eq12_no_sqrt_limit`), against the
    paper's `√T` rate.
- label: "Section 9.6, control group volume"
  sketch: |
    Multiplying `x` by `κ ≠ 0` multiplies the design on the right by `diag(1, κ)`
    (`simpleDesign_smul`), so `inv_gram_mul_diagonal` divides entry `(i, j)` of `V` by
    `d_i d_j` (`section96_v_alpha`, `section96_v_alpha_beta`, `section96_v_beta`). The powers of
    `κ` cancel against `κ x̄_T` (`section96_quad`), and the residuals are unchanged under an
    invertible reparameterization (`olsResid_mul_of_isUnit`). `section96_control` combines the
    two. The Lean route does not need the closed form (9).
- label: "Section 9.6, treatment group volume"
  sketch: |
    The least-squares residuals are linear in `y` (`olsResid_smul`), so for `κ ≥ 0` the residual
    standard deviation is multiplied by `κ` (`section96_residSD_smul`). The quadratic form
    depends on `x` only, so the scale (8) is multiplied by `κ` with the cost fixed
    (`section96_treatment`). For `κ > 1` and a positive scale this is a strict increase
    (`section96_treatment_lt`), against the sentence that a larger treatment group "helps to lower
    uncertainty". If the cost intensity is multiplied by `κ` too, `section42_scale` divides the scale
    by `κ` again and it is unchanged (`section96_treatment_cost`).
- label: "Section 9.7, TBR-OR"
  sketch: |
    With `d = s_yy/s_xx` the term `s_yy - d s_xx` is 0, so the root in the Deming slope is
    `(4 d s_xy²)^{1/2} = 2 |s_xy| √d` (`Real.sqrt_mul`, `Real.sqrt_sq_eq_abs`). Dividing by `2 s_xy`
    leaves `(|s_xy|/s_xy) √d` (`demingSlope_varRatio`), whose absolute value is `√d`
    (`abs_demingSlope_varRatio`). The paper blames the correlation in the denominator for the
    instability; it cancels, and only the sign of the slope depends on it.
- label: "Section 4.1, step 1"
  sketch: |
    `card_pair_choices_mem` is the two-geo case of `card_rankGroup_choices_mem`: among all maps
    choosing one geo per pair, those choosing a given geo are half of the `2^K`.
- label: "Section 4.1, step 3"
  sketch: |
    Day `k` of data set `i` is `(i + k) mod T`. Comparing day `0` shows the data sets are
    distinct as sequences (`window_injective`); a case split on `k = 0`, `k = 1`, `k ≥ 2` gives
    the paper's `D_{T-1}` (`window_T_sub_one`); and when `N_exp ≥ T` every day `j` is hit at
    offset `j - i` or `j + T - i` (`window_image_eq_univ`).
- label: "Section 4.2, ad spend intensity"
  sketch: |
    For `f > 0`, `R/(fC) = (R/C)/f`, so the events `{R/(fC) < u/f}` and `{R/C < u}` coincide
    (`section42_event`) and have the same measure (`section42_measure`). `section42_halfWidth`
    is the identity `(q_hi/f - q_lo/f)/2 = (1/f)(q_hi - q_lo)/2`. The response `R` is the same
    random variable on both sides, which a new experiment with more spend would not have.
    `section42_scale` avoids this: in (8) the cost intensity enters only through the factor `s/c̄`, so
    replacing `c̄` by `f c̄` divides the scale by `f` wherever the posterior is centred.
- label: "Section 4.3"
  sketch: |
    The four statements (`section43_rescaled`, `section43_predicted`, `section43_actual`,
    `section43_three_percent`) are numerical identities and bounds checked by `norm_num`.
- label: "Section 5.1, correlation"
  sketch: |
    `cov_simY` writes `(y_it, y_jt)` as a linear map of `(W, Z_i, Z_j)`, whose covariance matrix
    is diagonal because the three are assumed pairwise uncorrelated, and applies
    `cov_mulVec_eq`. `cov_y_eq` is the off-diagonal entry `m_i m_j c_w²/4`, and `cor_y_eq`
    divides by the two standard deviations `m (c_w² + c_z²)^{1/2} / 2`.
- label: "Section 5.1, coefficient of variation"
  sketch: |
    `mean_y_eq` gives `E y = m` by linearity. `variance_y_eq` writes `y` as a linear map of
    `(W, Z)`, whose covariance matrix is diagonal, and `cov_mulVec_eq` gives
    `Var y = m² (c_w² + c_z²)/4`. So the ratio of standard deviation to mean is `c/2`
    (`cv_y_eq_half`), which differs from `c` when `c > 0`. `rho_mul_csq` checks `c_w² = ρ c²` and
    `c_z² = (1 - ρ) c²`.
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.KermanWangVaver.Paper`: builds, no
  `sorry`, no warnings.
- `scripts/axcheck.sh KermanWangVaver`: 51 of 51 aliases use only `propext`,
  `Classical.choice`, and `Quot.sound`; none is flagged vacuous, and Equations (11) and (12) have
  witnesses.
- `scripts/check-outline-coverage.py`, `check-grades.py`, and `check-sketches.py`, with
  `--require`: pass.
- `tests/test_exact_kerman_wang_vaver_2017.py` (16 tests, exact `Fraction` arithmetic where no
  square root is needed): Equation (9) and the prediction-variance identity on random series;
  Equations (3) to (5) by enumeration of a discrete posterior; the rearrangement to (6); the
  sign in (2); the `1/n` bound of Equation (10); the linear growth of (12) and `T Q_T = 5/8` in
  the paper's example, and an interval that narrows with `T`; Section 9.6 on random series, with
  the larger treatment group; the Deming slope at `d = Var(y)/Var(x)`; the tails of the t second
  moment at `n = 4` and `n = 5`; the moments, correlation, and coefficient of
  variation of Section 5.1 under independent two-point laws; the circular windows; the quantile
  scaling of Section 4.2; and the Section 4.3 arithmetic.
- Review (step 9), 2026-12-28: an independent re-derivation from the page images found the error
  in Section 9.7, the last sentence of Section 9.6, the unqualified conclusion of Finding 1, the
  dropped quantile in Section 9.3, and the fixed `Δ_resp` in Section 4.2, and a separate
  back-translation graded the Lean statements. Their findings are applied above. The statements
  added in response were checked by an independent reader the same day (see "Statement grades").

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
