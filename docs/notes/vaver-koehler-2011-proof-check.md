# Proof check: Vaver and Koehler, "Measuring Ad Effectiveness Using Geo Experiments" (Google technical report, 2011)

Lean: `ExperimentLib/Papers/VaverKoehler/` (namespace `ExperimentLib.VaverKoehler`):
`Basic.lean` (the paper's setting: the design matrix of Equation (1), the centered design of
Equation (9), the weights `w_i = 1/y_{i,0}`, and the right side of Equation (4)),
`Variance.lean` (Equations (4), (8), (10), (12), (13), and (14)), `Arithmetic.lean`
(Section 4 and footnote 2), `Paper.lean`. Shared code: `ExperimentLib/Statistics/Regression/
WeightedLeastSquares.lean` (the WLS estimator and its covariance, the closed-form entries of the
inverse weighted Gram matrix for an intercept and two regressors, and the identity that makes
unweighted centering exact when `w_i x_i = 1`) and `ExperimentLib/Statistics/GeoExperiments/
Basic.lean` (the ad spend differential of Equation (3), the proportional allocation of
Equation (6), and the rank-and-group assignment of Section 5). Python mirror:
`tests/test_exact_vaver_koehler_2011.py`.

Source: Google Inc. technical report, 2011, 8 pages, PDF created November 22, 2011
(`~/data/experiment-lib/papers/vaver-koehler-2011/geo_experiments_final_version.pdf`; page images
at 150 dpi in `pages/`; Zotero item `P466FJQF`). Not on arXiv; no DOI. Licence: none. Every page
carries the footer "Google Inc. Confidential and Proprietary", and there is no open licence, so
`formalPapers := .ineligible`.

Read from: PDF text extraction. Every statement in the outline was transcribed from the page
images: Equation (1) and the weights (p. 3), Equations (2) and (3) (p. 3), Section 4 and
footnote 2 (p. 4), Equations (4) and (5) and the rank-and-group assignment (p. 5), Equations (6)
and (7) and the half-width rule (p. 6), and the Appendix, Equations (8) to (14) (pp. 7 and 8).
Every finding below was checked against those pages.

## Summary

The paper's design formula, Equation (4), is correct in the paper's setting, but the Appendix
derivation of it is valid only because of the paper's particular weights. With
`Var(ε_i) = σ_ε²/w_i` and `w_i = 1/y_{i,0}`, the WLS estimator of `β_2` in Equation (1) has
variance exactly `σ_ε² / ((1 - ρ²_{yδ}) Σ w_i (δ_i - δ̄)²)` with the unweighted means `ȳ_0` and
`δ̄` the paper prints (proved in Lean, `var_wlsEstimate_beta2_eq_eq4`). Equations (10), (13), and
(14) (with its typo fixed) hold. The worked numbers of Section 4 and footnote 2 are right. What
is off:

1. **Equation (12)** (minor, verified in Lean and in the mirror). The Appendix centers each
   variable by its unweighted mean, drops the intercept (Equation (8)), and claims the WLS fit of
   the centered model has covariance `σ_ε² (X'ᵀ W X')⁻¹`. For weighted least squares this is
   false in the `var(β_1)` entry, even with the paper's weights: for `y_0 = (1, 1, 2, 4)`,
   `δ = (1, 0, 1, 0)`, `w_i = 1/y_{i,0}`, the `var(β_1)` entry of Equation (12) is `11/32 σ_ε²`,
   while the variance of `β̂_1` from Equation (1) is `15/32 σ_ε²`
   (`eq12_var_beta1_counterexample`). The `var(β_2)` and covariance entries are right, which is
   all Equation (4) needs; they are right only because `w_i y_{i,0} = 1`
   (`eq12_corrected`, from `div_det_uMean_eq_of_mul_eq_one`). Unweighted centering is the OLS form of the
   Frisch–Waugh–Lovell reduction; for WLS the centering must use weighted means.
2. **Equation (4) with other weights** (remark, verified). The Appendix argument never uses the
   form of the weights, so a reader would expect Equation (4) to hold for any weights. It does
   not: with `w = (1, 1, 1, 2)` on the same geos, Equation (4) gives `20/17 σ_ε²` and the true
   variance is `46/39 σ_ε²` (`eq4_general_weights_counterexample`). The unweighted-mean formula
   then understates the variance (shown in the mirror on random instances), so a design
   evaluated with it would be overly optimistic. With constant weights (OLS) and with the
   paper's `w_i = 1/y_{i,0}` it is exact.
3. **Equation (8)** (minor, verified). Centering Equation (1) by unweighted means gives
   `y'_{i,1} = β_1 y'_{i,0} + β_2 δ'_i + (ε_i - ε̄)`, not `+ ε_i`; the error of the centered model
   is `ε_i - ε̄`, whose errors are correlated with covariance not `σ_ε² W⁻¹`, so Equation (10)
   cannot be applied to model (8). This is the source of finding 1. The
   definition line also prints `y'_{i,0} = y_{i,1} - ȳ_0` for `y_{i,0} - ȳ_0` (p. 7).
4. **Equation (14)** (nit, verified in Lean; verdict corrected). Printed with `(1 - ρ_{yδ})²` on
   the left (p. 7); the identity holds with `(1 - ρ²_{yδ})`, the factor in Equation (4), and fails
   as printed. Equation (12)'s upper
   right entry prints `δ'_1` for `δ'_i` (p. 7).
5. **Equation (4)** (nit). "where `σ_ε` is the residual variance" (p. 5): `σ_ε²` is the residual
   variance; the display uses `σ_ε²`.
6. **Equation (6)** (nit, suspected). The sum `Σ_i y_{i,0}` has no index set (p. 6). Read as the
   sum over the treatment geos, so that the geo-level differentials add up to the hypothesized
   aggregate `Δ`; summing over all geos would make them add up to `Δ` times the treated share of
   `y_0`. The paper's own convention for an unindexed `Σ_i` elsewhere (p. 7) is all `N` geos,
   so the text cannot settle the reading.

## Paper outline

```yaml
estimand: "beta_2, the return on ad spend (ROAS) in the geo-level model of Equation (1), and the variance of its WLS estimate"
settings:
  wls-model:
    random: "the errors epsilon_i of Equation (1)"
    fixed: "the geos i = 1..N, the pretest response y_{i,0} > 0, the ad spend differentials delta_i (given the assignment), the weights w_i = 1/y_{i,0}"
    law: "uncorrelated errors with mean zero and Var(epsilon_i) = sigma_epsilon^2 / w_i; model fit by weighted least squares with weights w_i"
    results: ["Equation (1)", "Equation (4)", "Equation (5)", "Equation (7)", "Equation (8)", "Equation (10)", "Equation (12)", "Equation (13)", "Equation (14)", "Section 5, half width"]
  spend-model:
    random: "none; the fitted coefficients gamma_0, gamma_1 are taken as given"
    fixed: "test and pretest ad spend s_{i,1}, s_{i,0}, the treatment and control sets T and C"
    law: "none"
    results: ["Equation (2)", "Equation (3)", "Equation (6)"]
  assignment:
    random: "the set T of treatment geos"
    fixed: "the geos ranked by y_{i,0} and cut into consecutive groups of size M"
    law: "independently in each group, one geo chosen uniformly at random for treatment"
    results: ["Section 5, rank-and-group assignment", "Section 5, empirical claims"]
  arithmetic:
    random: "none"
    fixed: "the numbers reported for the click example"
    law: "none"
    results: ["Section 4, CPIC", "Footnote 2"]
results:
  - label: "Equation (1)"
    kind: definition
    source: own
    statement: |
      After an experiment is executed, the results are analyzed using the following linear model:
      y_{i,1} = \beta_0 + \beta_1 y_{i,0} + \beta_2 \delta_i + \epsilon_i   (1)
      where y_{i,1} is the aggregate of the response metric during the test period for geo i,
      y_{i,0} is the aggregate of the response metric during the pretest period for geo i,
      \delta_i is the difference between the actual ad spend in geo i and the ad spend that would
      have occurred without the experiment, and \epsilon_i is the error term. This model is fit
      using weights w_i = 1/y_{i,0} in order to control for heteroscedasticity caused by the
      differences in geo size.
    inherits: []
    depends_on: []
    readings:
      - choice: "what the weights say about the error variance"
        reading: "Var(epsilon_i) = sigma_epsilon^2 / w_i = sigma_epsilon^2 y_{i,0}, errors uncorrelated with mean zero"
        evidence: "the weights are chosen to control heteroscedasticity, and Equation (10) is the WLS covariance under exactly this model"
  - label: "Equation (2)"
    kind: definition
    source: own
    statement: |
      ... then the ad spend differential is found by fitting a second linear model:
      s_{i,1} = \gamma_0 + \gamma_1 s_{i,0} + \mu_i   (2)
      Here, s_{i,1} is the ad spend in geo i during the test period, s_{i,0} is the ad spend in
      geo i during the pretest period, and \mu_i is the error term. This model is fit with
      weights w_i = 1/s_{i,0} using only the control geos (C).
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (3)"
    kind: definition
    source: own
    statement: |
      The ad spend differential in the control and treatment geos (T) is found using the
      following prescription:
      \delta_i = s_{i,1} - (\gamma_0 + \gamma_1 s_{i,0}) for i \in T;  0 for i \in C   (3)
      The zero ad spend differential in the control geos reflects the fact that these geos
      continue to operate at the baseline level during the test period.
    inherits: []
    depends_on: ["Equation (2)"]
    readings:
      - choice: "gamma_0, gamma_1"
        reading: "the fitted coefficients of Equation (2), taken as given numbers"
        evidence: "Equation (3) uses them only as the counterfactual spend"
  - label: "Equation (4)"
    kind: result
    source: own
    statement: |
      For an experiment with N geos, let \bar y_0 = (1/N)\sum_{i=1}^N y_{i,0} and
      \bar\delta = (1/N)\sum_{i=1}^N \delta_i. Linear theory indicates that the variance of
      \beta_2 from Equation 1 is
      var(\beta_2) = \sigma_\epsilon^2 / ( (1 - \rho_{y\delta}^2)
        [ \sum_{i=1}^N w_i (\delta_i - \bar\delta)^2 ] )   (4)
      where \sigma_\epsilon is the residual variance, and [Equation (5)] (see Appendix).
    inherits: ["Equation (1)"]
    depends_on: ["Equation (1)", "Equation (5)", "Equation (10)"]
    readings:
      - choice: "variance of what"
        reading: "the variance of the WLS estimate of beta_2 in Equation (1), with intercept, weights w_i = 1/y_{i,0}, and delta fixed"
        evidence: "'the variance of beta_2 from Equation 1'; Section 5 estimates y_{i,0} and w_i from pseudo pretest data and treats delta as given"
      - choice: "the means in the formula"
        reading: "unweighted means, as printed"
        evidence: "both means are defined on p. 5 as (1/N) sums, and the Appendix uses the same"
      - choice: "sigma_epsilon"
        reading: "sigma_epsilon^2 is the variance of sqrt(w_i) epsilon_i"
        evidence: "the display uses sigma_epsilon^2, and Equation (10) is the WLS covariance with this scale"
  - label: "Equation (5)"
    kind: definition
    source: own
    statement: |
      \rho_{y\delta}^2 = [ \sum_{i=1}^N w_i (y_{i,0} - \bar y_0)(\delta_i - \bar\delta) ]^2 /
        ( \sum_{i=1}^N w_i (y_{i,0} - \bar y_0)^2 \sum_{i=1}^N w_i (\delta_i - \bar\delta)^2 )   (5)
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (6)"
    kind: definition
    source: own
    statement: |
      Otherwise, an aggregate ad spend differential \Delta can be hypothesized and the geo-level
      ad spend differential can be estimated using
      \delta_i = \Delta (y_{i,0} / \sum_i y_{i,0}) for i \in T;  0 for i \in C   (6)
    inherits: []
    depends_on: []
    readings:
      - choice: "the index set of the sum in the denominator"
        reading: "the treatment geos T, so that the delta_i over T add up to Delta"
        evidence: "Delta is called the aggregate ad spend differential, and only treatment geos have a differential; but the paper's own convention for an unindexed sum over i (p. 7) is all N geos, so the alternative reading is plausible (suspected)"
  - label: "Equation (7)"
    kind: definition
    source: own
    statement: |
      The last value to estimate in Equation 4 is \sigma_\epsilon. This estimate is generated by
      considering the reduced linear model;
      y_{i,1} = \hat\beta_0 + \hat\beta_1 y_{i,0} + \hat\epsilon   (7)
      This model has the same form as Equation 1 except the ad spend differential term has been
      dropped. Fitting this model using the pseudo pretest and test period data results in a
      residual variance of \sigma_{\hat\epsilon}, which is used to approximate \sigma_\epsilon.
    inherits: []
    depends_on: ["Equation (1)"]
    readings: []
  - label: "Section 5, rank-and-group assignment"
    kind: result
    source: own
    statement: |
      The geos are ranked according to y_{i,0}. Then, this ranked list of geos is partitioned
      into groups of size M, where the test fraction is 1/M. One geo from each group is randomly
      selected for assignment to the treatment group.
    inherits: []
    depends_on: []
    readings:
      - choice: "what happens when M does not divide N"
        reading: "M divides N, so every group has exactly M geos"
        evidence: "'partitioned into groups of size M'"
      - choice: "'randomly selected'"
        reading: "uniformly at random, independently across groups"
        evidence: "the usual meaning; the paper gives no other law"
      - choice: "what 'test fraction is 1/M' asserts"
        reading: "exactly N/M geos are treated, and each geo is treated with probability 1/M"
        evidence: "one geo per group of M"
  - label: "Section 5, half width"
    kind: definition
    source: own
    statement: |
      The half width estimate for the ROAS confidence interval is 2\sqrt{\overline{var(\beta_2)}},
      where \overline{var(\beta_2)} is the average variance of \beta_2 across all of the random
      assignments.
    inherits: []
    depends_on: ["Equation (4)"]
    readings: []
  - label: "Section 5, empirical claims"
    kind: result
    source: own
    statement: |
      We have found that confidence interval estimates are lower by about 10% when this random
      assignment is constrained in the following manner. ... the example below demonstrates that
      this reuse of the data leads to estimates that are overly optimistic. ... The predictions
      are quite accurate beyond the very beginning of the test period.
    inherits: []
    depends_on: ["Equation (4)"]
    readings: []
  - label: "Section 4, CPIC"
    kind: result
    source: own
    statement: |
      Each dollar of ad spend generates 1/3 of an incremental click or, equivalently, the CPIC is
      $3. In this case, the reported CPC in AdWords is $2.40, which underestimates CPIC by 20%.
    inherits: []
    depends_on: []
    readings:
      - choice: "'underestimates CPIC by 20%'"
        reading: "(CPIC - CPC) / CPIC = 0.2"
        evidence: "the relative error of CPC as an estimate of CPIC"
  - label: "Footnote 2"
    kind: result
    source: "cited: Chan et al. (2011) for the definition of IAC"
    statement: |
      In [2] the authors define IAC (incremental ad clicks) as the fraction of paid clicks that
      are incremental. IAC = CPC / CPIC, so IAC = 80% in this example.
    inherits: []
    depends_on: ["Section 4, CPIC"]
    readings:
      - choice: "why IAC = CPC / CPIC"
        reading: "for spend S, paid clicks are S / CPC and incremental clicks are S / CPIC, so their ratio is CPC / CPIC"
        evidence: "the definitions of CPC and CPIC"
  - label: "Equation (8)"
    kind: result
    source: own
    statement: |
      To derive Equation 4, consider the centered versions of the variables y_{i,1}, y_{i,0},
      and \delta_i from Equation 1; y'_{i,1} = y_{i,1} - \bar y_1, y'_{i,0} = y_{i,1} - \bar y_0,
      and \delta'_i = \delta_i - \bar\delta for i \in 1...N and \bar y_j = (1/N)\sum_i y_{i,j}.
      With these translations, the relevant linear model becomes
      y'_{i,1} = \beta_1 y'_{i,0} + \beta_2 \delta'_i + \epsilon_i   (8)
    inherits: ["Equation (1)"]
    depends_on: ["Equation (1)"]
    readings:
      - choice: "y'_{i,0} = y_{i,1} - ybar_0"
        reading: "y'_{i,0} = y_{i,0} - ybar_0"
        evidence: "a typo: the centered version of y_{i,0} is meant, and Equation (12) uses it so"
  - label: "Equation (10)"
    kind: result
    source: "cited: Kutner et al. (2005)"
    statement: |
      Or, Y = X\beta + \epsilon (9), where Y = (y'_{1,1}, ..., y'_{N,1})^T, X has rows
      (y'_{i,0}, \delta'_i), \beta = (\beta_1, \beta_2)^T, \epsilon = (\epsilon_1, ...,
      \epsilon_N)^T. With the model in this form, the variance-covariance matrix of the weighted
      least squares estimated regression coefficients is:
      var(\beta) = \sigma_\epsilon^2 (X^T W X)^{-1}   (10)
      (see [4]), where W is a diagonal matrix containing the weights w_i (11).
    inherits: ["Equation (1)"]
    depends_on: ["Equation (8)"]
    readings:
      - choice: "which model the cited formula is applied to"
        reading: "the cited fact: for Y = X beta + epsilon with uncorrelated errors of variance sigma^2 / w_i and X of full column rank, the WLS estimator has covariance sigma^2 (X^T W X)^{-1}; for the paper's use, X is the design of Equation (1)"
        evidence: "Kutner et al. state it for a model whose errors have covariance sigma^2 W^{-1}; whether the centered model (8) is such a model is the content of Equation (12)"
  - label: "Equation (12)"
    kind: result
    source: own
    statement: |
      Now,
      var(\beta) = \sigma_\epsilon^2
        [ \sum_i w_i y'^2_{i,0}, \sum_i w_i y'_{i,0}\delta'_1 ;
          \sum_i w_i y'_{i,0}\delta'_i, \sum_i w_i \delta'^2_i ]^{-1}   (12)
    inherits: ["Equation (1)"]
    depends_on: ["Equation (8)", "Equation (10)"]
    readings:
      - choice: "delta'_1 in the upper right entry"
        reading: "delta'_i"
        evidence: "a typo: the Gram matrix X^T W X is symmetric"
      - choice: "var(beta)"
        reading: "the covariance matrix of the WLS estimates of (beta_1, beta_2) in Equation (1)"
        evidence: "the Appendix derives Equation (4), the variance of beta_2 from Equation 1, from it"
  - label: "Equation (13)"
    kind: result
    source: own
    statement: |
      and the last component of this matrix is the variance of \beta_2,
      var(\beta_2) = \sigma_\epsilon^2 \sum_i w_i y'^2_{i,0} /
        ( (\sum_i w_i y'^2_{i,0})(\sum_i w_i \delta'^2_i) - (\sum_i w_i y'_{i,0}\delta'_i)^2 )   (13)
    inherits: []
    depends_on: ["Equation (12)"]
    readings: []
  - label: "Equation (14)"
    kind: result
    source: own
    statement: |
      Using Equation 5,
      (\sum_i w_i y'^2_{i,0}) (\sum_i w_i \delta'^2_i) (1 - \rho_{y\delta})^2 =
      (\sum_i w_i y'^2_{i,0}) (\sum_i w_i \delta'^2_i) - (\sum_i w_i y'_{i,0}\delta'_i)^2   (14)
      which, after substituting into Equation 13, leads to Equation 4.
    inherits: []
    depends_on: ["Equation (5)", "Equation (13)"]
    readings:
      - choice: "(1 - rho_{y delta})^2"
        reading: "(1 - rho_{y delta}^2); the printed form is false for rho not in {0, 1}, a typo corrected in Lean"
        evidence: "Equation (4) has the factor (1 - rho^2), and the identity holds only with it"
symbols:
  - name: "\\bar y_0, \\bar\\delta"
    meaning: "unweighted means (1/N) sums over all N geos (p. 5 and p. 7), not weighted means"
  - name: "\\sigma_\\epsilon"
    meaning: "the error scale: Var(epsilon_i) = sigma_epsilon^2 / w_i; the text calls sigma_epsilon the residual variance"
  - name: "w_i"
    meaning: "1/y_{i,0} in Equations (1), (4), (5), and the Appendix; 1/s_{i,0} in Equation (2)"
```

## Findings

### 1. Equation (12): the `var(β_1)` entry is wrong (minor)

Printed (p. 7): `var(β) = σ_ε² [Σ w y'², Σ w y'δ'; Σ w y'δ', Σ w δ'²]⁻¹`, for the coefficients of
Equation (1) after centering every variable by its unweighted mean and dropping the intercept.

What is true. By Equation (10) applied to the design `X = [1, y_0, δ]` of Equation (1), the
covariance of the WLS estimates is `σ_ε² (XᵀWX)⁻¹`. Write `S_ab = Σ w_i (a_i - ā)(b_i - b̄)`. For
OLS, the Frisch–Waugh–Lovell theorem gives that the lower right 2 by 2 block of `(XᵀX)⁻¹` is the
inverse of the centered Gram matrix. For WLS the same holds only when the centering uses the
weighted means `Σ w a / Σ w`; with unweighted means it fails in general. With the paper's weights
`w_i = 1/y_{i,0}`, every unweighted-centered vector is `W`-orthogonal to `y_0`
(`Σ w_i y_{i,0} v_i = Σ v_i = 0`), and that rescues two of the three entries: the
`var(β_2)` and `cov(β_1, β_2)` entries of Equation (12) are correct
(`eq12_corrected`, from `div_det_uMean_eq_of_mul_eq_one`), but `var(β_1)` is not.

Witness: `y_0 = (1, 1, 2, 4)`, `δ = (1, 0, 1, 0)`, `w = (1, 1, 1/2, 1/4)`. Then
`(XᵀWX)⁻¹` has lower right block `[15/32, 1/8; 1/8, 3/2]`, and the centered Gram matrix inverts
to `[11/32, 1/8; 1/8, 3/2]`. The mirror also checks that the WLS coefficient `β̂_1` of the centered
fit equals that of Equation (1), and computes its exact variance `Σ c_i² σ_ε²/w_i = 15/32 σ_ε²`,
so the printed matrix is wrong about its own estimator.

Cause: Equation (8) (finding 3). The centered model's error is `ε_i - ε̄`, whose covariance is
`σ_ε² (W⁻¹ - ...)`, not `σ_ε² W⁻¹`, so Equation (10) does not apply to it.

Severity minor: the paper uses only the last entry, which is right, but the display is a claim
about the full matrix and is false; a reader who reuses Equation (12) for `β_1`, or who reruns the
argument with other weights, gets a wrong variance. Verdict `corrected`: counterexample
`eq12_var_beta1_counterexample`; repair `eq12_corrected` (the `var(β_2)` and covariance entries
equal those of `σ_ε²(XᵀWX)⁻¹` when `w_i y_{i,0} = 1`).

### 2. Equation (4) holds only for special weights (remark)

The derivation in the Appendix never uses `w_i = 1/y_{i,0}`. For other weights, Equation (4)
with unweighted means differs from the variance of `β̂_2`. Witness: the geos of finding 1 with
`w = (1, 1, 1, 2)`: Equation (4) gives `20/17 σ_ε²`, the variance is `46/39 σ_ε²`
(`eq4_general_weights_counterexample`). The correct general formula uses weighted means
(`inv_wlsGram_interceptDesign_two_two` with `cov_wlsEstimate`). The unweighted version is never
larger than the correct one: its denominator is the weighted residual sum of squares of `δ - δ̄`
on `y_0 - ȳ_0` alone, which is at least that of `δ` on `1` and `y_0` (checked in the mirror on
random instances; not proved in Lean). So with other weights the formula is optimistic. In the
paper's setting it is exact, and this is not an error in what the paper states. It matters for
the sibling papers, which reuse geo-level WLS.

### 3. Equation (8): the error term (minor)

Printed (p. 7): `y'_{i,1} = β_1 y'_{i,0} + β_2 δ'_i + ε_i`. Subtracting the unweighted mean of
Equation (1) gives `+ (ε_i - ε̄)`; the intercept cancels. The printed identity fails whenever
`ε̄ ≠ 0` (`eq8_counterexample`); the corrected identity is `eq8_corrected`. The definition
`y'_{i,0} = y_{i,1} - ȳ_0` is a typo for `y_{i,0} - ȳ_0`. `eq8_counterexample` is an `N = 1`
instance; that the identity fails whenever `ε̄ ≠ 0` follows from `eq8_corrected`. Severity minor,
not a notational slip: the centered errors `ε_i - ε̄` are correlated, so Equation (10), the WLS
covariance for uncorrelated errors with variance `σ_ε²/w_i`, cannot be applied to model (8), and
the next lines do not correct this. It is what makes Equation (12) wrong in its first entry, and
it leaves the Appendix valid only for constant weights or `w_i y_{i,0} = 1`. The paper's
conclusion, Equation (4), survives.

### 4. Equation (14): `(1 - ρ)²` for `(1 - ρ²)` (nit, corrected)

Printed (p. 7) with `(1 - ρ_{yδ})²`. With `(1 - ρ²_{yδ})` it is an identity by Equation (5)
(`eq14`; the printed form fails, `eq14_printed_counterexample`), and substituting it into Equation (13) gives Equation (4). As printed it is false
whenever `ρ ∉ {0, 1}`. The printed identity is false and Lean proves the repair: verdict
`corrected`. Severity nit: a typo, and the next line uses `1 - ρ²`.

### 5. Equation (4): "`σ_ε` is the residual variance" (nit)

The display has `σ_ε²`; `σ_ε` is the residual standard deviation. Nit.

### 6. Equation (6): the index set of the sum (nit)

`Σ_i y_{i,0}` has no range (p. 6). Read as the sum over `T`, `Σ_{i ∈ T} δ_i = Δ`
(`sum_propAllocation`); over all geos it would be `Δ Σ_T y_0 / Σ y_0`. The word "aggregate"
favours the sum over `T`, but the paper's own convention for an unindexed `Σ_i` is all `N` geos
(p. 7: `Σ_i w_i y'^2_{i,0}` and `ȳ_j = (1/N) Σ_i y_{i,j}`), so the alternative is plausible too.
We keep the reading over `T`; suspected either way. Nit.

### Checked and correct

- Equation (10) is the WLS covariance (`cov_wlsEstimate`), for uncorrelated errors with
  `Var(ε_i) = σ²/w_i` and a full-rank design.
- Equation (13) is the `(2, 2)` entry of the inverse of a symmetric 2 by 2 matrix (`inv_wlsGram_two_one_one`).
- Equation (4) in the paper's setting (`var_wlsEstimate_beta2_eq_eq4`).
- Section 5: one treated geo per group of `M` treats exactly `N/M` geos, and each geo with
  probability `1/M` (`card_rankGroupTreated`, `card_rankGroup_choices_mem`).
- Section 4 and footnote 2: `1/(1/3) = 3`, `(3 - 2.40)/3 = 0.2`, `2.40/3 = 0.8`; and for any
  spend, (spend/CPIC)/(spend/CPC) = CPC/CPIC.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Eq. (1), (4), (10), (12) | `0 < y_{i,0}` for every geo | the weights `1/y_{i,0}` | implied by the setting (aggregate response of a geo) |
| Eq. (4) | `Σ w (y_0 - ȳ_0)² ≠ 0` and `(1 - ρ²) Σ w (δ - δ̄)² ≠ 0` | the denominators of (4) and (5) | regularity the paper's expressions presuppose |
| Eq. (4), (10) | errors square-integrable, mean zero, uncorrelated, `Var ε_i = σ_ε²/w_i` | the WLS covariance | the reading of "fit using weights to control for heteroscedasticity"; implied |
| Eq. (10) | `XᵀWX` invertible | `(XᵀWX)⁻¹` | regularity the expression presupposes |
| Eq. (3) | `γ_0`, `γ_1` given numbers | Eq. (2)'s fit is not formalized | stated (they are fitted, then used) |
| Eq. (6) | `Σ_{i ∈ T} y_{i,0} ≠ 0` | the denominator | regularity |
| Section 5 | `M` divides `N`; geos indexed by (group, rank in group) | groups of exactly `M` | stated ("groups of size M") |
| Section 5 | uniform, independent choice within groups | the law of the assignment | reading of "randomly selected" |
| Eq. (4), (10), (12) | `y_{i,0}` and `δ_i` fixed (conditioned on), errors uncorrelated with them | Equation (4) is a variance conditional on the design; in the experiment `δ` depends on the assignment and on the fitted `γ` | implied by the setting; the Lean takes `y₀`, `δ` as fixed vectors |
| Eq. (12) | `eq12_corrected`: nonzero weighted Gram determinant (`hD`, `Variance.lean:204`) | the inverse of the weighted Gram matrix | regularity the expression presupposes |
| Eq. (4), (10) | errors of mean zero | not needed for the covariance; the Lean never uses it | stated in the setting |
| Eq. (7) | the residual variance of the reduced fit is the weighted one | with `Var(ε_i) = σ_ε² y_{i,0}` an unweighted residual variance estimates about `σ_ε² ȳ_0`, not `σ_ε²` | suspected; the paper does not say whether the reduced fit is weighted |

## What is formalized

| Label | Lean | Verdict | Severity |
|---|---|---|---|
| Equation (1) | `geoDesign`, `geoWeights`, `geoDesign_mulVec` | asStated | none |
| Equation (3) | `spendDifferential`, `spendDifferential_of_mem`, `spendDifferential_of_not_mem` | asStated | none |
| Equation (4) | `var_wlsEstimate_beta2_eq_eq4`, `eq4_general_weights_counterexample` (side) | asStated | nit |
| Equation (5) | `rhoSq` | asStated | none |
| Equation (6) | `propAllocation`, `sum_propAllocation` | asStated | nit |
| Equation (8) | `eq8_counterexample`, `eq8_corrected` | corrected | minor |
| Equation (10) | `cov_wlsEstimate`, `cov_geo_wlsEstimate` | asStated | none |
| Equation (12) | `eq12_var_beta1_counterexample`, `eq12_corrected` | corrected | minor |
| Equation (13) | `inv_wlsGram_two_one_one` | asStated | none |
| Equation (14) | `eq14`, `eq14_printed_counterexample` | corrected | nit |
| Section 5, rank-and-group assignment | `card_rankGroupTreated`, `card_rankGroup_choices_mem` | asStated | none |
| Section 4, CPIC | `section4_cpic`, `section4_underestimate` | asStated | none |
| Footnote 2 | `footnote2_iac_eq`, `footnote2_iac` | asStated | none |

## What is not formalized, and why

- **Equation (2)**: a WLS fit on the control geos. It enters Equation (3) only through its fitted
  coefficients, which the Lean takes as given; there is no claim about it to prove.
- **Equation (7)**: an approximation of `σ_ε` by the residual variance of a reduced model on
  pseudo data. It is a heuristic with no exact claim. Caveat (suspected): if that residual
  variance is the unweighted one, it estimates about `σ_ε² ȳ_0`, not `σ_ε²`.
- **Section 5, half width**: `2 √(average variance)` is a rule of thumb (2 for `z_{0.975}`, and
  the square root of an average rather than an average of square roots); a definition with no
  claim.
- **Section 5, empirical claims**: the 10% reduction from the constrained assignment, the
  optimism from reusing pretest data, and the accuracy in Figure 5 are empirical, on data not in
  the paper.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-15-vaver-koehler-2011.txt` (terms
`weighted least.?squares`, `Frisch.?Waugh`, `FWL`, `WLS`, `Kutner`, `heteroscedastic`,
`variance inflation`, `partial correlation`, `Gauss.?Markov`) and
`2026-12-15-vaver-koehler-2011-design.txt` (`stratified (randomi[sz]ation|design)`,
`matched.?pairs?`, `block(ed)? randomi[sz]`, `weighted mean`, `geo(graphic)? experiments?`,
`return on ad spend`, `adjugate_fin_three`, `inv_fin_two`).

- **WLS covariance `σ²(XᵀWX)⁻¹`** (Equation (10)): present, not imported. The overlapping
  upstream result is `PaperLib.ProbabilityTheory.estimatorCov_glsEstimate` (PaperLib,
  `Statistics/LinearModel/GaussMarkov.lean`): for Gauss–Markov errors with second moment
  `σ² Ω`, `Ω` positive definite and `X` injective, the GLS covariance is
  `σ² (XᵀΩ⁻¹X)⁻¹`; with `Ω = diag(1/w)` this is exactly Equation (10). Its import closure has
  16 modules, of which only `GaussMarkov.lean` itself is unbuilt (review log
  `~/data/experiment-lib/logs/upstream-search/2026-12-15-vaver-koehler-review.txt`). It is not
  used because that module is not built in this environment (it may not compile on Lean
  v4.37, and memory is tight). `ProbabilityTheory.cov_glsEstimator`
  (`GeneralizedLeastSquares.lean`) is the same result, with a large unbuilt import closure.
  `cov_wlsEstimate` follows the GLS proof, as `Statistics/Regression/OLSCovariance.lean` does
  for OLS, through a general `cov_mulVec_eq` (the covariance of `A Y`). Replace it by the
  PaperLib theorem once `GaussMarkov.lean` is built.
- **WLS as a minimizer**: present, `Matrix.weightedLeastSquares_eq_mul_inv` (PaperLib,
  `LinearAlgebra/Matrix/WeightedLeastSquares.lean`). Not used: the paper uses the closed form.
- **Frisch–Waugh–Lovell**: partial. PaperLib's `Statistics/LinearModel/FrischWaughLovell.lean`
  gives the block-inverse (Schur complement) identities
  `ProbabilityTheory.gramMatrix_inv_fromCols_toBlocks₂₂`, `_toBlocks₁₁`, and
  `gramMatrix_inv_fromCols_partialOrthog_toBlocks₁₁`, the OLS analogue of
  `inv_wlsGram_interceptDesign_*` and of the unweighted-centering lemma. What is missing is the
  `√W` rescaling bridge (`wlsGram X w = gramMatrix (√W X)`), not the Schur identity.
  `ExperimentLib/Papers/LindonHamTingley/FWL.lean` is stated for a general real inner-product
  space (`IsResidual`, `fwl_residual`, `gram_inv_zero_zero_eq_inv_norm_sq`), so a weighted
  inner product on `ℝᴺ` would instantiate it; it lacks that instance, and its Gram-inverse entry
  is only the `(0, 0)` one. `inv_wlsGram_interceptDesign_*` proves the entries directly from
  `Matrix.adjugate_fin_three` and `Matrix.det_fin_three` (Mathlib). Review log as above.
- **Unweighted centering exact when `w_i x_i = 1`**: absent (terms `weighted mean`,
  `Frisch.?Waugh`, `FWL`); new, `wCross_uMean_eq_of_mul_eq_one` and `div_det_uMean_eq_of_mul_eq_one`.
- **Rank-and-group (blocked, one treated per block) assignment**: absent as a design
  (`stratified`, `matched pairs`, `block randomization` found no design-based match).
  Causalean's `Experimentation/DesignBased/ProductBlock.lean` handles independence across blocks
  of a product design, not the count or the marginal probability. New,
  `Statistics/GeoExperiments/Basic.lean`.
- **Geo experiments, ROAS**: absent (`geo(graphic)? experiments?`, `return on ad spend`).

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.VaverKoehler.Paper`: builds, no `sorry`.
- `scripts/axcheck.sh VaverKoehler`: 26 of 26 aliases use only `propext`, `Classical.choice`,
  and `Quot.sound`.
- `scripts/check-outline-coverage.py --require`: every outline label is tagged.
- `tests/test_exact_vaver_koehler_2011.py` (9 tests, exact `Fraction` arithmetic): Equation (4)
  against the `(β_2, β_2)` entry of `(XᵀWX)⁻¹` on random instances with `w_i = 1/y_{i,0}`; the
  entries of Equation (12) on the witness; that the centered fit's `β̂_1` and `β̂_2` are the same
  estimators as those of Equation (1), and the exact variance `15/32` of `β̂_1`; the
  general-weights witness, and that Equation (4) never exceeds the true variance on random
  weights; Equations (8), (13), (14), and (6); the rank-and-group counts; and the Section 4
  arithmetic.
- Review (step 9): re-derivation and back-translation reviews done
  (`~/data/experiment-lib/reviews/vaver-koehler-2011/`); fixes applied, `review := .rederivation`.
- `scripts/check-grades.py --require` and `scripts/check-sketches.py --require`: pass.

## Upstream results used

- Mathlib: `Matrix.inv_def`, `Matrix.adjugate_fin_three`, `Matrix.det_fin_three`,
  `Matrix.adjugate_fin_two`, `Matrix.det_fin_two`, `ProbabilityTheory.covariance_fun_sum_fun_sum`
  and the covariance scaling lemmas.
- PaperLib: none imported (see "Upstream search" for the GLS covariance).

## Statement grades

Written by the step-9 back-translation reviewer, who read only the Lean.

```yaml
- alias: eq_1_design
  label: "Equation (1)"
  grade: matched
  back_translation: |
    For a finite geo type N and vectors y0, delta : N -> R, the N x 3 matrix with row i equal to (1, y0_i, delta_i).
    This is the design matrix of Equation (1), whose columns are the intercept, the pretest response and the ad spend differential.
    No hypotheses.
- alias: eq_1_weights
  label: "Equation (1)"
  grade: matched
  back_translation: |
    For y0 : N -> R, the weight vector w_i = 1 / y0_i (Lean's x/0 = 0 convention applies only at y0_i = 0, which the setting excludes by y_{i,0} > 0).
    These are the paper's weights.
- alias: eq_1_mean
  label: "Equation (1)"
  grade: matched
  back_translation: |
    For every beta in R^3 and geo i, (X beta)_i = beta_0 + beta_1 y0_i + beta_2 delta_i, with X the design above.
    This is the mean of Equation (1); the error term is not part of the statement.
- alias: eq_3
  label: "Equation (3)"
  grade: matched
  back_translation: |
    For a finite set T of geos, numbers gamma_0, gamma_1 and spend vectors s1, s0, the function delta_i = s1_i - (gamma_0 + gamma_1 s0_i) if i in T and 0 otherwise.
    This is Equation (3) with the fitted coefficients of Equation (2) taken as given numbers; nothing is random.
- alias: eq_3_treated
  label: "Equation (3)"
  grade: matched
  back_translation: |
    For i in T, delta_i = s1_i - (gamma_0 + gamma_1 s0_i).
    The first case of Equation (3).
- alias: eq_3_control
  label: "Equation (3)"
  grade: matched
  back_translation: |
    For i not in T, delta_i = 0.
    The second case of Equation (3).
- alias: eq_4
  label: "Equation (4)"
  grade: regularity
  back_translation: |
    Fix a probability space, geos N, y0 > 0 and delta : N -> R, write w_i = 1/y0_i, ybar0 and deltabar for the unweighted means, and rho^2 = [sum w (y0 - ybar0)(delta - deltabar)]^2 / (sum w (y0 - ybar0)^2 * sum w (delta - deltabar)^2).
    Suppose Y_i = b0 + b1 y0_i + b2 delta_i + eps_i with eps_i in L^2, pairwise uncorrelated, Var(eps_i) = sigma^2 y0_i = sigma^2 / w_i.
    If sum w (y0 - ybar0)^2 is nonzero and (1 - rho^2) * sum w (delta - deltabar)^2 is nonzero, then Var of the third WLS coordinate (the estimate of b2, weights w, design 1, y0, delta) equals sigma^2 / ((1 - rho^2) * sum w (delta - deltabar)^2).
    The two nonzero conditions are what the printed denominator presupposes.
    Invertibility of the Gram matrix is derived, not assumed.
- alias: eq_4_general_weights
  label: "Equation (4)"
  grade: side result
  back_translation: |
    For the specific data y0 = (1,1,2,4), delta = (1,0,1,0) and weights w = (1,1,1,2): the (b2,b2) entry of (X'WX)^{-1} for the Equation (1) design equals 46/39, while the right side of Equation (4) with sigma^2 = 1 and these weights and unweighted means equals 20/17.
    It shows that Equation (4) with unweighted means is not a formula for the WLS variance under arbitrary weights; it is not a version of the paper's claim, which has w_i = 1/y_{i,0}.
- alias: eq_5
  label: "Equation (5)"
  grade: matched
  back_translation: |
    For weights w and vectors y0, delta, rho^2 = [sum w (y0 - ybar0)(delta - deltabar)]^2 / (sum w (y0 - ybar0)^2 * sum w (delta - deltabar)^2), with ybar0 and deltabar the unweighted means (1/N) sum.
    Identical to Equation (5); the division-by-zero convention is only a Lean total function and plays no role in the statement.
- alias: eq_6
  label: "Equation (6)"
  grade: matched
  back_translation: |
    For a finite set T, a number Delta and y0, the allocation delta_i = Delta * y0_i / (sum over j in T of y0_j) for i in T and 0 otherwise.
    This is Equation (6) under the reading that the printed unindexed denominator sum runs over T; read over all geos it would be a different function.
    The Lean makes the T reading.
- alias: eq_6_sum
  label: "Equation (6)"
  grade: regularity
  back_translation: |
    If sum over j in T of y0_j is nonzero then the allocation over i in T sums to Delta.
    The nonzero denominator is what the formula presupposes.
    The paper does not print this sum as a claim; it is the meaning of the word aggregate.
- alias: sec5_rankGroup_card
  label: "Section 5, rank-and-group assignment"
  grade: matched
  back_translation: |
    Geos are indexed by pairs (k, r), group k in a finite set K and rank r in Fin M, so there are |K| * M geos and every group has exactly M members.
    For any choice c : K -> Fin M the treated set {(k, c k)} has |K| elements, and |treated| * M = total number of geos.
    So N/M geos are treated, a test fraction 1/M.
    The ranking by y0 is abstracted into the indexing, which loses nothing for a count.
    Divisibility M | N is built in, as the paper's partition into groups of size M presupposes.
- alias: sec5_rankGroup_prob
  label: "Section 5, rank-and-group assignment"
  grade: matched
  back_translation: |
    Among all M^|K| choice functions c : K -> Fin M, the number with c k = r, times M, equals the total number of choice functions.
    So under a uniform independent choice in each group, geo (k, r) is treated with probability exactly 1/M.
    A counting statement, equivalent to the probability claim for the uniform product law the paper's random selection one geo from each group means.
- alias: sec4_cpic
  label: "Section 4, CPIC"
  grade: matched
  back_translation: |
    The real-number identity 1 / (1/3) = 3: one third of an incremental click per dollar is $3 per incremental click.
- alias: sec4_underestimate
  label: "Section 4, CPIC"
  grade: matched
  back_translation: |
    The real-number identity (3 - 2.40) / 3 = 0.2, that is, CPC $2.40 underestimates CPIC $3 by 20% measured relative to CPIC.
- alias: fn2_iac_eq
  label: "Footnote 2"
  grade: regularity
  back_translation: |
    For reals S, cpc, cpic with S nonzero and cpc nonzero, (S / cpic) / (S / cpc) = cpc / cpic.
    With incremental clicks S/CPIC and paid clicks S/CPC, the fraction incremental is CPC/CPIC.
    The two nonzero conditions are presupposed by the ratio.
- alias: fn2_iac
  label: "Footnote 2"
  grade: matched
  back_translation: |
    The identity 2.40 / 3 = 0.8, so IAC = 80% in the example.
- alias: eq_8_counterexample
  label: "Equation (8)"
  grade: counterexample
  back_translation: |
    It is not true for all one-geo data y1, y0, delta, eps and all b0, b1, b2 with y1_i = b0 + b1 y0_i + b2 delta_i + eps_i that y1_i - mean(y1) = b1 (y0_i - mean y0) + b2 (delta_i - mean delta) + eps_i.
    Witness: y0 = delta = 0, beta = 0, eps = 1, y1 = 1, the left side is 0 and the right side is 1.
    This disproves Equation (8) as printed (with the centered y'_{i,0} read as y_{i,0} - ybar_0), whose error term is the uncentered eps_i.
- alias: eq_8_corrected
  label: "Equation (8)"
  grade: repair
  back_translation: |
    If y1_i = b0 + b1 y0_i + b2 delta_i + eps_i for every geo (N nonempty), then y1_i - mean(y1) = b1 (y0_i - mean y0) + b2 (delta_i - mean delta) + (eps_i - mean eps), means being unweighted (1/N) sums.
    The repair replaces eps_i by the centered error eps_i - epsbar.
- alias: eq_10
  label: "Equation (10)"
  grade: regularity
  back_translation: |
    For a design X (n x p), nonzero weights w, X'WX invertible, Y = X b + u with u_i in L^2, pairwise uncorrelated, Var(u_i) = sigma^2 / w_i: Cov(bhat_j, bhat_k) = sigma^2 ((X'WX)^{-1})_{jk} for the WLS estimate bhat = (X'WX)^{-1} X'W Y.
    This is Equation (10) for general X (the paper takes X = the centered design of Equation (9)), with invertibility, which the formula presupposes.
    The law of the errors is the paper's Var = sigma^2 / w_i reading.
- alias: eq_10_geo
  label: "Equation (10)"
  grade: regularity
  back_translation: |
    For the design of Equation (1) (columns 1, y0, delta), y0 > 0, weights 1/y0, X'WX invertible, Y_i = b0 + b1 y0_i + b2 delta_i + eps_i with uncorrelated L^2 errors of variance sigma^2 y0_i: Cov(bhat_j, bhat_k) = sigma^2 ((X'WX)^{-1})_{jk}.
    Equation (10) for the model actually fit, with invertibility presupposed.
    It is not the paper's use of Equation (10) on the centered design of Equation (9).
- alias: eq_12_counterexample
  label: "Equation (12)"
  grade: counterexample
  back_translation: |
    For y0 = (1,1,2,4), delta = (1,0,1,0), w = (1,1,1/2,1/4) the (b1,b1) entry of the inverse of the Equation (1) Gram matrix is 15/32, while the (1,1) entry of the inverse of the Gram matrix of the unweighted-centered two-column design is 11/32.
    Combined with eq_10_geo, the true Var(bhat_1) is sigma^2 * 15/32, but the printed Equation (12) matrix gives 11/32.
    This shows the printed matrix is not the covariance of the Equation (1) estimates.
    The Lean states the matrix entries; the link to the variance is eq_10_geo.
- alias: eq_12_corrected
  label: "Equation (12)"
  grade: repair
  back_translation: |
    For y0 > 0, N nonempty, with D = S_xx S_dd - S_xd^2 (weighted-mean cross moments) nonzero: the (delta, delta) entry of the inverse of the unweighted-centered Gram matrix equals the (b2,b2) entry of (X'WX)^{-1} for the Equation (1) design, and the (y0, delta) entries agree likewise.
    So the var(b2) and cov(b1, b2) entries of Equation (12) are right; the var(b1) entry is not claimed.
- alias: eq_13
  label: "Equation (13)"
  grade: matched
  back_translation: |
    For any n x 2 matrix X with columns a, b and any weights w, the (2,2) entry of (X'WX)^{-1} equals sum w a^2 / ((sum w a^2)(sum w b^2) - (sum w a b)^2), with Lean's x/0 = 0 (both sides 0 when singular).
    The paper's Equation (13) is this with a = y', b = delta'.
    No hypotheses, so the statement is a bit more general.
- alias: eq_14
  label: "Equation (14)"
  grade: repair
  back_translation: |
    For nonzero reals a, b and any c: a b (1 - c^2 / (a b)) = a b - c^2.
    With a = sum w y'^2, b = sum w delta'^2, c = sum w y' delta' and rho^2 = c^2/(a b), this is the identity with factor (1 - rho^2).
    The printed Equation (14) has (1 - rho)^2, a different expression; the Lean states the corrected identity, as an abstract algebraic fact not tied to rhoSq.
- alias: eq_14_printed
  label: "Equation (14)"
  grade: counterexample
  back_translation: |
    It is not true for all reals a, b, c (a, b nonzero) that a b (1 - c / sqrt(a b))^2 = a b - c^2.
    At a = b = 1, c = 1/2 the left is 1/4 and the right is 3/4.
    With rho = c/sqrt(ab) this is the printed Equation (14) with (1 - rho)^2, which therefore fails.
```

## Proof sketches

Written by the step-9 re-derivation reviewer. Equations (2) and (7), "Section 5, half width" and
"Section 5, empirical claims" have no sketch (not formalized).

```yaml
- label: "Equation (1)"
  sketch: |
    `geoDesign y₀ δ` is `interceptDesign y₀ δ`, the matrix with rows `(1, y_{i,0}, δ_i)`, and
    `geoWeights y₀` is `i ↦ (y_{i,0})⁻¹`. The only proof is `geoDesign_mulVec`: unfolding the
    matrix-vector product over `Fin 3` and `ring` give `(Xβ)_i = β₀ + β₁ y_{i,0} + β₂ δ_i`. The
    weights are `1/y_{i,0}` only for positive `y_{i,0}` (Lean's `0⁻¹ = 0` is never used), and the
    error law `Var(ε_i) = σ²/w_i = σ² y_{i,0}` is not part of the definition; it enters as the
    hypothesis `hε_cov` of Equations (4) and (10).
- label: "Equation (3)"
  sketch: |
    `spendDifferential T γ₀ γ₁ s₁ s₀ i` is `if i ∈ T then s₁ i - (γ₀ + γ₁ * s₀ i) else 0`, taking the
    fitted coefficients of Equation (2) as given numbers. `spendDifferential_of_mem` and
    `spendDifferential_of_not_mem` are `simp` with the membership hypothesis, so the two branches of
    the printed prescription are exactly the two lemmas.
- label: "Equation (4)"
  sketch: |
    The variance of `β̂₂` is `σ² ((XᵀWX)⁻¹)₂₂` by `cov_geo_wlsEstimate` (Equation (10)). For the
    intercept design, `inv_wlsGram_interceptDesign_two_two` (adjugate of a 3 by 3 matrix) writes this
    entry as `S_xx / (S_xx S_dd - S_xd²)` with cross moments about the weighted means `Σ w a / Σ w`.
    When `w_i y_{i,0} = 1`, the sums `Σ w y₀ = N`, `Σ w y₀² = Σ y₀`, `Σ w y₀ δ = Σ δ` make the
    cross moments about the unweighted means `ȳ₀`, `δ̄` a common multiple `k = ȳ₀ Σ w / N` of the
    weighted ones in `S_xx`, `S_xd` and in the determinant (`wCross_uMean_eq_of_mul_eq_one`), so
    the ratio is unchanged (`div_det_uMean_eq_of_mul_eq_one`). The last step is the algebra
    `S_xx/(S_xx S_dd - S_xd²) = 1/((1 - ρ²) S_dd)` (`div_det_eq_inv_one_sub_rhoSq`), and the
    hypotheses `hxx`, `hden` give the nonzero determinants. The Lean route goes through the
    full-design inverse and does not use the Appendix's centered model (Equations (8) and (12)),
    which is the step that fails for general weights (`eq4_general_weights_counterexample`:
    weights `(1, 1, 1, 2)` give `46/39` against `20/17`).
- label: "Equation (5)"
  sketch: |
    `rhoSq w y₀ δ` is the definition `wCross w y₀ δ ȳ₀ δ̄ ^ 2 / (wCross w y₀ y₀ ȳ₀ ȳ₀ * wCross w δ δ δ̄ δ̄)`
    with unweighted means (`uMean`). It has no proof of its own; `eq14` is its algebraic
    consequence and `var_wlsEstimate_beta2_eq_eq4` unfolds it. With Lean's `x / 0 = 0` it is `0`
    when a denominator vanishes, a case the theorems exclude by hypothesis.
- label: "Equation (6)"
  sketch: |
    `propAllocation T Δ y₀ i` is `Δ * (y₀ i / Σ_{j ∈ T} y₀ j)` on `T` and `0` off it, reading the
    unindexed sum of the paper as the sum over the treatment geos. `sum_propAllocation` rewrites
    each term on `T`, pulls the constant `Δ / Σ_T y₀` out of the sum, and uses
    `Σ_T y₀ / Σ_T y₀ = 1`, which needs `Σ_T y₀ ≠ 0`. With the sum over all geos instead, the
    allocations would add up to `Δ Σ_T y₀ / Σ y₀` (the mirror checks this); the note records why
    the first reading was chosen.
- label: "Section 5, rank-and-group assignment"
  sketch: |
    Geos are indexed by `(k, r)`, group `k` and rank `r < M` within the group, and a choice
    `c : κ → Fin M` treats `(k, c k)` in each group. `card_rankGroupTreated`: `k ↦ (k, c k)` is
    injective (its first coordinate is `k`), so `#treated = #groups`, and
    `#groups * M = #(κ × Fin M) = N`, a test fraction `1/M`. `card_rankGroup_choices_mem`: the
    choices with `c k = r` are counted by `Fintype.card_filter_piFinset_const_eq_of_mem` as
    `M ^ (#κ - 1)`, and multiplying by `M` gives `M ^ #κ`, the number of equally likely
    assignments; so each geo is treated with probability `1/M`. The ranking by `y_{i,0}` only fixes
    the indexing and plays no role in the counts.
- label: "Section 4, CPIC"
  sketch: |
    Both statements are numerical identities closed by `norm_num`: `1 / (1/3) = 3` (one third of
    an incremental click per dollar is a cost of `$3` per incremental click) and
    `(3 - 2.40) / 3 = 0.2` (a reported CPC of `$2.40` underestimates the CPIC by 20%, reading
    "underestimates by 20%" as the relative error `(CPIC - CPC)/CPIC`).
- label: "Footnote 2"
  sketch: |
    For spend `S ≠ 0` and `CPC ≠ 0`, the paid clicks are `S/CPC` and the incremental clicks are
    `S/CPIC`, and `footnote2_iac_eq` shows `(S/CPIC)/(S/CPC) = CPC/CPIC` by `field_simp` (the case
    `CPIC = 0` is both sides `0` by `simp`). `footnote2_iac` is `norm_num` on `2.40/3 = 0.8`.
    The definition `IAC = CPC/CPIC` itself is taken from Chan et al. (2011) as cited.
- label: "Equation (8)"
  sketch: |
    `eq8_corrected` sums `y_{i,1} = β₀ + β₁ y_{i,0} + β₂ δ_i + ε_i` over the geos, divides by `N`
    to get `ȳ₁ = β₀ + β₁ ȳ₀ + β₂ δ̄ + ε̄`, and subtracts: the intercept cancels and the centered
    model has error `ε_i - ε̄`, not `ε_i` (`field_simp; ring`). The printed identity fails
    whenever `ε̄ ≠ 0` (`eq8_counterexample`: one geo, `y₀ = δ = 0`, `β = 0`, `ε = 1`, so the centered
    response is `0`, not `1`). The failing step matters because the errors `ε_i - ε̄` are
    correlated and no longer have covariance `σ² W⁻¹`, so Equation (10) does not apply to the
    centered model; the Lean proof avoids the centered model for Equation (4) and uses it only to
    refute the entries of Equation (12).
- label: "Equation (10)"
  sketch: |
    `cov_wlsEstimate` writes `β̂ = A Y` with `A = (XᵀWX)⁻¹XᵀW` (`wlsMap`). `Y = Xβ + u` differs from
    `u` by a constant, so `Cov(Y_i, Y_j) = σ² / w_i` on the diagonal and `0` off it;
    `cov_mulVec_eq` (from `covariance_fun_sum_fun_sum`) gives `Cov(β̂) = A (σ² W⁻¹) Aᵀ`, and
    `wlsMap_mul_cov_mul_transpose` collapses it to `σ² (XᵀWX)⁻¹` using `W W⁻¹ W = W` and
    `(XᵀWX)⁻¹ (XᵀWX) = 1`. `cov_geo_wlsEstimate` specializes to the design of Equation (1) and
    `Var(ε_i) = σ² y_{i,0} = σ² / w_i`. This is the GLS covariance with `Ω = σ² W⁻¹`, proved
    directly in the style of PaperLib's `cov_glsEstimator` rather than imported from it.
- label: "Equation (12)"
  sketch: |
    For the centered Gram matrix, `inv_wlsGram_two_one_one` and `inv_wlsGram_two_zero_one` give the
    `(β₂, β₂)` and `(β₁, β₂)` entries as `S_xx,u/D_u` and `-S_xd,u/D_u` with cross moments about
    the unweighted means. When `w_i y_{i,0} = 1` these equal the weighted-mean versions
    (`div_det_uMean_eq_of_mul_eq_one`), which are the same entries of the inverse of the full
    Gram matrix of Equation (1) (`inv_wlsGram_interceptDesign_two_two`, `_one_two`): this is
    `eq12_corrected`. The `(β₁, β₁)` entry is `S_dd,u/D_u` against `S_dd,w/D_w`, and the unweighted
    `S_dd,u` is not a multiple of the weighted one; for `y₀ = (1, 1, 2, 4)`, `δ = (1, 0, 1, 0)`,
    `w = 1/y₀`, `norm_num` evaluates them to `11/32` and `15/32` (`eq12_var_beta1_counterexample`).
    The printed matrix is the covariance of the centered no-intercept fit, whose errors are not
    those of Equation (1) (the step of Equation (8)); the repair keeps the two entries Equation (4)
    needs.
- label: "Equation (13)"
  sketch: |
    `inv_wlsGram_two_one_one` unfolds `Matrix.inv_def` for the symmetric 2 by 2 matrix
    `[[a, b], [b, c]]` with `a = Σ w x₀²`, `b = Σ w x₀ x₁`, `c = Σ w x₁²`: the adjugate has
    `(2, 2)` entry `a` and the determinant is `a c - b²`, so the entry is `a / (a c - b²)`. The
    statement is for any two-column design and holds also when the determinant is `0` (both sides
    are `0` in Lean). Instantiated at the centered design, `sums_centeredDesign` identifies `a`,
    `b`, `c` with the sums printed in Equation (13).
- label: "Equation (14)"
  sketch: |
    With `a = Σ w y'²`, `b = Σ w δ'²`, `c = Σ w y' δ'` and `ρ² = c²/(a b)` (Equation (5)),
    `eq14` is `a b (1 - c²/(a b)) = a b - c²` by `field_simp`, given `a, b ≠ 0`; substituting it in
    Equation (13) gives `a/(a b - c²) = 1/(b (1 - ρ²))`, which is Equation (4)
    (`div_det_eq_inv_one_sub_rhoSq`). The printed left side has `(1 - ρ)²`, and
    `(1 - ρ)² = 1 - ρ²` only for `ρ ∈ {0, 1}`; `eq14_printed_counterexample` takes `a = b = 1`,
    `c = ρ = 1/2`, where the left side is `1/4` and the right side `3/4`. The next line of the
    paper uses `1 - ρ²`, so the slip is a typo.
```
