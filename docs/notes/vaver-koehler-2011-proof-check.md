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
3. **Equation (8)** (nit, verified). Centering Equation (1) by unweighted means gives
   `y'_{i,1} = β_1 y'_{i,0} + β_2 δ'_i + (ε_i - ε̄)`, not `+ ε_i`; the error of the centered model
   is `ε_i - ε̄`, whose covariance is not `σ_ε² W⁻¹`. This is the source of finding 1. The
   definition line also prints `y'_{i,0} = y_{i,1} - ȳ_0` for `y_{i,0} - ȳ_0` (p. 7).
4. **Equation (14)** (nit). Printed with `(1 - ρ_{yδ})²` on the left (p. 7); the identity holds
   with `(1 - ρ²_{yδ})`, the factor in Equation (4), and fails as printed. Equation (12)'s upper
   right entry prints `δ'_1` for `δ'_i` (p. 7).
5. **Equation (4)** (nit). "where `σ_ε` is the residual variance" (p. 5): `σ_ε²` is the residual
   variance; the display uses `σ_ε²`.
6. **Equation (6)** (nit). The sum `Σ_i y_{i,0}` has no index set (p. 6). Read as the sum over
   the treatment geos, so that the geo-level differentials add up to the hypothesized aggregate
   `Δ`; summing over all geos would make them add up to `Δ` times the treated share of `y_0`.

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
        evidence: "Delta is called the aggregate ad spend differential, and only treatment geos have a differential"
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
    readings: []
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

### 3. Equation (8): the error term (nit)

Printed (p. 7): `y'_{i,1} = β_1 y'_{i,0} + β_2 δ'_i + ε_i`. Subtracting the unweighted mean of
Equation (1) gives `+ (ε_i - ε̄)`; the intercept cancels. The printed identity fails whenever
`ε̄ ≠ 0` (`eq8_counterexample`); the corrected identity is `eq8_corrected`. The definition
`y'_{i,0} = y_{i,1} - ȳ_0` is a typo for `y_{i,0} - ȳ_0`. Severity nit: the slip in the error term
is what makes Equation (12) wrong in its first entry, but the paper's conclusion, Equation (4),
survives.

### 4. Equation (14): `(1 - ρ)²` for `(1 - ρ²)` (nit)

Printed (p. 7) with `(1 - ρ_{yδ})²`. With `(1 - ρ²_{yδ})` it is an identity by Equation (5)
(`eq14`; the printed form fails, `eq14_printed_counterexample`), and substituting it into Equation (13) gives Equation (4). As printed it is false
whenever `ρ ∉ {0, 1}`. A proof-step typo corrected by the next line's use: verdict `asStated`,
severity nit.

### 5. Equation (4): "`σ_ε` is the residual variance" (nit)

The display has `σ_ε²`; `σ_ε` is the residual standard deviation. Nit.

### 6. Equation (6): the index set of the sum (nit)

`Σ_i y_{i,0}` has no range (p. 6). Read as the sum over `T`, `Σ_{i ∈ T} δ_i = Δ`
(`sum_propAllocation`); over all geos it would be `Δ Σ_T y_0 / Σ y_0`. The word "aggregate"
settles it. Nit.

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

## What is formalized

| Label | Lean | Verdict | Severity |
|---|---|---|---|
| Equation (1) | `geoDesign`, `geoWeights`, `geoDesign_mulVec` | asStated | none |
| Equation (3) | `spendDifferential`, `spendDifferential_of_mem`, `spendDifferential_of_not_mem` | asStated | none |
| Equation (4) | `var_wlsEstimate_beta2_eq_eq4`, `eq4_general_weights_counterexample` (side) | asStated | nit |
| Equation (5) | `rhoSq` | asStated | none |
| Equation (6) | `propAllocation`, `sum_propAllocation` | asStated | nit |
| Equation (8) | `eq8_counterexample`, `eq8_corrected` | corrected | nit |
| Equation (10) | `cov_wlsEstimate`, `cov_geo_wlsEstimate` | asStated | none |
| Equation (12) | `eq12_var_beta1_counterexample`, `eq12_corrected` | corrected | minor |
| Equation (13) | `inv_wlsGram_two_one_one` | asStated | none |
| Equation (14) | `eq14`, `eq14_printed_counterexample` (side) | asStated | nit |
| Section 5, rank-and-group assignment | `card_rankGroupTreated`, `card_rankGroup_choices_mem` | asStated | none |
| Section 4, CPIC | `section4_cpic`, `section4_underestimate` | asStated | none |
| Footnote 2 | `footnote2_iac_eq`, `footnote2_iac` | asStated | none |

## What is not formalized, and why

- **Equation (2)**: a WLS fit on the control geos. It enters Equation (3) only through its fitted
  coefficients, which the Lean takes as given; there is no claim about it to prove.
- **Equation (7)**: an approximation of `σ_ε` by the residual variance of a reduced model on
  pseudo data. It is a heuristic with no exact claim.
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

- **WLS covariance `σ²(XᵀWX)⁻¹`** (Equation (10)): present, not imported.
  `ProbabilityTheory.cov_glsEstimator` (PaperLib, `Statistics/LinearModel/
  GeneralizedLeastSquares.lean`) and `PaperLib.ProbabilityTheory.estimatorCov_glsEstimate`
  (`Statistics/LinearModel/GaussMarkov.lean`) give the GLS covariance, and WLS is GLS with
  `Ω = σ² W⁻¹`. Neither module is built in this project, and their imports pull in unbuilt and
  unported TauCeti and PaperLib modules (`FisherSnedecor.ChiSquared`, `Uniform.Sphere.Basic`,
  `Bayesian.UniversalKriging`); with the machine under memory pressure we did not build them.
  `cov_wlsEstimate` follows the proof of `cov_glsEstimator`, as `Statistics/Regression/
  OLSCovariance.lean` already does for OLS, through a general `cov_mulVec_eq` (the covariance
  of `A Y`). Replace it by the PaperLib theorem once those modules are built.
- **WLS as a minimizer**: present, `Matrix.weightedLeastSquares_eq_mul_inv` (PaperLib,
  `LinearAlgebra/Matrix/WeightedLeastSquares.lean`). Not used: the paper uses the closed form.
- **Frisch–Waugh–Lovell**: partial. PaperLib's `Statistics/LinearModel/FrischWaughLovell.lean`
  and `ExperimentLib/Papers/LindonHamTingley/FWL.lean` are for OLS (unweighted residual makers);
  no weighted version, and no closed form of the inverse Gram entries for an intercept and two
  regressors. `inv_wlsGram_interceptDesign_*` proves these entries directly from
  `Matrix.adjugate_fin_three` and `Matrix.det_fin_three` (Mathlib).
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
- Review (step 9): not yet done.

## Upstream results used

- Mathlib: `Matrix.inv_def`, `Matrix.adjugate_fin_three`, `Matrix.det_fin_three`,
  `Matrix.adjugate_fin_two`, `Matrix.det_fin_two`, `ProbabilityTheory.covariance_fun_sum_fun_sum`
  and the covariance scaling lemmas.
- PaperLib: none imported (see "Upstream search" for the GLS covariance).
