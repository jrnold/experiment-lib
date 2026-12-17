# Proof check: Ting and Hung, "On the Limits of Regression Adjustment" (arXiv:2311.17858v1)

Source: arXiv 2311.17858v1 (2023), an extended abstract for CODE 2023. LaTeX source at
`~/data/experiment-lib/papers/2311.17858/src/code-5pp.tex` (with `code-5pp.bbl` and
`papers.bib`). Licence CC BY 4.0. Linear issue JRN-751.

Read from: LaTeX source

Reviewed 2026-12-17 by independent Sonnet reviewers (step 9): a re-derivation from the LaTeX
source with an upstream re-search, and a back-translation of every tagged statement from the
Lean alone. Their fixes are applied below; the statement grades and proof sketches are theirs.

The paper numbers one assumption (Assumption 1) and one theorem (Theorem 1). Four unnumbered
claims with mathematical content are also in scope: the variance comparison displayed in
Section 2 with its "50%" reading, the "29%" confidence-interval figure of Section 1, and the
factors `1 − ρ²` of basic and `1 − τ²` of advanced regression adjustment in Section 3. The last
was added as its own outline entry at review, when the alias for it was moved off the basic
factor's label.

## Summary

Theorem 1 is true as stated, under the reading the paper's own proof fixes: "best covariate"
means that among all combinations `aX + bY_pre` the signed correlation with `Y_post` is largest
at `(a, b) = (1, 0)`. It is proved in Lean on the correlation entries (any law) and for a user
drawn from a finite population, with `ρ < 1` so that the ratio is defined. The Section 2 display
and its "50%" reading follow, and so does the claim that advanced adjustment does nothing when
`ρ = 0` (in fact `τ² ≤ ρ`). The bound is sharp: equality holds whenever `σ = τ`. The findings,
all verified in Lean and in the mirror test:

1. **Theorem 1, proof step (minor).** The last step, `τ² ≤ στ = ρ`, multiplies Assumption 1
   (`τ ≤ σ`) by `τ`, which needs `τ ≥ 0`. The proof uses only the first-order conditions of the
   optimization, and those do not give `τ ≥ 0`: at `(σ, τ, ρ) = (−3/5, −4/5, 12/25)` they hold,
   `τ ≤ σ` and `0 ≤ ρ < 1`, yet `τ² = 16/25 > στ = 12/25` and the bound fails
   (`225/481 < 25/37`). Maximality itself gives `τ ≥ 0` at once (the point `(−1, 0)` is
   feasible), so one sentence repairs the proof.
2. **Theorem 1, reading of "best" (minor, same finding).** Regression adjustment by `X` and by
   `−X` is the same, and the paper itself measures a covariate by `1 − τ²`, so "best for
   regression adjustment" invites the sign-free reading (largest squared correlation). Under it
   the theorem is false: the configuration above is realized by four equally likely users, `X`
   leaves the smallest adjusted variance of any combination of `X` and `Y_pre`, Assumption 1
   holds, and the bound fails. The repair is to orient `X` so that `τ ≥ 0`, or to read
   Assumption 1 with absolute values, `|τ| ≤ |σ|`; both are proved.
3. **Theorem 1, printed Lagrangian (nit).** The proof writes the constraint as
   `a² + b² − 2abσ − 1`; the variance of `aX + bY_pre` is `a² + b² + 2abσ`. With the printed sign
   the first-order conditions give `ρ = −στ`; the next line, `ρ − 2σλ = 0`, is the derivative of
   the correct constraint, so the slip does not propagate.
4. **Section 1, "at most an additional 29%" (nit).** The sharp figure is
   `1 − 1/√2 = 29.29%`, a supremum approached as `ρ → 1` and never attained; narrowings between
   29% and 29.29% occur: at `σ = τ = 220/221` the interval narrows by a further 29.13%. "About
   29%" is right; "at most 29%" is a rounding slip.
5. **`ρ < 1` (remark, not a failure).** Section 2 allows `ρ ∈ [0, 1]`, but at `ρ = 1` the ratio
   is `0/0`, undefined (the case occurs, for example when `X = Y_pre = Y_post`). Theorem 1
   presupposes `ρ < 1`, and the Lean statements of the ratio assume it. The multiplied-out
   display of Section 2, its "50%" form and the interval-width bound need no such hypothesis.

The triage entry listed four suspected gaps. The first (`τ ≥ 0`) is finding 1. The second, that
the Lagrange condition needs `|σ| < 1`, is not a gap: the constraint gradient at `(1, 0)` is
`(2, 2σ) ≠ 0` for every `σ`, and the Lean proof of `ρ = στ` uses no bound on `σ`. The third
(`ρ < 1`) is finding 5. The fourth is right: maximizing over the span of `X` and `Y_pre` gives
`ρ = στ` and `τ ≥ 0`, and conversely (`isBestCorr_iff`, for `σ² ≤ 1`, which holds for any
correlation).

## Paper outline

```yaml
estimand: "the ratio (1 - \\tau^2)/(1 - \\rho^2) of the variance of the advanced regression-adjusted estimator to that of the basic one, where \\tau = cor(X, Y_post) and \\rho = cor(Y_pre, Y_post)"
settings:
  sampled-user:
    random: "the user drawn at random from the population; X, Y_pre and Y_post are that user's covariate, pre-experiment metric and post-experiment metric"
    fixed: "the population of users and each user's values of X, Y_pre and Y_post; the sampling law"
    law: "a randomly sampled user, so the correlations are population correlations under the sampling law; nothing beyond second moments is used"
    results: ["Assumption 1", "Theorem 1", "Section 2, variance comparison", "Section 1, confidence-interval width", "Section 3, basic adjustment factor", "Section 3, advanced adjustment factor"]
results:
  - label: "Section 3, basic adjustment factor"
    kind: "result"
    source: "cited: deng2013 (CUPED) and lin2013 (regression adjustment)"
    statement: |
      Suppose $\Ypre$ and $\Ypost$ are the pre-experiment and post-experiment values in the goal
      metric of a randomly sampled user. Then the basic regression adjustment reduces the
      variance of the estimated average treatment effect by
      \[ \frac{\var(\hat\delta_{\text{basic r.a.}})}{\var(\hat\delta_{\text{original}})}
         = 1 - \rho^2 = 1 - \cor(\Ypre, \Ypost)^2. \]
    inherits: []
    depends_on: []
    readings:
      - choice: "what var(\\hat\\delta) denotes when no estimator or sample size is defined"
        reading: "the variance of the outcome the estimator averages: Y_post for the original estimator, and the residual Y_post - \\theta^* Y_pre with the variance-minimizing \\theta^* for regression adjustment; the estimator variances share the factor 1/n, so their ratio is the ratio of these variances"
        evidence: "the introduction describes regression adjustment as regressing the goal metric on pre-experiment features to reduce the variance; the factor 1 - \\rho^2 is exactly the minimal residual variance of CUPED (Deng et al. 2013)"
  - label: "Section 3, advanced adjustment factor"
    kind: "result"
    source: "own"
    statement: |
      The variance reduction from advanced regression adjustment is $1 - \tau^2$, so the relative
      variance reduction compared to basic regression adjustment is given by
      $(1 - \tau^2) / (1 - \rho^2)$.
    inherits: []
    depends_on: ["Section 3, basic adjustment factor"]
    readings:
      - choice: "what 'variance reduction from advanced regression adjustment' measures"
        reading: "the ratio var(Y_post - \theta^* X)/var(Y_post), with the variance-minimizing coefficient \theta^* for the covariate X, as for the basic adjustment"
        evidence: "the sentence follows the basic factor 1 - \rho^2 = 1 - cor(Y_pre, Y_post)^2 and replaces Y_pre by X, with \tau = cor(X, Y_post)"
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      The correlation between $X$ and $\Ypost$ is at most the correlation between $X$ and
      $\Ypre$. In other words, $\tau \le \sigma$.
    inherits: []
    depends_on: []
    readings:
      - choice: "signed or absolute correlations"
        reading: "signed: cor(X, Y_post) \\le cor(X, Y_pre), that is \\tau \\le \\sigma"
        evidence: "the assumption says 'in other words, \\tau \\le \\sigma' with \\sigma, \\tau the entries of the correlation matrix (eq:cor-mat)"
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      Suppose $X$ is the best possible covariate for regression adjustment. Under
      \Cref{asm:main}, we have
      \[ \frac{1 - \tau^2}{1 - \rho^2} \ge \frac{1}{1+\rho}. \]
      [Setup before it: the correlation matrix of $(X, \Ypre, \Ypost)$ is
      $\begin{pmatrix} 1 & \sigma & \tau \\ \sigma & 1 & \rho \\ \tau & \rho & 1 \end{pmatrix}$,
      and $\rho \in [0, 1]$ (Section 2).]
    inherits: ["Assumption 1"]
    depends_on: ["Assumption 1", "Section 3, basic adjustment factor", "Section 3, advanced adjustment factor"]
    readings:
      - choice: "what 'the best possible covariate for regression adjustment' quantifies over and in what sense it is best"
        reading: "among all linear combinations aX + b Y_pre with positive variance, the signed correlation with Y_post is largest at (a, b) = (1, 0)"
        evidence: "the proof's first sentence: 'the maximum correlation between Y_post and any linear combination in form of aX + bY_pre must be attained at (a, b) = (1, 0)', and the optimization problem maximizes cov(aX + bY_pre, Y_post) subject to var(aX + bY_pre) = 1, which is signed"
      - choice: "the range of \\rho"
        reading: "\\rho \\lt 1, so that 1 - \\rho^2 is not zero"
        evidence: "Section 2 states \\rho \\in [0, 1]; at \\rho = 1 the left side is 0/0, so the ratio presupposes \\rho \\lt 1. \\rho \\ge 0 is not needed: under the best-covariate reading it follows"
      - choice: "what is random"
        reading: "X, Y_pre and Y_post are statistics of one user drawn from a population by a sampling law; formalized on a finite population with sampling weights"
        evidence: "Section 3: 'a randomly sampled user'; only the correlation matrix (eq:cor-mat) enters, and the parameter-level form of the theorem covers every law"
  - label: "Section 2, variance comparison"
    kind: "result"
    source: "own"
    statement: |
      Under a reasonable assumption (\Cref{asm:main}) that we cannot predict the goal metric in
      the post-experiment period any better than in the pre-experiment period, we show that this
      ``safe'' form of advanced regression adjustment is limited in further variance reduction.
      Specifically,
      \[ \var(\hat\delta_{\text{advanced r.a.}}) \ge \frac{1}{1 + \rho}
         \var(\hat\delta_{\text{basic r.a.}}). \]
      In particular, when basic regression adjustment is very effective ($\rho \approx 1$),
      advanced regression adjustment via feature engineering can only reduce it further by
      $50\%$; when basic regression adjustment is not effective ($\rho \approx 0$), advanced
      regression adjustment will not be effective either.
    inherits: ["Assumption 1"]
    depends_on: ["Theorem 1", "Section 3, basic adjustment factor", "Section 3, advanced adjustment factor"]
    readings:
      - choice: "what var(\\hat\\delta_{advanced r.a.}) denotes"
        reading: "the minimal residual variance of Y_post adjusted by the best covariate X, var(Y_post)(1 - \\tau^2), as for the basic adjustment"
        evidence: "Section 3: 'The variance reduction from advanced regression adjustment is 1 - \\tau^2'"
      - choice: "'can only reduce it further by 50%'"
        reading: "the ratio var(advanced)/var(basic) is at least 1/2 whatever \\rho \\in [0, 1)"
        evidence: "1/(1 + \\rho) \\ge 1/2 for \\rho \\le 1, which is what the display gives"
  - label: "Section 1, confidence-interval width"
    kind: "result"
    source: "own"
    statement: |
      The maximum reduction in variance is $50\%$ in \Cref{thm:main}, or equivalently, the
      confidence interval width can be reduced by at most an additional $29\%$.
    inherits: ["Assumption 1"]
    depends_on: ["Theorem 1"]
    readings:
      - choice: "how a variance ratio becomes a width ratio"
        reading: "the width is proportional to the standard deviation, so the width ratio is the square root of the variance ratio, at least 1/\\sqrt{2}, and the further reduction is at most 1 - 1/\\sqrt{2}"
        evidence: "Wald intervals have width proportional to the standard error; 1 - 1/\\sqrt 2 = 0.2929 is the only reading that gives 29%"
symbols:
  - name: "\\sigma, \\tau, \\rho"
    meaning: "cor(X, Y_pre), cor(X, Y_post) and cor(Y_pre, Y_post), the entries of the correlation matrix (eq:cor-mat) in Section 3"
  - name: "var(\\hat\\delta_{...})"
    meaning: "the variance of the average-treatment-effect estimator; read as the variance of the outcome it averages (Y_post, or Y_post minus its optimal regression on the covariate), since the factor 1/n cancels in every ratio the paper uses"
```

## Findings

### F1 (minor). Theorem 1: the step `τ² ≤ στ` needs `τ ≥ 0`, which the proof never derives

Printed: "Finally, we have `τ² ≤ στ = ρ`", after the first-order conditions `τ − 2λ = 0` and
`ρ − 2σλ = 0` give `ρ = στ`. From `τ ≤ σ` one gets `τ² ≤ στ` only when `τ ≥ 0`. The first-order
conditions hold at every critical point, minima included, and allow `τ < 0`:
`foc_counterexample` shows that at `(σ, τ, ρ) = (−3/5, −4/5, 12/25)` both conditions hold with
`λ = −2/5`, `τ ≤ σ`, `0 ≤ ρ < 1`, and both `τ² ≤ στ` and the conclusion fail. There `(1, 0)` is
the minimizer of the objective. What is true: if `(1, 0)` is the maximizer, as the theorem's
hypothesis says, then `τ ≥ 0` because `(−1, 0)` is feasible and gives `−τ ≤ τ`
(`IsBestCorr.nonneg`), and the theorem follows (`ratio_bound`, `theorem_1`). The theorem is true
and the proof needs one more sentence, so the verdict is `asStated` with severity `minor`.
Checked in Lean (`foc_counterexample`, `IsBestCorr.nonneg`) and in the mirror test
(`test_sign_counterexample`).

### F2 (minor, part of the same label). Under the sign-free reading of "best", Theorem 1 is false

Regression adjustment by `X` and by `−X` gives the same estimator, and the paper measures a
covariate by its variance reduction `1 − τ²`, which ignores the sign. Read so, "best" means that
`X` leaves the smallest adjusted variance among all combinations `aX + bY_pre`
(`IsBestForAdjustment`), equivalently the largest squared correlation with `Y_post`
(`isBestForAdjustment_iff`). The paper's proof settles the reading the other way (it maximizes
the signed covariance), so the theorem is graded under the signed reading; but the sign-free
reading is the natural one for the stated purpose, and under it the theorem fails on a genuine
instance. `sign_counterexample` takes four equally likely users with
`X = −(4/5)e₁ + (3/5)e₂`, `Y_post = e₁`, `Y_pre = (12/25)e₁ − (9/25)e₂ + (4/5)e₃` for the
orthonormal centred vectors `e₁ = (1, 1, −1, −1)`, `e₂ = (1, −1, 1, −1)`, `e₃ = (1, −1, −1, 1)`.
Then `σ = −3/5`, `τ = −4/5`, `ρ = 12/25`; `X` is best for adjustment; Assumption 1 holds; and
`(1 − τ²)/(1 − ρ²) = 225/481 < 25/37 = 1/(1 + ρ)`. The covariate `−X` is just as good and
violates Assumption 1 (`4/5 > 3/5`), so the assumption is only meaningful once `X` is oriented
with `τ ≥ 0`. With `|τ| ≤ |σ|` in place of `τ ≤ σ`, and `0 ≤ ρ < 1`, the bound holds under the
sign-free reading (`ratio_bound_sq`). Checked in Lean and in the mirror test, which also checks
by brute force over a grid of `(a, b)` that `X` maximizes the squared correlation.

The paper's own discussion of Assumption 1 supports the sign-free reading of the assumption:
TeX lines 130 to 134 motivate it as our ability to predict `Y_post` being no better than our
ability to predict `Y_pre`, which is a statement about predictability, `|τ| ≤ |σ|`. Under either
consistent reading the theorem holds (signed "best" with `τ ≤ σ`: `ratio_bound`; sign-free "best"
with `|τ| ≤ |σ|`: `ratio_bound_sq`); only the mixed reading, sign-free "best" with the signed
`τ ≤ σ`, fails. So F2 is a caveat about reading the paper, folded into the label's `minor`, not a
second error.

### F3 (nit). Theorem 1: sign slip in the printed Lagrangian

Printed: "maximize `(aτ + bρ) − λ(a² + b² − 2abσ − 1)`". With the correlation matrix (1),
`var(aX + bY_pre) = a² + b² + 2abσ`. The printed Lagrangian's `b`-derivative at `(1, 0)` is
`ρ + 2σλ`, which with `τ = 2λ` gives `ρ = −στ` (`printed_lagrangian_foc`); the paper's next line
`ρ − 2σλ = 0` is the derivative for the correct sign, so the conclusion `ρ = στ` is right. Checked
with sympy while refereeing and in `test_lagrangian_signs`.

### F4 (nit). Section 1: "at most an additional 29%" rounds down the supremum 29.29%

The interval width is proportional to the standard deviation, so Theorem 1's variance ratio
`≥ 1/(1 + ρ) > 1/2` gives a width ratio above `1/√2` and a further narrowing below
`1 − 1/√2 = 29.29%`. This sharp figure is a supremum: it is approached as `ρ → 1` with
`σ = τ = √ρ` and never attained, since `ρ < 1`. So narrowings between 29% and 29.29% occur: at
`σ = τ = 220/221` (`ρ = 0.991`, realized by four users) the width ratio is `0.7087`, a further
29.13% (`ci_29_counterexample`). The verdict is `corrected` with severity
`nit`: the repaired statement is `ci_width_ge` (width ratio at least `1/√2`), with
`0.29 < 1 − 1/√2 < 0.293` (`one_sub_inv_sqrt_two_bounds`). Checked in Lean and in
`test_ci_width_29`.

### F5 (remark). `ρ < 1` is presupposed

At `ρ = 1` the ratio `(1 − τ²)/(1 − ρ²)` is `0/0`, undefined in the paper's mathematics; the case
occurs (`σ = τ = ρ = 1`, for example `X = Y_pre = Y_post`), and `(1, 0)` is then best. This is
not a failure of the theorem but a presupposition of its ratio. `rho_one_example` records it: the
displayed inequality is false there only by Lean's convention `0/0 = 0`, which is why the Lean
statements of the ratio assume `ρ < 1`. `ρ ≥ 0` is not needed: under the signed reading it follows from
`ρ = στ ≥ τ² ≥ 0`. The Section 2 display multiplied out (`variance_comparison`), its "50%" form
(`variance_half_le`, since `1 − ρ ≥ (1 − ρ²)/2`) and the interval-width bound (`ci_width_ge`)
hold without `ρ < 1`. This is a degenerate case every reader excludes, graded `remark`.

### Remarks that are not errors

- The bound is sharp: if `σ = τ ≥ 0` and `ρ = στ < 1` then `(1 − τ²)/(1 − ρ²) = 1/(1 + ρ)`
  (`ratio_eq_of_eq`), and such configurations exist for every `ρ ∈ [0, 1)`
  (`theorem_1_witness` at `σ = τ = 3/5`).
- "Best" in the proof's sense is equivalent to `τ ≥ 0` and `ρ = στ` (`isBestCorr_iff`; the
  direction used needs no bound on `σ`, the converse needs `σ² ≤ 1`). So the hypothesis says
  that the part of `Y_pre` not explained by `X` is uncorrelated with `Y_post`.
- The theorem depends on the law of `(X, Y_pre, Y_post)` only through its correlation matrix,
  so the correlation-coordinate version `ratio_bound` covers every law; the finite-population
  version `theorem_1` is its instance for a user drawn by a sampling law.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 1, Section 2, Section 1, Section 3 | `0 < Var X`, `0 < Var Y_pre`, `0 < Var Y_post` | correlations are defined only for positive variances | regularity the paper's expressions presuppose |
| Theorem 1 (`theorem_1`, `ratio_bound`), `ci_29_counterexample` | `ρ < 1` | the ratio `(1 − τ²)/(1 − ρ²)` is `0/0` at `ρ = 1` | regularity the paper's expressions presuppose (F5) |
| all | the user is drawn from a finite population (`FiniteDesign`) | the library's `corr` and CUPED results live on finite designs | implied by the setting ("a randomly sampled user"); `ratio_bound` covers every law |
| Theorem 1 (sign-free repair) | `|τ| ≤ |σ|`, `0 ≤ ρ` | the printed `τ ≤ σ` is not enough under the sign-free reading (F2) | a repair of a reading the paper does not take, not used by the main aliases |

## What is formalized

- **Section 3, basic adjustment factor** (`specialization`): `variance_basic`, an instance of
  `Var_thetaStar_corr`.
- **Section 3, advanced adjustment factor** (`specialization`): `variance_advanced`, the same
  instance for `X`.
- **Assumption 1** (`asStated`): `Assumption1`.
- **Theorem 1** (`asStated`, `minor`): `theorem_1` (finite population) and `ratio_bound`
  (correlation coordinates), with side results `isBestCovariate_iff`, `IsBestCorr.foc`,
  `IsBestCorr.nonneg`, `isBestCorr_iff`, `foc_counterexample`, `printed_lagrangian_foc`,
  `sign_counterexample`, `ratio_bound_sq`, `rho_one_example`, `ratio_eq_of_eq`, and the witness
  `theorem_1_witness`.
- **Section 2, variance comparison** (`asStated`): `variance_comparison`, `variance_half_le`,
  `tau_sq_le_rho`.
- **Section 1, confidence-interval width** (`corrected`, `nit`): `ci_29_counterexample`,
  `ci_width_ge`, `one_sub_inv_sqrt_two_bounds`.

## What is not formalized, and why

Nothing in scope is left out. Section 4 discusses heuristics for Assumption 1 (stationarity,
seasonality, period lengths) and makes no mathematical claim. The variances
`var(δ̂)` of the treatment-effect estimators are not modelled as estimators: the paper defines
neither the estimator nor a sample size, and every claim is a ratio in which the common factor
`1/n` cancels, so the Lean statements are about the variances of the adjusted outcomes (the
reading in the outline).

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-17-ting-hung-correlation.txt`,
`2026-12-17-ting-hung-regression.txt` and `2026-12-17-ting-hung-maxcorr.txt`.

- **Correlation on a finite design:** present, `ExperimentLib.Statistics.Regression.corr`
  (`Statistics/Regression/ControlVariate.lean`); used. On a general measure, PaperLib's
  `ProbabilityTheory.pearsonCorr` (`Statistics/Dependence/Correlation.lean`) is the analogue;
  not used, since the CUPED results below are on finite designs.
- **CUPED optimum `Var(Y − θ*Z) = Var Y (1 − corr²)`:** present,
  `ExperimentLib.Statistics.Regression.Var_thetaStar_corr`; used for `variance_basic`,
  `variance_advanced` and `isBestForAdjustment_iff`. PaperLib's
  `Probability/MonteCarlo/ControlVariate.lean` is partial (affine mixes `αX + (1 − α)Y` under a
  probability measure).
- **Bilinearity of covariance:** present, Causalean `FiniteDesign.Cov_sub_left`,
  `Cov_const_mul_left`, `Cov_comm`, `Cov_self` (`Stat/FiniteDesign/DesignCore.lean`); used for
  `Cov_comb_left` and `Var_comb`.
- **Lagrange multipliers:** present, Mathlib `IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt`
  (`Analysis/Calculus/LagrangeMultipliers.lean`), and PaperLib's Banach-space version. Not used:
  the first-order condition follows from one explicit feasible test point
  (`IsBestCorr.foc`) without differentiability or a constraint qualification, and F1 is about
  what the first-order condition does not give.
- **Maximal correlation of a linear combination (multiple correlation):** partial, PaperLib
  `Matrix.ccaVariationalObj` and the variational optimality of canonical pairs
  (`Statistics/Dependence/CanonicalCorrelation.lean`), stated for whitened matrices with an
  eigengap; it gives the value of the maximum, not the characterization `τ ≥ 0, ρ = στ` of a
  given maximizer, which is what the theorem needs. PaperLib's
  `Statistics/Whitening/Basic.lean` (squared multiple correlation of whitened variables) is
  also partial for the same reason. Proved directly (`isBestCorr_iff`).
- **Regression adjustment variance ordering:** partial, PaperLib
  `Statistics/Causal/RegressionAdjustment.lean` (`limCreVarLin_le_limCreVarNeyman`, Lin's
  ordering of adjusted and unadjusted variances); it compares one adjustment with none, not two
  covariates, so it does not give Theorem 1.

`docs/notes/upstream-map.md` needs no new entry: nothing here duplicates an upstream result.

## Statement grades

Written by the independent back-translation grader (Sonnet, 2026-12-17), who read only the Lean
first. Adjusted after the review fixes: `sec_3_advanced` moved to the new label "Section 3,
advanced adjustment factor"; `sec_2_half` (now `matched`) and `sec_1_ci_repair` re-translated
after the unused `ρ < 1` was dropped from `variance_half_le` and `ci_width_ge`.

```yaml
- alias: "sec_3_basic"
  label: "Section 3, basic adjustment factor"
  grade: "regularity"
  back_translation: |
    For a finite sampling law D and statistics Y_pre, Y_post with Var Y_pre > 0 and Var Y_post > 0,
    Var(Y_post - θ* Y_pre) = Var(Y_post) (1 - corr(Y_pre, Y_post)²), where θ* = Cov(Y_post, Y_pre)/Var(Y_pre).
    The variance ratio of basic adjustment is 1 - ρ². The only additions are the positive variances
    that make corr defined.
- alias: "sec_3_advanced"
  label: "Section 3, advanced adjustment factor"
  grade: "regularity"
  back_translation: |
    For Var X > 0 and Var Y_post > 0, Var(Y_post - θ*_X X) = Var(Y_post) (1 - corr(X, Y_post)²), the
    factor 1 - τ² the paper uses for advanced adjustment.
- alias: "assumption_1"
  label: "Assumption 1"
  grade: "matched"
  back_translation: |
    corr(X, Y_post) ≤ corr(X, Y_pre), that is τ ≤ σ.
- alias: "thm_1"
  label: "Theorem 1"
  grade: "regularity"
  back_translation: |
    For a finite sampling law with Var X, Var Y_pre, Var Y_post all > 0, suppose
    (best) corr(aX + bY_pre, Y_post) ≤ corr(X, Y_post) for every a, b with Var(aX + bY_pre) > 0,
    (A1) corr(X, Y_post) ≤ corr(X, Y_pre), and ρ = corr(Y_pre, Y_post) < 1.
    Then 1/(1 + ρ) ≤ (1 - τ²)/(1 - ρ²) with τ = corr(X, Y_post).
    Additions over the paper: positive variances and ρ < 1 only (both presupposed by the printed
    ratio). "Best" is the proof's signed reading, restricted to the span of X and Y_pre, which is
    weaker than "best among all covariates", so the Lean theorem is at least as strong.
- alias: "thm_1_corr"
  label: "Theorem 1"
  grade: "regularity"
  back_translation: |
    For any reals σ, τ, ρ: if aτ + bρ ≤ τ for all a, b with a² + b² + 2abσ = 1, and τ ≤ σ, and
    ρ < 1, then 1/(1 + ρ) ≤ (1 - τ²)/(1 - ρ²). No positive-semidefiniteness of the correlation
    matrix is assumed, so this proves more than the paper; the only addition is ρ < 1.
- alias: "thm_1_best_iff"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    With positive variances, the finite-population best-covariate condition is equivalent to
    aτ + bρ ≤ τ for all a, b with a² + b² + 2abσ = 1 (the proof's optimization problem).
- alias: "thm_1_foc"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    If aτ + bρ ≤ τ whenever a² + b² + 2abσ = 1, then ρ = στ (the proof's Lagrange step).
- alias: "thm_1_nonneg"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    If aτ + bρ ≤ τ whenever a² + b² + 2abσ = 1, then τ ≥ 0 (test (a, b) = (-1, 0)); the step the
    proof omits.
- alias: "thm_1_best_corr_iff"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    If σ² ≤ 1, then (aτ + bρ ≤ τ whenever a² + b² + 2abσ = 1) iff (τ ≥ 0 and ρ = στ).
- alias: "thm_1_foc_counterexample"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    At σ = -3/5, τ = -4/5, ρ = 12/25: some λ satisfies τ - 2λ = 0 and ρ - 2σλ = 0; τ ≤ σ;
    0 ≤ ρ < 1; τ² ≤ στ fails; and the Theorem 1 inequality fails. So the first-order conditions
    alone do not give the bound.
- alias: "thm_1_printed_lagrangian"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    If τ - 2λ = 0 and ρ + 2σλ = 0 (stationarity of the printed Lagrangian), then ρ = -στ.
- alias: "thm_1_sign_counterexample"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    On four equally likely users with X = -(4/5)e1 + (3/5)e2, Y_pre = (12/25)e1 - (9/25)e2 +
    (4/5)e3, Y_post = e1: for all a, b with Var(aX + bY_pre) > 0 the CUPED-adjusted variance of
    Y_post by X is at most that by aX + bY_pre; X fails the signed best condition; Assumption 1
    holds; 0 ≤ ρ < 1; and the Theorem 1 inequality fails. Shows the theorem is false under the
    sign-free reading of "best".
- alias: "thm_1_sign_repair"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    If (aτ + bρ)² ≤ τ² whenever a² + b² + 2abσ = 1, |τ| ≤ |σ| and 0 ≤ ρ < 1, then
    1/(1 + ρ) ≤ (1 - τ²)/(1 - ρ²). A repaired statement for the sign-free reading, not the paper's.
- alias: "thm_1_rho_one"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    At σ = τ = ρ = 1 the best condition holds, yet 1/2 ≤ 0/0 fails (Lean's 0/0 = 0); shows ρ < 1
    cannot be dropped from the Lean statement.
- alias: "thm_1_sharp"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    If τ ≥ 0, σ = τ, ρ = στ and ρ < 1, then (1 - τ²)/(1 - ρ²) = 1/(1 + ρ): the bound is attained.
- alias: "sec_2_display"
  label: "Section 2, variance comparison"
  grade: "matched"
  back_translation: |
    Under positive variances, the best condition and Assumption 1 (no ρ < 1 needed):
    (1/(1 + ρ)) Var(Y_post - θ*_pre Y_pre) ≤ Var(Y_post - θ*_X X). The paper's var(δ̂) are modelled
    as the residual variances of the adjusted outcome, a ratio-level reading; the Lean proves the
    paper's display with weaker hypotheses than Theorem 1.
- alias: "sec_2_half"
  label: "Section 2, variance comparison"
  grade: "matched"
  back_translation: |
    Under positive variances, the best condition and Assumption 1 (no ρ < 1 needed):
    Var(Y_post - θ*_pre Y_pre)/2 ≤ Var(Y_post - θ*_X X), for every ρ, which is stronger than the
    paper's remark about ρ ≈ 1.
- alias: "sec_2_rho_small"
  label: "Section 2, variance comparison"
  grade: "matched"
  back_translation: |
    Under positive variances, the best condition and Assumption 1: corr(X, Y_post)² ≤
    corr(Y_pre, Y_post). So ρ = 0 forces τ = 0. A quantitative form of the paper's qualitative
    "when ρ ≈ 0 advanced adjustment will not be effective either".
- alias: "sec_1_ci_counterexample"
  label: "Section 1, confidence-interval width"
  grade: "counterexample"
  back_translation: |
    On four equally likely users with σ = τ = 220/221 (so ρ = τ² < 1): X satisfies the best
    condition, Assumption 1 holds, and 29/100 < 1 - sd(Y_post - θ*_X X)/sd(Y_post - θ*_pre Y_pre).
    So with width proportional to standard deviation, a further narrowing of more than 29% occurs
    under the paper's hypotheses, contradicting the printed "at most an additional 29%" (by rounding).
- alias: "sec_1_ci_repair"
  label: "Section 1, confidence-interval width"
  grade: "repair"
  back_translation: |
    Under positive variances, the best condition and Assumption 1 (no ρ < 1 needed):
    sd(Y_post - θ*_pre Y_pre)/√2 ≤ sd(Y_post - θ*_X X), so a Wald interval narrows by at most a
    further 1 - 1/√2 ≈ 29.29%.
- alias: "sec_1_ci_bounds"
  label: "Section 1, confidence-interval width"
  grade: "side result"
  back_translation: |
    29/100 < 1 - 1/√2 < 293/1000: the sharp figure is 29.3%, which the paper's 29% rounds down.
```

## Proof sketches

Written by the independent re-derivation reviewer (Sonnet, 2026-12-17). Adjusted after the
review fixes: the Section 3 sketch is split between the basic and the new advanced label, and the
Section 2 sketch no longer uses `ρ < 1` for the "50%" form.

```yaml
- label: "Section 3, basic adjustment factor"
  sketch: |
    For a covariate Z with positive variance, the CUPED coefficient is thetaStar = Cov(Y, Z)/Var Z,
    and the residual Y - thetaStar Z has variance Var Y (1 - corr(Y, Z)^2). This is the library's
    `Var_thetaStar_corr` (ExperimentLib/Statistics/Regression/ControlVariate.lean); `variance_basic`
    takes Z = Y_pre, after commuting the correlation with `corr_comm'`. The paper cites Deng et al.
    (2013) for the factor; the Lean proof does not reprove it, so the label is a specialization of
    the library result.
- label: "Section 3, advanced adjustment factor"
  sketch: |
    The same instance of `Var_thetaStar_corr` with Z = X: `variance_advanced` gives
    Var(Y_post - thetaStar X) = Var Y_post (1 - corr(X, Y_post)^2) = Var Y_post (1 - tau^2), after
    commuting the correlation with `corr_comm'`. Dividing by the basic factor gives the ratio
    (1 - tau^2)/(1 - rho^2) that Theorem 1 bounds.
- label: "Assumption 1"
  sketch: |
    A definition, not a proved statement: `Assumption1 D X Ypre Ypost` says corr(X, Y_post) <=
    corr(X, Y_pre), that is tau <= sigma, with the signs as printed. Theorem 1 and its corollaries
    take it as the hypothesis `hA`; the examples in `Examples.lean` satisfy it with sigma = tau
    (so that the bound is attained) and, in `sign_counterexample`, with tau = -4/5 <= -3/5 = sigma.
- label: "Theorem 1"
  sketch: |
    Step 1, reduction to correlation coordinates: for positive variances,
    Var(aX + b Y_pre) = quadVar sigma a' b' = a'^2 + b'^2 + 2 a' b' sigma and
    Cov(aX + b Y_pre, Y_post) / sd(Y_post) = a' tau + b' rho in the standardized coordinates
    a' = a sd(X), b' = b sd(Y_pre) (`Var_comb_eq`, `corr_comb`), so `IsBestCovariate` is
    equivalent to `IsBestCorr sigma tau rho`, the proof's optimization problem solved at (1, 0)
    (`isBestCovariate_iff`, via the homogeneous form `isBestCorr_iff_homog`).
    Step 2, first-order condition without calculus: if rho != sigma tau, a feasible point on the
    ellipse near (1, 0) on the line through (-1, 0) has strictly larger objective, a contradiction;
    hence rho = sigma tau (`IsBestCorr.foc`). This replaces the paper's Lagrange multiplier step.
    Step 3, the step the paper omits: (-1, 0) is feasible with value -tau, so maximality gives
    tau >= 0 (`IsBestCorr.nonneg`); conversely tau >= 0 and rho = sigma tau imply best when
    sigma^2 <= 1 (`isBestCorr_iff`).
    Step 4, conclusion: from tau <= sigma and tau >= 0, tau^2 <= sigma tau = rho (`IsBestCorr.sq_le`),
    so rho >= 0 and (1 - tau^2)/(1 - rho^2) >= (1 - rho)/(1 - rho^2) = 1/(1 + rho) when rho < 1
    (`ratio_bound`, `theorem_1`). The printed proof reaches tau^2 <= sigma tau without the sign of
    tau; `foc_counterexample` at (sigma, tau, rho) = (-3/5, -4/5, 12/25) shows the first-order
    conditions alone allow tau < 0 and then the bound fails (225/481 < 25/37), and `sign_counterexample`
    realizes it by four users where X is best in the sign-free sense. The sign-free repair
    `ratio_bound_sq` uses |tau| <= |sigma| and `IsBestCorrSq.foc`. The bound is attained when
    sigma = tau (`ratio_eq_of_eq`); `theorem_1_witness` applies `theorem_1` to four users at
    sigma = tau = 3/5. `printed_lagrangian_foc` records that the printed constraint sign gives
    rho = -sigma tau, while the next printed line is correct.
- label: "Section 2, variance comparison"
  sketch: |
    From `tau_sq_le_rho` (tau^2 <= rho for a best covariate under Assumption 1, the middle step of
    Theorem 1) and the adjusted variances of `variance_basic` and `variance_advanced`,
    Var(advanced) = Var Y_post (1 - tau^2) >= Var Y_post (1 - rho) = Var(basic)/(1 + rho)
    (`variance_comparison`; the multiplied-out form needs no hypothesis rho < 1, and rho >= 0 comes
    from tau^2 <= rho). Since 1 - rho >= (1 - rho^2)/2, as (1 - rho)^2 >= 0, Var(advanced) >=
    Var(basic)/2 for every rho (`variance_half_le`), the "50%" reading. The claim for rho near 0 is `tau_sq_le_rho`: tau^2 <=
    rho, so no gain when basic adjustment has none.
- label: "Section 1, confidence-interval width"
  sketch: |
    A Wald interval has width proportional to the standard deviation, so the variance bound
    Var(advanced) >= Var(basic)/2 gives sd(advanced) >= sd(basic)/sqrt 2 (`ci_width_ge`), i.e. a
    further width reduction of at most 1 - 1/sqrt 2 = 29.29% (`one_sub_inv_sqrt_two_bounds`:
    0.29 < 1 - 1/sqrt 2 < 0.293). The printed "at most an additional 29%" rounds this down and is
    exceeded: at sigma = tau = 220/221 (four users, `ci_29_counterexample`) X is best, Assumption 1
    holds, rho = tau^2 < 1, and the width falls by 29.13% > 29%. The repair is the sharp bound, which
    is a supremum approached as rho -> 1 and never attained.
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.TingHung.Paper`: builds with no `sorry`.
- `scripts/axcheck.sh TingHung`: 22/22 aliases use only `propext`, `Classical.choice` and
  `Quot.sound`; none vacuous; no missing witness.
- `tests/test_exact_ting_hung.py` (exact `Fraction` arithmetic, `mpmath` for `√2`): the four-user
  moments, feasibility and gain of the test point used in `IsBestCorr.foc` on a grid, both signs
  of the Lagrangian, Theorem 1 on a grid with equality at `σ = τ`, the sign-free counterexample
  with a brute-force check of squared-correlation maximality, and the 29% figure.
- Review (2026-12-17, independent, Sonnet): the re-derivation reviewer re-derived Theorem 1 and
  F1 to F5 from the LaTeX source, agreed with every verdict and severity (calling F4's `corrected`
  a judgment call against `asStated`), and reran the upstream search
  (`~/data/experiment-lib/logs/upstream-search/2026-12-17-ting-hung-review.txt`; nothing new).
  Its fixes are applied: the `1 − τ²` factor has its own label; `rho_one_example` and
  `printed_lagrangian_foc` are reworded; F2 cites TeX lines 130 to 134; F4 gives 29.29% as a
  supremum. The back-translation grader found no drift; its grades are below. The unused
  `ρ < 1` was dropped from `variance_half_le` and `ci_width_ge`.

## Upstream results used

- `ExperimentLib.Statistics.Regression.corr`, `thetaStar`, `Var_thetaStar_corr`
  (`ExperimentLib/Statistics/Regression/ControlVariate.lean`).
- Causalean `FiniteDesign` and its covariance algebra (`vendor/Causalean/Stat/FiniteDesign/
  DesignCore.lean`).
