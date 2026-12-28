# Proof check: Deng, Hagar, Stevens, Xifara, Yuan & Gandhi, "From Augmentation to Decomposition: A New Look at CUPED in 2023" (arXiv:2312.02935)

Lean: `ExperimentLib/Papers/DengHagarStevens/` (namespace `ExperimentLib.DengHagarStevens`):

- `Augmentation.lean`, §2.1 and the weights of §2.2, on any probability space;
- `Ancova.lean`, the least-squares fits of ANCOVA1 and ANCOVA2;
- `ANA.lean`, §4: the Theorem, the normal model, and the posterior;
- `WitnessApplied.lean`, concrete models to which the theorems apply; and `Paper.lean`, the index.

No `sorry`; `scripts/axcheck.sh` finds only `propext`, `Classical.choice`, and `Quot.sound` in the
32 result aliases and 6 witnesses. Built by the `ExperimentLib.Papers.DengHagarStevens.+` glob in
`lakefile.toml`. The control-variate algebra and the two-arm sampling model come from
`ExperimentLib/Statistics/Regression/ControlVariatePopulation.lean`. Python mirror:
`tests/test_exact_deng_hagar_stevens.py` (exact `Fraction` arithmetic; 51 tests).

Source: arXiv v1 (the only version on 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/2312.02935/src/main.tex`, licence CC BY 4.0 (so
`formalPapers := .eligible`). Zotero `9IX8GAUB`. Numbered displays are equations (1)–(5); the two
regression displays are tagged ANCOVA1 and ANCOVA2. There is one Theorem, with two parts,
eqs. (4) and (5). The paper prints no proofs: the Theorem is stated without one, and the §4.1
inequality comes with "The proof is omitted here". Unnumbered claims are labelled
by section.

Read from: LaTeX source (`src/main.tex`, `src/mymacro.sty`). This backfill read it on 2026-12-24
and wrote the outline below after the Lean existed. The original check read the LaTeX source too,
as its "Source:" line records.

## Summary

The augmentation view of CUPED (§2.1, first and second insights), the optimal `θ` of eq. (2), the
posterior mean (3), and the minimum-error `θ` of the Theorem (4) are correct. Four claims fail as
printed. Each is easy to repair, and each has a counterexample proved in Lean:

1. **Eq. (5) maximizes the correlation only when the posterior weight on `Δ₂` is positive
   (minor).** When it is negative, the printed `θ` is the minimizer.
2. **The strict inequality of §4.1 is only weak (minor).** `1ᵀ(I − S)Λ1 ≤ Aσ²`, with equality
   exactly when `Σ1` is parallel to `Λ1`, for example `Λ = Σ = I`.
3. **The third insight needs `E M_{nt} = E M_{nc}` (minor).** For a percentile or ratio metric
   with unequal arms, `Δ_pre(M)` need not be mean zero at a finite sample size.
4. **ANCOVA2 as printed needs a centred covariate (minor).** Its coefficient on `A` is the effect
   at `X = 0`, not the average effect.

One nit: §2.2's limit of `θ*` drops the division by `var X` (finding 5; Lean counterexample). With
the division the statement is exact, not asymptotic.

The asymptotic equivalence of CUPED with ANCOVA1 and ANCOVA2, which the paper cites, is not proved
here.

## Paper outline

Statements are copied from `src/main.tex` by line range, macros unexpanded. `[...]` marks omitted lines.

```yaml
estimand: 'the average treatment effect δ; in Section 4, δ = δ_1 + δ_2'
settings:
  augmentation:
    random: 'the estimators δhat and δhat_0; the paper does not say whether through sampling or assignment'
    fixed: 'the true effect δ and the coefficient θ'
    law: 'not specified beyond finite variances and E[δhat_0] = 0'
    results: ['Equation (1)', 'Section 2.1, second insight']
  two-arm:
    random: 'the data of the treatment and control groups'
    fixed: 'the group sizes n_t and n_c and the proportion p = n_t/(n_t+n_c)'
    law: 'not specified; independence of the two arms is implicit in Equation (2)'
    results: ['Section 2.1, third insight', 'Section 2.2, ANCOVA1 and ANCOVA2', 'Equation (2)', 'Section 2.2, weights of θ*', 'Section 2.2, ANCOVA2 better', 'Section 2.2, asymptotic equivalence']
  decomposition:
    random: 'the true effect vector δ (empirical Bayes) and the noise ε'
    fixed: 'the covariance matrices Λ and Σ(n), taken as known, and θ'
    law: 'Δ = δ + ε, δ bivariate normal with mean 0 and covariance Λ, ε approximately normal with covariance Σ'
    results: ['Section 4, ANA model', 'Section 4.1, bivariate posterior', 'Section 4.1, univariate posterior', 'Equation (3)', 'Section 4.1, posterior variance inequality', 'Equation (4)', 'Equation (5)']
results:
  - label: 'Section 1, notation'
    kind: definition
    source: own
    statement: |
      Henceforth, we denote the observed metric value from the treatment and control groups as $M_t$ and $M_c$, the unknown true average treatment effect (ATE) as $\delta$, and we use $\widehat{\delta}=M_t-M_c$ to denote the naive estimate of $\delta$ based on the difference between two metric values. This is also denoted as $\Delta$.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Equation (1)'
    kind: result
    source: own
    statement: |
      \paragraph{First insight: Augmentation with Mean-Zero Term} For any estimator $\widehat{\delta}$ of $\delta$, define a new estimator
       \begin{equation}\label{eq-vraug1}
       \widehat{\delta}^* = \widehat{\delta} + \widehat{\delta}_0\
       \end{equation}
      such that $\mathbb{E}\left[\widehat{\delta}_0\right] = 0$ . Then $\widehat{\delta}^*$ is also an estimator of $\delta$ and is unbiased if $\widehat{\delta}$ is. Thus, the CUPED estimator is a mean-preserving augmentation of any existing estimator. The purpose of the augmentation is to find an augmentation such that $
      \var\left[\widehat{\delta}^*\right] < \var\left[\widehat{\delta}\right]\ .
      $
    inherits: ['Section 1, notation']
    depends_on: []
    readings: []
  - label: 'Section 2.1, second insight'
    kind: result
    source: own
    statement: |
      The second insight of CUPED is that variance reduction is almost guaranteed with any mean-zero augmentation $\widehat{\delta_0}$! This is because any mean-zero augmentation can be multiplied by a scalar $\theta$ yielding a whole family of mean-zero augmentations $\widehat{\delta}^*(\theta) = \widehat{\delta} + \theta\widehat{\delta_0}$, with variance
      $
      \var\left[\widehat{\delta}^*(\theta)\right] = \var\left[\widehat{\delta}\right]+\theta^2 \var\left[\widehat{\delta}_0\right] + 2\theta \text{Cov}\left[\widehat{\delta}, \widehat{\delta}_0\right]
      $.
      This variance is minimized when
      \[
      \theta \equiv - \frac{\text{Cov}\left[\widehat{\delta}_0, \widehat{\delta}\right]}{\var\left[\widehat{\delta}_0\right]}
      \]
      with minimum variance
      \[
      \var\left[\widehat{\delta}^*(\theta)\right] = \var\left[\widehat{\delta}\right] \times \left(1 - \frac{\text{Cov}\left[\widehat{\delta}_0, \widehat{\delta}\right]^2}{\var\left[\widehat{\delta}\right] \var\left[\widehat{\delta}_0\right]}\right )
      = \var\left[\widehat{\delta}\right] \times \left(1-\text{Corr}\left[\widehat{\delta}, \widehat{\delta_0}\right]^2\right)\ .
      \]
      The amount of variance reduction from augmentation by $\widehat{\delta_0}$ is equal to the correlation between the augmentation term and the existing estimator $\text{Corr}\left[\widehat{\delta}, \widehat{\delta_0}\right]^2$. Any mean-zero augmentation is like a direction of gradient descent, and variance is optimally reduced with an appropriate choice of step size.
    inherits: ['Section 1, notation']
    depends_on: ['Equation (1)']
    readings:
      - choice: '"the amount of variance reduction ... is equal to the correlation"'
        reading: 'the relative reduction is the squared correlation Corr[δhat, δhat_0]^2'
        evidence: 'the display just above and the squared expression in the same sentence'
      - choice: 'the variances in the denominators'
        reading: 'Var[δhat_0] > 0 and, for the correlation form, Var[δhat] > 0'
        evidence: 'the printed ratios divide by both'
  - label: 'Section 2.1, third insight'
    kind: result
    source: own
    statement: |
      The final insight of CUPED is that mean-zero augmentations are abundant if we tap into pre-experiment period data. Let $M(\bX_{pre})$ be any metric computed from a (multivariate) signal $\bX$ on pre-experiment period data (e.g., $\overline{f(\bX)}$ or a percentile, etc.). Then $\Delta_{pre}(M) = M(\bX_{pre})_t - M(\bX_{pre})_c$ is a mean-zero augmentation.
    inherits: ['Section 1, notation']
    depends_on: ['Equation (1)']
    readings:
      - choice: 'whether "mean-zero" is exact at a finite sample size or asymptotic'
        reading: 'exact: E[Δ_pre(M)] = 0'
        evidence: 'the first insight defines an augmentation by E[δhat_0] = 0 and no limit is mentioned; the choice changes the truth of the claim (finding 3)'
  - label: 'Section 2.2, ANCOVA1 and ANCOVA2'
    kind: result
    source: own
    statement: |
      When the metric of interest is a simple average and the naive estimator of ATE is the difference in means $\widehat{\delta} = \Delta(Y)$, and the augmentation is also a difference in means $\Delta(Y)^* = \Delta(Y) - \theta \Delta(X)$, CUPED is often compared to regression adjustment of the form
      \begin{equation}\label{eq:ancova}
      Y_i = \alpha + \delta A_i + \beta X_i  + \epsilon_i \,. \tag{ANCOVA1}
      \end{equation}  and
      \begin{equation}\label{eq:ancova2}
      Y_i = \alpha + \delta A_i + \beta X_i  + (\gamma X_i)A_i + \epsilon_i \, , \tag{ANCOVA2}
      \end{equation}
      where $A_i$ is the treatment assignment assignment indicator. \cite{tsiatiscovariateadj} showed both ANCOVA1 and ANCOVA2 estimate $\delta$ asymptotically by
      $$
      \overline{Y_{t}} - \overline{Y_{c}} - (\overline{f(X_{t})}-\overline{f(X_{c})})\, ,
      $$
      for some function $f$.
    inherits: ['Section 1, notation']
    depends_on: []
    readings:
      - choice: 'centring of X, not printed'
        reading: 'as printed, uncentred'
        evidence: 'the display; δ is the ATE by Section 1 (finding 4)'
      - choice: 'what "estimate δ by" asserts'
        reading: 'the fitted coefficient on A equals the display, with f linear and its slope computed from the data'
        evidence: 'the next sentences identify the slope that each regression uses'
  - label: 'Equation (2)'
    kind: result
    source: own
    statement: |
      For CUPED, the optimal $\theta$ is
      \begin{equation}\label{eq:opttheta}
      \theta^* =  \frac{Cov[\overline{Y_{t}},\overline{X_{t}}]+Cov[\overline{Y_{c}},\overline{X_{c}}]}{Var[\overline{X_{t}}]+Var[\overline{X_{c}}]}\ .
      \end{equation}
    inherits: ['Section 1, notation']
    depends_on: ['Section 2.1, second insight']
    readings:
      - choice: 'what "optimal" means'
        reading: 'θ* minimizes Var[Δ(Y) - θ Δ(X)] over a common θ, with independent arms'
        evidence: 'it is the second insight applied to δhat = Δ(Y) and δhat_0 = Δ(X); the denominator adds the arm variances with no cross-arm term'
  - label: 'Section 2.2, weights of θ*'
    kind: result
    source: own
    statement: |
      The linear regression coefficient estimator is $\mathrm{Cov}(X,Y)/\mathrm{Var}[X]$, where the denominator $\mathrm{Var}[X]$ is the same for treatment and control. However, $\mathrm{Cov}[X,Y]$ differs from treatment to control  due to the treatment effect. ANCOVA1 pools the data together and fits a linear regression. In this case we have $$\mathrm{Cov}[X,Y] = p\mathrm{Cov}_T[X,Y] + (1-p)\mathrm{Cov}_C[X,Y]\,,
      $$ where $\mathrm{Cov}_T(X,Y)$ and $\mathrm{Cov}_C(X,Y)$ are the covariances in the treatment and control groups respectively. Note that $p$ is the proportion of all units in the treatment group. On the other hand, ANCOVA2 uses $$
      \mathrm{Cov}[X,Y] = (1-p)\mathrm{Cov}_T[X,Y] + p\mathrm{Cov}_C[X,Y]\,.
      $$
      For CUPED, the optimal $\theta$ is
      \begin{equation}\label{eq:opttheta}
      \theta^* =  \frac{Cov[\overline{Y_{t}},\overline{X_{t}}]+Cov[\overline{Y_{c}},\overline{X_{c}}]}{Var[\overline{X_{t}}]+Var[\overline{X_{c}}]}\ .
      \end{equation}
      This $\theta$ asymptotically converges to $(1-p)\mathrm{Cov}_T[X,Y] + p\mathrm{Cov}_C[X,Y]$. Hence CUPED with this arrangement of $\theta$ is asymptotically equivalent to ANCOVA2. Because $\mathrm{Cov}[\overline{Y_{t}},\overline{X_{t}}] = \mathrm{Cov}_T[X,Y]/n_t$ and $\mathrm{Cov}[\overline{Y_{c}},\overline{X_{c}}] = \mathrm{Cov}_C[X,Y]/n_c$, we can see covariances are weighted inversely proportional to the sample sizes. This explains why it is better to weight $\mathrm{Cov}_T[X,Y]$ by $1-p$ and $\mathrm{Cov}_C[X,Y]$ by $p$, instead of using a more straightforward choice of $p$ for $\mathrm{Cov}_T[X,Y]$ and $1-p$ for $\mathrm{Cov}_C[X,Y]$ as in ANCOVA1.
    inherits: ['Section 1, notation']
    depends_on: ['Section 2.2, ANCOVA1 and ANCOVA2', 'Equation (2)']
    readings:
      - choice: 'the limit printed for θ*, which has no denominator'
        reading: 'θ* = ((1-p) Cov_T[X,Y] + p Cov_C[X,Y]) / Var[X]'
        evidence: 'the same paragraph gives the regression coefficient as Cov/Var with Var[X] common to both arms; as printed the division is missing (finding 5)'
      - choice: 'the law of the pooled covariance'
        reading: 'X is a pre-experiment covariate, so E_T[X] = E_C[X]'
        evidence: 'the section is about pre-experiment adjustment; without it a between-arm term appears'
  - label: 'Section 2.2, ANCOVA2 better'
    kind: result
    source: own
    statement: |
      From here we also see ANCOVA2 is theoretically better than ANCOVA1, as advocated by \citep{lin2013agnostic}. In practice this difference is small unless $p$ is far from 0.5 and $\mathrm{Cov}_T[X,Y]$ is very different from $\mathrm{Cov}_C[X,Y]$. When $p=0.5$, ANCOVA1 and ANCOVA2 are equivalent.
    inherits: ['Section 1, notation']
    depends_on: ['Section 2.2, ANCOVA1 and ANCOVA2', 'Equation (2)', 'Section 2.2, weights of θ*']
    readings:
      - choice: 'what "theoretically better" compares'
        reading: 'the variance of Δ(Y) - θ Δ(X) at the two weightings of θ'
        evidence: 'the preceding sentences compare the two only through the weights of the covariances in θ'
  - label: 'Section 2.2, asymptotic equivalence'
    kind: result
    source: own
    statement: |
      Therefore, we can see ANCOVA1 and ANCOVA2 are both asymptotically special cases of CUPED.
    inherits: ['Section 1, notation']
    depends_on: ['Section 2.2, ANCOVA1 and ANCOVA2']
    readings: []
  - label: 'Section 4, ANA model'
    kind: assumption
    source: own
    statement: |
      We can extend the augmentation view further and consider an augmentation that is not guaranteed to have mean zero. This is motivated by the idea of metric decomposition, where we decompose a metric into two components where treatment effects are believed to be mostly captured in one of the two components. Specifically,  let
      $$M = M_1 + M_2 ~~~ \text{and} ~~~ \Delta(M) = \Delta(M_1)+\Delta(M_2)$$ where the true effect also has the decomposition $\delta = \delta_1+\delta_2$. If $\delta_1$ is close to 0 in most cases, and $M_1$ accounts for a significant portion of variation in $M$, treating $\Delta(M_1)$ as an augmentation and using $\Delta(M_2) = \Delta(M) - \Delta(M_1)$ can yield significant variance reduction.
      Compared to CUPED, we no longer have the guarantee that the augmentation has mean zero. We call this scenario approximate null augmentation (\textbf{ANA}). Let $\vDelta =(\Delta_1, \Delta_2)$ be the decomposed vector of $\Delta(M_1)$ and $\Delta(M_2)$, and let $\vdelta = (\delta_1, \delta_2)$ be the vector of true effect for the two components. Then
      $$
      \vDelta \sim \vdelta + \veps
      $$
      where $\veps$ has known covariance matrix $\Sigma(n)$ and is assumed to be approximately normally distributed due to the Central Limit Theorem. The effect $\vdelta$ follows a bivariate normal distribution with variance-covariance matrix $\Lambda$. Taking an empirical Bayes approach, assuming $\vdelta$ has mean $(0,0)$, we can estimate $\Lambda$ from a set of historical experiments with many realization of $\vDelta$.  Our inference target is $\delta = \delta_1+\delta_2$.
    inherits: ['Section 1, notation']
    depends_on: []
    readings:
      - choice: 'the dependence between δ and ε, not stated'
        reading: 'δ and ε are uncorrelated (independent under normality)'
        evidence: 'the posterior formula with S = Λ(Λ+Σ)^{-1} in Section 4.1 presupposes it'
      - choice: 'the mean of ε, not stated'
        reading: 'E[ε] = 0'
        evidence: 'ε is the noise in Δ = δ + ε, with δ the true effect'
  - label: 'Section 4.1, bivariate posterior'
    kind: definition
    source: own
    statement: |
      The first research question we studied is how decomposing a metric into two components changes the Bayesian posterior distribution for $\delta$. In the simple normal-normal model, assuming $\vdelta$ has mean $0$ and covariance $\Lambda$, we know
      \begin{equation*}
      \e \left[\vdelta | \vDelta \right] = S \vDelta\ ~~~ \text{and} ~~~ \var \left[\vdelta | \vDelta\right] = (I - S) \Lambda
      \end{equation*}
      where $S = \Lambda (\Lambda+\Sigma)^{-1}$.
    inherits: ['Section 4, ANA model']
    depends_on: []
    readings: []
  - label: 'Equation (3)'
    kind: result
    source: own
    statement: |
      Since $\delta = (1,1)\cdot \vdelta$, we derive the posterior mean to be
      \begin{align}\label{eq:bivmean}
      \e \left[\delta | \Delta_1, \Delta_2 \right] = C^{-1} \left[(\Lambda_{11}+\Lambda_{12})(\Lambda_{22}+\Sigma_{22}) - (\Lambda_{12}+\Sigma_{12})(\Lambda_{12}+\Lambda_{22})\right ] \Delta_1 \notag \\
      + C^{-1} \left[ (\Lambda_{12}+\Lambda_{22})(\Lambda_{11}+\Sigma_{11}) - (\Lambda_{12}+\Sigma_{12})(\Lambda_{11}+\Lambda_{12}) \right] \Delta_2 \, ,
      \end{align}
      where $C = \Lambda_{11}\Lambda_{22}+\Lambda_{11}\Sigma_{22}+\Lambda_{22}\Sigma_{11}+\Sigma_{11}\Sigma_{22}-\Lambda_{12}^2-2\Lambda_{12}\Sigma_{12}-\Sigma_{12}^2$.
    inherits: ['Section 4, ANA model']
    depends_on: ['Section 4.1, bivariate posterior']
    readings:
      - choice: 'invertibility of Λ + Σ, not stated'
        reading: 'C = det(Λ+Σ) ≠ 0'
        evidence: 'the display divides by C'
  - label: 'Section 4.1, univariate posterior'
    kind: definition
    source: own
    statement: |
      Alternatively, without the ANA metric decomposition,
      \begin{equation*}
      \e \left[\delta| \Delta \right] = A \Delta\ ,\quad  \var \left[\delta | \Delta\right] = A \sigma^2  \ ,
      \end{equation*}
      where $A = \frac{\lambda^2}{\lambda^2+\sigma^2}$ with $\lambda^2 = \Lambda_{11}+\Lambda_{12}+\Lambda_{21}+\Lambda_{22}$ and $\sigma^2 = \Sigma_{11}+\Sigma_{12}+\Sigma_{21}+\Sigma_{22}$.
    inherits: ['Section 4, ANA model']
    depends_on: []
    readings: []
  - label: 'Section 4.1, posterior variance inequality'
    kind: result
    source: own
    statement: |
      ANA metric decomposition naturally leads to variance reduction under the Bayesian framework. We proved that
      $$
      1^T\cdot (I - S) \Lambda \cdot 1 < A \sigma^2\, .
      $$
      The proof is omitted here but we will demonstrate the finding using empirical results.
    inherits: ['Section 4, ANA model']
    depends_on: ['Section 4.1, bivariate posterior', 'Section 4.1, univariate posterior']
    readings:
      - choice: 'the class of Λ and Σ for which the strict inequality is claimed, not stated'
        reading: 'all covariance matrices Λ and Σ with det(Λ+Σ) > 0 and λ^2 + σ^2 > 0'
        evidence: 'the model of Section 4 restricts them no further; the strict form then fails (finding 2)'
  - label: 'Equation (4)'
    kind: result
    source: own
    statement: |
      \begin{thm}
      Among ANA estimators $\Delta^* := \Delta_2 + \theta \Delta_1$, the mean squared error $\e [(\delta - \Delta^*)^2]$ is minimized when
      \begin{equation}\label{eq:minerr}
      \theta = \frac{\Lambda_{11}-\Sigma_{12}}{\Lambda_{11}+\Sigma_{11}}\, .
      \end{equation}
      [...]
      It is a generalization of CUPED in the sense that when $\Lambda_{11}=0$, $\theta = -\Sigma_{12}/\Sigma_{11}$ reduces to CUPED.
    inherits: ['Section 4, ANA model']
    depends_on: []
    readings:
      - choice: 'the range of θ and the law in the expectation'
        reading: 'θ ranges over all reals; E is over both δ and ε'
        evidence: 'the Theorem puts no bound on θ, and the error δ - Δ* involves both'
  - label: 'Equation (5)'
    kind: result
    source: own
    statement: |
      \begin{thm}
      Among ANA estimators $\Delta^* := \Delta_2 + \theta \Delta_1$, the mean squared error $\e [(\delta - \Delta^*)^2]$ is minimized when
      \begin{equation}\label{eq:minerr}
      \theta = \frac{\Lambda_{11}-\Sigma_{12}}{\Lambda_{11}+\Sigma_{11}}\, .
      \end{equation}
      The correlation between $\delta$ and $\Delta^*$ is maximized when
      \begin{equation}\label{eq:maxcorr}
      \theta = \frac{(\Lambda_{12}+\Sigma_{12})(\Lambda_{12}+\Lambda_{22})-(\Lambda_{11}+\Lambda_{12})(\Lambda_{22}+\Sigma_{22})}{(\Lambda_{12}+\Sigma_{12})(\Lambda_{11}+\Lambda_{12})-(\Lambda_{12}+\Lambda_{22})(\Lambda_{11}+\Sigma_{11})} \, .
      \end{equation}
      \end{thm}
    inherits: ['Section 4, ANA model']
    depends_on: ['Equation (3)']
    readings:
      - choice: 'the range of θ'
        reading: 'θ ranges over all reals'
        evidence: 'the Theorem puts no bound on θ'
      - choice: 'the sign of the posterior weight on Δ_2, not stated'
        reading: 'no restriction; the Theorem is read as claimed for every Λ and Σ'
        evidence: 'no condition is printed. The remark after the Theorem calls the estimator a rescaled posterior mean, which preserves the sign of the correlation only when that weight is positive (finding 1)'
symbols:
  - name: '\vDelta, \vdelta, \veps'
    meaning: 'macros for under-tilded Δ, δ, ε: the two-component vectors'
  - name: '\e, \var, \bX'
    meaning: 'macros for E, Var, and bold X'
  - name: 'Δ_1, Δ_2'
    meaning: 'Δ(M_1), the ANA component, and Δ(M_2), the signal component'
  - name: 'δ'
    meaning: 'the true ATE; also the treatment coefficient in ANCOVA1 and ANCOVA2'
  - name: 'A'
    meaning: 'the treatment indicator A_i in Section 2.2; the shrinkage factor λ^2/(λ^2+σ^2) in Section 4.1'
  - name: 'C'
    meaning: 'the determinant in Equation (3); also the control-group subscript in Cov_C'
  - name: 'λ^2, σ^2'
    meaning: 'the sums of all entries of Λ and of Σ, so the prior and noise variances of δ and Δ'
  - name: 'Δ^*'
    meaning: 'Δ_2 + θ Δ_1 in Section 4.2; Δ(Y)^* is Δ(Y) - θ Δ(X) in Section 2.2'
  - name: 'θ'
    meaning: 'sign differs: δhat + θ δhat_0 in Section 2.1, Δ(Y) - θ Δ(X) in Section 2.2'
```

## Setting as formalized

- **§2.1** is stated for random variables on any probability space: integrable for the means,
  square-integrable for the variances. In the third insight each arm's pre-period data are
  independent draws from one law `ρ` on any measurable space, and a metric is one function of the
  sample for each sample size. The two arms need not be independent of each other.
- **§2.2, `θ*`** uses `IsPairedSample`: a treatment sample of pairs `(Y₁, X₁)` and a control sample
  of pairs `(Y₀, X₀)`, pairwise independent within each arm and independent across arms. `θ` is
  fixed, not estimated.
- **§2.2, the regressions** are least-squares fits to one finite data set, with the design matrices
  of the two displays. Nothing is random there; the identities hold for every data set in which the
  covariate varies within the arms.
- **§4.2** (the Theorem) is stated for `δ₁, δ₂, ε₁, ε₂` on any probability space with the moment
  conditions `Moments`: `cov δ = Λ`, `cov ε = Σ`, `δ` and `ε` uncorrelated, and `E δ = E ε = 0`.
  The Theorem is a second-moment statement, so normality is not needed; the paper's normal model
  satisfies the conditions (`moments_of_gaussian`). Index `0` in Lean is the paper's component 1
  (the ANA component), and index `1` is component 2.
- **§4.1, bivariate posterior:** for independent normal `δ` and `ε`, the law of `δ` given `Δ` is
  `N(SΔ, (I − S)Λ)` (`posterior_law`), so eq. (3) is about the conditional expectation, and
  `1ᵀ(I − S)Λ1` is the posterior variance of `δ₁ + δ₂` (`posterior_variance`). The univariate
  posterior variance `Aσ²` is taken as printed.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (1), first insight | a mean-zero augmentation keeps the mean | correct | `aug_unbiased` |
| Second insight | `var(δ̂ + θδ̂₀)`, optimal `θ`, minimum `var δ̂ (1 − corr²)` | correct | `aug_var`, `aug_opt`, `aug_min` |
| Third insight | `Δ_pre(M)` is mean zero for any metric `M` | needs `E M_{nt} = E M_{nc}` (finding 3) | `deltaPre_max_counterexample`; `E_deltaPre`, `E_deltaPre_equal`, `E_deltaPre_mean` |
| §2.2, ANCOVA2 display | the coefficient on `A` estimates `δ` as `Δ(Y) − Δ(f(X))` | needs centred `X` (finding 4) | `ancova2_uncentred_counterexample`; `ancova2_centred`, `ancova2_printed` |
| §2.2, ANCOVA1 display | the same | correct | `ancova1_eq` |
| Eq. (2) | optimal common `θ` | correct | `thetaOpt_optimal` |
| §2.2 | `θ*` "converges to `(1 − p) cov_T + p cov_C`" | missing `/var X` (finding 5) | `thetaOpt_limit_counterexample`; `thetaOpt_p` |
| §2.2, ANCOVA1 | pooled covariance `p cov_T + (1 − p) cov_C` | correct for a pre-experiment covariate | `Cov_mix`, `Cov_mix_pre` |
| §2.2, ANCOVA2 | weights `(1 − p) cov_T + p cov_C` | correct for centred `X` | `ancova2_centred` |
| §2.2 | ANCOVA2 is better than ANCOVA1 | correct, comparing variances at the two weightings | `ancova2_better` |
| §2.2 | asymptotic equivalence with ANCOVA1, ANCOVA2 (Tsiatis et al.) | not formalized | none |
| Eq. (3) | `E[δ \| Δ₁, Δ₂]` | correct | `posterior_mean`, `bivmean` |
| §4.1 | `1ᵀ(I − S)Λ1 < Aσ²` | weak inequality only (finding 2) | `bayes_strict_fails`; `bayes_le`, `bayes_gap`, `bayes_eq_iff`, `posterior_variance` |
| Theorem, eq. (4) | `θ = (Λ₁₁ − Σ₁₂)/(Λ₁₁ + Σ₁₁)` minimizes `E(δ − Δ*)²` | correct | `mse_eq`, `thetaErr_optimal`, `thetaErr_cuped` |
| Theorem, eq. (5) | printed `θ` maximizes `corr(δ, Δ*)` | needs `k > 0` (finding 1) | `thetaCorr_counterexample`; `thetaCorr_optimal`, `thetaCorr_minimal` |
| §3, §5 | advantages; empirical results | not formalized | none |

## Findings

### 1. Eq. (5) maximizes the correlation only when `k > 0` (minor)

Write `a = Λ₁₁ + Λ₁₂`, `b = Λ₁₂ + Λ₂₂`, `B = Λ + Σ`, and
`k = b B₁₁ − a B₁₂ = (Λ₁₂ + Λ₂₂)(Λ₁₁ + Σ₁₁) − (Λ₁₁ + Λ₁₂)(Λ₁₂ + Σ₁₂)`. Then
`cov(δ, Δ*) = b + θa` and `var Δ* = B₂₂ + 2θB₁₂ + θ²B₁₁`, so

`corr(δ, Δ*) = (b + θa)/√(var δ · (B₂₂ + 2θB₁₂ + θ²B₁₁))`.

This function of `θ` has one critical point, `θ* = (aB₂₂ − bB₁₂)/k`, which is eq. (5). At `θ*`
the numerator is `b + θ*a = M/k` with `M = a²B₂₂ − 2abB₁₂ + b²B₁₁ ≥ 0`, so the correlation at the
critical point has the sign of `k`. When `k > 0` it is the maximum (`thetaCorr_optimal`, through
the real-variable lemma `corr_quad_bound`). When `k < 0` it is the minimum, the correlation there
is negative, and the supremum is approached as `θ` goes to `+∞` or `−∞` without being attained.
When `k = 0` eq. (5) divides by zero.

Basis: Lean proves the maximum for `k > 0`, the minimum for `k < 0` (`thetaCorr_minimal`), and the
counterexample below. That the supremum is not attained when `k < 0` is derived by hand. Eq. (5) still finds the critical point of `corr²` correctly when `k < 0`. What fails is the sign of the correlation at that point.

`k/det(Λ + Σ)` is the coefficient of `Δ₂` in the posterior mean (3). So the paper's reading of
eq. (5), "a rescaled Bayesian posterior mean estimator such that `Δ₂` receives no shrinkage", is
right, but the rescaling divides by a negative number when the posterior weight on `Δ₂` is
negative, which flips the sign of the correlation.

Counterexample (`thetaCorr_counterexample`, and `test_theta_corr_counterexample`): the paper's normal
model with `Λ = diag(1, 1/10)` and `Σ = [[2, 1], [1, 1]]`, both positive definite. Then `k = −7/10`,
eq. (5) gives `θ = −10/7`, and `corr(δ, Δ*(−10/7)) < 0 < corr(δ, Δ*(1))`. In this example the signal
component carries little of the effect, which is the opposite of the paper's intended use.

With the paper's §5 estimates `k > 0` (`test_paper_estimates`, exact computation), so the empirical
section is unaffected. The finding is minor: the formula is right on the region the paper has in
mind, and the statement is missing the condition.

### 2. The §4.1 inequality is weak, with equality when `Σ1 ∥ Λ1` (minor)

The paper states `1ᵀ(I − S)Λ1 < Aσ²` and omits the proof. The exact gap is

`Aσ² − 1ᵀ(I − S)Λ1 = g²/((λ² + σ²) det(Λ + Σ))`,
`g = Λ₁₁Σ₁₂ + Λ₁₁Σ₂₂ − Λ₁₂Σ₁₁ + Λ₁₂Σ₂₂ − Λ₂₂Σ₁₁ − Λ₂₂Σ₁₂`

(`bayes_gap`), so the weak inequality holds whenever `det(Λ + Σ) > 0` and
`λ² + σ² > 0` (`bayes_le`). `g` is the cross product of the row sums `Λ1` and `Σ1`, so the gap is
zero exactly when the two vectors are parallel (`bayes_eq_iff`). `Λ = Σ = I` gives `1 = 1`
(`bayes_strict_fails`), and so does any `Σ` proportional to `Λ`. All of this is proved in Lean; the
Python test repeats it on examples. In
words: decomposing the metric helps the Bayesian posterior only when the two components have
different signal-to-noise profiles. The finding is minor because equality is a measure-zero case.

### 3. The third insight needs `E M_{nt} = E M_{nc}` (minor)

The paper says that for "any metric" `M` computed on pre-experiment data, "e.g., `f(X)`-bar or a
percentile", `Δ_pre(M) = M(X_pre)_t − M(X_pre)_c` "is a mean-zero augmentation". The exact
statement is `E Δ_pre(M) = E M_{nt} − E M_{nc}` (`E_deltaPre`), the difference of the metric's
expectations at the two sample sizes. So `Δ_pre(M)` is mean zero exactly when the metric has the same
expectation at the two sizes. That holds with equal arms (`E_deltaPre_equal`), for a sample mean at
any arm sizes (`E_deltaPre_mean`), and for any other unbiased statistic. The sample variance with
divisor `n − 1` is a non-linear example (exact computation,
`test_third_insight_unbiased_nonlinear_metric`). For a metric whose bias depends on the sample size,
unequal arms give a nonzero mean.

Counterexample (Lean: `deltaPre_max_counterexample`; also `test_third_insight`): a fair `0/1` signal,
the sample maximum (the 100th percentile), arms of sizes 2 and 1: `E Δ_pre = 3/4 − 1/2 = 1/4`.
The Python test also computes a nonzero mean for a sample median of a skewed signal and for a ratio
metric. For metrics that are smooth functions of means the bias is `O(1/n)`, below the `O(1/√n)`
standard error, so the claim holds to first order and the practical advice stands (hand argument, not
proved). The finding is minor: the paper's later sections lean on this insight for ratio and
percentile metrics and should say "asymptotically".

### 4. ANCOVA2 as printed needs a centred covariate (minor)

§2.2 prints ANCOVA2 as `Yᵢ = α + δAᵢ + βXᵢ + (γXᵢ)Aᵢ + εᵢ`, with `δ` the average effect, and says that
both regressions estimate `δ` by `Ȳ_t − Ȳ_c − (f̄(X_t) − f̄(X_c))` for some `f`. The fitted coefficient
on `A` in that regression is the difference of the two arm fits at `X = 0`. It equals the coefficient
with `X − X̄` in place of `X`, minus `(β_T − β_C)X̄` (`ancova2_printed`), and this term does not shrink
with the sample size.

Counterexample (Lean: `ancova2_uncentred_counterexample`; also
`test_ancova2_printed_does_not_estimate_ate`): `X = 0, 2, 0, 2`, `A = 1, 1, 0, 0`, `Y(1) = X`, and
`Y(0) = 0`, so `Y = 0, 2, 0, 0`, in any number of copies. The average effect is `1`, and the paper's
form is `1` for every function `f`, because the two arms have the same covariate values. The printed
regression gives `0`, and the centred one gives `1`.

Repair (Lean: `ancova2_centred`): with `X − X̄`, the coefficient is
`Δ(Y) − ((1 − p)β_T + pβ_C)Δ(X)`, which is the paper's form with a linear `f` and the weights that the
paper gives for ANCOVA2. ANCOVA1 needs no centring: its coefficient is `Δ(Y) − β̂Δ(X)` with `β̂` the
pooled within-arm slope (`ancova1_eq`). The finding is minor because the omission is easily repaired
and the weights the paper goes on to use are those of the centred regression.

The counterexample is about the fitted coefficient on given data sets of growing size. No limit in
probability is proved.

### 5. §2.2: the limit of `θ*` is missing `/var X`, and it is exact (nit)

After eq. (2) the paper says "This `θ` asymptotically converges to
`(1 − p) Cov_T[X, Y] + p Cov_C[X, Y]`". For a pre-experiment covariate eq. (2) equals
`((1 − p) cov_T + p cov_C)/var X` exactly at every sample size, with `p = nt/(nt + nc)` (Lean:
`thetaOpt_p`): no limit is needed, and the division by `var X` is missing. Counterexample (Lean:
`thetaOpt_limit_counterexample`): for `Y = X = ±2`, a fair coin, `θ* = 1` at all positive arm sizes,
and the printed limit is `4` for every `p`. The preceding sentences work with covariances because the
regression coefficient is `Cov/Var` with a common denominator, so the meaning is clear, and the
severity is nit. The verdict is `corrected` because the slip is in what the paper asserts.

## Checked and correct, with no finding

- The second insight's "variance reduction ... is equal to the correlation" means the squared
  correlation, as the display shows (`aug_min`).
- ANCOVA1 has the treatment indicator, so its slope uses the within-arm covariance
  `p cov_T + (1 − p) cov_C` for any covariate means, as the paper says (`ancova1_eq`). The covariance
  of the pooled data without the indicator has the extra term
  `p(1 − p)(μ_{Y,T} − μ_{Y,C})(μ_{X,T} − μ_{X,C})` (`Cov_mix`). It vanishes when either the covariate
  means or the outcome means agree, or when `p` is 0 or 1; a pre-experiment covariate gives the
  first (`Cov_mix_pre`).
- "When `p = 0.5`, ANCOVA1 and ANCOVA2 are equivalent" holds for the population weightings
  (`ancova2_better`). The fitted coefficients can still differ in a finite sample: with
  `X = 0, 1, 0, 2`, `Y = 0, 1, 0, 0`, `A = 1, 1, 0, 0` the two slopes are `1/5` and `1/2` (exact
  computation, `test_ancovas_differ_in_finite_samples_at_half`). The paper's claims in this section
  are asymptotic, so this is not a finding.
- Eq. (4): `E(δ − Δ*)² = (1 − θ)²Λ₁₁ + Σ₂₂ + θ²Σ₁₁ + 2θΣ₁₂` (`mse_eq`). It does not involve
  `Λ₁₂` or `Λ₂₂`. The minimizer reduces to CUPED's `−Σ₁₂/Σ₁₁` when `Λ₁₁ = 0`
  (`thetaErr_cuped`), as the paper says.
- §5's numbers are consistent with the formulas: the noise variance of `Δ₁` is about five times
  that of `Δ₂` (`4.020/0.811`; the total variances under the model are 4.596 and 5.140), the effect variance ratio is below `1/7` (`0.576/4.329`), and the
  sampling variances order as `Δ₂ < ANA_corr < ANA_err`, as Figure 3 reports
  (`test_paper_estimates`, exact computation).
- `Δ*` estimates `δ` with bias `−(1 − θ)δ₁` for a given effect (by hand), so a significance test based
  on it is a test about `θδ₁ + δ₂`. The paper calls `Δ*` a proxy and describes the trade-off.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Eq. (1) | integrable `δ̂` and `δ̂₀` | the means exist | implied: the paper takes their expectations |
| Second insight | square-integrable `δ̂` and `δ̂₀`; `var δ̂₀ > 0`; `var δ̂ > 0` for the minimum | the variances exist and the ratios are defined | implied by the displays |
| Third insight | each arm's data are independent draws from one law; the metric is integrable | defines `E M_n` | implied: pre-experiment data of randomized arms |
| Third insight, repairs | `nt = nc`, or a sample mean with non-empty arms | false without it (finding 3) | **added; the paper omits it** |
| Eq. (2) and the weights of `θ*` | pairs independent within and across arms; square-integrable; `var X̄_t + var X̄_c > 0` | variances of the arm means add | independence across arms is implicit in eq. (2); the rest is implied by the display |
| Weights of `θ*`, ANCOVA2 better | `var X₁ = var X₀ > 0` in the variance comparison; `var X₁ = var X₀` in the identity | one `var X` | stated: "the denominator is the same for treatment and control" |
| Pooled covariance | `E_T X = E_C X` | removes the between-arm term | implied for a pre-experiment covariate |
| ANCOVA2 | `X` varies in both arms | the arm slopes are identified | implied: the fit is unique only then |
| ANCOVA2, repair | `X` centred at its mean over all units | false without it (finding 4) | **added; the paper omits it** |
| ANCOVA1 | both arms non-empty; `X` varies in at least one | the slope is identified | implied, as above |
| Eq. (3), §4.1 | `δ` and `ε` independent; `E ε = 0` | the normal posterior | implied by the paper's posterior formula |
| Eq. (3) | `det(Λ + Σ) ≠ 0` | the display divides by it | implied |
| §4.1, posterior variance | `Σ` positive definite | used to show that `(I − S)Λ` is a covariance matrix | regularity |
| §4.1, weak inequality | `det(Λ + Σ) > 0`, `λ² + σ² > 0` | the ratios are defined | implied for covariance matrices |
| Eq. (4) | `Λ₁₁ + Σ₁₁ > 0` | the display divides by it | implied |
| Eq. (5) | `Λ + Σ` positive definite, `var δ > 0` | the correlation is defined | implied |
| Eq. (5), repair | `k > 0` | false without it (finding 1) | **added; the paper omits it** |

## Upstream search

Searched with `scripts/find-upstream.py`; logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-24-deng-hagar-stevens-review.txt` and `2026-12-24-deng-hagar-stevens-fixes.txt`. PaperLib
paths are relative to `.lake/packages/PaperLib/PaperLib/`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Conditioning a normal vector on a noisy linear observation | present, used | `ProbabilityTheory.condDistrib_linearObs_noisy_of_posDef` (`Probability/Filtering/LinearObservation.lean`), with `H = I` |
| The posterior covariance is positive semidefinite | present, used | `ProbabilityTheory.posSemidef_kalmanMeasUpdateCov` (`Probability/Filtering/KalmanRecursion.lean`) |
| Interacted least squares as two arm-wise fits | present, used | `ProbabilityTheory.multipleOlsEstimate_interactionDesign_treatment` (`Statistics/LinearModel/RobustVariance.lean`) |
| Correlation | present, used | `ProbabilityTheory.pearsonCorr` (`Statistics/Dependence/Correlation.lean`) |
| Control-variate variance and optimal coefficient for two independent samples | present, used | `variance_deltaCv`, `variance_sub_mul_eq_sq` (`ExperimentLib/Statistics/Regression/ControlVariatePopulation.lean`) |
| Asymptotic equivalence of ANCOVA1 and ANCOVA2 with CUPED | partial | Causalean's `Stat/CLT/AsymptoticLinearity.lean` has asymptotic linearity of estimators in general, and PaperLib's `Statistics/LinearModel/Consistency.lean` has consistency of pooled least squares; neither treats a two-arm regression with a covariate. Terms: `ANCOVA`, `Tsiatis`, `Lin.?s? (estimator\|adjust\w*)`, `regression adjust\w*`, `asymptotic(ally)? linear`, `interacted` |

## Not formalized

- The asymptotic equivalence of ANCOVA1 and ANCOVA2 with CUPED (cited from Tsiatis et al.), tagged
  `paper_not_formalized`. The coefficients are computed exactly, but a proof also needs the limits of
  the estimated slopes and a comparison of the estimators at the `1/√n` scale.
- The univariate posterior `E[δ | Δ] = AΔ`, `var[δ | Δ] = Aσ²` of §4.1, taken as printed.
- §3 (flexible metric and augmentation forms). It makes no new claim: its opening restates the
  equivalences of §2.2.
- §5 (empirical results on 25 experiments).

## Statement grades

The first back-translation (2026-12-24) was written by a reviewer who read only the Lean. It graded
aliases of seven labels `weaker`, because they were proved on finite probability spaces or as matrix
algebra. The statements were then generalized or replaced, and the entries below were
rewritten by the author of the new statements. A separate reader (2026-12-24) checked the new entries
and agreed with each grade.

Notation: `Δ(Y) = Ȳ_t − Ȳ_c`; `θ*` is the coefficient of eq. (2) as printed; `p = nt/(nt + nc)`. "Two-arm
sample" means `nt` pairs with the law of `(Y₁, X₁)` and `nc` pairs with the law of `(Y₀, X₀)`,
pairwise independent within arms and independent across arms, all variables square-integrable, on any
probability space. "Moment model" means `δ₁, δ₂, ε₁, ε₂` square-integrable with mean zero on any
probability space, `cov δ = Λ`, `cov ε = Σ`, and `cov(δᵢ, εⱼ) = 0`; `δ = δ₁ + δ₂` and
`Δ*(θ) = (δ₂ + ε₂) + θ(δ₁ + ε₁)`. "Normal model" means `δ ~ N(0, Λ)` and `ε ~ N(0, Σ)` independent.

```yaml
- alias: eq_1
  label: "Equation (1)"
  grade: regularity
  back_translation: |
    For integrable d and d₀ on any probability space with E d₀ = 0, E(d + d₀) = E d.
- alias: insight_2_var
  label: "Section 2.1, second insight"
  grade: regularity
  back_translation: |
    For square-integrable d, d₀ and any real θ, Var(d + θd₀) = Var d + θ² Var d₀ + 2θ Cov(d, d₀).
- alias: insight_2_opt
  label: "Section 2.1, second insight"
  grade: regularity
  back_translation: |
    For square-integrable d, d₀ with Var d₀ > 0 and θ₀ = −Cov(d₀, d)/Var d₀, Var(d + θ₀d₀) ≤ Var(d
    + θd₀) for every real θ.
- alias: insight_2_min
  label: "Section 2.1, second insight"
  grade: regularity
  back_translation: |
    For square-integrable d, d₀ with positive variances and the same θ₀, Var(d + θ₀d₀) = Var d (1
    − Cov(d₀, d)²/(Var d Var d₀)) = Var d (1 − Corr(d, d₀)²).
- alias: insight_3_counterexample
  label: "Section 2.1, third insight"
  grade: counterexample
  back_translation: |
    Independent arms of 2 and 1 fair coin flips; the metric is 1 if any flip in the arm is 1 and 0
    otherwise. Then E Δ_pre = 1/4.
- alias: insight_3_exact
  label: "Section 2.1, third insight"
  grade: repair
  back_translation: |
    Let the arms' data be nt and nc independent draws from one law ρ, the arms possibly dependent,
    and let M_n be a function of a sample of size n for each n, integrable at nt and nc. Then E
    Δ_pre = E M_nt − E M_nc, and E Δ_pre = 0 if and only if the two expectations are equal.
- alias: insight_3_equal
  label: "Section 2.1, third insight"
  grade: repair
  back_translation: |
    In the same setting with both arms of size n and M_n integrable, E Δ_pre = 0.
- alias: insight_3_mean
  label: "Section 2.1, third insight"
  grade: repair
  back_translation: |
    In the same setting with nt, nc > 0 and M_n the sample mean of f(X), f measurable and
    integrable, E Δ_pre = 0.
- alias: sec_2_2_ancova_counterexample
  label: "Section 2.2, ANCOVA1 and ANCOVA2"
  grade: counterexample
  back_translation: |
    Take m > 0 copies of four units with X = 0, 2, 0, 2, A = 1, 1, 0, 0, Y(1) = X, Y(0) = 0. The
    average of Y(1) − Y(0) is 1; for every real function f, Δ(Y) − Δ(f(X)) = 1; the least-squares
    coefficient on A in the regression on 1, A, X, AX is 0; with X minus its mean over all units
    in place of X it is 1.
- alias: sec_2_2_ancova_centred
  label: "Section 2.2, ANCOVA1 and ANCOVA2"
  grade: repair
  back_translation: |
    For any finite data set in which X is not constant in either arm, the least-squares
    coefficient on A in the regression on 1, A, X − X̄, A(X − X̄) is Δ(Y) − ((1 − p)β_T +
    pβ_C)Δ(X), with p the proportion treated and β_z the least-squares slope of Y on X in arm z.
- alias: sec_2_2_ancova_printed
  label: "Section 2.2, ANCOVA1 and ANCOVA2"
  grade: side result
  back_translation: |
    For the same data sets, the coefficient on A with X not centred is the coefficient with X
    centred minus (β_T − β_C)X̄.
- alias: sec_2_2_ancova1
  label: "Section 2.2, ANCOVA1 and ANCOVA2"
  grade: matched
  back_translation: |
    For any finite data set with both arms non-empty and X not constant in at least one, the
    least-squares coefficient on A in the regression on 1, A, X is Δ(Y) − bΔ(X), where b is the
    sum over arms of the within-arm sums of products of X and Y, divided by the sum over arms of
    the within-arm sums of squares of X.
- alias: eq_2
  label: "Equation (2)"
  grade: regularity
  back_translation: |
    For a two-arm sample with Var X̄_t + Var X̄_c > 0, θ* = (Cov(Ȳ_t, X̄_t) + Cov(Ȳ_c, X̄_c))/(Var
    X̄_t + Var X̄_c) minimizes Var(Δ(Y) − θΔ(X)) over real θ, and any θ with the same variance
    equals θ*.
- alias: sec_2_2_theta_counterexample
  label: "Section 2.2, weights of θ*"
  grade: counterexample
  back_translation: |
    For arms of any positive sizes with Y = X = ±2, a fair coin, all units independent, θ* = 1.
    For every real p, (1 − p) Cov(X, X) + p Cov(X, X) = 4.
- alias: sec_2_2_theta_p
  label: "Section 2.2, weights of θ*"
  grade: repair
  back_translation: |
    For a two-arm sample with nt, nc > 0 and Var X₁ = Var X₀, θ* = ((1 − p) Cov(Y₁, X₁) + p
    Cov(Y₀, X₀))/Var X₀, an identity at every sample size.
- alias: sec_2_2_ancova2
  label: "Section 2.2, weights of θ*"
  grade: repair
  back_translation: |
    The same statement as sec_2_2_ancova_centred: the regression with X − X̄ weights the arm
    slopes by 1 − p and p.
- alias: sec_2_2_pooled
  label: "Section 2.2, weights of θ*"
  grade: regularity
  back_translation: |
    Let T and C be laws of a unit in the two arms, Y and X square-integrable under both, and 0 ≤ p
    ≤ 1. If E_T X = E_C X, then under the mixture pT + (1 − p)C, Cov(Y, X) = p Cov_T(Y, X) + (1 −
    p) Cov_C(Y, X).
- alias: sec_2_2_pooled_general
  label: "Section 2.2, weights of θ*"
  grade: side result
  back_translation: |
    Without the condition on the means, the mixture covariance has the additional term p(1 −
    p)(E_T Y − E_C Y)(E_T X − E_C X).
- alias: sec_2_2_better
  label: "Section 2.2, ANCOVA2 better"
  grade: regularity
  back_translation: |
    For a two-arm sample with nt, nc > 0 and Var X₁ = Var X₀ = V > 0, let θ₁ = (p c₁ + (1 − p)
    c₀)/V and θ₂ = ((1 − p) c₁ + p c₀)/V, with c₁ = Cov(Y₁, X₁) and c₀ = Cov(Y₀, X₀). Then
    Var(Δ(Y) − θ₂Δ(X)) ≤ Var(Δ(Y) − θ₁Δ(X)), the difference is Var Δ(X) ((1 − 2p)(c₁ − c₀)/V)²,
    and θ₁ = θ₂ if p = 1/2. The coefficients are fixed, not estimated.
- alias: eq_3
  label: "Equation (3)"
  grade: regularity
  back_translation: |
    In the normal model with Λ, Σ positive semidefinite and C = det(Λ + Σ) ≠ 0, the conditional
    expectation of δ₁ + δ₂ given the vector Δ = δ + ε is almost surely C⁻¹[(Λ₁₁ + Λ₁₂)(Λ₂₂ + Σ₂₂)
    − (Λ₁₂ + Σ₁₂)(Λ₁₂ + Λ₂₂)]Δ₁ + C⁻¹[(Λ₁₂ + Λ₂₂)(Λ₁₁ + Σ₁₁) − (Λ₁₂ + Σ₁₂)(Λ₁₁ + Λ₁₂)]Δ₂.
- alias: eq_3_coef
  label: "Equation (3)"
  grade: side result
  back_translation: |
    For real symmetric 2 by 2 matrices Λ and Σ, the entries of (1, 1)Λ(Λ + Σ)⁻¹ are those two
    coefficients.
- alias: sec_4_1_counterexample
  label: "Section 4.1, posterior variance inequality"
  grade: counterexample
  back_translation: |
    For Λ = Σ = I, V_biv = 1 and V_uni = 1, so V_biv < V_uni fails. Here V_biv = 1ᵀ(I − S)Λ1 with
    S = Λ(Λ + Σ)⁻¹, a = 1ᵀΛ1, b = 1ᵀΣ1, and V_uni = ab/(a + b).
- alias: sec_4_1_le
  label: "Section 4.1, posterior variance inequality"
  grade: repair
  back_translation: |
    For real symmetric Λ, Σ with det(Λ + Σ) > 0 and a + b > 0, V_biv ≤ V_uni. Here V_biv = 1ᵀ(I −
    S)Λ1 with S = Λ(Λ + Σ)⁻¹, a = 1ᵀΛ1, b = 1ᵀΣ1, and V_uni = ab/(a + b).
- alias: sec_4_1_gap
  label: "Section 4.1, posterior variance inequality"
  grade: repair
  back_translation: |
    If det(Λ + Σ) ≠ 0 and a + b ≠ 0, then V_uni − V_biv = g²/((a + b) det(Λ + Σ)), with g = Λ₁₁Σ₁₂
    + Λ₁₁Σ₂₂ − Λ₁₂Σ₁₁ + Λ₁₂Σ₂₂ − Λ₂₂Σ₁₁ − Λ₂₂Σ₁₂. Here V_biv = 1ᵀ(I − S)Λ1 with S = Λ(Λ + Σ)⁻¹, a
    = 1ᵀΛ1, b = 1ᵀΣ1, and V_uni = ab/(a + b).
- alias: sec_4_1_eq_iff
  label: "Section 4.1, posterior variance inequality"
  grade: repair
  back_translation: |
    If det(Λ + Σ) ≠ 0 and a + b ≠ 0, then V_biv = V_uni if and only if (Λ₁₁ + Λ₁₂)(Σ₁₂ + Σ₂₂) =
    (Λ₁₂ + Λ₂₂)(Σ₁₁ + Σ₁₂). Here V_biv = 1ᵀ(I − S)Λ1 with S = Λ(Λ + Σ)⁻¹, a = 1ᵀΛ1, b = 1ᵀΣ1, and
    V_uni = ab/(a + b).
- alias: sec_4_1_posterior_variance
  label: "Section 4.1, posterior variance inequality"
  grade: side result
  back_translation: |
    In the normal model with Λ positive semidefinite and Σ positive definite, the variance of δ₁ +
    δ₂ under the conditional law of δ given δ + ε is almost surely 1ᵀ(I − S)Λ1, S = Λ(Λ + Σ)⁻¹.
- alias: eq_4
  label: "Equation (4)"
  grade: regularity
  back_translation: |
    In the moment model with Λ₁₁ + Σ₁₁ > 0, θ = (Λ₁₁ − Σ₁₂)/(Λ₁₁ + Σ₁₁) minimizes E(δ − Δ*(θ))²
    over real θ.
- alias: eq_4_mse
  label: "Equation (4)"
  grade: side result
  back_translation: |
    In the moment model, E(δ − Δ*(θ))² = (1 − θ)²Λ₁₁ + Σ₂₂ + θ²Σ₁₁ + 2θΣ₁₂ for every real θ.
- alias: eq_4_cuped
  label: "Equation (4)"
  grade: matched
  back_translation: |
    If Λ₁₁ = 0, then (Λ₁₁ − Σ₁₂)/(Λ₁₁ + Σ₁₁) = −Σ₁₂/Σ₁₁ (both sides are 0 when Σ₁₁ = 0).
- alias: eq_5_counterexample
  label: "Equation (5)"
  grade: counterexample
  back_translation: |
    Let Λ = diag(1, 1/10) and Σ = [[2, 1], [1, 1]], both positive definite, and take the normal
    model. Then k = (Λ₁₂ + Λ₂₂)(Λ₁₁ + Σ₁₁) − (Λ₁₁ + Λ₁₂)(Λ₁₂ + Σ₁₂) = −7/10, the θ of eq. (5) is
    θ₀ = −10/7, and Corr(δ, Δ*(θ₀)) < 0 < Corr(δ, Δ*(1)).
- alias: eq_5_minimal
  label: "Equation (5)"
  grade: side result
  back_translation: |
    In the moment model with Λ₁₁ + Σ₁₁ > 0, det(Λ + Σ) > 0, Λ₁₁ + 2Λ₁₂ + Λ₂₂ > 0, and k = (Λ₁₂ +
    Λ₂₂)(Λ₁₁ + Σ₁₁) − (Λ₁₁ + Λ₁₂)(Λ₁₂ + Σ₁₂) < 0, the θ of eq. (5) minimizes Corr(δ, Δ*(θ)) over
    real θ.
- alias: eq_5
  label: "Equation (5)"
  grade: repair
  back_translation: |
    In the moment model with Λ₁₁ + Σ₁₁ > 0, det(Λ + Σ) > 0, Λ₁₁ + 2Λ₁₂ + Λ₂₂ > 0, and k = (Λ₁₂ +
    Λ₂₂)(Λ₁₁ + Σ₁₁) − (Λ₁₁ + Λ₁₂)(Λ₁₂ + Σ₁₂) > 0, the θ of eq. (5) maximizes Corr(δ, Δ*(θ)) over
    real θ.
```

## Proof sketches

```yaml
- label: "Equation (1)"
  sketch: |
    `aug_unbiased` is linearity of the integral: the added term has mean zero, so the mean of `δ̂
    + δ̂₀` is the mean of `δ̂`.
- label: "Section 2.1, second insight"
  sketch: |
    `aug_var` is Mathlib's variance of a sum. The coefficient `−cov(δ̂₀, δ̂)/var δ̂₀` is minus the
    control-variate coefficient, so `aug_opt` follows from completing the square in `θ`, which
    needs `var δ̂₀ > 0`. `aug_min` evaluates the square at the minimizer and writes `cov²/(var δ̂
    var δ̂₀)` as the squared `pearsonCorr`.
- label: "Section 2.1, third insight"
  sketch: |
    Each arm's data have the law of `n` independent draws, so the expectation of the difference is
    `E M_{nt} − E M_{nc}`, whatever the dependence between arms (`E_deltaPre`). This is zero when
    `nt = nc`, and for a sample mean because both expectations equal the population mean
    (`E_deltaPre_mean`). For the printed claim, take a fair `0/1` signal and the sample maximum:
    its mean is `3/4` for two draws and `1/2` for one, so `E Δ_pre = 1/4` with arms of sizes 2 and
    1.
- label: "Section 2.2, ANCOVA1 and ANCOVA2"
  sketch: |
    PaperLib's `multipleOlsEstimate_interactionDesign_treatment` says that the interacted fit is a
    separate fit in each arm, so the coefficient on `A` is the difference of the two arm fits at
    the origin of the covariate; `ancova2_shift` writes this for the covariate `X − c`. Taking `c
    = X̄` and `X̄ = pX̄_t + (1 − p)X̄_c` gives `ancova2_centred`, and comparing `c = 0` with `c =
    X̄` gives `ancova2_printed`. For ANCOVA1, `ancova1_eq` checks that the stated coefficients
    solve the normal equations, whose solution is unique when `X` varies within an arm. The
    printed ANCOVA2 fails for `X = 0, 2, 0, 2`, `Y = 0, 2, 0, 0`: the arm slopes are `1` and `0`,
    both intercepts are `0`, and the average effect is `1`.
- label: "Equation (2)"
  sketch: |
    For independent arms `var(Δ(Y) − θΔ(X))` is a quadratic in `θ` with leading coefficient `var
    X̄_t + var X̄_c`, and `thetaOpt_eq_cvCoef` identifies the printed ratio with its vertex.
    `variance_deltaCv_eq_sq` completes the square, which gives both that `θ*` is optimal and that
    it is the only minimizer (`thetaOpt_optimal`).
- label: "Section 2.2, weights of θ*"
  sketch: |
    The covariance and variances of the arm means are `cov_T/nt`, `cov_C/nc`, `var X/nt`, and `var
    X/nc` (`covariance_avg`, `variance_avg`). Substituting them in eq. (2) and clearing
    denominators gives `((1 − p) cov_T + p cov_C)/var X` at every sample size (`thetaOpt_p`). The
    printed limit has no division: with `Y = X = ±2` it is `4`, while `θ* = 1`
    (`thetaOpt_limit_counterexample`). The weights of ANCOVA2 are `ancova2_centred`. `Cov_mix`
    expands the covariance under the two-arm mixture, and its between-arm term vanishes when the
    arm means of `X` agree (`Cov_mix_pre`).
- label: "Section 2.2, ANCOVA2 better"
  sketch: |
    By `thetaOpt_p`, the ANCOVA2 weighting is `θ*`. `variance_deltaCv_eq_sq` then gives the excess
    variance at the ANCOVA1 weighting as `var Δ(X)` times the squared difference of the two
    coefficients, and that difference is `(1 − 2p)(cov_T − cov_C)/var X` up to sign. The excess is
    nonnegative and zero at `p = 1/2`.
- label: "Equation (3)"
  sketch: |
    `posterior_law` applies PaperLib's `condDistrib_linearObs_noisy_of_posDef` with the identity
    as observation matrix: given `Δ`, `δ` is `N(SΔ, (I − S)Λ)`. The conditional expectation of `δ₁
    + δ₂` is its integral under that law (Mathlib's `condExp_ae_eq_integral_condDistrib`), which
    is `1ᵀSΔ`. `bivmean` multiplies out `1ᵀΛ(Λ + Σ)⁻¹` with the two-by-two inverse, whose
    determinant is the paper's `C`.
- label: "Section 4.1, posterior variance inequality"
  sketch: |
    `bayes_gap` substitutes the two-by-two inverse and clears denominators to get `Aσ² − 1ᵀ(I −
    S)Λ1 = g²/((λ² + σ²) det(Λ + Σ))`, where `g` is the determinant of the vectors `Λ1` and `Σ1`.
    This gives the weak inequality (`bayes_le`) and equality exactly when `g = 0`
    (`bayes_eq_iff`). At `Λ = Σ = I` both sides equal 1, so the printed strict inequality fails
    (`bayes_strict_fails`). `posterior_variance` reads `1ᵀ(I − S)Λ1` off the posterior law. The
    paper omits its proof, so no printed step can be compared.
- label: "Equation (4)"
  sketch: |
    The target, the estimator, and the error are linear combinations of `(δ₁, δ₂, ε₁, ε₂)`, whose
    covariances are given by the moment conditions (`Moments.cov_lin`). This gives `E(δ − Δ*)² =
    (1 − θ)²Λ₁₁ + Σ₂₂ + θ²Σ₁₁ + 2θΣ₁₂` (`mse_eq`). Completing the square in `θ`, with leading
    coefficient `Λ₁₁ + Σ₁₁ > 0`, gives the minimizer (`thetaErr_optimal`), and setting `Λ₁₁ = 0`
    gives CUPED's coefficient (`thetaErr_cuped`).
- label: "Equation (5)"
  sketch: |
    `cov(δ, Δ*)`, `var δ`, and `var Δ*` come from `Moments.cov_lin`, so the correlation is `(b +
    θa)/√(var δ · q(θ))`. When `k > 0`, `corr_quad_bound` shows that `q(θ)M − det(Λ + Σ)(b + θa)²`
    is a square that vanishes at the printed `θ`, where `b + θa ≥ 0`, so that point is the maximum
    (`thetaCorr_optimal`). When `k < 0`, the same bound applied to `−a` and `−b` makes it the
    minimum (`thetaCorr_minimal`). For the counterexample, `Λ = diag(1, 1/10)` and `Σ = [[2, 1],
    [1, 1]]` give `k = −7/10` and a printed `θ = −10/7` with negative correlation, while `θ = 1`
    has positive correlation.
```
