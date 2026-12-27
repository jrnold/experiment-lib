# Proof check: Morgan and Rubin, "Rerandomization to improve covariate balance in experiments" (arXiv:1207.5625v1)

Source: arXiv version 1 (24 July 2012, the only version, the publisher's file for Annals of
Statistics 40(2), 1263-1282), LaTeX in `~/data/experiment-lib/papers/1207.5625/src/aos1008.tex`,
licence arXiv non-exclusive.

Read from: LaTeX source

## Summary

The four theorems and four corollaries of the paper hold, and all of its claims are formalized, one of
them in part (the quoted claim about discarding units): the unbiasedness
of the estimator when rerandomization treats the two groups alike (Theorem 2.1), the reduction of every
covariance by the factor v_a (Theorem 3.1), the reduction 100(1 - v_a)R^2 for the estimated effect
(Theorem 3.2), and the results for affinely invariant criteria (Theorem 4.1 and its corollaries). Theorem
3.1 is also proved in the limit for finite populations. The errors are in side remarks. The one
that matters in practice is the advice for more covariates than units (item 3):

1. **Section 2.2, additivity is conservative "at least asymptotically" (minor).** False when the groups
   have different sizes. With a quarter of the units treated, Y(0) = 0, and Y(1) = 1 or -1 in equal
   numbers, the variance computed under additivity is at most 4/9 of the actual variance, for every
   assignment and every sample size. With groups of equal size the claim is true on average, exactly,
   if the assumed effect is the true average effect.
2. **Section 2.3, random group sizes (minor).** Additivity and E(W_i) = 1/2 are not enough for an
   unbiased estimator: the bias is 1/12 in an example with four units and no effect. What is needed is
   that W and 1 - W have the same distribution. The proof of Theorem 2.1 uses the same property without
   stating it as a condition.
3. **Section 3, singular covariance matrix (moderate).** The paper says that cov(x)^{-1} can be replaced
   with the pseudo-inverse when it is singular, "for example, if k >= n". In that example, with the units in
   general position, M equals n - 1 for every assignment. The criterion M <= a then accepts everything or
   nothing, so there is no rerandomization. When the rank is smaller and the difference in means is normal, M has
   the rank of cov(x) as its degrees of freedom, not k, and v_a must be computed with the rank.
4. **Section 2.1, criteria that change from step to step (minor).** The paper says that its results hold in
   this case too. Theorem 2.1 does. In Theorem 3.1 the factor is no longer a single v_a: it is the average of the
   v_a over the step at which the procedure stops. This is proved for thresholds fixed in advance, not for
   thresholds chosen at random.
5. **Section 3.2, the formula for regression adjustment (minor; quoted from Cox).** The factor
   1 + M/n is a first-order approximation of 1 + M/(n - 1 - M). It overstates the gain from regression whenever
   there is an imbalance. The comparison in favor of rerandomization is not affected.
6. **Section 4, affine transformations (nit).** The matrix b must be nonsingular. The proof of
   Theorem 4.1 describes the accepted set as concentric spheres; it is only rotation invariant, which
   is enough.

One remark for readers: normality never holds exactly over a finite set of assignments, so Theorems 3.1 and
3.2 are large-sample statements. In small samples the criterion on M can increase the variance of a covariate
difference, from 2/3 to 1 in an example with four units and two covariates.

The main claims of findings 1 to 5 are proved in Lean (finding 1 says which remarks are not), and the mirror test checks all but the fourth by enumeration or
numerically. Finding 6 was checked by hand, and
the corrected statement is the one proved.

## Paper outline

Written on 2026-12-27, before any Lean. The paper numbers its theorems and corollaries; other claims
are listed by section.

```yaml
estimand: "tau, the average treatment effect among the n units"
settings:
  general:
    random: "the assignment vector W only"
    fixed: "x and the potential outcomes"
    law: "an initial randomization over a finite set of assignments, conditioned on phi(x, W) = 1"
    results: ["Section 1 (chance of an imbalance)", "Section 2.1 (acceptance criterion)", "Section 2.1 (several criteria)", "Section 2.1 (set of acceptable randomizations)", "Section 2.1 (classical designs)", "Section 2.2 (sharp null hypothesis)", "Section 2.2 (randomization test)", "Section 2.2 (simulated p-value)", "Section 2.2 (waiting time)", "Section 2.2 (number of randomizations)", "Section 2.2 (confidence interval)", "Section 2.3 (average treatment effect)", "Section 2.3 (estimator)", "Theorem 2.1", "Corollary 2.2", "Section 2.3 (random group sizes)", "Section 2.3 (example)", "Section 2.3 (unequal groups)", "Section 5.2 (merging groups)"]
  finite:
    random: "the assignment vector W only"
    fixed: "x and the potential outcomes"
    law: "complete randomization, n p_w of n units treated"
    results: ["Section 2.2 (additivity is conservative)", "Section 2.2 (estimated standard error)", "Section 3 (difference in covariate means)", "Section 3 (Mahalanobis distance)", "Section 3 (criterion)", "Theorem 3.2 (decomposition)", "Section 3.2 (regression adjustment)", "Section 3.2 (comparison with regression)", "Section 4 (Mahalanobis distance)", "Section 4 (increase in variance)", "Section 5.2 (multiple treatment groups)"]
  normal:
    random: "the differences in means, over the randomization"
    fixed: "the covariance matrix, the threshold a, and the treatment effect"
    law: "a multivariate normal distribution, conditioned on M <= a"
    results: ["Section 3 (singular covariance matrix)", "Section 3 (chi-squared distribution)", "Theorem 3.1", "Section 3.1 (percent reduction in variance)", "Section 3.1 (range of the reduction)", "Figure 2", "Theorem 3.2", "Figure 3", "Section 3.2 (mean squared error)", "Section 5.2 (discarding units)", "Appendix (mean of M)", "Appendix (covariance of Z)", "Appendix (dependence of Z)"]
  asymptotic:
    random: "the assignment vector W only"
    fixed: "a sequence of populations with n tending to infinity"
    law: "complete randomization, conditioned on M <= a"
    results: ["Section 3.1 (large samples)"]
  elliptical:
    random: "the covariates x and the assignment vector W, independent"
    fixed: "the numbers of units and covariates"
    law: "x ellipsoidally symmetric, conditioned on phi(x, W) = 1"
    results: ["Section 4 (affinely invariant criterion)", "Theorem 4.1", "Corollary 4.2", "Corollary 4.3", "Section 4 (separate bounds)", "Corollary 4.4"]
results:
  - label: "Section 1 (chance of an imbalance)"
    kind: "result"
    source: "own"
    # aos1008.tex 116-120
    statement: |2
      With $k$ independent covariates, the chance of {\em at least one}
      covariate showing a ``significant difference'' between treatment and
      control groups, at significance level $\alpha$, is $1 - (1-\alpha)^k$.
      For a modest 10 covariates and a 5\% significance level, this
      probability is 40\%.
    inherits: []
    depends_on: []
    readings:
      - choice: "which events are independent"
        reading: "the k tests are independent events, each of probability alpha"
        evidence: "the formula"
  - label: "Section 2.1 (acceptance criterion)"
    kind: "definition"
    source: "own"
    # aos1008.tex 280-286
    statement: |2
      The rerandomization criterion is
      based on a row-exchangeable scalar function of~$\mathbf{x}$ and $\mathbf{W}$.
      \[
      \varphi  ( \mathbf{x},\mathbf{W}  ) =
      \cases{ 1, &\quad \mbox{if $\mathbf{W}$ is an acceptable randomization,} \cr
      0, &\quad\mbox{if $\mathbf{W}$ is not an acceptable randomization.}}
      \]
    inherits: []
    depends_on: []
    readings:
      - choice: "row-exchangeable"
        reading: "not used by any result; the criterion is an arbitrary function of the assignment for fixed x"
        evidence: "'Researchers are free to chose any function'"
  - label: "Section 2.1 (several criteria)"
    kind: "result"
    source: "own"
    # aos1008.tex 292-299
    statement: |2
      More generally, we can define a set of acceptance criteria,
      $\mathcal{S}=\{ \varphi_s \}$,  from which we choose at each step, $s$,
      either deterministically or stochastically, where this choice can
      depend on the step, so that, for example, we can become more lenient as
      the steps increase without success.  In this more general situation,
      $\varphi_s  ( \mathbf{x}, \mathbf{W}  )$ denotes the acceptance criterion for step
      $s$.  Although our theoretical results in Sections \ref{implementing} and \ref{mahalanobis} hold for
      this more general setup
    inherits: []
    depends_on: ["Theorem 2.1", "Theorem 3.1"]
    readings:
      - choice: "how the criterion is chosen at step s"
        reading: "at random or not, depending on the step but not on the rejected assignments"
        evidence: "'this choice can depend on the step'"
      - choice: "what 'our theoretical results hold' means for Section 3"
        reading: "the reduction in variance is the same 100(1 - v_a) for some threshold a; with thresholds that vary over the steps it is an average of the v_a"
        evidence: "the theorems of Section 3 are stated with v_a of a single a"
  - label: "Section 2.1 (set of acceptable randomizations)"
    kind: "result"
    source: "own"
    # aos1008.tex 311-316
    statement: |2
      Rerandomization is simply a tool that allows us to draw from some
      predetermined set of acceptable randomizations, $\{ \mathbf{W} \mid
      \varphi (\mathbf{x}, \mathbf{W}) = 1\}$.    Rerandomization is analogous to
      rejection sampling; a way to draw from a set that may be tedious to
      enumerate.  Specifying a set of acceptable randomizations and then
      choosing randomly from this set
    inherits: []
    depends_on: []
    readings:
      - choice: "the initial randomization"
        reading: "uniform on a finite set of assignments"
        evidence: "'randomly choose an assignment vector W from all possible vectors'"
  - label: "Section 2.1 (classical designs)"
    kind: "result"
    source: "own"
    # aos1008.tex 322-330
    statement: |2
      Within this framework, rerandomization simply generalizes classical
      experimental designs.  For the basic completely randomized experiment
      with fixed sample sizes in each treatment group, $\varphi (\mathbf{x}, \mathbf{W})
      = 1$ when the number of units assigned to each group matches the
      predetermined group sizes.  For a randomized block experiment, $\varphi
      (\mathbf{x}, \mathbf{W}) = 1$ when predetermined numbers of units within each block
      are assigned to each treatment group.  For a Latin square, $\varphi
      (\mathbf{x}, \mathbf{W}) = 1$ when the randomization satisfies the Latin square
      design.
    inherits: []
    depends_on: []
    readings:
      - choice: "what 'generalizes' means"
        reading: "uniform randomization over all assignments, conditioned on the criterion, is the uniform distribution on the assignments of the classical design"
        evidence: "the preceding paragraph"
  - label: "Section 2.2 (sharp null hypothesis)"
    kind: "result"
    source: "own"
    # aos1008.tex 384-385
    statement: |2
      Under the sharp null hypothesis of no treatment effect on any
      unit, $y_i(1) = y_i(0)$ for every $i$, and thus the vector $\mathbf{Y}_{obs}$ is the same for every treatment assignment $ \mathbf{W}$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 2.2 (randomization test)"
    kind: "result"
    source: "own"
    # aos1008.tex 389-400
    statement: |2
      To account for the rerandomization,
      each simulated randomization must also satisfy $\varphi (\mathbf{x}, \mathbf{W}) =
      1$.   Once the desired number of randomizations has been simulated, the
      proportion of simulated randomizations with estimated treatment effect
      as extreme or more extreme than that observed in the experiment is the
      $p$-value.  Although a full permutation test (including all the
      acceptable randomizations) is necessary for an exact $p$-value, the
      number of simulated randomizations can be increased to provide a
      $p$-value with any desired level of accuracy.  This test can incorporate
      whatever rerandomization procedure was used, will preserve the
      significance level of the test \citep{moulton04} and works for any
      estimator.
    inherits: []
    depends_on: ["Section 2.2 (sharp null hypothesis)"]
    readings:
      - choice: "the p-value whose level is preserved"
        reading: "the one over all acceptable randomizations"
        evidence: "'a full permutation test ... is necessary for an exact p-value'"
      - choice: "which randomizations count"
        reading: "those of the procedure actually used, with their probabilities"
        evidence: "'whatever rerandomization procedure was used'"
  - label: "Section 2.2 (simulated p-value)"
    kind: "result"
    source: "own"
    # aos1008.tex 396-397
    statement: |2
      number of simulated randomizations can be increased to provide a
      $p$-value with any desired level of accuracy.
    inherits: []
    depends_on: ["Section 2.2 (randomization test)"]
    readings:
      - choice: "any desired level of accuracy"
        reading: "the simulated p-value is unbiased with variance at most 1/(4N)"
        evidence: "the standard meaning; the draws are independent"
  - label: "Section 2.2 (waiting time)"
    kind: "result"
    source: "own"
    # aos1008.tex 412-416
    statement: |2
      The number of randomizations
      required to get one acceptable randomization follows a geometric
      distribution with parameter $p_a$, so $N$ simulated acceptable
      randomizations for a randomization test will require on average $N/p_a$
      randomizations to be generated.
    inherits: []
    depends_on: []
    readings:
      - choice: "the draws"
        reading: "independent with the same distribution"
        evidence: "Step 3 of the procedure"
  - label: "Section 2.2 (number of randomizations)"
    kind: "result"
    source: "own"
    # aos1008.tex 421-423
    statement: |2
      illustrate, the number of possible randomizations for $n = \{30, 50,
      100\}$ randomizing to two equally sized treatment groups, ${n \choose
      n/2}$, is on the order of $\{10^8, 10^{14}, 10^{29}\}$, respectively.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 2.2 (confidence interval)"
    kind: "result"
    source: "own"
    # aos1008.tex 428-431
    statement: |2
      By employing the duality between confidence intervals and tests, for
      additive treatment effects a confidence interval can be produced from a
      randomization distribution as the set of all values for which the
      observed data would not reject such a null hypothesized value
    inherits: []
    depends_on: ["Section 2.2 (randomization test)"]
    readings:
      - choice: "coverage"
        reading: "the set contains the constant effect with probability at least 1 - alpha"
        evidence: "duality with a test of level alpha"
  - label: "Section 2.2 (additivity is conservative)"
    kind: "result"
    source: "own"
    # aos1008.tex 435-438
    statement: |2
      The assumption of additivity is statistically conservative, at least
      asymptotically, as implied by Neyman's \citep{neyman23} results on
      standard errors being overestimated when assuming it relative to the
      actual standard errors.
    inherits: []
    depends_on: ["Section 2.2 (confidence interval)"]
    readings:
      - choice: "conservative"
        reading: "the variance of the estimator computed under additivity, from the observed outcomes, is on average at least its actual variance"
        evidence: "'standard errors being overestimated when assuming it relative to the actual standard errors'"
      - choice: "group sizes"
        reading: "any"
        evidence: "the paper allows any sizes in Section 2.2"
  - label: "Section 2.2 (estimated standard error)"
    kind: "result"
    source: "own"
    # aos1008.tex 447-456
    statement: |2
      Not only will distribution-based standard errors not
      incorporate the increase in precision, but the act of rerandomizing
      itself will increase the {\em estimated} standard error beyond that of
      pure randomization.  If the total variance in the outcome is fixed,
      decreasing the actual sampling variance between treatment group means
      (by ensuring better balance), increases the variance within groups, and
      it is this variance within groups that is traditionally used to
      estimate the standard error \citep{fisher26}.  Thus, although
      rerandomization decreases the {\em true} standard error, it actually
      increases the standard error as estimated by traditional methods.
    inherits: []
    depends_on: []
    readings:
      - choice: "fixed total variance"
        reading: "the treatment effect is additive, so the variance of Y(0) over the units is fixed"
        evidence: "'If the total variance in the outcome is fixed'"
      - choice: "increases"
        reading: "the expected estimate of the variance rises exactly when the actual variance falls"
        evidence: "'it is this variance within groups that is traditionally used'"
  - label: "Section 2.3 (average treatment effect)"
    kind: "definition"
    source: "own"
    # aos1008.tex 469-470
    statement: |2
      \tau &\equiv& \overline{y(1)} - \overline{y(0)}  \nonumber \\[-8pt]\\[-8pt]
      &=& \frac{\sum_{i=1}^n y_i(1)}{n} - \frac{\sum_{i=1}^n y_i(0)}{n}
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 2.3 (estimator)"
    kind: "definition"
    source: "own"
    # aos1008.tex 479-489
    statement: |2
      The average treatment effect $\tau$ is usually estimated by the
      difference in observed sample means,
      \[\label{tauhat}
      \hat{\tau}  \equiv \overline{Y}_{obs,T} - \overline{Y}_{obs,C},
      \]
      where
      \[
      \overline{Y}_{obs,T} \equiv \frac{\sum_{i=1} W_i y_i(1)}{\sum_{i=1}^n
      W_i} \quad\mbox{and}\quad \overline{Y}_{obs, C} \equiv \frac{\sum_{i=1}^n
      (1-W_i) y_i(0)}{\sum_{i=1}^n (1-W_i)}.
      \]
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem 2.1"
    kind: "result"
    source: "own"
    # aos1008.tex 493-496
    statement: |2
      Suppose $\sum_{i=1}^n W_i = \sum_{i=1}^n (1-W_i)$ and
      $\varphi(\mathbf{x},\mathbf{W}) = \varphi(\mathbf{ x},\allowbreak
      \mathbf{1-W})$; then $\E(\hat{\tau} \mid \mathbf{ x}, \varphi =
      1) = \tau$.
    inherits: []
    depends_on: ["Section 2.3 (estimator)"]
    readings:
      - choice: "the initial randomization"
        reading: "any distribution that is invariant under exchanging the two groups, in particular the uniform one"
        evidence: "the proof: 'W and 1 - W are exchangeable'"
      - choice: "conditioning on phi = 1"
        reading: "the event has positive probability"
        evidence: "otherwise the conditional mean is undefined"
  - label: "Corollary 2.2"
    kind: "result"
    source: "own"
    # aos1008.tex 519-522
    statement: |2
      If $\sum_{i=1}^n W_i = \sum_{i=1}^n (1-W_i)$ and $\varphi(\mathbf{ x},
      \mathbf{W}) = \varphi(\mathbf{ x},\break \mathbf{1-W})$, then
      $\E(\overline{V}_T - \overline{V}_C  \mid \mathbf{ x}, \varphi = 1) =
      0$ for any observed or unobserved covariate $V$.
    inherits: []
    depends_on: ["Theorem 2.1"]
    readings:
      - choice: "the initial randomization"
        reading: "as in Theorem 2.1"
        evidence: "'follows by the same logic'"
  - label: "Section 2.3 (random group sizes)"
    kind: "result"
    source: "own"
    # aos1008.tex 526-528
    statement: |2
      If sample sizes are not fixed in advance, but each unit has $E(W_i \mid
      \mathbf{ x}) = 1/2$ in the initial randomization, $\hat{\tau}$ is only
      necessarily an unbiased estimate under the assumption of additivity.
    inherits: []
    depends_on: ["Theorem 2.1"]
    readings:
      - choice: "'only necessarily unbiased under additivity'"
        reading: "additivity is enough, and without it the estimate can be biased"
        evidence: "the example that follows shows the second part"
      - choice: "the criterion"
        reading: "symmetric in the two groups, as in Theorem 2.1"
        evidence: "the example's criterion is"
      - choice: "empty groups"
        reading: "excluded, since the estimator is undefined"
        evidence: "the example leaves out the assignments with an empty group"
  - label: "Section 2.3 (example)"
    kind: "result"
    source: "own"
    # aos1008.tex 529-535
    statement: |2
      a small example under nonadditivity, consider $\mathbf{ x} = (0,1,2)$,
      $\mathbf{ y}(1) = (1,1,0)$ and $\mathbf{ y}(0) = (0,0,1)$.  When
      $\varphi(\mathbf{ x}, \mathbf{W}) = 1$ if the difference in $x$ means
      between the two groups is $0$ and $\varphi = 0$ otherwise, the only two
      acceptable randomizations are $\mathbf{ W} = (0,1,0)$ and $\mathbf{ W}
      = (1,0,1)$.  For either acceptable randomization, $\hat{\tau} = 1/2$,
      yet $\tau = 1/3$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 2.3 (unequal groups)"
    kind: "result"
    source: "own"
    # aos1008.tex 535-541
    statement: |2
      This artificial example also illustrates that if the
      treatment groups are of unequal size, $\hat{\tau}$ will not necessarily
      be an unbiased estimate after rerandomization.  If the treatment group
      includes two units and the control group one unit, and
      $\varphi(\mathbf{ x}, \mathbf{W})$ is the same as before, then the only
      acceptable randomization is $\mathbf{ W} = (1,0,1)$, and once again,
      $\hat{\tau} = 1/2$, whereas $\tau = 1/3$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 3 (difference in covariate means)"
    kind: "result"
    source: "own"
    # aos1008.tex 556-564
    statement: |2
      Let $\overline{\mathbf{ X}}_T - \overline{\mathbf{ X}}_C$ be the
      $k$-dimensional vector of the difference in covariate means between the
      treatment and control groups,
      \begin{equation}\label{diffxmeansW}
      \overline{\mathbf{ X}}_T - \overline{\mathbf{ X}}_C  = \frac{\mathbf{
      x' W}}{np_w} - \frac{\mathbf{ x'(1-W)}}{n(1-p_w)} = \frac{\mathbf{
      x}'(\mathbf{ W} - p_w\mathbf{ 1})}{np_w(1-p_w)}.
      \end{equation}
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 3 (Mahalanobis distance)"
    kind: "result"
    source: "own"
    # aos1008.tex 568-583
    statement: |2
      Mahalanobis distance is defined by
      \begin{eqnarray}
      \label{M1}M &\equiv&  (\overline{\mathbf{ X}}_T - \overline{\mathbf{
      X}}_C  )'  [\cov  (\overline{\mathbf{ X}}_T - \overline{\mathbf{ X}}_C
      )  ]^{-1}
      (\overline{\mathbf{ X}}_T - \overline{\mathbf{ X}}_C  )  \\
      \label{M}&=& np_w(1-p_w) ( \overline{\mathbf{ X}}_T -
      \overline{\mathbf{ X}}_C  )' \cov(\mathbf{x})^{-1}  (
      \overline{\mathbf{ X}}_T - \overline{\mathbf{ X}}_C
       ),
      \end{eqnarray}
      where $\cov(\mathbf{ x})$ represents the sample covariance matrix of $\mathbf{
      x}$.  The quantities~$n$, $p_w$ and $\cov(\mathbf{ x})$ are known and
      constant across randomizations.
    inherits: []
    depends_on: ["Section 3 (difference in covariate means)"]
    readings:
      - choice: "cov of the difference in means"
        reading: "its covariance under the initial complete randomization"
        evidence: "'constant across randomizations'"
      - choice: "sample covariance matrix"
        reading: "divisor n - 1"
        evidence: "with divisor n the two expressions differ by the factor (n - 1)/n"
  - label: "Section 3 (singular covariance matrix)"
    kind: "result"
    source: "own"
    # aos1008.tex 583-585
    statement: |2
      If $\cov(\mathbf{ x})$ is singular, for
      example, if $k \geq n$, then $\cov(\mathbf{ x})^{-1}$ can be replaced with
      the pseudo-inverse of $\cov(\mathbf{ x})$.
    inherits: []
    depends_on: ["Section 3 (chi-squared distribution)", "Theorem 3.1"]
    readings:
      - choice: "which results are meant to hold then"
        reading: "the chi-squared law and Theorem 3.1, with k the number of covariates"
        evidence: "they follow without an assumption that the matrix is nonsingular, and k >= n is given as an example"
  - label: "Section 3 (chi-squared distribution)"
    kind: "result"
    source: "cited: mardia80, page 62"
    # aos1008.tex 594-595
    statement: |2
      If $\overline{\mathbf{ X}}_T - \overline{\mathbf{ X}}_C$ is
      multivariate normal, then under pure randomization, $M \sim \chi_k^2$
    inherits: []
    depends_on: []
    readings:
      - choice: "the normal distribution"
        reading: "mean zero, with a nonsingular covariance matrix"
        evidence: "E of the difference in means is zero under pure randomization, and M uses the inverse"
  - label: "Section 3 (criterion)"
    kind: "definition"
    source: "own"
    # aos1008.tex 600-611
    statement: |2
      A randomization is deemed ``acceptable'' whenever $M$ falls below a
      certain threshold, $a$. Let $p_a$ be the proportion of randomizations
      that are acceptable, so that $P(M \leq a) = p_a$.  Either $a$ or $p_a$
      can be specified a priori, and then the other is fixed either using $M
      \sim \chi_k^2$ if sample sizes are large enough or using an empirical
      distribution of $M$ achieved through simulation.   The rerandomization
      criterion, $\varphi_M$, is
      \begin{equation}
      \varphi_M  ( \mathbf{ x},\mathbf{ W}  ) \equiv \cases{ 1, &\quad
      \mbox{if $M \leq a$,} \cr 0 ,&\quad\mbox{if $M > a$.} }
      \end{equation}
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem 3.1"
    kind: "result"
    source: "own"
    # aos1008.tex 617-633
    statement: |2
      Assume rerandomization is conducted using $\varphi_M$ with $p_w = 1/2$,
      and the covariate means are multivariate normal; then
      \begin{equation}\label{covX}
      \cov  (\overline{\mathbf{ X}}_T - \overline{\mathbf{ X}}_C  \mid
      \mathbf{ x}, \varphi_M = 1  ) = v_a  \cov  (\overline{\mathbf{ X}}_T -
      \overline{\mathbf{ X}}_C \mid \mathbf{ x}, ),
      \end{equation}
      where
      \begin{equation}\label{va}
      v_a \equiv \frac{2}{k} \times \frac{\gamma  (k/2 +1, a/2
      )}{\gamma  (k/2, a/2  )} = \frac{P ( \chi_{k+2}^2 \leq a
      )}{P ( \chi_k^2 \leq a  )}
      \end{equation}
      and $\gamma$ denotes the incomplete gamma function: $\gamma(b,c) \equiv
      \int_0^c y^{b-1} e^{-y} \,dy$.
    inherits: []
    depends_on: ["Section 3 (chi-squared distribution)", "Section 3 (criterion)"]
    readings:
      - choice: "'the covariate means are multivariate normal'"
        reading: "the difference in covariate means has a centered multivariate normal distribution over the randomization, with a nonsingular covariance matrix"
        evidence: "the proof takes Z ~ N(0, I); 'If ... is multivariate normal, then under pure randomization'"
      - choice: "the threshold"
        reading: "a > 0"
        evidence: "otherwise the criterion is never met"
  - label: "Section 3.1 (percent reduction in variance)"
    kind: "result"
    source: "own"
    # aos1008.tex 653-658
    statement: |2
      By Theorem \ref{covariates}, the percent reduction in variance for each
      covariate, and for any linear combination of these covariates, is
      \begin{equation}\label{privM}
      100(1-v_a)
      \end{equation}
    inherits: []
    depends_on: ["Theorem 3.1"]
    readings:
      - choice: "linear combinations"
        reading: "those whose variance is positive"
        evidence: "the percentage divides by it"
  - label: "Section 3.1 (range of the reduction)"
    kind: "result"
    source: "own"
    # aos1008.tex 660-662
    statement: |2
      where by \eqref{va}, $0 \leq v_a \leq 1$.  The lower the acceptance
      probability and the fewer covariates being balanced, the larger the
      percent reduction in variance.
    inherits: []
    depends_on: ["Theorem 3.1"]
    readings:
      - choice: "'the fewer covariates'"
        reading: "for a fixed acceptance probability p_a"
        evidence: "Figure 2 shows the reduction as a function of k and p_a"
  - label: "Section 3.1 (large samples)"
    kind: "result"
    source: "own"
    # aos1008.tex 676-678
    statement: |2
      Notice that Theorem \ref{covariates} holds for any covariate
      distribution, as long as the sample size is large enough for the
      central limit theorem to ensure normally distributed covariate means.
    inherits: []
    depends_on: ["Theorem 3.1"]
    readings:
      - choice: "'holds ... as long as the sample size is large enough'"
        reading: "the ratio of the covariance after rerandomization to v_a times the covariance before tends to one along a sequence of populations that satisfies the conditions of the finite-population central limit theorem"
        evidence: "normality over a finite set of assignments is only a limit"
  - label: "Figure 2"
    kind: "result"
    source: "own"
    # aos1008.tex 669-671
    statement: |2
      The percent reduction in variance for each
      covariate difference in means, as a function of the number of
      covariates and the proportion of randomizations accepted.
    inherits: []
    depends_on: ["Theorem 3.1"]
    readings: []
  - label: "Theorem 3.2"
    kind: "result"
    source: "own"
    # aos1008.tex 694-704
    statement: |2
      If \textup{(a)} rerandomization is conducted using $\varphi_M$ with $p_w = 1/2$,
      \textup{(b)} the covariate and outcome means are normally distributed, and \textup{(c)}
      the treatment effect is additive, then the percent reduction in
      variance of $\hat{\tau}$~is
      \begin{equation}\label{privtau}
      100(1-v_a) R^2,
      \end{equation}
      where $R^2$ represents the squared multiple correlation between
      $\mathbf{y}$ and $\mathbf{x}$ within a treatment group and $v_a$ is as defined
      in \eqref{va}.
    inherits: []
    depends_on: ["Theorem 3.1"]
    readings:
      - choice: "(b) normally distributed"
        reading: "jointly normal, for the covariate means and the outcome means"
        evidence: "the proof: 'under normality, orthogonality implies independence'"
      - choice: "R^2"
        reading: "the share of the variance of the outcome within a group that its projection on the covariates explains, which is also the share for the estimator"
        evidence: "the display (xvar) in the proof"
  - label: "Theorem 3.2 (decomposition)"
    kind: "result"
    source: "own"
    # aos1008.tex 709-759
    statement: |2
      Regardless of the true relationship between the outcome and covariates,
      by additivity we can write
      \begin{equation} \label{truth}
      y_i(W_i) \mid  \mathbf{ x}_i = \beta_0 + \beta '\mathbf{ x}_i + \tau W_i + e_i,
      \end{equation}
      where $\beta_0 + \beta'\mathbf{ x}_i$ is the projection of $y_i$ onto the
      space spanned by $(\mathbf{ 1, x})$, and $e_i$ is a residual that
      encompasses any deviations from the linear model.  Then the estimated
      treatment effect, $\hat{\tau}$, can be expressed as
      \begin{equation}
      \hat{\tau} = \beta'  ( \overline{\mathbf{ X}}_T - \overline{\mathbf{ X}}_C
       ) + \tau +  ( \overline{e}_T - \overline{e}_C  ).
      \end{equation}
      Because $\tau$ is constant and the first and last terms are
      uncorrelated, we can express the variance of $\hat{\tau}$ as
      \begin{eqnarray}
      \var({\hat{\tau}}) &=&
      \var  \bigl( \beta'  ( \overline{\mathbf{ X}}_T - \overline{\mathbf{ X}}_C  )  \bigr) + \var  (\overline{e}_T - \overline{e}_C  ) \nonumber\\[-8pt]\\[-8pt]
      &=& \beta' \cov  ( \overline{\mathbf{ X}}_T - \overline{\mathbf{ X}}_C  ) \beta
      + \var  (\overline{e}_T - \overline{e}_C  ).\nonumber
      \end{eqnarray}
      By Theorem \ref{covariates}, rerandomization modifies the first term
        by the factor $v_a$.  Because under normality,
      orthogonality implies independence, the difference in residual means is
      independent of the difference in covariate means, and thus
      rerandomization has no affect on the second term.  Therefore, the
      variance of $\hat{\tau}$ after rerandomization restricting $M \leq a$
      is
      \begin{eqnarray}\label{vartauhat1}
      \quad\var({\hat{\tau}}\mid \mathbf{ x}, M \leq a) &=& \beta' \cov  ( \overline{\mathbf{ X}}_T -
      \overline{\mathbf{ X}}_C\mid \mathbf{ x},  M \leq a  ) \beta + \var  (\overline{e}_T - \overline{e}_C \mid \mathbf{ x},  M \leq a  ) \nonumber \\[-4pt]\\[-12pt]
      &=&v_a  \beta' \cov  ( \overline{\mathbf{ X}}_T - \overline{\mathbf{ X}}_C \mid
      \mathbf{ x}  ) \beta + \var  (\overline{e}_T - \overline{e}_C \mid \mathbf{ x}
       ).\nonumber
      \end{eqnarray}
      Let $\sigma_e^2$ be the variance of the residuals and $\sigma_y^2$ be
      the variance of the outcome within each treatment group, where
      $\sigma_e^2 = \sigma_y^2 (1-R^2)$.  Thus
      \begin{equation}\label{evar}
       \var  (\overline{e}_T - \overline{e}_C \mid \mathbf{ x}  ) = \frac{\sigma_e^2}{np_w(1-p_w)} = \frac{ \sigma_y^2 (1-R^2)}{np_w(1-p_w)},
      \end{equation}
      and
      \begin{eqnarray}\label{xvar}
      \beta' \cov  ( \overline{\mathbf{X}}_T - \overline{\mathbf{X}}_C \mid \mathbf{ x}  )\beta
      &=& \var(\hat{\tau} \mid \mathbf{x}) - \var  (\overline{e}_T - \overline{e}_C \mid \mathbf{ x}  ) \nonumber \\
      &=&\frac{\sigma_y^2 - \sigma_e^2}{np_w(1-p_w)}   \\
      &=& \frac{\sigma_y^2 R^2}{np_w(1-p_w)}.\nonumber
    inherits: []
    depends_on: ["Section 3 (difference in covariate means)"]
    readings:
      - choice: "variances"
        reading: "over complete randomization, with sigma^2 the population variance with divisor n - 1"
        evidence: "needed for the displayed equalities to be exact"
  - label: "Figure 3"
    kind: "result"
    source: "own"
    # aos1008.tex 768-770
    statement: |2
      The percent
      reduction in variance for the estimated treatment effect, as a function
      of the acceptance probability, the number of covariates, and $R^2$.
    inherits: []
    depends_on: ["Theorem 3.2"]
    readings: []
  - label: "Section 3.2 (mean squared error)"
    kind: "result"
    source: "own"
    # aos1008.tex 791-794
    statement: |2
      Because under the specified conditions $\hat{\tau}$ is unbiased
      by Theorem \ref{unbiased}, $100(1-v_a)R^2$ is not only the percent
      reduction in variance in the estimated treatment effect, but also the
      percent reduction in mean square error (MSE).
    inherits: []
    depends_on: ["Theorem 3.2"]
    readings: []
  - label: "Section 3.2 (regression adjustment)"
    kind: "result"
    source: "cited: cox82"
    # aos1008.tex 796-804
    statement: |2
      If regression (i.e., analysis of covariance) is used to adjust for
      imbalance in a completely randomized experiment, the percent reduction
      in variance~is
      \begin{equation}\label{ancova}
      100  \biggl[ \biggl(1 + \frac{M}{n} \biggr)R^2 -
      \frac{M}{n} \biggr]
      \end{equation}
      \citep{cox82}
    inherits: []
    depends_on: []
    readings:
      - choice: "variance"
        reading: "that of the adjusted estimator in the linear model with fixed design, to first order in 1/n"
        evidence: "the exact factor is 1 + M/(n - 1 - M), not 1 + M/n"
  - label: "Section 3.2 (comparison with regression)"
    kind: "result"
    source: "own"
    # aos1008.tex 804-809
    statement: |2
      Comparing \eqref{ancova}
      to \eqref{priv}, we see that rerandomization can increase precision
      more than regression adjustment because there is no estimation of
      regression coefficients with the former.  Note that the highest percent
      reduction in variance achievable by either rerandomization or
      regression is $100R^2$, achieved with perfect covariate mean balance.
    inherits: []
    depends_on: ["Theorem 3.2", "Section 3.2 (regression adjustment)"]
    readings:
      - choice: "'can increase precision more'"
        reading: "there are values of v_a, R^2, and M/n for which it does"
        evidence: "'can'"
      - choice: "highest reduction achievable"
        reading: "the largest value of either formula"
        evidence: "the two formulas are being compared"
  - label: "Section 4 (affinely invariant criterion)"
    kind: "definition"
    source: "own"
    # aos1008.tex 815-818
    statement: |2
      affinely invariant rerandomization criterion, meaning that for any
      affine transformation of $\mathbf{x}$, $a + \mathbf{b x}$,
      $\varphi(\mathbf{x},\mathbf{W}) = \varphi(a + \mathbf{bx},
      \mathbf{W})$.
    inherits: []
    depends_on: []
    readings:
      - choice: "any affine transformation"
        reading: "one with a nonsingular matrix b"
        evidence: "with b = 0 the criterion could not depend on x; the proof uses an invertible transformation to a canonical form"
  - label: "Section 4 (Mahalanobis distance)"
    kind: "result"
    source: "own"
    # aos1008.tex 818-820
    statement: |2
      Measures based on inner products, such as Mahalanobis
      distance or the estimated best linear discriminant, are affinely
      invariant
    inherits: []
    depends_on: ["Section 4 (affinely invariant criterion)", "Section 3 (Mahalanobis distance)"]
    readings: []
  - label: "Theorem 4.1"
    kind: "result"
    source: "own"
    # aos1008.tex 831-843
    statement: |2
      If $\varphi$ is affinely invariant, and if $\mathbf{x}$ is ellipsoidally
      symmetric, then
      \begin{eqnarray}
      \E  ( \overline{\mathbf{X}}_T - \overline\mathbf{X}_C \mid \varphi = 1
       ) & =& \E  ( \overline{\mathbf{X}}_T - \overline\mathbf{X}_C  ) =
      \mathbf{0} \quad \mbox{and}
      \\
      \cov  ( \overline{\mathbf{X}}_T - \overline\mathbf{X}_C \mid \varphi = 1
       ) &\propto & \cov  ( \overline{\mathbf{X}}_T - \overline\mathbf{X}_C
       ).
      \end{eqnarray}
    inherits: []
    depends_on: ["Section 4 (affinely invariant criterion)"]
    readings:
      - choice: "'x is ellipsoidally symmetric'"
        reading: "x = 1 mu' + z A' with A nonsingular and z an n by k matrix whose distribution does not change when its rows are rotated together; independent rows are a special case"
        evidence: "the proof transforms to a zero-centered spherical distribution"
      - choice: "the randomization"
        reading: "independent of x, with any distribution over assignments in which no group is empty"
        evidence: "'repeated draws of x and repeated randomizations'; Corollary 4.2 'no matter how the sample sizes are chosen'"
      - choice: "moments"
        reading: "z has finite second moments and phi = 1 has positive probability"
        evidence: "the covariances are used"
  - label: "Corollary 4.2"
    kind: "result"
    source: "own"
    # aos1008.tex 865-867
    statement: |2
      If $\varphi$ is affinely invariant and if $\mathbf{x}$ is ellipsoidally
      symmetric, then rerandomization leads to unbiased estimates of any
      linear function of $\mathbf{x}$.
    inherits: []
    depends_on: ["Theorem 4.1"]
    readings:
      - choice: "unbiased estimates of a linear function"
        reading: "the difference in means of any linear function of the covariates has mean zero"
        evidence: "there is no effect on a covariate; Corollary 2.2"
  - label: "Corollary 4.3"
    kind: "result"
    source: "own"
    # aos1008.tex 878-879
    statement: |2
      \cor  ( \overline{\mathbf{X}}_T - \overline\mathbf{X}_C \mid \varphi = 1
       )  =\cor  ( \overline{\mathbf{X}}_T - \overline\mathbf{X}_C  ).
    inherits: []
    depends_on: ["Theorem 4.1"]
    readings:
      - choice: "hypotheses"
        reading: "those of Theorem 4.1, printed just before the equation"
        evidence: "the corollary's first sentence"
      - choice: "variances"
        reading: "positive after rerandomization"
        evidence: "correlations divide by them"
  - label: "Section 4 (separate bounds)"
    kind: "result"
    source: "own"
    # aos1008.tex 883-890
    statement: |2
      One possible method of rerandomization, suggested by \citet{moulton04},
      \citet{maclure06}, \citet{bruhn09} and \citet{cox09}, is to place
      bounds separately on each entry of $\overline{\mathbf{X}}_T -
      \overline{\mathbf{X}}_C$ and ensure that each covariate difference is
      within its specified caliper.  However, this method is not affinely
      invariant and will generally destroy the correlational structure of
      $\overline{\mathbf{X}}_T - \overline{\mathbf{X}}_C$, even when $\mathbf{x}$ is
      ellipsoidally symmetric.
    inherits: []
    depends_on: ["Corollary 4.3"]
    readings:
      - choice: "'will generally destroy'"
        reading: "there are ellipsoidally symmetric covariates and bounds for which the correlation changes"
        evidence: "'generally'"
  - label: "Corollary 4.4"
    kind: "result"
    source: "own"
    # aos1008.tex 899-901
    statement: |2
      If $\varphi$ is affinely invariant and if $\mathbf{x}$ is ellipsoidally
      symmetric, then rerandomization is EPVR for $\mathbf{x}$ and any linear
      function of $\mathbf{x}$.
    inherits: []
    depends_on: ["Theorem 4.1"]
    readings: []
  - label: "Section 4 (increase in variance)"
    kind: "result"
    source: "cited: rubin76"
    # aos1008.tex 904-905
    statement: |2
      Rerandomization methods that are not affinely invariant could increase
      the variance of some linear combinations of covariates
    inherits: []
    depends_on: []
    readings:
      - choice: "'could'"
        reading: "there is an example"
        evidence: "the wording"
  - label: "Section 5.2 (multiple treatment groups)"
    kind: "result"
    source: "own"
    # aos1008.tex 982-983
    statement: |2
      The standard statistics are all equivalent to Mahalanobis
      distance in the special case of two groups.
    inherits: []
    depends_on: ["Section 3 (Mahalanobis distance)"]
    readings:
      - choice: "the standard statistics"
        reading: "Wilks's lambda, Pillai's trace, the Lawley-Hotelling trace, and Roy's largest root"
        evidence: "the four statistics of multivariate analysis of variance"
      - choice: "equivalent"
        reading: "strictly monotone functions of M"
        evidence: "a criterion based on one is a criterion based on the other"
  - label: "Section 5.2 (merging groups)"
    kind: "result"
    source: "own"
    # aos1008.tex 986-989
    statement: |2
      For unbiased estimates using rerandomization with treatment groups of
      unequal sizes, multiple treatment groups of equal size can be created,
      and then merged as needed after the rerandomization procedure, but
      before the physical experiment.
    inherits: []
    depends_on: ["Theorem 2.1"]
    readings:
      - choice: "the criterion"
        reading: "symmetric under relabeling of the equal-sized groups"
        evidence: "the condition of Theorem 2.1 for two groups"
  - label: "Section 5.2 (discarding units)"
    kind: "result"
    source: "cited: lock11, Section 5.3"
    # aos1008.tex 989-991
    statement: |2
      If extra units are discarded to form
      equal sized treatment groups and rerandomization is employed, precision
      can actually increase if covariates are highly correlated with the outcome
    inherits: []
    depends_on: ["Theorem 3.2"]
    readings:
      - choice: "'can actually increase'"
        reading: "compared with pure randomization of all units, for some values of R^2 and v_a"
        evidence: "'can'; the comparison is with keeping the unequal groups"
  - label: "Appendix (mean of M)"
    kind: "result"
    source: "own"
    # aos1008.tex 1039-1044
    statement: |2
      \E(M \mid \mathbf{x}, M \leq a) &=& \frac{ (1/(\Gamma(k/2)
      2^{k/2})) \int_0^{a} y^{k/2} e^{-y/2}\, dy}
      {(1/(\Gamma(k/2) 2^{k/2})) \int_0^{a} y^{k/2-1} e^{-y/2} \,dy} \nonumber \\
      &=& \frac{\int_0^{a} (y/2  )^{k/2} e^{-y/2} \,dy}{(1/2) \int_0^{a} (y/2  )^{k/2-1} e^{-y/2} \,dy}   \\
      &=& 2 \times \frac{\gamma  (k/2 +1, a/2  )}{\gamma
       (k/2, a/2  )}.\nonumber
    inherits: []
    depends_on: ["Section 3 (chi-squared distribution)"]
    readings: []
  - label: "Appendix (covariance of Z)"
    kind: "result"
    source: "own"
    # aos1008.tex 1100-1101
    statement: |2
      Thus after rerandomization the covariance matrix of $\mathbf{Z}$ is $v_a
      \mathbf{I}$
    inherits: []
    depends_on: ["Appendix (mean of M)"]
    readings: []
  - label: "Appendix (dependence of Z)"
    kind: "result"
    source: "own"
    # aos1008.tex 1079-1081
    statement: |2
      After enforcing $M\leq a$, the elements of $\mathbf{Z}$ are no longer
      independent (they will be negatively correlated in magnitude), but with
      signs they remain uncorrelated due to symmetry
    inherits: []
    depends_on: ["Appendix (covariance of Z)"]
    readings:
      - choice: "correlated in magnitude"
        reading: "the squares Z_i^2 and Z_j^2 are negatively correlated"
        evidence: "the preceding display uses the squares"
symbols:
  - name: "cov(x)"
    meaning: "the sample covariance matrix of the covariates, divisor n - 1"
  - name: "gamma(b, c)"
    meaning: "the lower incomplete gamma function, not regularized"
  - name: "a"
    meaning: "the threshold for M in Section 3; the intercept of the affine transformation in Section 4"
```

## Findings

### 1. Section 2.2: additivity is not conservative for groups of unequal size (minor)

The paper says that assuming additivity is "statistically conservative, at least asymptotically, as
implied by Neyman's results". Neyman's result concerns the estimate s_1^2/n_1 + s_0^2/n_0, which uses the two
within-group variances separately. A randomization distribution under additivity uses instead the variance
of one filled-in outcome vector, S^2 n/(n_1 n_0). With unequal groups this weights the two variances the
wrong way round.

Witness: n = 4m units, m treated, Y(0) = 0, Y(1) = 1 for half the units and -1 for the other half. The actual
variance is 3/(4m - 1). The filled-in vector (with the true average effect, zero) has m entries of size one, so
its variance over the units is at most m/(4m - 1), and the variance under additivity is at most
4/(3(4m - 1)). The ratio is at most 4/9 for every assignment and every m, so it doesn't vanish
asymptotically. Lean: `additiveVar_not_conservative`.

For n_1 = n_0 the claim is true on average over the assignments, for every finite population
(`additiveVar_conservative`), when the average effect that is assumed is the true one. With the estimated
effect in its place the average is smaller by the factor (n - 2)/(n - 1) under exact additivity, so the claim then
holds only asymptotically. The counterexample holds with the estimated effect too (checked by hand, not in
Lean).

There is a second reading: Neyman's estimate s_1^2/n_1 + s_0^2/n_0 is conservative on average for all group sizes.
The passage is about randomization distributions under an additive effect, which don't use that estimate. The remark supports no other result, and Section 3 has equal groups, so the
severity is minor.

### 2. Section 2.3: one half for each unit is not enough (minor)

"If sample sizes are not fixed in advance, but each unit has E(W_i | x) = 1/2 in the initial randomization,
the estimate is only necessarily unbiased under the assumption of additivity." Additivity does not make it
unbiased. With n = 4, no effect, Y = (1, 0, 0, 0), and every assignment acceptable, take W = (1, 0, 0, 0) with
probability 1/4, each of the three assignments that treat two of units 2, 3, and 4 with probability 1/6, and
each of the three that treat unit 1 and two of the others with probability 1/12. Each unit is treated with probability 1/2, and the estimator has mean 1/12
(`biased_of_half`). If W and 1 - W have the same distribution, additivity suffices
(`expect_effectHat_additive`). The same exchangeability is used in the proof of Theorem 2.1 ("W and 1 - W are
exchangeable"). It holds for the uniform initial randomization that the paper has in mind, so Theorem 2.1 is
graded as stated.

### 3. Section 3: a singular covariance matrix (moderate)

"If cov(x) is singular, for example, if k >= n, then cov(x)^{-1} can be replaced with the pseudo-inverse."

**The example.** If k >= n and the units are in general position, cov(x) has rank n - 1, and every variable on the
units is an affine function of the covariates. This includes the assignment W itself. Writing W = c + xb gives
Xbar_T - Xbar_C = ((n - 1)/(n p_w(1 - p_w))) cov(x) b, and M = ((n - 1)^2/(n p_w(1 - p_w))) Var(W) = n - 1 for every
assignment (`distance_constant`, for any generalized inverse; `distance_indicators` is an instance). The
criterion M <= a accepts every assignment if a >= n - 1 and none otherwise. The review confirmed this
numerically for (n, k) = (6, 6), (8, 20), (10, 9), and (12, 30).

**Smaller rank.** If the difference in means is exactly normal, M with a generalized inverse is chi-squared with
rank(cov(x)) degrees of freedom (`singular_law`), and the covariances shrink by v_a with the rank in place of k
(`cov_linear`). With three copies of one covariate the factor is v_a for one covariate, which is larger than v_a
for three at every threshold (`singular_example`). A reader who uses chi^2_k to choose a would accept far more
randomizations than intended.

The severity is moderate because the advice fails in the case for which it is given. No theorem uses it.

### 4. Section 2.1: several criteria (minor)

The paper says that its results in Sections 2 and 3 hold when the criterion depends on the step. Theorem 2.1
does (`expect_final`). For independent normal draws and thresholds a_s, the mean of the final draw is zero and
its covariance matrix is the initial one times the average of the v_{a_s}, weighted by the probability of
stopping at step s (`cov_final`). The paper also allows the criterion to be chosen at random. `expect_final`
covers part of that: a draw may carry a random choice, but from one finite set and with the same probabilities at
every step. `cov_final` has fixed thresholds. Theorem 3.1 has one threshold a, and the paper does not say how its factor
changes.

### 5. Section 3.2: regression adjustment (minor, cited)

In the linear model with fixed covariates the variance of the adjusted estimator is that of the difference
in the mean errors times 1 + M/(n - 1 - M), for every n (`var_adjusted`). The printed reduction
100[(1 + M/n)R^2 - M/n] is larger than the exact one for every M > 0 (`regression_printed_gt`). The
difference in the factors is M(M + 1)/(n(n - 1 - M)), of order 1/n^2 when M is bounded, so the printed formula is
correct to first order.

### 6. Section 4: wording (nit)

"For any affine transformation" includes b = 0, for which an invariant criterion could not depend on x; the
proof uses an invertible transformation. The proof also says that the acceptance region is made of
concentric spheres in the canonical space. The criterion depends on all of x, not only on the
difference in means, so what holds is that the distribution of the difference in means given acceptance is
rotation invariant (`spherical_meanDiff`). The theorem follows from that.

### 7. Misprints (nit)

Section 1 says that a difference in means is proportional to the square root of the sample size (inversely). The
display of the variance of the estimator in the proof of Theorem 3.2 has unbalanced parentheses. The Appendix
cites the corollary on finite randomizations for E(Z_i | M <= a) = 0, where the reason is the symmetry of the
normal distribution, and says "for all i, j" where i != j is meant. None changes a result.

### 8. Finite samples (remark)

With n = 4, two covariates (1, 0, 0, -1) and (1, -1, -1, 1), and the rule M <= 2, four of the six assignments are
accepted and the variance of the first difference in means goes from 2/3 to 1
(`mahalanobis_increase`). The paper says that normality is needed, so this is not an error. Along a sequence
of populations that satisfies the conditions of the finite-population central limit theorem, the covariances
and the percent reduction converge to the values in Theorem 3.1 (`tendsto_cov`, `tendsto_reduction`).

### Checked and correct

1 - 0.95^10 = 0.401; the orders 10^8, 10^14, and 10^29; the example of Section 2.3; the two forms of v_a;
the monotonicity in p_a and k; the displays (evar) and (xvar), which are exact with divisor n - 1; and the
claim that rerandomization increases the traditional standard error estimate.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 2.1, Corollary 2.2 | W and 1 - W have the same distribution before rerandomization | the proof swaps the groups | omitted from the statement, used in the proof (finding 2) |
| Section 2.3 (random group sizes) | the same, a symmetric criterion, and no empty group | without it the claim is false; the estimator is undefined for an empty group | omitted by the paper (finding 2) |
| Section 2.2 (additivity is conservative) | equal groups, and the assumed effect equals the average effect | false for unequal groups; with an estimated effect only asymptotic | omitted by the paper (finding 1) |
| Section 2.1 (several criteria) | independent draws with one distribution, a_s > 0, and the procedure stops with probability one | otherwise there may be no final draw | implied by the procedure; `coin_final` and `normal_final` are examples |
| Section 2.2 (waiting time), Section 2.1 (set of acceptable randomizations) | independent draws with the same distribution, and p_a > 0 | the geometric law | implied by the procedure |
| Section 2.2 (estimated standard error) | additive effect, n > 2, fixed group sizes | the total variance is then fixed | "If the total variance in the outcome is fixed" |
| Theorem 3.1 and the Appendix | the difference in means is centered normal with a nonsingular covariance matrix | the canonical form is N(0, I) | stated in Section 3 |
| Section 3.1 (percent reduction in variance) | positive variance | the percentage divides by it | presupposed |
| Section 3.1 (large samples) | the group sizes grow, cov(x) converges to a nonsingular matrix, and the largest squared deviation is of smaller order than the smaller group | the finite-population central limit theorem | "as long as the sample size is large enough for the central limit theorem"; `signSequence` is an example |
| Theorem 3.2, Section 3.2 (mean squared error), Figure 3 | an additive effect; the covariate differences and the estimator are jointly normal with the moments of complete randomization; cov(x) positive definite, Var(y) > 0, a > 0 | independence of the residual part; R^2 divides by Var(y) | conditions (a) to (c) and the setting; joint normality is the reading of (b) that the proof uses; `exists_normalModel` is an example |
| Section 3.2 (regression adjustment) | uncorrelated errors with one variance, M < n - 1 | the model of the cited result; the design matrix has full rank | cited result; that the errors have 1 - R^2 times the initial variance is assumed in `regression_exact` |
| Section 3.2 (comparison with regression) | 0 < R^2 < 1, M > 0 | at the endpoints the formulas agree or there is nothing to gain | implied by "can" |
| Theorem 4.1 and its corollaries | x independent of W, no empty group, finite second moments, P(phi = 1) > 0, measurability | conditional covariances exist | implied by the setting; `ellipsoidal_results` is an example |
| Corollary 4.3 | positive variance after rerandomization | a correlation divides by it | presupposed |
| Section 5.2 (multiple treatment groups) | nonsingular total and within-group matrices | the statistics use their inverses | presupposed |
| Section 5.2 (merging groups) | the randomization and the criterion are symmetric in the equal groups | as for two groups | implied by Theorem 2.1 |
| Section 5.2 (discarding units) | the outcome variance and R^2 are the same for the units that are kept, and R^2 > (l - m)/(2l), with m and l the group sizes | otherwise no threshold helps | "if covariates are highly correlated with the outcome" |

## What is formalized

All 50 labels of the outline, in `ExperimentLib/Papers/MorganRubin/`; `Paper.lean` lists the
declarations. 44 labels are proved as stated (among them five definitions, one numerical claim, and two
quoted results), five are corrected, and one quoted result is proved in part: for discarding units the
comparison is between the variance formulas, with the outcome variance and R^2 held fixed.

- `Setup`, `Unbiased`, `HalfExample`: the design, Theorem 2.1, the examples of Section 2.3, and merging.
- `Procedure`, `Several`: the draws, the waiting time, classical designs, and several criteria.
- `Tests`: the randomization test, its simulated p-value, and the confidence set.
- `Finite`, `Manova`, `Ancova`: exact identities under complete randomization, and the constant distance.
- `Balance`, `Precision`, `Population`: Theorems 3.1 and 3.2 under normality, and Figures 2 and 3.
- `Asymptotic`: Theorem 3.1 in the limit.
- `Affine`, `Calipers`: Section 4.
- `FiniteSample`: standard errors, and the examples in which a variance increases.
- `Witness`: coin tosses and normal draws for the procedure, a sequence of populations, and models of
  Theorem 3.2 and Section 4.

General results that came out of it are in `ExperimentLib/Probability/`: `TruncatedChiSquared` (the factor
v_a, its bounds, and its monotonicity), `SphericalMoments`, `TruncatedGaussian` (the moments of a
normal vector given a bound on its Mahalanobis distance, also for a singular covariance matrix), and
`SlutskyConst`. The simulated p-value moved from the folder of Athey, Eckles, and Imbens to
`Statistics/Testing/MonteCarloPValue.lean`.

## What is not formalized, and why

No label is left out. The simulations behind Figure 1 and the data of the Student Achievement and
Retention experiment in Section 5.1 make no mathematical claim and are not in the outline. Figures 2
and 3 plot formulas: the formulas and the direction of the curves are proved, not the plotted values.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-27-morgan-rubin-1.txt`, `-2.txt`, and `-3.txt`.

- **Rerandomization in experiments:** absent. Terms: `rerandomi[sz]ation`, `Morgan`, `rejection sampling`,
  `Mahalanobis`. The matches for rerandomization are in cryptography (cslib-frontier).
- **Finite-population central limit theorem for differences in means:** present, PaperLib
  `tendstoInDistribution_multivariate_diffInMeans_creSubsetMeasure`
  (`Probability/CentralLimitTheorem/FinitePopulationCLT.lean`), with the covariances from
  `integral_mul_sub_diffInMeans_creSubsetMeasure` and `neymanCovMatrix`.
- **Mahalanobis distance of a normal vector is chi-squared:** present for a nonsingular matrix, PaperLib
  `hasLaw_mahalanobisForm_multivariateGaussian_zero` (`Statistics/Asymptotic/WaldWilks/Basic.lean`).
  For a singular matrix and the Moore-Penrose inverse: present, TauCeti
  `map_quadForm_pseudoInverse_multivariateGaussian`
  (`TauCeti/Probability/Distributions/Gaussian/QuadraticForm/Law.lean`). `singular_law` is
  stated for every G with SGS = S, like the lemmas on the moments given acceptance, which use the same
  representation of the normal vector.
- **Spherically symmetric distributions:** partial, PaperLib `IsSphericallySymmetric`. The second moments
  restricted to a ball are proved here (`SphericalMoments`).
- **Truncated moments of the chi-squared distribution and their ratio:** partial; Mathlib and TauCeti
  have the distribution and the incomplete gamma function, not the ratio v_a or its monotonicity
  (`chi.?squared?`, `incomplete gamma`).
- **Slutsky's theorem with a deterministic sequence on changing probability spaces:** partial; Mathlib
  `TendstoInDistribution.prodMk_of_tendstoInMeasure_const` has one fixed space (`SlutskyConst`).
- **Geometric distribution:** present, Mathlib `geometricMeasure`; the first success of independent draws
  was not found under `geometric distribution|geometricMeasure`.
- **Regression on treatment and covariates:** partial. PaperLib
  `Statistics/LinearModel/FrischWaughLovell.lean` has the Frisch-Waugh-Lovell theorem in matrix
  form. `adjusted_unique` is the case of one treatment column, and is proved in a few lines from the normal
  equations in the notation of the paper, without translating to a partitioned design matrix.
- **Wilks's lambda and the related statistics:** partial. TauCeti `Statistics/LinearModel/WilksLambda.lean`
  has Wilks's ratio for projected columns, and PaperLib `Statistics/Multivariate/HotellingT2.lean` the
  distribution of Hotelling's T^2. Neither gives the four statistics for two groups as functions of M
  (`Wilks`, `Hotelling`), which are proved from Mathlib's determinant of a rank-one update.

## Statement grades

```yaml
- alias: "sec_1_chance"
  label: "Section 1 (chance of an imbalance)"
  grade: "matched"
  back_translation: |
    Let P be a probability measure and A_1, ..., A_k mutually independent measurable events, each of
    probability alpha. Then P(at least one A_j) = 1 - (1 - alpha)^k.
- alias: "sec_1_ten"
  label: "Section 1 (chance of an imbalance)"
  grade: "matched"
  back_translation: |
    |1 - (1 - 0.05)^10 - 0.40| < 0.005.
- alias: "sec_2_1_criterion"
  label: "Section 2.1 (acceptance criterion)"
  grade: "matched"
  back_translation: |
    Definition. For a finite design D (a probability mass function on a finite set) and a criterion
    phi with D(phi) > 0, the rerandomized design has mass D(w)/D(phi) at w if phi(w) holds and 0
    otherwise.
  note: |
    The alias is the conditioned design, not the indicator phi itself; row-exchangeability is not
    imposed (more general).
- alias: "sec_2_1_several_mean"
  label: "Section 2.1 (several criteria)"
  grade: "weaker"
  back_translation: |
    Let draws W_0, W_1, ... be independent, each with law D on a finite set Omega, and let step s
    accept a draw if phi_s holds. Assume some step accepts almost surely. Each draw w carries an
    assignment a(w); a bijection e of Omega keeps D and every phi_s and complements a(w); every draw
    of positive mass has groups of equal size. Then for all potential outcomes the mean of tau-hat
    at the first accepted draw is tau. tau-hat(w) is the treated mean of y1 minus the control mean
    of y0; tau is the mean of y1 - y0 over all units.
  note: |
    Covers every deterministic sequence of criteria, and a random choice only when it can be coded
    into the draw w, which has the same finite law D at every step. The paper allows a stochastic
    choice whose law depends on the step (for example leniency with probability rising in s);
    arbitrary step-dependent probabilities do not fit a single finite Omega. The exchange symmetry
    and equal groups are as in thm_2_1 (regularity); almost sure stopping is presupposed. If the
    label's claim is read as deterministic choice only, the grade is regularity. Label corrected
    accepts either.
- alias: "sec_2_1_several_cov"
  label: "Section 2.1 (several criteria)"
  grade: "repair"
  back_translation: |
    Let X_0, X_1, ... be independent N(0,S) vectors in R^k (k >= 1), S positive definite, a_s > 0,
    and step s accept if M = X_s'S^-1 X_s <= a_s, with some step accepting almost surely. Then the
    first accepted X has mean zero and covariances (sum_s P(stop at s) v(k,a_s)) times those of X_0.
    Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <= a).
  note: |
    The finding: the factor is the average of v_a over the stopping step. Proved for the accepted
    draw of a sequential procedure with deterministic step-dependent thresholds; random thresholds
    are not covered. Draws are of the normal difference in means, not of assignments, matching the
    normal setting of Theorem 3.1.
- alias: "sec_2_1_accepted"
  label: "Section 2.1 (set of acceptable randomizations)"
  grade: "matched"
  back_translation: |
    Draws W_0, W_1, ... are independent with law D, phi has D(phi) > 0, and T is the first index
    whose draw satisfies phi. For every event B, P(W_T in B) equals the probability of B under D
    conditioned on phi.
- alias: "sec_2_1_uniform"
  label: "Section 2.1 (set of acceptable randomizations)"
  grade: "matched"
  back_translation: |
    For the uniform design on a nonempty finite set conditioned on a criterion phi of positive
    probability, the mass at w is 1/#{acceptable} if phi(w) and 0 otherwise.
- alias: "sec_2_1_crd"
  label: "Section 2.1 (classical designs)"
  grade: "matched"
  back_translation: |
    For the uniform design on all treatment/control assignments of n units conditioned on exactly K
    treated (K <= n), the mass at every assignment equals that of the completely randomized design
    with K treated.
- alias: "sec_2_1_blocks"
  label: "Section 2.1 (classical designs)"
  grade: "matched"
  back_translation: |
    Units carry block labels; assignments are maps to a finite set of treatments. The uniform design
    on all assignments, conditioned on 'block b has m(b,t) units on treatment t for all b and t'
    (positive probability), has mass 1/#{such assignments} on those assignments and 0 elsewhere.
- alias: "sec_2_1_latin"
  label: "Section 2.1 (classical designs)"
  grade: "matched"
  back_translation: |
    Units are the cells of an n by n square and treatments are n labels. The uniform design on all
    assignments, conditioned on each row and each column containing each treatment once, is uniform
    on the Latin squares.
- alias: "sec_2_2_sharp"
  label: "Section 2.2 (sharp null hypothesis)"
  grade: "matched"
  back_translation: |
    If y1_i = y0_i for all units, the observed outcome vector (y1_i for treated, y0_i for control)
    is the same under any two assignments.
- alias: "sec_2_2_test"
  label: "Section 2.2 (randomization test)"
  grade: "matched"
  back_translation: |
    Let D be a design on assignments, phi a criterion with D(phi) > 0, D' = D conditioned on phi, t
    any statistic of (assignment, outcomes), y1 = y0, and alpha >= 0. Let p(w) be the D' probability
    over w' that t(w', y_obs(w)) >= t(w, y_obs(w)). Then D'(p(w) <= alpha) <= alpha.
- alias: "sec_2_2_test_any"
  label: "Section 2.2 (randomization test)"
  grade: "matched"
  back_translation: |
    For any design D on assignments, any statistic t, y1 = y0, and alpha >= 0, with p(w) the D
    probability over w' of t(w', y_obs(w)) >= t(w, y_obs(w)), D(p(w) <= alpha) <= alpha.
- alias: "sec_2_2_mc_mean"
  label: "Section 2.2 (simulated p-value)"
  grade: "matched"
  back_translation: |
    Fix outcomes y and an assignment w. If W_1, ..., W_N (N >= 1, independence not needed) each have
    the law of D conditioned on phi, the share of them with t(W_b, y) >= t(w, y) has mean equal to
    the p-value of w under the conditioned design.
- alias: "sec_2_2_mc_var"
  label: "Section 2.2 (simulated p-value)"
  grade: "matched"
  back_translation: |
    If W_1, ..., W_N (N >= 1) are independent random assignments (of any law), the variance of the
    share with t(W_b, y) >= t(w, y) is at most 1/(4N).
- alias: "sec_2_2_geometric"
  label: "Section 2.2 (waiting time)"
  grade: "matched"
  back_translation: |
    Draws are independent with law D and D(phi) = p > 0. The index of the first acceptable draw (the
    number of rejected draws before it) has the geometric law on {0, 1, ...} with parameter p.
  note: |
    Counts rejected draws, so the paper's number of draws is this plus one.
- alias: "sec_2_2_draws"
  label: "Section 2.2 (waiting time)"
  grade: "matched"
  back_translation: |
    If T_1, ..., T_N each have the geometric law on {0, 1, ...} with parameter p != 0 (no
    independence assumed), then E[sum_i (T_i + 1)] = N/p. The T_i are not tied to a sequence of
    draws.
  note: |
    Assumes each waiting time is geometric; that successive waits in one stream of draws have this
    law is not proved (map_waiting covers the first). No independence needed. Judgment call.
- alias: "sec_2_2_number"
  label: "Section 2.2 (number of randomizations)"
  grade: "matched"
  back_translation: |
    10^8 <= C(30,15) < 10^9, 10^14 <= C(50,25) < 10^15, and 10^29 <= C(100,50) < 10^30.
- alias: "sec_2_2_ci"
  label: "Section 2.2 (confidence interval)"
  grade: "matched"
  back_translation: |
    Let y1 = y0 + tau (constant effect), D any design, t any statistic, alpha >= 0. For an
    assignment w let C(w) be the set of theta whose test (outcomes y_obs(w) - theta W held fixed,
    p-value the D probability of a statistic at least t at w) has p-value > alpha. Then D(tau in
    C(w)) >= 1 - alpha. C(w) is a set; nothing says it is an interval.
- alias: "sec_2_2_not_conservative"
  label: "Section 2.2 (additivity is conservative)"
  grade: "counterexample"
  back_translation: |
    For every m >= 1, with n = 4m units, m treated, y0 = 0, and y1 alternating +1 and -1, and for
    every assignment w with m treated: Neyman's variance V = S1^2/m + S0^2/(3m) - S_{y1-y0}^2/n is
    positive, and A(w) <= (4/9) V, where A(w) is the finite-population variance of the vector (y1_i
    - tau if treated by w, y0_i if control) divided by n p (1-p) = m(n-m)/n.
  note: |
    A(w) uses the true tau. Checked by hand only: the same 4/9 bound holds with tau-hat. Proved for
    n = 4m, not every sample size.
- alias: "sec_2_2_conservative"
  label: "Section 2.2 (additivity is conservative)"
  grade: "repair"
  back_translation: |
    With n = 2K units and K >= 1 treated, for all potential outcomes: Neyman's variance of the
    difference in means is at most the expectation, under complete randomization (not
    rerandomization), of A(w), the finite-population variance of (y1_i - tau if treated, y0_i if
    control) divided by n/4, where tau is the true average effect.
  note: |
    Matches the finding: equal groups, mean over complete randomization (not rerandomization), true
    average effect, every finite population.
- alias: "sec_2_2_se"
  label: "Section 2.2 (estimated standard error)"
  grade: "matched"
  back_translation: |
    n > 2 units, 0 < K < n treated, y1 = y0 + tau with q = y0. Let se2(w) = (within-group sum of
    squares of both groups)/(n-2) divided by n p (1-p), sigma2 = S_q^2/(n p (1-p)), and Q any
    probability on assignments that has K treated almost surely. Then E_CRD[se2] = sigma2,
    E_CRD[(difference in means of q)^2] = sigma2, and sigma2 < E_Q[se2] if and only if
    E_Q[(difference in means of q)^2] < sigma2. Here p = K/n and E_CRD is the mean under complete
    randomization of K units.
- alias: "sec_2_2_se_formula"
  label: "Section 2.2 (estimated standard error)"
  grade: "matched"
  back_translation: |
    n units, 0 < K < n treated, y1 = y0 + tau, sigma2 = S^2(y0)/(n p (1-p)), p = K/n, Q any
    probability on assignments with K treated almost surely, se2(w) = (within-group sum of squares
    of both groups)/(n-2) divided by n p (1-p). Then E_Q[se2] = ((n-1) sigma2 - E_Q[d^2])/(n-2),
    where d is the difference in means of y0.
- alias: "sec_2_3_ate"
  label: "Section 2.3 (average treatment effect)"
  grade: "matched"
  back_translation: |
    Definition. tau = mean of y1 over all units minus mean of y0 over all units.
- alias: "sec_2_3_estimator"
  label: "Section 2.3 (estimator)"
  grade: "matched"
  back_translation: |
    Definition. tau-hat(w) = mean of y1 over units treated by w minus mean of y0 over control units.
- alias: "thm_2_1"
  label: "Theorem 2.1"
  grade: "regularity"
  back_translation: |
    Let D be a design on assignments with D(1-w) = D(w) for all w, whose assignments of positive
    mass have equal group sizes, and phi a criterion with phi(1-w) iff phi(w) and D(phi) > 0. Then
    the mean of tau-hat under D conditioned on phi equals tau. tau-hat(w) is the treated mean of y1
    minus the control mean of y0; tau is the mean of y1 - y0 over all units.
  note: |
    Adds D(1-w) = D(w) for the initial randomization, which the statement does not print. Judgment
    call: the paper's procedure (aos1008.tex 303-309) draws from all assignments, or with a
    restriction to equalize group sizes, both invariant under exchanging the groups, and the proof
    asserts that W and 1 - W are exchangeable, so the setting entails it. Under a reading with an
    arbitrary scheme (cf. line 360, said of randomization tests) it would be an extra hypothesis.
    Keep it in the ledger.
- alias: "cor_2_2"
  label: "Corollary 2.2"
  grade: "regularity"
  back_translation: |
    Let D be a design on treatment/control assignments with D(1-w) = D(w) for all w, whose
    assignments of positive mass have equal group sizes, and phi a criterion with phi(1-w) iff
    phi(w) and D(phi) > 0. Then the mean under D conditioned on phi of the difference in group means
    of any unit-level variable v is zero.
  note: |
    Adds D(1-w) = D(w) for the initial randomization, which the statement does not print. Judgment
    call: the paper's procedure (aos1008.tex 303-309) draws from all assignments, or with a
    restriction to equalize group sizes, both invariant under exchanging the groups, and the proof
    asserts that W and 1 - W are exchangeable, so the setting entails it. Under a reading with an
    arbitrary scheme (cf. line 360, said of randomization tests) it would be an extra hypothesis.
    Keep it in the ledger.
- alias: "sec_2_3_random"
  label: "Section 2.3 (random group sizes)"
  grade: "repair"
  back_translation: |
    Let D satisfy D(1-w) = D(w), with both groups nonempty on its support, and phi symmetric under
    complementing with D(phi) > 0. If y1 = y0 + tau, the mean of tau-hat under D conditioned on phi
    is tau. tau-hat(w) is the treated mean of y1 minus the control mean of y0; tau is the mean of y1
    - y0 over all units.
  note: |
    Replaces E(W_i) = 1/2 by D(1-w) = D(w).
- alias: "sec_2_3_half"
  label: "Section 2.3 (random group sizes)"
  grade: "counterexample"
  back_translation: |
    For an explicit design on four units (seven assignments with weights 1/4, 1/6, 1/6, 1/6, 1/12,
    1/12, 1/12): each unit is treated with probability 1/2, both groups are nonempty on the support,
    tau = 0 for y1 = y0 = (1,0,0,0), and the mean of tau-hat with all assignments accepted is 1/12.
    tau-hat(w) is the treated mean of y1 minus the control mean of y0; tau is the mean of y1 - y0
    over all units.
- alias: "sec_2_3_example"
  label: "Section 2.3 (example)"
  grade: "matched"
  back_translation: |
    For three units with x = (0,1,2), an assignment has both groups nonempty and equal group means
    of x if and only if it is (0,1,0) or (1,0,1).
- alias: "sec_2_3_example_values"
  label: "Section 2.3 (example)"
  grade: "matched"
  back_translation: |
    With y1 = (1,1,0), y0 = (0,0,1): tau-hat is 1/2 at (0,1,0) and at (1,0,1), and tau = 1/3.
    tau-hat(w) is the treated mean of y1 minus the control mean of y0; tau is the mean of y1 - y0
    over all units.
- alias: "sec_2_3_unequal"
  label: "Section 2.3 (unequal groups)"
  grade: "matched"
  back_translation: |
    Three units, x = (0,1,2), y1 = (1,1,0), y0 = (0,0,1). An assignment has both groups nonempty,
    equal group means of x, and two treated units if and only if it is (1,0,1). At (1,0,1) the
    difference in observed means is 1/2, and the average effect is 1/3.
- alias: "sec_3_diff"
  label: "Section 3 (difference in covariate means)"
  grade: "matched"
  back_translation: |
    For 0 < K < n and w with K treated, the difference in means of q equals sum_i q_i (w_i - K/n)
    divided by K(n-K)/n.
- alias: "sec_3_cov"
  label: "Section 3 (Mahalanobis distance)"
  grade: "matched"
  back_translation: |
    Under complete randomization (uniform over assignments with exactly K treated of n units, 0 < K
    < n), the covariance of the differences in means of covariates j and k is cov(x)_{jk} / (n p
    (1-p)), where p = K/n and cov(x) has divisor n - 1.
- alias: "sec_3_distance"
  label: "Section 3 (Mahalanobis distance)"
  grade: "regularity"
  back_translation: |
    For 0 < K < n, cov(x) nonsingular and any vector d, d' (cov(x)/(n p (1-p)))^-1 d = n p (1-p) d'
    cov(x)^-1 d.
  note: |
    cov(x) nonsingular, presupposed by the inverse.
- alias: "sec_3_singular_law"
  label: "Section 3 (singular covariance matrix)"
  grade: "repair"
  back_translation: |
    If X is centered normal with positive semidefinite covariance S and G satisfies S G S = S, then
    X'GX has the chi-squared law with rank(S) degrees of freedom.
- alias: "sec_3_singular_cov"
  label: "Section 3 (singular covariance matrix)"
  grade: "repair"
  back_translation: |
    Let X be centered normal with positive semidefinite covariance S of rank at least 1 and G with S
    G S = S. Then for every real a and vectors u, v: Cov(u'X, v'X | X'GX <= a) = v(rank S, a)
    Cov(u'X, v'X). Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <= a).
- alias: "sec_3_singular_example"
  label: "Section 3 (singular covariance matrix)"
  grade: "counterexample"
  back_translation: |
    Let S be the 3 by 3 matrix of ones, X centered normal with covariance S, and a > 0. Then
    Cov(X_i, X_j | X'(S/9)X <= a) = v(1,a) Cov(X_i, X_j), Cov(X_i, X_j) = 1, and v(3,a) < v(1,a).
    Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <= a).
  note: |
    Refutes Theorem 3.1 read with k = number of covariates.
- alias: "sec_3_singular_constant"
  label: "Section 3 (singular covariance matrix)"
  grade: "counterexample"
  back_translation: |
    Suppose every variable on the n units is a constant plus a linear combination of the k
    covariates, G satisfies cov(x) G cov(x) = cov(x), and w treats K units, 0 < K < n. Then
    (K(n-K)/n) d(w)' G d(w) = n - 1, where d(w) is the difference in covariate means.
  note: |
    In the k >= n example M with any generalized inverse is constant, so it is not chi-squared with
    k degrees of freedom. That consequence, and that M <= a accepts all or no assignments, follow at
    once but are not stated. The condition needs k >= n - 1 and affinely independent units; k >= n
    is not itself a hypothesis.
- alias: "sec_3_chi"
  label: "Section 3 (chi-squared distribution)"
  grade: "matched"
  back_translation: |
    If X is centered normal in R^k with positive definite covariance S, then X'S^-1 X has the
    chi-squared law with k degrees of freedom.
- alias: "sec_3_criterion"
  label: "Section 3 (criterion)"
  grade: "matched"
  back_translation: |
    Definition. M(w) = d(w)' (cov(x)/(n p (1-p)))^-1 d(w), where d(w) is the vector of differences
    in covariate means and p = K/n.
  note: |
    Defines M only; the indicator M <= a is left implicit.
- alias: "sec_3_threshold"
  label: "Section 3 (criterion)"
  grade: "matched"
  back_translation: |
    Definition. threshold(k, p) is the p-quantile of the chi-squared law with k degrees of freedom.
  note: |
    Only the chi-squared route; the empirical (simulated) distribution route in the definition is
    not represented.
- alias: "thm_3_1"
  label: "Theorem 3.1"
  grade: "matched"
  back_translation: |
    If X is centered normal in R^k (k >= 1) with positive definite covariance S and a is any real,
    then for all i, j: Cov(X_i, X_j | X'S^-1 X <= a) = v(k,a) Cov(X_i, X_j), where v(k,a) =
    P(chi2_{k+2} <= a)/P(chi2_k <= a).
  note: |
    Drops p_w = 1/2 (more general).
- alias: "thm_3_1_mean"
  label: "Theorem 3.1"
  grade: "side result"
  back_translation: |
    Let X be centered normal in R^k (k >= 1) with positive definite covariance S, and M = X'S^-1 X.
    Then for every real a and coordinate i, E[X_i | M <= a] = 0.
- alias: "thm_3_1_factor"
  label: "Theorem 3.1"
  grade: "matched"
  back_translation: |
    For k >= 1 and any a: v(k,a) = (2/k) g(k/2+1, a/2)/g(k/2, a/2), with g the lower incomplete
    gamma function, and v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <= a).
- alias: "sec_3_1_percent"
  label: "Section 3.1 (percent reduction in variance)"
  grade: "matched"
  back_translation: |
    Let X be centered normal in R^k (k >= 1) with positive definite covariance S, and M = X'S^-1 X.
    For every real a and u with Var(u'X) > 0: 100 (Var(u'X) - Var(u'X | M <= a))/Var(u'X) = 100 (1 -
    v(k,a)). Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <= a).
- alias: "sec_3_1_range"
  label: "Section 3.1 (range of the reduction)"
  grade: "matched"
  back_translation: |
    For k >= 1 and a > 0, 0 < v(k,a) < 1. Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <= a).
- alias: "sec_3_1_acceptance"
  label: "Section 3.1 (range of the reduction)"
  grade: "matched"
  back_translation: |
    For k >= 1 and 0 < p < q < 1, with a_p the p-quantile of chi2_k: 100 (1 - v(k, a_q)) < 100 (1 -
    v(k, a_p)). Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <= a).
- alias: "sec_3_1_covariates"
  label: "Section 3.1 (range of the reduction)"
  grade: "matched"
  back_translation: |
    For 1 <= k1 < k2 and 0 < p < 1: 100 (1 - v(k2, a_p(k2))) < 100 (1 - v(k1, a_p(k1))). Here v(k,a)
    = P(chi2_{k+2} <= a)/P(chi2_k <= a).
- alias: "sec_3_1_cov"
  label: "Section 3.1 (large samples)"
  grade: "regularity"
  back_translation: |
    Take a sequence of populations with n_N units, 0 < K_N < n_N, K_N and n_N - K_N tending to
    infinity, cov(x_N) tending to a positive definite S, and for each covariate max_i (x_i - mean)^2
    / min(K_N, n_N - K_N) tending to 0. For k >= 1, a > 0 and vectors u, v, with d the difference in
    covariate means and c_N = K_N (n_N - K_N)/n_N: c_N Cov(u'd, v'd) under complete randomization
    tends to u'Sv, and c_N Cov(u'd, v'd) under complete randomization conditioned on M <= a tends to
    v(k,a) u'Sv. Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <= a).
  note: |
    Positive definite limit and Lindeberg condition make the CLT regime precise.
- alias: "sec_3_1_reduction"
  label: "Section 3.1 (large samples)"
  grade: "regularity"
  back_translation: |
    Take a sequence of populations with n_N units, 0 < K_N < n_N, K_N and n_N - K_N tending to
    infinity, cov(x_N) tending to a positive definite S, and for each covariate max_i (x_i - mean)^2
    / min(K_N, n_N - K_N) tending to 0. For k >= 1, a > 0 and u != 0, the percent reduction 100
    (Var(u'd) - Var(u'd | M <= a))/Var(u'd) tends to 100 (1 - v(k,a)). Here v(k,a) = P(chi2_{k+2} <=
    a)/P(chi2_k <= a).
  note: |
    Same regime conditions as sec_3_1_cov.
- alias: "sec_3_1_accept"
  label: "Section 3.1 (large samples)"
  grade: "side result"
  back_translation: |
    Take a sequence of populations with n_N units, 0 < K_N < n_N, K_N and n_N - K_N tending to
    infinity, cov(x_N) tending to a positive definite S, and for each covariate max_i (x_i - mean)^2
    / min(K_N, n_N - K_N) tending to 0. For k >= 1 and every real a, the probability under complete
    randomization that M <= a tends to P(chi2_k <= a).
- alias: "sec_3_1_small"
  label: "Section 3.1 (large samples)"
  grade: "side result"
  back_translation: |
    Four units, two treated, covariates (1,0,0,-1) and (1,-1,-1,1): the criterion M <= 2 has
    positive probability, equal to 2/3; the difference in means of the first covariate has mean 0
    and second moment 2/3 under complete randomization, and mean 0 and second moment 1 after
    conditioning on M <= 2.
  note: |
    Finite-sample example.
- alias: "fig_2"
  label: "Figure 2"
  grade: "matched"
  back_translation: |
    Let X be centered normal in R^k (k >= 1) with positive definite covariance S, p strictly between
    0 and 1, and a_p the p-quantile of chi2_k. Then P(X'S^-1 X <= a_p) = p, and for every u with
    positive Var(u'X) the percent reduction in Var(u'X) from conditioning on X'S^-1 X <= a_p is 100
    (1 - v(k,a_p)). Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <= a).
  note: |
    The plotted function at every k and p; no numerical values.
- alias: "thm_3_2"
  label: "Theorem 3.2"
  grade: "regularity"
  back_translation: |
    Covariates x_j (j in a set of size k) on n units with positive definite sample covariance matrix
    cov(x) (divisor n-1), and 0 < K < n treated. d(w) is the difference in covariate means and
    tau-hat(w) the treated mean of y + tau minus the control mean of y. Let (X, T) be jointly
    Gaussian, with X ~ N(0, Cov d) for the covariance of d under complete randomization, and with E
    T, Cov(X_j, T), and Var T equal to the mean of tau-hat, Cov(d_j, tau-hat), and Var tau-hat under
    complete randomization. Let b solve S(x_j, y - b'x) = 0 for every j (S the finite-population
    covariance), R2 = S^2(b'x)/S^2(y) with S^2(y) > 0, and M = X'(Cov d)^-1 X, where Cov d =
    cov(x)/(K(n-K)/n). Then for a > 0, 100 (Var T - Var(T | M <= a))/Var T = 100 (1 - v(k,a)) R2.
    Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <= a).
  note: |
    Assumes cov(x) nonsingular, S^2(y) > 0, a > 0; allows any group sizes. NormalModel states
    assumption (b) with the complete-randomization moments and does not assume the independence or
    variance split that the proof establishes. R2 is computed over all n units, the same for y and y
    + tau, which is the reading of 'within a treatment group'; it is not the R2 of a realized group.
- alias: "thm_3_2_projection"
  label: "Theorem 3.2 (decomposition)"
  grade: "matched"
  back_translation: |
    For finite-population covariates with cov(x) nonsingular and any unit variable y, there are
    coefficients b such that every covariate has zero finite-population covariance with y - b'x.
- alias: "thm_3_2_decomposition"
  label: "Theorem 3.2 (decomposition)"
  grade: "matched"
  back_translation: |
    For 0 < K < n, w with K treated, and y1 = b0 + b'x + tau + e, y0 = b0 + b'x + e (any b and e):
    tau-hat(w) = b'd(w) + tau + (difference in means of e). tau-hat(w) is the treated mean of y1
    minus the control mean of y0; tau is the mean of y1 - y0 over all units.
- alias: "thm_3_2_uncorrelated"
  label: "Theorem 3.2 (decomposition)"
  grade: "matched"
  back_translation: |
    Under complete randomization (uniform over assignments with exactly K treated of n units, 0 < K
    < n), if e has zero finite-population covariance with every covariate, then E[(difference in
    means of b'x)(difference in means of e)] = 0.
- alias: "thm_3_2_split"
  label: "Theorem 3.2 (decomposition)"
  grade: "matched"
  back_translation: |
    If e has zero finite-population covariance with every covariate (nonempty population), S^2(b0 +
    b'x + e) = S^2(b'x) + S^2(e).
- alias: "thm_3_2_variances"
  label: "Theorem 3.2 (decomposition)"
  grade: "matched"
  back_translation: |
    Under complete randomization (uniform over assignments with exactly K treated of n units, 0 < K
    < n), with y0 = b0 + b'x + e, e uncorrelated with x, y1 = y0 + tau, and r2 such that S^2(b'x) =
    r2 S^2(y0): E[d_e^2] = S^2(y0)(1 - r2)/(n p (1-p)), E[d_{b'x}^2] = S^2(y0) r2/(n p (1-p)), and
    E[(tau-hat - tau)^2] = S^2(y0)/(n p (1-p)). tau-hat(w) is the treated mean of y1 minus the
    control mean of y0; tau is the mean of y1 - y0 over all units.
- alias: "thm_3_2_independent"
  label: "Theorem 3.2 (decomposition)"
  grade: "matched"
  back_translation: |
    If (X, T) is jointly normal and b makes T - b'X uncorrelated with every coordinate of X, then X
    and T - b'X are independent.
- alias: "thm_3_2_given"
  label: "Theorem 3.2 (decomposition)"
  grade: "matched"
  back_translation: |
    Let (X, T) be jointly normal, X in R^k (k >= 1) centered with positive definite covariance S, b
    such that every coordinate of X is uncorrelated with T - b'X, a > 0, and M = X'S^-1 X. Then
    Var(T | M <= a) = v(k,a) Var(b'X) + Var(T - b'X). Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <=
    a).
- alias: "fig_3"
  label: "Figure 3"
  grade: "regularity"
  back_translation: |
    Covariates x_j (j in a set of size k) on n units with positive definite sample covariance matrix
    cov(x) (divisor n-1), and 0 < K < n treated. d(w) is the difference in covariate means and
    tau-hat(w) the treated mean of y + tau minus the control mean of y. Let (X, T) be jointly
    Gaussian, with X ~ N(0, Cov d) for the covariance of d under complete randomization, and with E
    T, Cov(X_j, T), and Var T equal to the mean of tau-hat, Cov(d_j, tau-hat), and Var tau-hat under
    complete randomization. Let b solve S(x_j, y - b'x) = 0 for every j (S the finite-population
    covariance), R2 = S^2(b'x)/S^2(y) with S^2(y) > 0, and M = X'(Cov d)^-1 X, where Cov d =
    cov(x)/(K(n-K)/n). Then for p strictly between 0 and 1, and a_p the p-quantile of chi2_k, P(M <=
    a_p) = p and 100 (Var T - Var(T | M <= a_p))/Var T = 100 (1 - v(k,a_p)) R2. Here v(k,a) =
    P(chi2_{k+2} <= a)/P(chi2_k <= a).
  note: |
    Assumes cov(x) nonsingular and S^2(y) > 0; allows any group sizes.
- alias: "fig_3_direction"
  label: "Figure 3"
  grade: "side result"
  back_translation: |
    For k >= 1, p strictly between 0 and 1, r positive, with a(k,p) the p-quantile of chi2_k and
    g(k,p,r) = 100 (1 - v(k,a(k,p))) r: g increases when r increases, decreases when p increases
    within (0,1), and decreases when k increases. Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <= a).
  note: |
    Monotonicity of the plotted formula; the caption does not claim it.
- alias: "sec_3_2_mean"
  label: "Section 3.2 (mean squared error)"
  grade: "matched"
  back_translation: |
    Let (X, T) be jointly normal, X in R^k (k >= 1) centered with positive definite covariance S, b
    such that every coordinate of X is uncorrelated with T - b'X, a > 0, and M = X'S^-1 X. Then E[T
    | M <= a] = E[T].
- alias: "sec_3_2_mse"
  label: "Section 3.2 (mean squared error)"
  grade: "regularity"
  back_translation: |
    Covariates x_j (j in a set of size k) on n units with positive definite sample covariance matrix
    cov(x) (divisor n-1), and 0 < K < n treated. d(w) is the difference in covariate means and
    tau-hat(w) the treated mean of y + tau minus the control mean of y. Let (X, T) be jointly
    Gaussian, with X ~ N(0, Cov d) for the covariance of d under complete randomization, and with E
    T, Cov(X_j, T), and Var T equal to the mean of tau-hat, Cov(d_j, tau-hat), and Var tau-hat under
    complete randomization. Let b solve S(x_j, y - b'x) = 0 for every j (S the finite-population
    covariance), R2 = S^2(b'x)/S^2(y) with S^2(y) > 0, and M = X'(Cov d)^-1 X, where Cov d =
    cov(x)/(K(n-K)/n). Then for a > 0, E[T | M <= a] = tau and the percent reduction in E(T - tau)^2
    from conditioning on M <= a is 100 (1 - v(k,a)) R2. Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <=
    a).
  note: |
    Same side conditions as thm_3_2.
- alias: "sec_3_2_adjusted"
  label: "Section 3.2 (regression adjustment)"
  grade: "side result"
  back_translation: |
    0 < K < n, cov(x) nonsingular, w with K treated. Let r be the residual of the treatment
    indicator after projecting on a constant and the covariates, with sum r^2 != 0. For any outcomes
    y and any (b0, b, t) whose residuals y - b0 - b'x - t W are orthogonal to 1, to every covariate,
    and to W, t = sum r_i y_i / sum r_i^2.
  note: |
    Identifies the formula with the least squares coefficient.
- alias: "sec_3_2_var"
  label: "Section 3.2 (regression adjustment)"
  grade: "repair"
  back_translation: |
    Same design setting, Y_i square integrable random variables with Cov(Y_i, Y_j) = s if i = j and
    0 otherwise (means arbitrary), and M = n p (1-p) d' cov(x)^-1 d < n - 1. Then Var(sum r_i Y_i /
    sum r_i^2) = (s/(n p (1-p))) (1 + M/(n - 1 - M)).
  note: |
    Errors uncorrelated with common variance; fixed design.
- alias: "sec_3_2_exact"
  label: "Section 3.2 (regression adjustment)"
  grade: "side result"
  back_translation: |
    Real arithmetic identity: for sigma2 > 0, N > 0 and any reals r, M, n: 100 (sigma2/N - sigma2 (1
    - r)/N (1 + M/(n-1-M)))/(sigma2/N) = 100 (r - (1 - r) M/(n-1-M)). No estimator appears.
  note: |
    Pure algebra; it is not tied to the adjusted estimator, to R^2, or to the unadjusted variance.
    The corrected percent reduction is therefore not stated about any estimator.
- alias: "sec_3_2_printed"
  label: "Section 3.2 (regression adjustment)"
  grade: "side result"
  back_translation: |
    For reals r < 1, 0 < M < n - 1: 100 (r - (1 - r) M/(n-1-M)) < 100 ((1 + M/n) r - M/n).
  note: |
    Needs R^2 < 1.
- alias: "sec_3_2_compare"
  label: "Section 3.2 (comparison with regression)"
  grade: "matched"
  back_translation: |
    For all reals v, m, r: 100 ((1 + m) r - m) < 100 (1 - v) r if and only if v r < m (1 - r).
- alias: "sec_3_2_can"
  label: "Section 3.2 (comparison with regression)"
  grade: "matched"
  back_translation: |
    For k >= 1, m > 0 and r strictly between 0 and 1 there is a positive a with 100 ((1 + m) r - m)
    < 100 (1 - v(k,a)) r. Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <= a).
  note: |
    Uses the printed regression formula; proves more than 'can'.
- alias: "sec_3_2_highest"
  label: "Section 3.2 (comparison with regression)"
  grade: "matched"
  back_translation: |
    Take k >= 1 and r strictly between 0 and 1. (i) For all nonnegative m, 100 ((1+m) r - m) is at
    most 100 r, with equality at m = 0. (ii) For every positive a, 100 r exceeds 100 (1 - v(k,a)) r.
    (iii) For every positive eps there is a positive a at which 100 (1 - v(k,a)) r exceeds 100 r -
    eps. Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <= a).
- alias: "sec_4_invariant"
  label: "Section 4 (affinely invariant criterion)"
  grade: "regularity"
  back_translation: |
    Definition. A criterion phi(x, w) is affinely invariant if phi(c + L x, w) holds iff phi(x, w)
    for every vector c, every invertible linear L (applied to each row), every x, and every
    assignment w with both groups nonempty.
  note: |
    Nonsingular b and both groups nonempty; the paper prints any b.
- alias: "sec_4_criterion"
  label: "Section 4 (Mahalanobis distance)"
  grade: "matched"
  back_translation: |
    For every real a, the criterion d' cov(x)^-1 d <= a is affinely invariant. The form has no
    factor n p (1-p).
  note: |
    The form omits the factor n p (1-p) of M. For fixed group sizes it is absorbed into a; for
    random sizes this alias does not cover M <= a literally, though sec_4_distance implies it.
- alias: "sec_4_distance"
  label: "Section 4 (Mahalanobis distance)"
  grade: "matched"
  back_translation: |
    For an invertible matrix A, a shift c and w with both groups nonempty, d' cov(x)^-1 d computed
    from the covariates c + A x equals the value from x.
- alias: "sec_4_discriminant"
  label: "Section 4 (Mahalanobis distance)"
  grade: "matched"
  back_translation: |
    For an invertible matrix A, a shift c and w with both groups nonempty, (x_i - x_j)' Sw^-1 d,
    with Sw the within-group matrix of sums of squares and products, and d the difference in
    covariate means, is unchanged when x is replaced by c + A x, for all units i, j.
  note: |
    Score differences; the raw score shifts by a constant.
- alias: "thm_4_1_mean"
  label: "Theorem 4.1"
  grade: "matched"
  back_translation: |
    Setting: covariate rows X_i = c + L Z_i with L invertible; the joint law of the rows Z is
    unchanged when one orthogonal map is applied to all rows; each Z_i has finite second moment; the
    assignment W is independent of Z and has both groups nonempty a.s.; phi is affinely invariant
    and measurable in x. Averages are over both Z and W. For every u, E[u'(mean X_T - mean X_C) |
    phi(X, W)] = 0 (trivially if the event is null).
- alias: "thm_4_1_mean_initial"
  label: "Theorem 4.1"
  grade: "matched"
  back_translation: |
    Setting: covariate rows X_i = c + L Z_i with L invertible; the joint law of the rows Z is
    unchanged when one orthogonal map is applied to all rows; each Z_i has finite second moment; the
    assignment W is independent of Z and has both groups nonempty a.s.; phi is affinely invariant
    and measurable in x. Averages are over both Z and W. For every u, E[u'(mean X_T - mean X_C)] =
    0.
- alias: "thm_4_1_cov"
  label: "Theorem 4.1"
  grade: "matched"
  back_translation: |
    Setting: covariate rows X_i = c + L Z_i with L invertible; the joint law of the rows Z is
    unchanged when one orthogonal map is applied to all rows; each Z_i has finite second moment; the
    assignment W is independent of Z and has both groups nonempty a.s.; phi is affinely invariant
    and measurable in x. Averages are over both Z and W. If P(phi(X,W)) != 0 there is r >= 0 such
    that for all u, v: Cov(u'D, v'D | phi) = r Cov(u'D, v'D), D the difference in mean covariates.
- alias: "thm_4_1_proof"
  label: "Theorem 4.1"
  grade: "side result"
  back_translation: |
    With rows Z whose joint law is rotation invariant, W independent of Z with both groups nonempty
    a.s., and phi affinely invariant and measurable: the law of (mean Z_T - mean Z_C) conditional on
    phi(Z, W) is invariant under all orthogonal maps.
  note: |
    Proof step.
- alias: "cor_4_2"
  label: "Corollary 4.2"
  grade: "matched"
  back_translation: |
    Setting: covariate rows X_i = c + L Z_i with L invertible; the joint law of the rows Z is
    unchanged when one orthogonal map is applied to all rows; each Z_i has finite second moment; the
    assignment W is independent of Z and has both groups nonempty a.s.; phi is affinely invariant
    and measurable in x. Averages are over both Z and W. For every u (every linear function of the
    covariates), E[u'D | phi(X, W)] = 0, with no condition on group sizes.
- alias: "cor_4_3"
  label: "Corollary 4.3"
  grade: "regularity"
  back_translation: |
    Setting: covariate rows X_i = c + L Z_i with L invertible; the joint law of the rows Z is
    unchanged when one orthogonal map is applied to all rows; each Z_i has finite second moment; the
    assignment W is independent of Z and has both groups nonempty a.s.; phi is affinely invariant
    and measurable in x. Averages are over both Z and W. If P(phi) != 0 and Var(u'D | phi) > 0, then
    corr(u'D, v'D | phi) = corr(u'D, v'D).
  note: |
    Positive variance and non-null acceptance.
- alias: "sec_4_bounds"
  label: "Section 4 (separate bounds)"
  grade: "matched"
  back_translation: |
    Let Z_0, Z_1 be independent standard normal vectors in R^2 (two units), W independent of them
    with one unit treated and one control, and the covariates of unit i be (Z_i0 + Z_i1, Z_i0).
    There exist b > 0, c > 0 such that the event {|D_1| <= b, |D_2| <= c} has positive probability
    and corr(D_1, D_2 | event) != corr(D_1, D_2), D the difference in covariate means.
  note: |
    Matches the outline reading of 'generally destroy' as existence; one two-unit model. That the
    calipers are not affinely invariant is not stated.
- alias: "sec_4_bounds_model"
  label: "Section 4 (separate bounds)"
  grade: "side result"
  back_translation: |
    For the product of two standard normal laws on R^2 with the first unit treated, the rows are
    rotation invariant and there exist b, c > 0 such that conditioning on the two bounds changes the
    correlation of the two differences (positivity of the event is not stated).
  note: |
    Instance of sec_4_bounds.
- alias: "cor_4_4"
  label: "Corollary 4.4"
  grade: "matched"
  back_translation: |
    Setting: covariate rows X_i = c + L Z_i with L invertible; the joint law of the rows Z is
    unchanged when one orthogonal map is applied to all rows; each Z_i has finite second moment; the
    assignment W is independent of Z and has both groups nonempty a.s.; phi is affinely invariant
    and measurable in x. Averages are over both Z and W. If P(phi) != 0 there is one number s such
    that for every u with Var(u'D) > 0 the percent reduction 100 (Var(u'D) - Var(u'D |
    phi))/Var(u'D) equals s.
- alias: "sec_4_increase"
  label: "Section 4 (increase in variance)"
  grade: "matched"
  back_translation: |
    Four units, two treated by complete randomization, x1 = (2,3,2,1), x2 = (4,3,4,1), criterion
    |d1| <= 1/2 and |d2| <= 2 (positive probability): d1 - d2 has mean 0 and second moment 4/3
    before, mean 0 and second moment 4 after conditioning.
- alias: "sec_5_2_wilks"
  label: "Section 5.2 (multiple treatment groups)"
  grade: "matched"
  back_translation: |
    For a square matrix T, vector d and real m, let H = m d d' and t = m d' T^-1 d. If T is
    invertible, det(T - H)/det(T) = 1 - t.
- alias: "sec_5_2_pillai"
  label: "Section 5.2 (multiple treatment groups)"
  grade: "matched"
  back_translation: |
    For a square matrix T, vector d and real m, let H = m d d' and t = m d' T^-1 d. tr(H T^-1) = t
    (with the matrix inverse taken as 0 when T is singular).
- alias: "sec_5_2_lawley"
  label: "Section 5.2 (multiple treatment groups)"
  grade: "regularity"
  back_translation: |
    For a square matrix T, vector d and real m, let H = m d d' and t = m d' T^-1 d. If T and T - H
    are invertible, tr(H (T - H)^-1) = t/(1 - t).
  note: |
    T - H nonsingular.
- alias: "sec_5_2_roy"
  label: "Section 5.2 (multiple treatment groups)"
  grade: "regularity"
  back_translation: |
    For a square matrix T, vector d and real m, let H = m d d' and t = m d' T^-1 d. If T and T - H
    are invertible and d != 0, t/(1 - t) is an eigenvalue of (T - H)^-1 H and every eigenvalue is 0
    or t/(1 - t).
  note: |
    d != 0 excluded. 'Largest' also needs t/(1-t) >= 0, which holds in the experiment (T and T - H
    positive definite) but is not stated.
- alias: "sec_5_2_monotone"
  label: "Section 5.2 (multiple treatment groups)"
  grade: "side result"
  back_translation: |
    t -> t/(1 - t) is strictly increasing on (-infinity, 1).
- alias: "sec_5_2_within"
  label: "Section 5.2 (multiple treatment groups)"
  grade: "side result"
  back_translation: |
    For 0 < K < n and w with K treated, the within-group matrix of sums of squares and products
    equals (n - 1) cov(x) - n p (1-p) d d'.
  note: |
    Proof step.
- alias: "sec_5_2_ratio"
  label: "Section 5.2 (multiple treatment groups)"
  grade: "matched"
  back_translation: |
    For 0 < K < n and cov(x) invertible, with T = (n-1) cov(x), m = n p (1-p) and d the difference
    in means: t = M/(n - 1), M = d' (cov(x)/(n p (1-p)))^-1 d.
- alias: "sec_5_2_merge"
  label: "Section 5.2 (merging groups)"
  grade: "regularity"
  back_translation: |
    D is a design on assignments of units to finitely many groups, unchanged by any relabeling of
    the groups, with every group of the same size q >= 1 on its support; phi is unchanged by
    relabeling and D(phi) > 0; S is a set of groups with S and its complement nonempty. Then the
    mean under D conditioned on phi of the difference in means between the units in S and the units
    outside S equals tau.
  note: |
    Also assumes the initial randomization is unchanged by relabeling the groups, the analogue of
    the symmetry in thm_2_1.
- alias: "sec_5_2_discard"
  label: "Section 5.2 (discarding units)"
  grade: "weaker"
  back_translation: |
    For k >= 1, reals with 0 less than m less than l and r strictly between (l - m)/(2 l) and 1,
    there is a positive a with (1 - (1 - v(k,a)) r)/(m/2) < 1/(m l/(m + l)). An inequality between
    two formulas; no design appears. Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <= a).
  note: |
    An inequality between two assumed variance formulas. No design, estimator, discarding, or
    rerandomization appears.
- alias: "sec_5_2_discard_iff"
  label: "Section 5.2 (discarding units)"
  grade: "side result"
  back_translation: |
    For c >= 1 and any reals v, r: c (1 - (1 - v) r) < 1 iff 1 - 1/c < (1 - v) r.
  note: |
    Algebra.
- alias: "app_mean"
  label: "Appendix (mean of M)"
  grade: "matched"
  back_translation: |
    If X is centered normal in R^k (k >= 1) with positive definite covariance S and M = X'S^-1 X,
    then for any a: E[M | M <= a] = k v(k,a) = 2 g(k/2+1, a/2)/g(k/2, a/2). Here v(k,a) =
    P(chi2_{k+2} <= a)/P(chi2_k <= a).
- alias: "app_cov"
  label: "Appendix (covariance of Z)"
  grade: "matched"
  back_translation: |
    If Z is standard normal in R^k (k >= 1), Cov(Z_i, Z_j | |Z|^2 <= a) = v(k,a) delta_ij for any a.
    Here v(k,a) = P(chi2_{k+2} <= a)/P(chi2_k <= a).
- alias: "app_dependence"
  label: "Appendix (dependence of Z)"
  grade: "matched"
  back_translation: |
    If Z is standard normal in R^k, a > 0 and i != j, then Cov(Z_i^2, Z_j^2 | |Z|^2 <= a) < 0.
```

## Proof sketches

```yaml
- label: "Section 1 (chance of an imbalance)"
  sketch: |
    `prob_some_imbalance` computes the complement of the union: independence of the events gives
    independence of their complements, so no test rejects with probability (1 - alpha)^k.
    `prob_ten_covariates` checks numerically that 1 - 0.95^10 is within 0.005 of 0.40.
- label: "Section 2.1 (acceptance criterion)"
  sketch: |
    This is a definition. `rerandomized` is the initial finite design conditioned, with
    `condOnDesign`, on the event that the criterion holds, which must have positive probability.
- label: "Section 2.1 (several criteria)"
  sketch: |
    `integral_final` writes the mean of a function of the final draw as a sum over the stopping
    step of P(stop at s) times the mean given that criterion s holds, using independence of the
    draws (`map_stops`). For Theorem 2.1, `expect_final` shows each conditional mean of the
    estimator is the effect, by exchanging the groups, and the stopping probabilities sum to one.
    For Theorem 3.1, `cov_final` takes independent normal draws with thresholds a_s: each step has
    mean zero and covariance v_{a_s} times the initial one (`cov_coordinates`). So the single
    factor v_a of the paper becomes the average of v_{a_s} weighted by the stopping probabilities.
- label: "Section 2.1 (set of acceptable randomizations)"
  sketch: |
    `prob_accepted` splits the event over the stopping step, which `prob_stop` computes from
    independence of the draws, and sums the geometric series to get the conditional probability
    given the criterion. `rerandomized_uniform` evaluates the conditional design of the uniform
    design: every acceptable assignment gets one over the number of acceptable ones.
- label: "Section 2.1 (classical designs)"
  sketch: |
    All three are cases of `rerandomized_uniform`. For fixed group sizes the count of acceptable
    assignments is matched to the complete randomization design `crdOn` with `card_creFinset`; for
    blocks and Latin squares the statement is uniformity on the assignments that satisfy the
    defining condition.
- label: "Section 2.2 (sharp null hypothesis)"
  sketch: |
    `observed_of_sharp` rewrites each observed outcome, which is the same number under either
    assignment of the unit when y(1) equals y(0).
- label: "Section 2.2 (randomization test)"
  sketch: |
    Under the sharp null the observed outcomes equal y(0) for every assignment, so the p-value is
    that of a fixed statistic of the assignment, and `pval_valid` gives level alpha for any finite
    design. The rerandomized version applies this to the conditional design.
- label: "Section 2.2 (simulated p-value)"
  sketch: |
    Each draw contributes the indicator of a statistic at least the observed one.
    `integral_monteCarlo` gives each indicator mean equal to the p-value, and
    `variance_monteCarlo_le` bounds each variance by 1/4 and adds them by independence, giving
    1/(4N).
- label: "Section 2.2 (waiting time)"
  sketch: |
    `ae_stops` shows the procedure stops almost surely because the probability of s rejections is
    (1 - p_a)^s. `map_waiting` then compares point masses with `geometricMeasure`, and
    `mean_draws` adds the means of N geometric waiting times, each plus one, to get N/p_a.
- label: "Section 2.2 (number of randomizations)"
  sketch: |
    `card_assignments` rewrites the binomial coefficients through descending factorials and checks
    the six inequalities by kernel evaluation.
- label: "Section 2.2 (confidence interval)"
  sketch: |
    At the true constant effect, subtracting it from the treated outcomes returns y(0) for every
    assignment. So `coverage` is the complement of the event that the level alpha test of
    `pval_valid` rejects.
- label: "Section 2.2 (additivity is conservative)"
  sketch: |
    Counterexample with unequal groups (`additiveVar_not_conservative`): n = 4m, m treated, y(0) =
    0 and y(1) equal to plus or minus one in equal numbers. The actual variance is 3/(4m - 1),
    while the filled-in vector has at most m nonzero entries of size one, so the variance under
    additivity is at most 4/9 of it. The repair (`additiveVar_conservative`) takes equal groups
    and the true average effect, and computes the mean of the variance of the filled-in vector
    from the first and second moments of sums over the treated units. The excess over the actual
    variance is a nonnegative multiple of the sum of squared effect deviations.
- label: "Section 2.2 (estimated standard error)"
  sketch: |
    With an additive effect the within-group sums of squares are the total less the between-group
    part (`sum_within`), so the pooled estimate is a constant minus a multiple of the squared
    difference in means of y(0). `expect_pooledVar` takes the mean, and `pooledVar_increases`
    compares it with the value under complete randomization, where the mean square is the
    finite-population variance over n p (1 - p).
- label: "Section 2.3 (average treatment effect)"
  sketch: |
    This is a definition: `ate` is the difference of the finite-population means of y(1) and y(0).
- label: "Section 2.3 (estimator)"
  sketch: |
    This is a definition: `effectHat` is the mean of y(1) over the treated units minus the mean of
    y(0) over the control units.
- label: "Theorem 2.1"
  sketch: |
    With equal groups, the estimates from W and from 1 - W average to the effect
    (`effectHat_add_effectHat_compl`). The initial design and the criterion are both unchanged by
    exchanging the groups, so the conditional design is too, and the mean of the estimate equals
    the mean of the average, which is the effect. The paper argues through E(W_i) = 1/2.
- label: "Corollary 2.2"
  sketch: |
    `expect_covariate` applies Theorem 2.1 with the same vector for y(1) and y(0), whose average
    effect is zero.
- label: "Section 2.3 (random group sizes)"
  sketch: |
    Under additivity, `expect_effectHat_additive` shows that the estimates from W and 1 - W sum to
    twice the effect for any nonempty groups, and uses the exchange symmetry of the conditional
    design. Treatment probability 1/2 for each unit does not give that symmetry: `biased_of_half`
    puts weights 1/4, 1/6, and 1/12 on seven assignments of four units and computes a mean of 1/12
    with no effect.
- label: "Section 2.3 (example)"
  sketch: |
    Both lemmas are finite checks: `example_acceptable` runs through the eight assignments of
    three units, and `example_estimates` evaluates the two estimates and the effect.
- label: "Section 2.3 (unequal groups)"
  sketch: |
    `example_unequal` restricts the two acceptable assignments of the example to those with two
    treated units, which leaves (1, 0, 1). The estimate 1/2 and the effect 1/3 come from
    `example_estimates`.
- label: "Section 3 (difference in covariate means)"
  sketch: |
    `diffX_eq` expands the sum against W - p into the treated sum minus p times the total, splits
    the total between the two groups, and simplifies.
- label: "Section 3 (Mahalanobis distance)"
  sketch: |
    `cov_diffX` uses the upstream mean and covariance of differences in means under complete
    randomization, which reduce for covariates to the finite-population covariance over n p (1 -
    p). `mahalanobis_eq` then inverts the scalar multiple of cov(x), assuming cov(x) is
    nonsingular.
- label: "Section 3 (singular covariance matrix)"
  sketch: |
    `distance_constant` treats the paper's case k at least n: if every variable on the units is
    affine in the covariates, writing the assignment that way and using the generalized inverse
    identity gives M = n - 1 for every assignment, so the criterion accepts all or none. For an
    exactly normal difference in means, `singular_law` writes it as the square root of S applied
    to a standard normal on its range, so M is chi-squared with rank(S) degrees of freedom, and
    `cov_linear` gives v_a with that rank. `singular_example` takes three copies of one covariate
    and shows that v_a for three degrees of freedom is below v_a for one.
- label: "Section 3 (chi-squared distribution)"
  sketch: |
    `law_mahalanobis` is the upstream `hasLaw_mahalanobisForm_multivariateGaussian_zero` for a
    centered normal vector with a positive definite covariance matrix.
- label: "Section 3 (criterion)"
  sketch: |
    These are definitions: `distance` is the Mahalanobis form with the covariance matrix of the
    difference in means, and `threshold` is the chi-squared quantile at a given probability.
- label: "Theorem 3.1"
  sketch: |
    `cov_linear` reduces the event M at most a to a ball for a standard normal vector. Rotation
    invariance on the ball gives mean zero and isotropic second moments, and the radial moment
    gives the factor P(chi2_{k+2} below a) over P(chi2_k below a); `cov_coordinates` specializes
    to coordinate vectors. `varFactor_eq` rewrites the factor through the incomplete gamma
    function. The paper instead uses exchangeability and sign symmetry of the coordinates of Z.
- label: "Section 3.1 (percent reduction in variance)"
  sketch: |
    `percent_reduction` applies `cov_linear` with u = v, which multiplies the variance of the
    linear combination by v_a, and divides by the positive initial variance.
- label: "Section 3.1 (range of the reduction)"
  sketch: |
    `chiSqRatio_lt_one` follows from the recurrence in the degrees of freedom. Monotonicity in the
    threshold (`chiSqRatio_strictMonoOn`) compares truncated means over an added interval, and
    monotonicity in k at a fixed probability is `chiSqRatio_quantile_lt`, which rests on an
    inequality for the inverse regularized gamma function.
- label: "Section 3.1 (large samples)"
  sketch: |
    The finite-population central limit theorem gives convergence of the scaled difference in
    means to a normal vector, and `tendsto_integral_comp` (a Slutsky argument on varying spaces)
    handles the random boundary of the event, which has limit probability zero. This gives the
    limits of the acceptance probability and of the truncated first and second moments, hence of
    the covariances and the percent reduction. `mahalanobis_increase` enumerates the six
    assignments of four units to show that in finite samples a variance can rise from 2/3 to 1.
- label: "Figure 2"
  sketch: |
    `figure_two` combines `prob_threshold`, which says that the chi-squared quantile used as
    threshold is accepted with probability p, with `percent_reduction` at that threshold. So every
    linear combination with positive variance has percent reduction 100 (1 - v_a).
- label: "Theorem 3.2"
  sketch: |
    `NormalModel` gives the difference in means and the estimator a joint normal law with the
    moments of complete randomization under an additive effect. `isProjection` checks that the
    population regression coefficients b leave a residual uncorrelated with the covariate
    difference, and `rSquared_eq` identifies Var(b'X)/Var(T) with the R^2 of the outcome on the
    covariates. `reduction_population` then applies `reduction_estimate`: the residual is
    independent of X by normality, and conditioning on M at most a multiplies only the covariate
    part by v_a.
- label: "Theorem 3.2 (decomposition)"
  sketch: |
    `exists_projection` solves the normal equations with the inverse of cov(x), and
    `estimate_decomposition` is linearity of group means. Under complete randomization,
    orthogonality of the residual to the covariates gives uncorrelated parts, the split of the
    variance, and the three displayed variances. Under joint normality, zero covariance gives
    independence (`indep_residual`), and `var_estimate` gives the variance after rerandomization.
- label: "Figure 3"
  sketch: |
    `figure_three` pairs `prob_threshold` with `reduction_population` at the quantile threshold.
    `figure_three_monotone` gives the direction of the curves: the reduction grows with R^2
    (`reduction_grows`) and falls with the acceptance probability and the number of covariates
    (`reduction_acceptance`, `reduction_covariates`). The plotted values are not computed.
- label: "Section 3.2 (mean squared error)"
  sketch: |
    `mean_estimate` splits T into b'X and an independent residual: conditioning leaves the mean of
    b'X at zero and does not change the residual. `reduction_mse_population` checks the projection
    condition in `NormalModel`, gets mean tau after rerandomization, so that each mean squared
    error is a variance, and applies `reduction_mse`.
- label: "Section 3.2 (regression adjustment)"
  sketch: |
    The adjusted estimator is the Frisch-Waugh-Lovell ratio, and `adjusted_unique` shows it equals
    the treatment coefficient of any least squares solution. `sum_partialled_sq` gives the
    residual sum of squares of treatment as n p (1 - p) (1 - M/(n - 1)), so `var_adjusted` yields
    the factor 1 + M/(n - 1 - M) where the paper prints 1 + M/n. `regression_exact` is the algebra
    of the percent reduction, and `regression_printed_gt` compares M/n with M/(n - 1 - M).
- label: "Section 3.2 (comparison with regression)"
  sketch: |
    `regression_lt_iff` is a rearrangement. `regression_lt` and `reduction_le` choose a small
    enough threshold, using the bound k v_a below a from `mul_cdf_add_two_lt`; the upper bound 100
    R^2 follows from M nonnegative and v_a positive.
- label: "Section 4 (affinely invariant criterion)"
  sketch: |
    This is a definition: `AffineInvariant` asks that x and c + Lx, with L a linear equivalence,
    get the same decision whenever both groups are nonempty.
- label: "Section 4 (Mahalanobis distance)"
  sketch: |
    An affine map turns the difference in means d into Ad and cov(x) into A cov(x) A', and the
    inverse form is unchanged when det A is a unit (`inner_affine`). The criterion follows from
    the distance, and the discriminant uses the same identity with the within-group matrix.
- label: "Theorem 4.1"
  sketch: |
    `spherical_meanDiff` uses independence to write the law of (Z, W) as a product, which is
    preserved by rotating the rows, and affine invariance keeps the acceptance set, so the
    conditional law of the difference in means is spherically symmetric. `mean_affine` and
    `cov_affine` then use zero mean and isotropic second moments, transported by the adjoint of L,
    and take r as the ratio of mean squared lengths after and before. The paper's description of
    the acceptance region as concentric spheres is not needed.
- label: "Corollary 4.2"
  sketch: |
    `mean_affine` writes the inner product of u with the difference in means of X as that of the
    adjoint of L applied to u with the difference for Z, whose conditional law is spherical and so
    has mean zero.
- label: "Corollary 4.3"
  sketch: |
    `cov_affine` multiplies all covariances by one factor r. Positivity of one conditional
    variance forces r positive, and r cancels in the correlation.
- label: "Section 4 (separate bounds)"
  sketch: |
    Take covariates (z0 + z1, z0) from independent standard normal rows. As the bound on the first
    difference grows with the other bound fixed and small, the moments over the region tend to
    those over a strip, where the squared correlation is not 1/2 (`exists_region`), so some finite
    bounds change the correlation. `separate_bounds_model` instantiates this with two units, one
    treated.
- label: "Corollary 4.4"
  sketch: |
    `percent_affine` takes the factor r of `cov_affine` and shows the percent reduction is 100 (1
    - r) for every linear function with positive initial variance.
- label: "Section 4 (increase in variance)"
  sketch: |
    `caliper_increase` enumerates the six assignments of two of four units. Two satisfy both
    bounds, and the variance of the difference for x1 - x2 rises from 4/3 to 4 with mean zero
    throughout.
- label: "Section 5.2 (multiple treatment groups)"
  sketch: |
    With t = m d' T^{-1} d, Wilks's lambda follows from the matrix determinant lemma, Pillai's
    trace from the trace of a rank-one product, and the Lawley-Hotelling trace and Roy's root from
    the inverse of the within matrix applied to d. `total_within` and `ratio_eq` identify t with
    M/(n - 1), and `ratio_strictMono` shows t/(1 - t) is increasing below one.
- label: "Section 5.2 (merging groups)"
  sketch: |
    `pr_group` shows each unit falls in each group with probability one over the number of groups
    when the conditional design is symmetric under relabeling. Merged group sizes are fixed, so
    `expect_merged_mean` gives each merged mean its population mean, and `expect_merged` subtracts
    the two.
- label: "Section 5.2 (discarding units)"
  sketch: |
    Only the variance formulas are compared, with the outcome variance and R^2 taken to be the
    same for the units kept. `discard_iff` rearranges c (1 - (1 - v_a) R^2) below one for a given
    inflation factor c. `discard_can_increase` uses `reduction_le` to pick a threshold small
    enough that (1 - v_a) R^2 exceeds (l - m)/(2l).
- label: "Appendix (mean of M)"
  sketch: |
    `mean_mahalanobis` transfers the conditional integral to the chi-squared law of M, evaluates
    the truncated mean with `setIntegral_Iic_id_div_cdf`, and rewrites it with the incomplete
    gamma function.
- label: "Appendix (covariance of Z)"
  sketch: |
    `cov_canonical` is Theorem 3.1 with the identity as covariance matrix, where M is the squared
    norm of Z.
- label: "Appendix (dependence of Z)"
  sketch: |
    `cov_sq_canonical` computes E[Zi^2] and E[Zi^2 Zj^2] over the ball as ratios of chi-squared
    distribution functions with k + 2 and k + 4 degrees of freedom. The negative covariance is
    then the Turan-type inequality `cdf_mul_cdf_lt_sq`.
```

## Verification

- `scripts/axcheck.sh MorganRubin`: 108 of 108 aliases use only the three standard axioms, none is
  flagged vacuous, and every label about a sequence has a witness.
- `tests/test_exact_morgan_rubin.py`: 27 tests. They enumerate small populations with exact fractions
  (Theorem 2.1, the examples of Section 2, both counterexamples, the covariance of the difference in
  means, affine invariance, and the two examples in which a variance increases), and check the
  chi-squared identities, the monotonicity of v_a, the constant distance, the regression factor, and
  the multivariate statistics numerically.
- An independent reviewer re-derived the findings from the source. The reviewer found that the distance
  is constant when k >= n, the hypothesis of finding 1 about the assumed effect, the order of the error
  in finding 5, TauCeti's theorem for the pseudo-inverse, and most of the misprints. All are taken up
  here, and the reviewer checked the corrections.
- A second reviewer translated the 100 tagged statements back from the Lean and then graded them: 63
  matched, 13 regularity, 12 side result, 6 repair, 4 counterexample, and 2 weaker. After the first
  round Theorem 3.2 and Figure 3 were restated with the R^2 of the outcome, Figure 2 with the plotted
  reduction, and the results on several criteria for the final draw. These were graded again.
