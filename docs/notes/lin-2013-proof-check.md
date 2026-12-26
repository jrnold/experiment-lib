# Proof check: Lin, "Agnostic Notes on Regression Adjustments to Experimental Data: Reexamining Freedman's Critique" (arXiv:1208.2301)

Source: arXiv v2 (2013-04-19), LaTeX source `aoas583.tex`, and the proof supplement
`agnostic-proofs.pdf` (16 pages, from the author's Berkeley page; AOAS supplement
DOI 10.1214/12-AOAS583SUPP), both in `~/data/experiment-lib/papers/1208.2301/`. Published in
Annals of Applied Statistics 7(1), 295-318 (2013). Licence: arXiv non-exclusive distribution
licence 1.0, so the paper is ineligible for formal-papers.

Read from: LaTeX source (the paper). The supplement has no LaTeX; its statements and displays were
read from page images `pages/s-01.png` to `s-16.png`.

## Summary

The main results are correct. Theorems 1 and 2, Corollaries 1.1 and 1.2, and Lemmas 1-9 of the
supplement are proved in Lean as stated, with their proofs' conclusions unchanged. So are the
finite-sample claims: the poststratification identity, the two expressions as regression estimators,
the variance with a fixed slope, and the equality of HC2 with Neyman's variance estimate.

1. **Section 6, the order of the bias (moderate).** The paper says that the bias of each adjusted
   estimator is of order 1/n. Under Conditions 1-3 this is false: for the populations in
   `Bias.lean`, with one covariate and a balanced design, both biases tend to minus infinity. A
   sample whose covariate is almost constant within each arm has probability 1/C(n, n/2), and the
   fitted slope on it can be made as large as one likes. Consistency and asymptotic normality are
   not affected, since they concern probabilities. The claim needs a condition that keeps the slope
   integrable. The paper defers the technical conditions for its Section 4.1 discussion but gives
   none for Section 6. The outcomes and the covariate of the example are bounded, so no stronger
   moment condition helps. Verified in Lean and, for n up to 10, in the mirror test.
2. **Section 7.3, a constant treatment effect (moderate).** The paper says that the bias of the
   usual adjusted estimator is then of order n^(-3/2) or smaller. This fails for the same reason
   when the groups have unequal sizes: with a third of the subjects treated and no effect on
   anyone, the bias can tend to minus infinity. Verified in Lean and, for n up to 15, in the mirror
   test.
3. **Corollary 1.2, remark (v) (remark).** That z has "a larger covariance with the treatment effect"
   than with the expected outcome must be read in absolute value. With signed covariances the
   condition is not necessary: p_A = 2/5, a = -5z, b = 5z. Verified in Lean.
4. **Section 4.1, the OLS slope (remark).** The approximate equality of the variances of the OLS and
   PLS regression estimators holds for the variances of the limit laws. The literal
   variances need not be close: a hand argument in finding 4 below shows that the first can
   diverge.
5. **Section 6, remarks (iii) and (iv), and Section 7.3, the leading term (remark).** The displayed leading terms are the expectations
   of the linearized errors up to the factor N/(N - 1), which tends to one. That the remainders are
   of smaller order is false under Conditions 1-3 alone, by findings 1 and 2.

## Paper outline

Written on 2026-12-25, before any Lean. The numbered results of the supplement are Lemmas 1-9 and
Condition 4; the paper's numbered results are Conditions 1-3, Theorems 1-2, and Corollaries 1.1-1.2.
The remarks and in-text claims that make a mathematical statement are listed by section.

```yaml
estimand: "ATE = mean of a_i - mean of b_i over the n subjects"
settings:
  finite:
    random: "the assignment vector T only"
    fixed: "the potential outcomes a_i, b_i and the covariates z_i"
    law: "a simple random sample of fixed size n_A gets treatment A, the rest B"
    results: ["Section 2.1", "Section 2.2", "Section 2.2 (poststratification)", "Section 3 (regression estimators)", "Condition 1", "Condition 2", "Condition 3", "Corollary 1.1, remark (ii)", "Corollary 1.2, remark (iv)", "Corollary 1.2, remark (vi)", "Section 4.2.3", "Theorem 2, remark (ii)", "Theorem 2, remark (v)", "Section 6, remark (ii)", "Section 6, remark (iv)", "Section 6, remark (v)", "Section 7.3 (balanced design)", "Condition 4", "Lemma 2", "Lemma 3", "Lemma 8"]
  asymptotic:
    random: "the assignment vector, for each n"
    fixed: "one finite population for each n, not nested; K constant"
    law: "as in finite, along a sequence satisfying Conditions 1-3"
    results: ["Section 4.2 (consistency)", "Section 4.2.2 (prediction errors)", "Theorem 1", "Corollary 1.1", "Corollary 1.1, remark (i)", "Corollary 1.1, remark (iii)", "Corollary 1.2", "Corollary 1.2, remark (i)", "Corollary 1.2, remark (ii)", "Corollary 1.2, remark (iii)", "Corollary 1.2, remark (v)", "Theorem 2", "Section 6 (order of the bias)", "Section 7.3 (leading term)", "Section 7.3 (constant effect)", "Lemma 1", "Lemma 4", "Lemma 5", "Lemma 6", "Lemma 7", "Lemma 9"]
  sampling:
    random: "the sample"
    fixed: "the population of N values y_i, z_i"
    law: "a simple random sample of size n from N units"
    results: ["Section 4.1 (fixed slope)", "Section 4.1 (OLS slope)", "Section 6, remark (iii)"]
  multiarm:
    random: "the assignment of subjects to three or more groups"
    fixed: "potential outcomes a_i, b_i, c_i, ... and covariates"
    law: "groups of fixed sizes, all assignments equally likely"
    results: ["Corollary 1.1, remark (iv)", "Theorem 2, remark (i)"]
results:
  - label: "Section 2.1"
    kind: "definition"
    source: "own"
    # aoas583.tex 258-307
    statement: |2
      There are $n$ subjects, indexed by $i = 1, \ldots,
      n$. We assign a simple random sample of fixed size $n_A$ to treatment $A$
      and the remaining $n - n_A$ subjects to treatment $B$.
      For each subject, we observe an outcome $Y_i$ and
      a row vector of covariates $\mb{z}_i = (z_{i1}, \ldots, z_{iK})$,
      where $1 \leq K < \min(n_A, n - n_A) - 1$.
      Treatment does not affect the covariates.

      Assume that each subject has two potential outcomes
      [\citet{Ney23},
      Rubin (\citeyear{Rubin74}, \citeyear{Rubin05}), \citet{Holland}], $a_i$ and $b_i$, which would be
      observed under treatments $A$ and $B$,
      respectively.\footnote{Most authors use notation such as $Y_i(1)$ and
      $Y_i(0)$, or $Y_{1i}$ and $Y_{0i}$, for potential outcomes.
      Freedman's (\citeyear{Freed08b}) choice of $a_i$ and $b_i$ helps make
      the finite-population asymptotics more readable.
      }
      Thus, the observed outcome is
      $
      Y_i = a_i T_i + b_i (1 - T_i)
      $,
      where $T_i$ is a dummy variable for treatment $A$.

      Random assignment is the sole source of randomness in this
      model.
      The $n$ subjects are the population of interest; they
      are not assumed to be randomly drawn from a superpopulation.
      For each subject, $a_i$, $b_i$, and $\mb{z}_i$ are fixed,
      but $T_i$ and thus~$Y_i$ are random.

      Let $\ov{a}$, $\ov{a}_A$, and $\ov{a}_B$ denote
      the means of $a_i$ over the population, treatment group~$A$, and
      treatment group $B$:
      \[
      \ov{a} = \frac{1}{n} \sum_{i=1}^n
      a_i,\qquad \ov{a}_A = \frac{1}{n_A} \sum
      _{i \in A} a_i,\qquad \ov{a}_B =
      \frac{1}{n - n_A} \sum_{i \in B} a_i.
      \]
      Use similar notation for the means of
      $b_i$, $Y_i$, $\mb{z}_i$, and other variables.

      Our goal is to estimate the average treatment effect of $A$ relative
      to $B$:
      \[
      \operatorname{ATE} = \ov{a} - \ov{b}.
      \]
    inherits: []
    depends_on: []
    readings:
      - choice: "the size of the covariate vector relative to the groups"
        reading: "K below min(n_A, n - n_A) - 1 is a standing condition; the asymptotic results need it only for large n, where Condition 3 implies it"
        evidence: "K is constant as n grows (Section 4.2.1)"
  - label: "Section 2.2"
    kind: "definition"
    source: "own"
    # aoas583.tex 311-331
    statement: |2
      The unadjusted or difference-in-means estimator of $\operatorname{ATE}$ is
      \[
      \hatw{\operatorname{ATE}}_{\mathrm{unadj}} = \ov{Y}_A -
      \ov{Y}_B = \ov {a}_A - \ov{b}_B.
      \]

      The usual OLS-adjusted estimator of $\operatorname{ATE}$ is
      the estimated coefficient on~$T_i$ in the OLS regression of
      $Y_i$ on $T_i$ and $\mb{z}_i$.
      (All
      regressions described in this paper include intercepts.)
      Let $\hatw{\operatorname{ATE}}_{\mathrm{adj}}$ denote this estimator.

      A third estimator, $\hatw{\operatorname{ATE}}_{\mathrm{interact}}$,
      can be computed as the estimated coefficient on
      $T_i$ in the OLS regression of
      $Y_i$ on $T_i$, $\mb{z}_i$, and $T_i (\mb{z}_i - \ov{\mb{z}})$.
      Section~\ref{sec3} motivates
      this estimator by analogy with regression
      estimators in survey sampling.
    inherits: []
    depends_on: ["Section 2.1"]
    readings:
      - choice: "the value of an adjusted estimator when its regressors are collinear"
        reading: "the difference in means, as in the supplement; the slopes are then 0"
        evidence: "the supplement, Section 1, uses the difference in means and says that other arbitrary values could be used"
  - label: "Section 2.2 (poststratification)"
    kind: "result"
    source: "own"
    # aoas583.tex 341-345
    statement: |2
      When $\mb{z}_i$ is a set of indicators
      for the values of a categorical variable,
      $\hatw{\operatorname{ATE}}_{\mathrm{interact}}$ is equivalent to
      subclassification or
      poststratification [\citet{Miratrix}].
    inherits: []
    depends_on: ["Section 2.2"]
    readings: []
  - label: "Section 3 (regression estimators)"
    kind: "result"
    source: "own"
    # aoas583.tex 376-420
    statement: |2

      Regression adjustment in randomized experiments can be motivated
      analogously
      under the Neyman model.
      The potential outcome $a_i$ is measured for
      only a simple random sample (treatment group $A$), but
      the covariates $\mb{z}_i$ are measured
      for the whole population (the $n$ subjects). The sample mean
      $\ov{a}_A$ is an unbiased estimator of $\ov{a}$, but it
      ignores the auxiliary data on $\mb{z}_i$.
      If the covariates are of some help in predicting $a_i$, then
      another estimator to consider is
      %e2 #&#
      \begin{equation}
      \hatw{\ov{a}}_{\mathrm{reg}} = \ov{a}_A + (\ov{\mb{z}} - \ov{
      \mb{z}}_A) \mb{q}_a, \label{rega}
      \end{equation}
      where $\mb{q}_a$ is a $K \times1$ vector of
      adjustment factors.
      Similarly, we can consider using
      %e3 #&#
      \begin{equation}
      \hatw{\ov{b}}_{\mathrm{reg}} = \ov{b}_B + (\ov{\mb{z}} - \ov{
      \mb{z}}_B) \mb{q}_b \label{regb}
      \end{equation}
      to estimate $\ov{b}$ and then
      $\hatw{\ov{a}}_{\mathrm{reg}} - \hatw{\ov{b}}_{\mathrm{reg}}$
      to estimate $\operatorname{ATE} = \ov{a} - \ov{b}$.

      The analogy suggests deriving
      $\mb{q}_a$ and $\mb{q}_b$ from OLS regressions of
      $a_i$ on $\mb{z}_i$ in treatment group $A$
      and $b_i$ on $\mb{z}_i$ in treatment group $B$---in other words,\vspace*{1pt}
      separate regressions of $Y_i$ on $\mb{z}_i$ in the two treatment groups.
      The estimator $\hatw{\ov{a}}_{\mathrm{reg}} - \hatw{\ov
      {b}}_{\mathrm{reg}}$
      is then just $\hatw{\operatorname{ATE}}_{\mathrm{interact}}$.
      If, instead, we use a pooled regression of
      $Y_i$ on $T_i$ and $\mb{z}_i$ to derive a single vector
      $\mb{q}_a = \mb{q}_b$,
      then we get $\hatw{\operatorname{ATE}}_{\mathrm{adj}}$.
    inherits: []
    depends_on: ["Section 2.2"]
    readings: []
  - label: "Section 4.1 (fixed slope)"
    kind: "result"
    source: "own"
    # aoas583.tex 462-513
    statement: |2
      First imagine using a ``fixed-slope'' regression estimator,
      where $q$ in equation~(\ref{reg}) is fixed at
      some value $q_0$ before sampling:
      \[
      \hatw{\ov{y}}_f = \ov{y}_S + q_0 (\ov{z}
      - \ov{z}_S).
      \]
      If $q_0 = 0$, $\hatw{\ov{y}}_f$ is just $\ov{y}_S$.
      More generally, $\hatw{\ov{y}}_f$ is the sample mean of
      $
      y_i - q_0 (z_i - \ov{z})
      $,
      so its variance follows the usual formula
      with a finite-population correction:
      \[
      \var ( \hatw{\ov{y}}_f ) = \frac{N-n}{N-1} \frac{1}{n}
      \frac{1}{N} \sum_{i=1}^N
      \bigl[(y_i - \ov{y}) - q_0(z_i - \ov{z})
      \bigr]^2,
      \]
      where $N$ is the population size and $n$ is the sample size.

      Thus, choosing $q_0$ to minimize the variance of $\hatw{\ov{y}}_f$
      is equivalent to running an OLS regression of
      $y_i$ on $z_i$ in the
      population. The solution is the ``population least squares'' slope,
      \[
      q_{\mathrm{PLS}} = \frac{
      \sum_{i=1}^N (z_i - \ov{z})(y_i - \ov{y})
      }{
      \sum_{i=1}^N (z_i - \ov{z})^2
      },
      \]
      and the minimum-variance fixed-slope regression estimator is
      \[
      \hatw{\ov{y}}_{\mathrm{PLS}} = \ov{y}_S + q_{\mathrm{PLS}} (\ov {z}
      - \ov{z}_S).
      \]
      Since the sample mean $\ov{y}_S$ is a fixed-slope regression
      estimator, it follows
      that $\hatw{\ov{y}}_{\mathrm{PLS}}$
      has lower variance than the sample mean, unless
      $q_{\mathrm{PLS}} = 0$ (in which case $\hatw{\ov{y}}_{\mathrm{PLS}}
      = \ov{y}_S$).
    inherits: []
    depends_on: []
    readings:
      - choice: "'has lower variance than the sample mean'"
        reading: "strictly lower, for 0 < n < N and z not constant"
        evidence: "with n = N both variances are 0; the slope q_PLS needs a nonzero denominator"
  - label: "Section 4.1 (OLS slope)"
    kind: "result"
    source: "own"
    # aoas583.tex 515-547
    statement: |2
      The actual OLS regression estimator
      is almost as precise as $\hatw{\ov{y}}_{\mathrm{PLS}}$ in
      sufficiently large
      samples.
      The difference between the two estimators is
      \[
      \hatw{\ov{y}}_{\mathrm{OLS}} - \hatw{\ov{y}}_{\mathrm{PLS}} = (
      \hatw{q}_{\mathrm{OLS}} - q_{\mathrm{PLS}}) (\ov{z} - \ov{z}_S),
      \]
      where $\hatw{q}_{\mathrm{OLS}}$ is the estimated slope from a
      regression of
      $y_i$ on $z_i$ in the sample.
      The estimation errors\vadjust{\goodbreak}
      $\hatw{q}_{\mathrm{OLS}} - q_{\mathrm{PLS}}$, $\ov{z}_S - \ov{z}$, and
      $\hatw{\ov{y}}_{\mathrm{PLS}} - \ov{y}$ are of order $1/\sqrt{n}$ in
      probability.
      Thus, the difference $\hatw{\ov{y}}_{\mathrm{OLS}} - \hatw{\ov
      {y}}_{\mathrm{PLS}}$
      is of order $1/n$, which is negligible
      compared to the estimation error in $\hatw{\ov{y}}_{\mathrm{PLS}}$
      when $n$ is large enough.

      In sum, in large enough samples,
      \[
      \var (\hatw{\ov{y}}_{\mathrm{OLS}} ) \approx \var (\hatw{\ov{y}}_{\mathrm{PLS}}
      ) \leq \var (\ov{y}_S )
      \]
      and the inequality is strict unless $y_i$ and $z_i$ are
      uncorrelated in the \mbox{population}.
    inherits: []
    depends_on: ["Section 4.1 (fixed slope)"]
    readings:
      - choice: "the regularity conditions, which the subsection omits"
        reading: "Conditions 1-3 with the sample as group A, so that n/N has a limit strictly between 0 and 1"
        evidence: "Section 4.2.1 says the asymptotic results assume Conditions 1-3; the text does not say that n/N is bounded away from 0, so this is an extra hypothesis"
      - choice: "the approximation sign and 'in large enough samples'"
        reading: "an informal limit statement"
        evidence: "the subsection says regularity conditions and other technical details are omitted"
  - label: "Section 4.2 (consistency)"
    kind: "result"
    source: "own"
    # aoas583.tex 566-570
    statement: |2
      \item[(1)]$\hatw{\operatorname{ATE}}_{\mathrm{interact}}$ is consistent and
      asymptotically
      normal (as are $\hatw{\operatorname{ATE}}_{\mathrm{unadj}}$ and $\hatw
      {\operatorname{ATE}}_{\mathrm{adj}}$, from
      Freedman's results).
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Section 2.2", "Theorem 1"]
    readings:
      - choice: "consistent for a quantity ATE_n that changes with n"
        reading: "the estimator minus ATE_n tends to 0 in probability"
        evidence: "Section 4.2.1 says the ATE carries a dropped subscript n"
  - label: "Condition 1"
    kind: "assumption"
    source: "own"
    # aoas583.tex 627-640
    statement: |2
      There is a bound
      $L < \infty$ such that for all $n = 1, 2, \ldots$ and
      $k = 1, \ldots, K$,
      \[
      \frac{1}{n} \sum_{i=1}^n
      a_i^4 < L,\qquad \frac{1}{n} \sum
      _{i=1}^n b_i^4 < L,\qquad
      \frac{1}{n} \sum_{i=1}^n
      z_{ik}^4 < L.
      \]
      \end{cond}

    inherits: []
    depends_on: ["Section 2.1"]
    readings: []
  - label: "Condition 2"
    kind: "assumption"
    source: "own"
    # aoas583.tex 644-653
    statement: |2
      Let $\mb{Z}$ be the $n \times(K + 1)$ matrix whose $i$th row is
      $(1, \mb{z}_i)$.
      Then $n^{-1} \mb{Z}'\mb{Z}$ converges to a finite, invertible
      matrix.
      Also,
      the population means of $a_i$, $b_i$, $a_i^2$, $b_i^2$,
      $a_ib_i$, $a_i \mb{z}_i$, and $b_i \mb{z}_i$
      converge to finite limits. For example,
      $\lim_{n \goto\infty} n^{-1} \sum_{i=1}^n a_i \mb{z}_i$
      exists and is a finite vector.
    inherits: []
    depends_on: ["Section 2.1"]
    readings: []
  - label: "Condition 3"
    kind: "assumption"
    source: "own"
    # aoas583.tex 659-659
    statement: |2
      The proportion $n_A/n$ converges to a limit $p_A$, with $0 <  p_A < 1$.
    inherits: []
    depends_on: ["Section 2.1"]
    readings: []
  - label: "Section 4.2.2 (prediction errors)"
    kind: "definition"
    source: "own"
    # aoas583.tex 664-701
    statement: |2
      Let $\mb{Q}_a$ denote the limit of the vector of slope coefficients
      in the population least squares regression of $a_i$ on
      $\mb{z}_i$, that is,
      \[
      \mb{Q}_a = \lim_{n \goto\infty} \Biggl[ \Biggl(\sum
      _{i=1}^n (\mb{z}_i - \ov{
      \mb{z}})' (\mb{z}_i - \ov{\mb {z}})
      \Biggr)^{-1} \sum_{i=1}^n (
      \mb{z}_i - \ov{\mb{z}})' (a_i - \ov{a})
      \Biggr].
      \]
      Define $\mb{Q}_b$ analogously.

      Now define the prediction errors
      \[
      a^{*}_i = (a_i - \ov{a}) - (
      \mb{z}_i - \ov{\mb{z}}) \mb{Q}_a ,\qquad b^{*}_i
      = (b_i - \ov{b}) - (\mb{z}_i - \ov{\mb{z}})
      \mb{Q}_b
      \]
      for $i = 1, \ldots, n$.

      For any variables $x_i$ and $y_i$, let $\sigma^2_x$ and $\sigma_{x,y}$
      denote the population variance of $x_i$ and the population covariance
      of $x_i$ and $y_i$. For example,
      \[
      \sigma_{a^{*}, b^{*}} = \frac{1}{n} \sum_{i=1}^n
      \bigl( a^{*}_i - \ov{a^{*}} \bigr) \bigl(
      b^{*}_i - \ov{b^{*}} \bigr) = \frac{1}{n}
      \sum_{i=1}^n a^{*}_i
      b^{*}_i.
      \]

    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Section 2.1"]
    readings: []
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    # aoas583.tex 707-717
    statement: |2
      Assume Conditions~\ref{co1}--\ref{co3}. Then
      $\sqrt{n} (\hatw{\operatorname{ATE}}_{\mathrm{interact}} - \operatorname{ATE})$
      converges in distribution to a Gaussian random variable with mean 0
      and variance
      \[
      \frac{1-p_A}{p_A} \lim_{n \goto\infty} \sigma^2_{a^{*}} +
      \frac{p_A}{1-p_A} \lim_{n \goto\infty} \sigma^2_{b^{*}} + 2
      \lim_{n \goto\infty} \sigma_{a^{*}, b^{*}}.\vadjust{\goodbreak}
      \]
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Section 2.2", "Section 4.2.2 (prediction errors)", "Lemma 3", "Lemma 5"]
    readings: []
  - label: "Corollary 1.1"
    kind: "result"
    source: "own"
    # aoas583.tex 723-739
    statement: |2
      Assume Conditions~\ref{co1}--\ref{co3}.
      Then $\hatw{\operatorname{ATE}}_{\mathrm{unadj}}$ has at least as much
      asymptotic variance as
      $\hatw{\operatorname{ATE}}_{\mathrm{interact}}$.
      The difference is
      \[
      \frac{1}{np_A(1-p_A)} \lim_{n \goto\infty} \sigma^2_E,
      \]
      where $E_i = (\mb{z}_i - \ov{\mb{z}}) \mb{Q}_E$ and
      $
      \mb{Q}_E = (1 - p_A) \mb{Q}_a + p_A \mb{Q}_b
      $.
      Therefore, adjustment with $\hatw{\operatorname{ATE}}_{\mathrm{interact}}$
      helps asymptotic precision if
      $\mb{Q}_E \neq\mb{0}$ and is neutral if \mbox{$\mb{Q}_E = \mb{0}$}.
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Theorem 1"]
    readings:
      - choice: "'asymptotic variance'"
        reading: "the variance of the limiting Gaussian law of sqrt(n)(estimator - ATE), divided by n"
        evidence: "the supplement's avar is read off Freedman's central limit theorem; the variance of the estimator itself need not converge under Conditions 1-3 (finding 4)"
  - label: "Corollary 1.1, remark (i)"
    kind: "result"
    source: "own"
    # aoas583.tex 745-753
    statement: |2
      (i)
      $\mb{Q}_E$ can be thought of as a weighted average of $\mb{Q}_a$ and
      $\mb{Q}_b$,
      or as the limit of the vector of slope coefficients in the population
      least squares regression of
      $
      (1 - p_A) a_i + p_A b_i
      $
      on $\mb{z}_i$.\vspace*{-6pt}
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Corollary 1.1"]
    readings: []
  - label: "Corollary 1.1, remark (ii)"
    kind: "result"
    source: "own"
    # aoas583.tex 755-778
    statement: |2
      \item[(ii)]
      The weights may seem counterintuitive at first, but the sampling
      analogy and equations (\ref{rega}) and (\ref{regb}) can help. Other things
      being equal, adjustment has a larger effect on the estimated mean
      from the smaller treatment group, because its mean covariate values
      are further away from the population mean.
      The adjustment added to $\ov{a}_A$ is
      \[
      (\ov{\mb{z}} - \ov{\mb{z}}_A) \hatw{\mb{Q}}_a =
      \frac{n - n_A}{n}(\ov{\mb{z}}_B - \ov{\mb{z}}_A) \hatw{
      \mb{Q}}_a,
      \]
      while the adjustment added to $\ov{b}_B$ is
      \[
      (\ov{\mb{z}} - \ov{\mb{z}}_B) \hatw{\mb{Q}}_b = -
      \frac{n_A}{n}(\ov{\mb{z}}_B - \ov{\mb{z}}_A) \hatw{
      \mb{Q}}_b,
      \]
      where $\hatw{\mb{Q}}_a$ and $\hatw{\mb{Q}}_b$ are OLS estimates that
      converge to $\mb{Q}_a$ and $\mb{Q}_b$.
    inherits: []
    depends_on: ["Corollary 1.1", "Lemma 3"]
    readings: []
  - label: "Corollary 1.1, remark (iii)"
    kind: "result"
    source: "own"
    # aoas583.tex 780-789
    statement: |2
      \item[(iii)]
      If the covariates' associations with $a_i$ and $b_i$ go in opposite
      directions, it is possible for adjustment with $\hatw{\operatorname{ATE}}_{\mathrm{interact}}$
      to have no effect on asymptotic precision. Specifically,
      if
      $
      (1 - p_A) \mb{Q}_a = -p_A \mb{Q}_b
      $,
      the adjustments to $\ov{a}_A$ and $\ov{b}_B$ tend to cancel each
      other out.
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Corollary 1.1"]
    readings:
      - choice: "'asymptotic variance'"
        reading: "the variance of the limiting Gaussian law of sqrt(n)(estimator - ATE), divided by n"
        evidence: "the supplement's avar is read off Freedman's central limit theorem; the variance of the estimator itself need not converge under Conditions 1-3 (finding 4)"
  - label: "Corollary 1.1, remark (iv)"
    kind: "result"
    source: "own"
    # aoas583.tex 791-800
    statement: |2
      \item[(iv)]
      In designs with more than two treatment groups, estimators analogous
      to $\hatw{\operatorname{ATE}}_{\mathrm{interact}}$ can be derived from a separate
      regression in each treatment group, or, equivalently, a single
      regression with the appropriate treatment dummies, covariates, and
      interactions. The resulting estimator of (e.g.) $\ov{a} -
      \ov{b}$ is at least as efficient as $\ov{Y}_A - \ov{Y}_B$, and more
      efficient unless the covariates are uncorrelated with both $a_i$ and
      $b_i$. The supplementary material [\citet{Lin}] gives a proof.
      \end{longlist}
    inherits: []
    depends_on: ["Corollary 1.1"]
    readings:
      - choice: "the regularity conditions for more than two groups"
        reading: "the analogues of Conditions 1-3 with group shares p_A, p_B > 0 and p_A + p_B < 1"
        evidence: "the supplement, Section 5"
  - label: "Corollary 1.2"
    kind: "result"
    source: "own"
    # aoas583.tex 806-819
    statement: |2
      Assume Conditions~\ref{co1}--\ref{co3}.
      Then $\hatw{\operatorname{ATE}}_{\mathrm{adj}}$ has at least as much
      asymptotic variance as
      $\hatw{\operatorname{ATE}}_{\mathrm{interact}}$.
      The difference is
      \[
      \frac{(2 p_A - 1)^2}{np_A(1-p_A)} \lim_{n \goto\infty} \sigma^2_D,
      \]
      where $D_i = (\mb{z}_i - \ov{\mb{z}}) (\mb{Q}_a - \mb{Q}_b)$.
      Therefore, the two estimators have equal asymptotic precision if
      $p_A = 1/2$ or $\mb{Q}_a = \mb{Q}_b$. Otherwise,
      $\hatw{\operatorname{ATE}}_{\mathrm{interact}}$ is asymptotically more efficient.
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Theorem 1", "Lemma 6"]
    readings:
      - choice: "'asymptotic variance'"
        reading: "the variance of the limiting Gaussian law of sqrt(n)(estimator - ATE), divided by n"
        evidence: "the supplement's avar is read off Freedman's central limit theorem; the variance of the estimator itself need not converge under Conditions 1-3 (finding 4)"
  - label: "Corollary 1.2, remark (i)"
    kind: "result"
    source: "own"
    # aoas583.tex 825-828
    statement: |2
      (i)
      $\mb{Q}_a - \mb{Q}_b$ is the limit of the vector of slope coefficients
      in the population least squares regression of the treatment effect
      $a_i - b_i$ on $\mb{z}_i$.\vspace*{-6pt}
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Corollary 1.2"]
    readings: []
  - label: "Corollary 1.2, remark (ii)"
    kind: "result"
    source: "own"
    # aoas583.tex 830-872
    statement: |2
      \item[(ii)]
      For intuition about the behavior of $\hatw{\operatorname{ATE}}_{\mathrm{adj}}$,
      suppose there is a single covariate, $z_i$, and the population least
      squares slopes are $Q_a = 10$ and $Q_b = 2$.
      Let~$\hatw{Q}$ denote the estimated coefficient on $z_i$ from
      a pooled OLS regression of $Y_i$ on $T_i$ and $z_i$.
      In sufficiently large samples, $\hatw{Q}$ tends to fall close to
      $p_A Q_a + (1-p_A) Q_b$. Consider two cases:
      \begin{itemize}
      \item If the two treatment groups have equal size, then
      $\ov{z} - \ov{z}_B = - (\ov{z} - \ov{z}_A)$, so
      when $\ov{z} - \ov{z}_A = 1$,
      the ideal linear adjustment
      would add 10 to $\ov{a}_A$ and subtract 2 from $\ov{b}_B$.
      Instead, $\hatw{\operatorname{ATE}}_{\mathrm{adj}}$ uses the pooled slope estimate
      $\hatw{Q} \approx6$, so it
      tends to underadjust $\ov{a}_A$ (adding
      about 6) and
      overadjust $\ov{b}_B$ (subtracting about 6).
      Two wrongs make a right:
      the adjustment adds about 12 to
      $\ov{a}_A - \ov{b}_B$, just as
      $\hatw{\operatorname{ATE}}_{\mathrm{interact}}$ would have done.

      \item If group $A$ is 9 times larger than group $B$,
      then $\ov{z} - \ov{z}_B = - 9(\ov{z} - \ov{z}_A)$, so
      when $\ov{z} - \ov{z}_A = 1$,
      the ideal linear adjustment
      adds 10 to $\ov{a}_A$ and subtracts
      $9 \cdot2 = 18$ from $\ov{b}_B$, thus adding 28 to the
      estimate of $\operatorname{ATE}$.
      In contrast, the pooled adjustment adds $\hatw{Q} \approx9.2$
      to $\ov{a}_A$ and subtracts
      $9 \hatw{Q} \approx82.8$ from $\ov{b}_B$, thus adding
      about 92 to the estimate of $\operatorname{ATE}$. The problem is that the pooled
      regression has more observations of $a_i$ than of $b_i$, but the
      adjustment has a larger effect on the estimate of $\ov{b}$
      than on that of $\ov{a}$, since
      group $B$'s mean covariate value is further away from the population
      mean.
      \end{itemize}
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Lemma 4"]
    readings: []
  - label: "Corollary 1.2, remark (iii)"
    kind: "result"
    source: "own"
    # aoas583.tex 874-887
    statement: |2
      \item[(iii)]
      The example above suggests an alternative regression adjustment:
      when group $A$ has nine-tenths of the subjects, give group $B$
      nine-tenths of the weight.
      More generally, let $\tilde{p}_A = n_A/n$.
      Run a weighted least squares regression of $Y_i$ on~$T_i$ and
      $\mb{z}_i$, with weights of $(1 - \tilde{p}_A)/\tilde{p}_A$ on each
      observation from group $A$ and $\tilde{p}_A/(1-\tilde{p}_A)$ on each
      observation from group $B$.
      This ``tyranny of the minority'' estimator is asymptotically
      equivalent to $\hatw{\operatorname{ATE}}_{\mathrm{interact}}$ (the
      supplementary material [\citet{Lin}] outlines a proof).
      It is equal to
      $\hatw{\operatorname{ATE}}_{\mathrm{adj}}$ when $\tilde{p}_A = 1/2$.
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Theorem 1"]
    readings:
      - choice: "'asymptotically equivalent'"
        reading: "sqrt(n) times the difference of the two estimators tends to 0 in probability"
        evidence: "the last line of the supplement's Section 7"
  - label: "Corollary 1.2, remark (iv)"
    kind: "result"
    source: "cited: Rubin and van der Laan (2011)"
    # aoas583.tex 889-895
    statement: |2
      \item[(iv)]
      The tyranny estimator can also be seen as a one-step variant of
      Rubin and van der Laan's (\citeyear{Rubin11}) two-step ``targeted ANCOVA.''
      Their estimator is equivalent to the difference in means of the
      residuals from a
      weighted least squares regression of $Y_i$ on $\mb{z}_i$, with the
      same weights as in remark (iii).
    inherits: []
    depends_on: ["Corollary 1.2, remark (iii)"]
    readings: []
  - label: "Corollary 1.2, remark (v)"
    kind: "result"
    source: "own"
    # aoas583.tex 897-913
    statement: |2
      \item[(v)]
      When is the usual adjustment worse than no adjustment?
      Equation (23) in \citet{Freed08a} implies that
      with a single covariate $z_i$,
      for
      $\hatw{\operatorname{ATE}}_{\mathrm{adj}}$ to have higher asymptotic
      variance than
      $\hatw{\operatorname{ATE}}_{\mathrm{unadj}}$, a necessary (but not
      sufficient) condition is
      that
      either the design must be so imbalanced that
      more than three-quarters of the subjects are assigned to one group,
      or $z_i$ must have a
      larger covariance with the treatment effect $a_i - b_i$
      than with the expected outcome $p_A a_i + (1-p_A)b_i$.
      With multiple covariates, a similar condition can be derived from
      equation (14) in \citet{Schochet}.
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Corollary 1.2"]
    readings:
      - choice: "'asymptotic variance'"
        reading: "the variance of the limiting Gaussian law of sqrt(n)(estimator - ATE), divided by n"
        evidence: "the supplement's avar is read off Freedman's central limit theorem; the variance of the estimator itself need not converge under Conditions 1-3 (finding 4)"
      - choice: "'larger covariance'"
        reading: "larger in absolute value, in the limit"
        evidence: "with signed covariances the claim is false: p_A = 0.4, Q = 1, Q_a - Q_b = -10"
  - label: "Corollary 1.2, remark (vi)"
    kind: "result"
    source: "cited: Freedman (2008b)"
    # aoas583.tex 915-923
    statement: |2
      \item[(vi)]
      With more than two treatment groups,
      the usual adjustment can be
      worse than no adjustment even when the design is balanced
      [\citet{Freed08b}].
      All the groups are pooled in a single
      regression without treatment $\times$ covariate interactions,
      so group $B$'s data can affect the contrast between $A$ and
      $C$.
    inherits: []
    depends_on: ["Section 2.2"]
    readings: []
  - label: "Section 4.2.3"
    kind: "result"
    source: "own"
    # aoas583.tex 929-958
    statement: |2
      This simulation illustrates some of the key ideas.
      \begin{longlist}[(1)]
      \item[(1)] For $n = 1000$ subjects, a covariate $z_i$ was drawn
      from the uniform distribution on $[-4, 4]$.
      The potential outcomes were then generated as
      \begin{eqnarray*}
      a_{i} &=& \frac{\exp(z_i) + \exp(z_i/2)}{4} + \nu_i,
      \\
      b_{i} &=& \frac{-\exp(z_i) + \exp(z_i/2)}{4} + \varepsilon_i,
      \end{eqnarray*}
      with $\nu_i$ and $\varepsilon_i$ drawn independently from the
      standard normal distribution.

      \item[(2)] A completely randomized experiment was simulated 40,000 times,
      assigning $n_A = 750$ subjects to treatment $A$
      and the remainder to treatment~$B$.

      \item[(3)] Step 2 was repeated for four other values of $n_A$ (600, 500,
      400, and~250).
      \end{longlist}

      These are adverse conditions for regression adjustment:
      $z_i$ covaries much more with the treatment effect $a_i -
      b_i$ than with the potential outcomes, and
      the population least squares slopes $Q_a = 1.06$ and $Q_b = -0.73$ are
      of opposite signs.
    inherits: []
    depends_on: ["Section 2.2"]
    readings:
      - choice: "what is claimed"
        reading: "the output of one simulated population"
        evidence: "the numbers are Monte Carlo summaries"
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    # aoas583.tex 1106-1146
    statement: |2
      Assume Conditions~\ref{co1}--\ref{co3}.
      Let $\hatw{v}_{\mathrm{adj}}$ and $\hatw{v}_{\mathrm{interact}}$
      denote the sandwich
      variance estimators for
      $\hatw{\operatorname{ATE}}_{\mathrm{adj}}$ and $\hatw{\operatorname{ATE}}_{\mathrm{interact}}$.
      Then $n \hatw{v}_{\mathrm{adj}}$ converges in probability to
      \[
      \frac{1}{p_A} \lim_{n \goto\infty} \sigma^2_{a^{**}} +
      \frac{1}{1 - p_A} \lim_{n \goto\infty} \sigma^2_{b^{**}},
      \]
      which is greater than or equal to the true asymptotic variance of
      $\sqrt{n} (\hatw{\operatorname{ATE}}_{\mathrm{adj}} - \operatorname{ATE})$.
      The difference is
      \[
      \lim_{n \goto\infty} \sigma^2_{(a - b)} = \lim_{n \goto\infty}
      \frac{1}{n} \sum_{i=1}^n
      \bigl[(a_i - b_i) - \operatorname{ATE}
      \bigr]^2.
      \]
      Similarly, $n \hatw{v}_{\mathrm{interact}}$ converges in probability to
      \[
      \frac{1}{p_A} \lim_{n \goto\infty} \sigma^2_{a^{*}} +
      \frac{1}{1 - p_A} \lim_{n \goto\infty} \sigma^2_{b^{*}},
      \]
      which is greater than or equal to the true asymptotic variance of\break
      $\sqrt{n} (\hatw{\operatorname{ATE}}_{\mathrm{interact}} - \operatorname{ATE})$. The difference is
      \[
      \lim_{n \goto\infty} \sigma^2_{(a^{*} - b^{*})} = \lim_{n \goto\infty}
      \frac{1}{n} \sum_{i=1}^n
      \bigl[(a_i - b_i) - \operatorname{ATE} - (
      \mb{z}_i - \ov{\mb{z}}) (\mb{Q}_a -
      \mb{Q}_b)\bigr]^2.
      \]
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Theorem 1", "Lemma 6", "Lemma 8", "Lemma 9"]
    readings:
      - choice: "the sandwich estimator's normalization"
        reading: "no degrees-of-freedom factor (HC0)"
        evidence: "the display in Section 5"
  - label: "Theorem 2, remark (i)"
    kind: "result"
    source: "own"
    # aoas583.tex 1151-1153
    statement: |2
      \begin{com*}
      (i) Theorem~\ref{th2} generalizes to designs with more than two treatment
      groups.\vspace*{-4pt}
    inherits: []
    depends_on: ["Theorem 2"]
    readings:
      - choice: "the general statement"
        reading: "the limit is the sum over the two compared groups of lim sigma^2 / p, for the regression with group dummies interacted with the covariates"
        evidence: "Section 5 of the supplement sets up the three-group regression"
  - label: "Theorem 2, remark (ii)"
    kind: "result"
    source: "cited: Freedman (2008a)"
    # aoas583.tex 1155-1160
    statement: |2
      \item[(ii)]
      With two treatment groups of equal size, the
      conventional OLS variance estimator
      for $\hatw{\operatorname{ATE}}_{\mathrm{adj}}$
      is also consistent or
      asymptotically conservative [\citet{Freed08a}].
    inherits: []
    depends_on: ["Theorem 2"]
    readings: []
  - label: "Theorem 2, remark (v)"
    kind: "result"
    source: "own"
    # aoas583.tex 1183-1196
    statement: |2
      \item[(v)]
      When $\hatw{\operatorname{ATE}}_{\mathrm{unadj}}$ is computed by
      regressing $Y_i$ on $T_i$,
      the HC2 bias-corrected sandwich estimator
      [\citet{MacWhite}, \citet{Royall},
      Wu (\citeyear{Wu}), page~1274] gives
      exactly
      the variance estimate
      preferred by \citet{Ney23} and \citet{Freed08a}:
      $
      \hatw{\sigma}^2_a /n_A + \hatw{\sigma}^2_b / (n - n_A)
      $,
      where $\hatw{\sigma}^2_a$ and $\hatw{\sigma}^2_b$
      are the sample variances of $Y_i$ in the two groups.\footnote{For
    inherits: []
    depends_on: ["Section 2.2"]
    readings: []
  - label: "Section 6 (order of the bias)"
    kind: "result"
    source: "own"
    # aoas583.tex 1230-1234
    statement: |2
      The bias of OLS adjustment diminishes rapidly with the number of
      randomly assigned units:
      $\hatw{\operatorname{ATE}}_{\mathrm{adj}}$ and $\hatw{\operatorname{ATE}}_{\mathrm{interact}}$ have biases of
      order $1/n$, while their standard errors are of order
      $1/\sqrt{n}$.
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Section 2.2"]
    readings:
      - choice: "the conditions under which the biases have order 1/n"
        reading: "Conditions 1-3"
        evidence: "Section 4.2.1 says the asymptotic results in the paper assume them; Section 6 states no others"
  - label: "Section 6, remark (ii)"
    kind: "result"
    source: "own"
    # aoas583.tex 1254-1266
    statement: |2
      \item[(ii)]
      As noted in Section~\ref{sec2.2}, poststratification is a special case of
      $\hatw{\operatorname{ATE}}_{\mathrm{interact}}$.
      The poststratified estimator is
      a population-weighted average of
      subgroup-specific differences in means.
      Conditional on the numbers of
      subgroup members assigned to each treatment, the poststratified
      estimator is unbiased, but $\hatw{\operatorname{ATE}}_{\mathrm{unadj}}$
      can be biased.
      \citet{Miratrix} give finite-sample and
      asymptotic analyses of poststratification and blocking;
      see also \citet{Holt} in the sampling context.
    inherits: []
    depends_on: ["Section 2.2 (poststratification)"]
    readings:
      - choice: "the event conditioned on"
        reading: "every subgroup has at least one member in each treatment, so that the poststratified estimator is defined"
        evidence: "'conditional on the numbers of subgroup members assigned to each treatment'"
  - label: "Section 6, remark (iii)"
    kind: "result"
    source: "own"
    # aoas583.tex 1268-1285
    statement: |2
      \item[(iii)]
      \citet{Cochran77} analyzes the bias of $\hatw{\ov{y}}_{\mathrm{reg}}$ in
      equation (\ref{reg}). If the adjustment factor $q$ is fixed,
      $\hatw{\ov{y}}_{\mathrm{reg}}$ is unbiased,
      but if $q$ varies with the sample, $\hatw{\ov{y}}_{\mathrm{reg}}$
      has a
      bias of $- \cov(q, \ov{z}_S)$.
      The leading term in the bias of $\hatw{\ov{y}}_{\mathrm{OLS}}$ is
      \[
      - \frac{1}{\sigma_z^2} \biggl(\frac{1}{n} - \frac{1}{N} \biggr)
      \lim_{N \goto\infty} \frac{1}{N} \sum_{i=1}^N
      e_i (z_i - \ov{z})^2,
      \]
      where $n$ is the sample size, $N$ is the population size,
      and $e_i$ is the prediction error in the population least squares
      regression of $y_i$ on $z_i$.
    inherits: []
    depends_on: ["Section 3 (regression estimators)"]
    readings: []
  - label: "Section 6, remark (iv)"
    kind: "result"
    source: "own"
    # aoas583.tex 1287-1306
    statement: |2
      \item[(iv)]
      By analogy, the leading term in the bias of
      $\hatw{\operatorname{ATE}}_{\mathrm{interact}}$ (with a single covariate
      $z_i$) is
      \[
      - \frac{1}{\sigma_z^2} \Biggl[ \biggl(\frac{1}{n_A} - \frac{1}{n}
      \biggr) \lim_{n \goto\infty} \frac{1}{n} \sum_{i=1}^n
      a_i^{*} (z_i - \ov{z})^2 -
      \biggl(\frac{1}{n - n_A} - \frac{1}{n} \biggr) \lim_{n \goto\infty}
      \frac{1}{n} \sum_{i=1}^n
      b_i^{*} (z_i - \ov{z})^2 \Biggr].
      \]
      Thus, the bias tends to depend largely on $n$, $n_A/n$, and
      the importance of
      omitted quadratic terms in the regressions of
      $a_i$ and $b_i$ on $z_i$. With multiple covariates, it would also
      depend on the importance of omitted first-order interactions
      between the covariates.
    inherits: []
    depends_on: ["Section 6, remark (iii)"]
    readings:
      - choice: "'leading term'"
        reading: "the expectation of the linearized estimation error, in which the sample variance of z is replaced by its population value"
        evidence: "Cochran (1977) derives it this way; the exact bias can diverge under Conditions 1-3 (finding 1)"
  - label: "Section 6, remark (v)"
    kind: "result"
    source: "own"
    # aoas583.tex 1308-1321
    statement: |2
      \item[(v)]
      Remark (iii) also implies that if the adjustment factors
      $\mb{q}_a$ and $\mb{q}_b$ in
      equations (\ref{rega}) and (\ref{regb}) do not vary with
      random assignment,
      the resulting estimator of $\operatorname{ATE}$
      is unbiased.
      Middleton and Aronow's (\citeyear{Middleton}) insightful paper uses out-of-sample
      data to determine $\mb{q}_a = \mb{q}_b$.
      In-sample data can be used when
      multiple pretests
      (pre-randomization outcome measures) are available:
      if the only covariate~$z_i$ is the most recent pretest,
      a common adjustment factor $q_a = q_b$ can be determined by
    inherits: []
    depends_on: ["Section 6, remark (iii)"]
    readings: []
  - label: "Section 7.3 (leading term)"
    kind: "result"
    source: "own"
    # aoas583.tex 1595-1610
    statement: |2
      With a single covariate $z_i$, the leading term in the bias of
      $\hatw{\operatorname{ATE}}_{\mathrm{adj}}$ is\footnote{An equivalent
      expression appears in the
      version of \citet{Freed08a} on his web page. It can be derived from
      \citet{Freed08b} after correcting a minor error in equations (17) and (18):
      the potential outcomes should be centered.
      }
      \[
      - \frac{1}{n} \frac{1}{\sigma_z^2} \lim_{n \goto\infty} \frac{1}{n}
      \sum_{i=1}^n \bigl[(a_i -
      b_i) - \operatorname{ATE}\bigr] (z_i -
      \ov{z})^2.
      \]
      Thus, with a constant treatment effect, the leading term is zero (and
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Section 2.2"]
    readings:
      - choice: "'the leading term in the bias'"
        reading: "the expectation of the linearized error, as in Section 6, remarks (iii) and (iv)"
        evidence: "the paper derives it from Freedman's expansion"
  - label: "Section 7.3 (constant effect)"
    kind: "result"
    source: "own"
    # aoas583.tex 1610-1611
    statement: |2
      Thus, with a constant treatment effect, the leading term is zero (and
      the bias is of order $n^{-3/2}$ or smaller).
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Section 7.3 (leading term)"]
    readings:
      - choice: "the conditions under which the bias has this order"
        reading: "Conditions 1-3"
        evidence: "as for the order of the bias in Section 6"
  - label: "Section 7.3 (balanced design)"
    kind: "result"
    source: "cited: Freedman (2008b)"
    # aoas583.tex 1612-1613
    statement: |2
      \citet{Freed08b} shows that with a balanced design and a constant
      treatment effect, the bias is exactly zero.
    inherits: []
    depends_on: ["Section 2.2"]
    readings: []
  - label: "Condition 4"
    kind: "assumption"
    source: "own"
    # agnostic-proofs.pdf, page 1
    statement: |2
      The population means of the potential outcomes and the covariates are zero: $\overline{a} = \overline{b} = 0$ and $\overline{\mathbf{z}} = \mathbf{0}$.
    inherits: []
    depends_on: ["Section 2.1"]
    readings: []
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    # agnostic-proofs.pdf, page 2
    statement: |2
      Assume Conditions 1--3. The means over group A or group B of $a_i$, $b_i$, $\mathbf{z}_i$, $a_i^2$, $b_i^2$, $\mathbf{z}_i'\mathbf{z}_i$, $a_i b_i$, $a_i \mathbf{z}_i$, and $b_i \mathbf{z}_i$ converge in probability to the limits of the population means. For example:
      $\overline{a}_A \to_p \langle a \rangle$, $\overline{a^2}_A \equiv \frac{1}{n_A}\sum_{i \in A} a_i^2 \to_p \langle a^2 \rangle$, $\overline{ab}_A \to_p \langle ab \rangle$, $\overline{a\mathbf{z}}_A \to_p \langle a\mathbf{z} \rangle$, $\overline{\mathbf{z}'\mathbf{z}}_A \to_p \langle \mathbf{z}'\mathbf{z} \rangle$.
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: []
    readings: []
  - label: "Lemma 2"
    kind: "result"
    source: "own"
    # agnostic-proofs.pdf, page 3
    statement: |2
      The pooled-slopes estimator of mean potential outcomes is
      $\hat{\beta}_{adj} = [\overline{Y}_A - (\overline{\mathbf{z}}_A - \overline{\mathbf{z}})\hat{\mathbf{Q}}, \overline{Y}_B - (\overline{\mathbf{z}}_B - \overline{\mathbf{z}})\hat{\mathbf{Q}}]'$.
    inherits: []
    depends_on: ["Section 2.2"]
    readings: []
  - label: "Lemma 3"
    kind: "result"
    source: "own"
    # agnostic-proofs.pdf, page 3
    statement: |2
      The separate-slopes estimator of mean potential outcomes is
      $\hat{\beta}_{interact} = [\overline{Y}_A - (\overline{\mathbf{z}}_A - \overline{\mathbf{z}})\hat{\mathbf{Q}}_a, \overline{Y}_B - (\overline{\mathbf{z}}_B - \overline{\mathbf{z}})\hat{\mathbf{Q}}_b]'$.
    inherits: []
    depends_on: ["Section 2.2"]
    readings: []
  - label: "Lemma 4"
    kind: "result"
    source: "own"
    # agnostic-proofs.pdf, page 4
    statement: |2
      Assume Conditions 1--3. Then $\hat{\mathbf{Q}} \to_p \mathbf{Q}$.
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Lemma 1"]
    readings: []
  - label: "Lemma 5"
    kind: "result"
    source: "own"
    # agnostic-proofs.pdf, page 5
    statement: |2
      Assume Conditions 1--3. Then $\hat{\mathbf{Q}}_a \to_p \mathbf{Q}_a$ and $\hat{\mathbf{Q}}_b \to_p \mathbf{Q}_b$.
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Lemma 1"]
    readings: []
  - label: "Lemma 6"
    kind: "result"
    source: "own"
    # agnostic-proofs.pdf, page 6
    statement: |2
      Assume Conditions 1--3. Then $\sqrt{n}(\hat{\beta}_{adj} - \beta) \to_d N(0, \mathbf{V})$ where
      $\mathbf{V} = \begin{bmatrix} \frac{1-p_A}{p_A} \lim_{n\to\infty} \sigma^2_{a^{**}} & -\lim_{n\to\infty} \sigma_{a^{**},b^{**}} \\ -\lim_{n\to\infty} \sigma_{a^{**},b^{**}} & \frac{p_A}{1-p_A} \lim_{n\to\infty} \sigma^2_{b^{**}} \end{bmatrix}$.
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Lemma 2", "Lemma 4"]
    readings: []
  - label: "Lemma 7"
    kind: "result"
    source: "own"
    # agnostic-proofs.pdf, page 6
    statement: |2
      Assume Conditions 1--3. Let $\theta$ be any $K \times 1$ vector that is constant as $n \to \infty$. Then
      $\frac{1}{n_A}\sum_{i \in A}(a_i + \mathbf{z}_i\theta)^2 \to_p \lim_{n\to\infty}\frac{1}{n}\sum_{i=1}^n (a_i + \mathbf{z}_i\theta)^2$,
      $\frac{1}{n - n_A}\sum_{i \in B}(b_i + \mathbf{z}_i\theta)^2 \to_p \lim_{n\to\infty}\frac{1}{n}\sum_{i=1}^n (b_i + \mathbf{z}_i\theta)^2$.
    inherits: ["Condition 1", "Condition 2", "Condition 3"]
    depends_on: ["Lemma 1"]
    readings: []
  - label: "Lemma 8"
    kind: "result"
    source: "own"
    # agnostic-proofs.pdf, page 7
    statement: |2
      Let $\mathbf{W} = (\tilde{\mathbf{X}}'\tilde{\mathbf{X}})^{-1}\left(\sum_{i=1}^n \hat{e}_i^2 \tilde{\mathbf{x}}_i'\tilde{\mathbf{x}}_i\right)(\tilde{\mathbf{X}}'\tilde{\mathbf{X}})^{-1}$
      where $\tilde{\mathbf{X}}$ is the $n \times (K+2)$ matrix with row $i$ equal to $\tilde{\mathbf{x}}_i = (T_i, 1 - T_i, \mathbf{z}_i - \overline{\mathbf{z}})$ and $\hat{e}_i$ is the residual from the no-intercept OLS regression of $Y_i$ on $\tilde{\mathbf{x}}_i$. Then $\hat{v}_{adj} = W_{11} + W_{22} - 2W_{12}$, where $W_{ij}$ is the $(i, j)$ element of $\mathbf{W}$.
    inherits: []
    depends_on: ["Section 2.2"]
    readings: []
  - label: "Lemma 9"
    kind: "result"
    source: "own"
    # agnostic-proofs.pdf, page 8
    statement: |2
      Assume Conditions 1--4. Let $\hat{e}_i$ denote the residual from the no-intercept OLS regression of $Y_i$ on $T_i$, $1 - T_i$, and $\mathbf{z}_i$. Then
      $\frac{1}{n_A}\sum_{i \in A}\hat{e}_i^2 \to_p \lim_{n\to\infty}\sigma^2_{a^{**}}$, $\frac{1}{n - n_A}\sum_{i \in B}\hat{e}_i^2 \to_p \lim_{n\to\infty}\sigma^2_{b^{**}}$,
      and $n^{-1}\sum_{i \in A}\hat{e}_i^2\mathbf{z}_i$, $n^{-1}\sum_{i \in B}\hat{e}_i^2\mathbf{z}_i$, and $n^{-1}\sum_{i=1}^n \hat{e}_i^2\mathbf{z}_i'\mathbf{z}_i$ are all $O_p(1)$.
    inherits: ["Condition 1", "Condition 2", "Condition 3", "Condition 4"]
    depends_on: ["Lemma 4", "Lemma 7"]
    readings: []
symbols:
  - name: "sigma^2_x, sigma_{x,y}"
    meaning: "population variance and covariance with divisor n, not n - 1 (Section 4.2.2)"
  - name: "Q"
    meaning: "p_A Q_a + (1 - p_A) Q_b, the limit of the pooled slope (Section 5); not Q_E = (1 - p_A) Q_a + p_A Q_b"
  - name: "n"
    meaning: "the number of subjects, except in Sections 4.1 and 6(iii), where n is the sample size and N the population size"
```

## Findings

### 1. The bias need not be of order 1/n (Section 6; moderate)

Printed: "the bias of OLS adjustment diminishes rapidly with the number of randomly assigned units:
ATE-hat_adj and ATE-hat_interact have biases of order 1/n". The claim is stated without conditions,
in a section that follows results under Conditions 1-3.

Counterexample (`biasS`, K = 1, n even, m = n/2 = n_A): z = 1 for the first half and -1 for the
second, except that the first unit has 1 + e and the last -1 - e, with e = 1/(n C(n, m)); a is 1 for
the first unit and 0 otherwise; b = 0. Conditions 1-3 hold with p_A = 1/2 (`biasS_conditions`), and
the regressors are never collinear for n >= 4. If the first half is treated, the covariate varies
within arms only through e, the fitted slopes are of order 1/e, and both estimates are at most
1 - 1/(2e). For every other assignment both are at most 17. The bad assignment has probability
1/C(n, m), so the bias is at most 17 - n/2 (`tendsto_bias_adj`, `tendsto_bias_interact`).

Severity: moderate. It is a claim about a rate, made in the text and not used in any proof; the
paper's main conclusions, which are about limits in distribution, stand. The bias of the limit law
is zero, and the mean of the linearized error is of order 1/n (finding 5). A condition that bounds
the fitted slopes, or trimming, would restore the claim.

### 2. The bias with a constant treatment effect (Section 7.3; moderate)

Printed: "with a constant treatment effect, the leading term is zero (and the bias is of order
$n^{-3/2}$ or smaller)". The first part is right (`leading_bias_adj_const`), the second is not.

Counterexample (`constS`, K = 1, m = n_A = n/3 rounded down): z = 1 for the first m subjects and 0
for the others, plus e = 1/(n C(n, m)) for the first subject; a = b = 1 for the first subject and 0
otherwise. Conditions 1-3 hold with p_A = 1/3 (`constS_conditions`), and the treatment has no effect
(`constS_effect`). If the first m subjects are treated, the estimate is at most 1 - 1/(2e). For any
other assignment the first subject shares a group with a subject whose covariate is 0, since the
control group is larger than m, and the estimate is at most 9. So the bias is at most 9 - n/2
(`tendsto_bias_adj_const`). Unequal groups matter: the paper cites Freedman (2008b) for a bias of
exactly zero in balanced designs.

Severity: moderate, as for finding 1. It is a rate stated in passing and used in no proof.

### 3. The comparison of covariances is in absolute value (Corollary 1.2, remark (v); remark)

The remark gives a necessary condition for the usual adjustment to raise the asymptotic variance
when K = 1: either the design is so imbalanced that more than 3/4 of the subjects are in one group,
or the covariance of z with a - b is larger than the covariance of z with p_A a + (1 - p_A) b. This
holds for absolute covariances (`Conditions.imbalance_or_covariance`). For p_A = 2/5, a = -5z, and
b = 5z the signed covariances are -10 and 1 times the variance of z, neither group has more than 3/4
of the subjects, and adjustment raises the variance (`signed_covariance_false`). The remark's
following sentence, that the condition is not sufficient, holds (`imbalance_not_sufficient`).

### 4. Variances of estimators and of limit laws (Section 4.1, OLS slope; remark)

The section compares Var of the OLS and PLS regression estimators, and says that regularity
conditions are omitted. The Lean proves what the argument delivers under Conditions 1-3: the
difference between the estimators is O_p(1/n), and sqrt(n) times it tends to zero in probability
(`Conditions.bounded_ols_sub_pls`, `Conditions.tendsto_ols_sub_pls`). By Slutsky's lemma the limit
laws then agree. The step from there to variances needs uniform integrability, which can fail. By
hand, not in Lean: in the example of finding 1, b = 0, so ATE-hat_interact is the OLS regression
estimator of the mean of a from a sample of half the units. It is 0 when unit 1 is not sampled,
which has probability 1/2, and at most 1 - n C(n, m)/2 with probability 1/C(n, m), so its variance
is at least of order n^2 C(n, m).

### 5. The leading terms of the bias (Section 6, remarks (iii) and (iv), and Section 7.3; remark)

With e the residual of the population regression, the expectation of
[mean of (z - z-bar) e over the sample / variance of z] times (z-bar - z-bar_S) is exactly N/(N - 1)
times the paper's -(1/variance of z)(1/n - 1/N) times the mean of e (z - z-bar)^2 (`leading_bias`),
and similarly for the two adjusted estimators (`leading_bias_interact`, `leading_bias_adj`). The factor does not matter to the order of
the term. The bias itself is -cov(q, z-bar_S) (`bias_regMean`), as the paper says.

### 6. Two signs in the proof of Lemma 9 (supplement, pages 8 and 9; nit)

The expansions of the mean squared residuals end in "- 2 S_6" and "- 2 R_6"; both signs should be
plus. The terms tend to zero in probability, so the lemma is unaffected. Found by the reviewer from
the page images.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Section 2.2 (poststratification) | each subgroup has members in both groups | the subgroup means exist | regularity the expressions presuppose |
| Section 3 (regression estimators), Lemma 3 | the regressors are not collinear | the fitted slopes are unique | regularity; for Lemma 3 a second theorem gives the supplement's convention in the collinear case, and Lemmas 2 and 8 hold for every assignment |
| Section 4.1 (fixed slope) | 0 < n <= N; for strictness, n < N, z not constant, and q_PLS not 0 | a mean of a nonempty sample; a slope exists | regularity, and the paper's own exception |
| Section 4.1 (OLS slope) | Conditions 1-3 with the sample as group A: bounded fourth moments of y and z, convergent moments, and n/N with a limit in (0, 1) | the limit theorems used are those for two groups | extra hypothesis: the paper omits its regularity conditions, and the last one excludes n/N tending to 0 |
| Corollary 1.2, remark (ii) | group B is not empty | the ratio of the group sizes exists | regularity |
| Theorem 2, remark (v) | two subjects in each group | the sample variances have divisor n_A - 1 | regularity |
| Section 6, remark (ii) | each subgroup count is positive and below the subgroup's size | the subgroup means exist | regularity |
| Section 6, remarks (iii), (iv) | e is orthogonal to z - z-bar | it is a population least squares residual | implied by the setting |
| Corollary 1.1, remark (iv) | p_A, p_B > 0 and p_A + p_B < 1 | there is a third group | implied by the setting |
| Theorem 1 and the other limits | a value of the estimators on collinear samples | the supplement's convention | stated in the supplement |

The Lean drops two hypotheses of the paper: K < min(n_A, n - n_A) - 1, which holds for large n when
K is fixed and Condition 3 holds, and Condition 4 in Lemma 9, which the paper uses only to center
the covariates.

## What is formalized

All in `ExperimentLib/Papers/Lin2013/`; `Paper.lean` lists the aliases.

- Setting and estimators: `Setup.lean`. Lemmas 2, 3, and 8: `Centered.lean`.
- Conditions, limits, and prediction errors: `Limits.lean`. Lemma 4: `Slopes.lean`. Lemma 5 and the
  OLS slope of Section 4.1: `SampleSlope.lean`. Lemmas 1, 7, and 9: `GroupMeans.lean`. Lemma 6:
  `Joint.lean`.
- Theorem 1 and the limit laws of the other two estimators: `Asymptotics.lean`. Corollaries 1.1
  and 1.2: `Comparison.lean`. Theorem 2: `Sandwich.lean`.
- Remarks: `Remarks.lean`, `Tyranny.lean`, `MultiArm.lean`, `Poststratification.lean`, and
  `FiniteSample.lean`. The counterexamples to the bias claims: `Bias.lean` and
  `ConstantEffect.lean`.
- General results went to `Statistics/Regression/{RandomizedOLS,RandomizedOLSCovariates,
  Reparameterization}.lean` and `Statistics/DesignBased/CompleteRandomizationLimits.lean`.

## What is not formalized, and why

- Theorem 2, remark (i): the sandwich estimator with more than two groups. It is a precise claim
  and counts as not yet formalized. It needs complete randomization to several groups, with a law of
  large numbers within groups; `RandomizedOLSLimits` already allows finitely many groups.
- Corollary 1.1, remark (iv), in part: only the comparison of the two variance formulas is proved.
  The central limit theorem behind the formulas needs the same design (see below).
- Cited without proof: Corollary 1.2, remarks (iv) and (vi), Theorem 2, remark (ii), and the exact
  unbiasedness in balanced designs in Section 7.3.
- Section 4.2.3 is a simulation. The data example of Section 7 has no other mathematical claims.

## Upstream search

Logs `~/data/experiment-lib/logs/upstream-search/2026-12-25-lin-2013.txt`,
`2026-12-25-lin-2013-2.txt`, and the reviewer's `2026-12-25-lin-2013-review.txt`.

- **Regression with treatment-covariate interactions:** present. PaperLib
  `Statistics/LinearModel/RobustVariance.lean` (`interactionDesign`, `armOlsSlope`,
  `multipleOlsEstimate_interactionDesign_inr_inl`), used for Section 3 and Lemma 3. Its regression
  has uncentered covariates, so the Lean changes the regressors.
- **Sandwich variances HC0 and HC2:** present. `hcCovMatrix` in the same file, used throughout. No
  limit theorem for it under randomization: partial, new in `RandomizedOLS.lean`.
- **Finite-population central limit theorem:** present for two groups. PaperLib
  `Probability/CentralLimitTheorem/FinitePopulationCLT.lean`
  (`tendstoInDistribution_diffInMeans_creSubsetMeasure`), used after deriving its condition on the
  largest squared deviation from bounded fourth moments.
- **The same for more than two groups:** partial. The nearest results are the two-group theorem and
  Bolthausen's combinatorial theorem, `bolthausen_combinatorial_clt_general`
  (`Probability/SteinMethod/CombinatorialCLT/BerryEsseen.lean`), for sums over a random permutation.
  The second should imply it, but the reduction is not done. Terms `finite.?population.{0,30}(CLT|
  central limit)`, `combinatorial (CLT|central limit)`, `multi.?arm\w*`.
- **Cramer-Wold device on varying probability spaces:** present for a general limit in TauCeti
  `Probability/CramerWold.lean` (`tendstoInDistribution_iff_tendstoInDistribution_inner_dep`).
  `ForMathlib/Probability/CramerWold.lean` is a short version with a Gaussian limit, proved from
  Mathlib alone.
- **Invertible change of regressors:** partial. PaperLib has the interaction regression's
  equivalence with separate regressions, but no general rule for `X * S`; new in
  `Reparameterization.lean`. Terms `Frisch|FWL`, `least squares`.
- **Regression adjustment under randomization:** partial. Terms `regression.?adjust\w*`,
  `covariate.?adjust\w*`, `agnostic`. PaperLib has only the finite-sample algebra above; this
  repository has adjustments for sampled users (Ting and Hung) and for clusters and two-stage
  designs (Lu, Shi, Fang, Zhang, and Ding).
- **Poststratification:** partial. This repository's `Papers/SuDuan/BiasCorrection.lean` has the
  unbiasedness and variance of a poststratified mean, and the Deng, Xu, Kohavi, and Walker folder has
  stratification for sampled users; neither has the identity with the interacted regression. No
  upstream library has poststratification. Term `post.?stratif\w*`.

## Statement grades

```yaml
- alias: "sec_2_1_observed"
  label: "Section 2.1"
  grade: "matched"
  back_translation: |
    For an assignment T and real vectors a, b over the units, the observed outcome of unit i is a_i
    if T_i is true (group A) and b_i otherwise.
- alias: "sec_2_1_ate"
  label: "Section 2.1"
  grade: "matched"
  back_translation: |
    The average treatment effect is mean(a) minus mean(b), each a sum over all units divided by
    their number (0 for an empty population).
- alias: "sec_2_1_law"
  label: "Section 2.1"
  grade: "matched"
  back_translation: |
    For each n, the law of T on n subjects is uniform over all assignments with exactly nA(n)
    members in group A, where nA(n) is at most n. The potential outcomes and covariates are fixed.
    No bound relating the number of covariates to the group sizes is imposed.
- alias: "sec_2_2_unadj"
  label: "Section 2.2"
  grade: "matched"
  back_translation: |
    ATE_unadj(T, Y) is the mean of Y over group A minus the mean of Y over group B; the mean of an
    empty group is 0.
- alias: "sec_2_2_adj"
  label: "Section 2.2"
  grade: "matched"
  back_translation: |
    ATE_adj(T, Y, z) is the coefficient on the treatment dummy in least squares of Y on (1, T, z) if
    X'X is invertible, and otherwise the difference in means.
- alias: "sec_2_2_interact"
  label: "Section 2.2"
  grade: "matched"
  back_translation: |
    ATE_interact(T, Y, z) is the coefficient on the treatment dummy in least squares of Y on (1, T,
    z, T (z - zbar)), zbar the mean of z over all units, if X'X is invertible, and otherwise the
    difference in means.
- alias: "sec_2_2_poststratification"
  label: "Section 2.2 (poststratification)"
  grade: "regularity"
  back_translation: |
    Let c assign each unit a category in a finite set plus a reference category, and let the
    covariates be the indicators of the non-reference categories. If every category, including the
    reference, has at least one member in each treatment group, then for every Y, ATE_interact
    equals the sum over categories of (category size / number of units) times (mean of Y among its
    group A members minus mean among its group B members).
- alias: "sec_3_interact"
  label: "Section 3 (regression estimators)"
  grade: "regularity"
  back_translation: |
    If the Gram matrix of the interacted regression is invertible, then for every Y, ATE_interact =
    [mean_A Y - (zbar_A - zbar) q_a] - [mean_B Y - (zbar_B - zbar) q_b], where q_a and q_b are the
    slopes on z of the separate regressions of Y on (1, z) within groups A and B (zero if that
    regression is collinear).
- alias: "sec_3_adj"
  label: "Section 3 (regression estimators)"
  grade: "regularity"
  back_translation: |
    If the Gram matrix of (1, T, z) is invertible, then for every Y, ATE_adj = [mean_A Y - (zbar_A -
    zbar) q] - [mean_B Y - (zbar_B - zbar) q], where q is the vector of coefficients on z in the
    pooled regression of Y on (1, T, z).
- alias: "sec_3_unbiased"
  label: "Section 3 (regression estimators)"
  grade: "matched"
  back_translation: |
    For a single covariate z, a fixed number q, and a simple random sample S of size n from N units
    with 0 less than n and n at most N, the expectation of mean_S y + q (zbar - mean_S z) is the
    population mean of y. With q = 0 this is unbiasedness of the sample mean.
- alias: "sec_4_1_mean"
  label: "Section 4.1 (fixed slope)"
  grade: "regularity"
  back_translation: |
    For any assignment with a nonempty sample S, mean_S y + q (zbar - mean_S z) equals the mean over
    S of y_i - q (z_i - zbar).
- alias: "sec_4_1_variance"
  label: "Section 4.1 (fixed slope)"
  grade: "matched"
  back_translation: |
    For a simple random sample of size n from N units (0 less than n, n at most N) and a fixed q, E
    (mean_S y + q (zbar - mean_S z) - ybar)^2 = (N - n)/(N - 1) (1/n) (1/N) sum_i ((y_i - ybar) - q
    (z_i - zbar))^2 (both sides 0 when N = 1).
- alias: "sec_4_1_pls"
  label: "Section 4.1 (fixed slope)"
  grade: "regularity"
  back_translation: |
    If z is not constant and 0 less than n, n at most N, then with q_PLS = sum (z_i - zbar)(y_i -
    ybar) / sum (z_i - zbar)^2, the mean squared error about ybar of the regression estimator with
    slope q_PLS is at most that with any fixed slope q.
- alias: "sec_4_1_pls_lt"
  label: "Section 4.1 (fixed slope)"
  grade: "regularity"
  back_translation: |
    If z is not constant, 0 less than n, n strictly below N, and q_PLS is not 0, the mean squared
    error of the regression estimator with slope q_PLS is strictly below that of the sample mean.
- alias: "sec_4_1_difference"
  label: "Section 4.1 (OLS slope)"
  grade: "matched"
  back_translation: |
    For every assignment and all numbers q, r, the regression estimators with slopes q and r differ
    by (q - r) (zbar - mean_S z). Taking q the sample slope and r = q_PLS gives the identity for OLS
    and PLS.
- alias: "sec_4_1_slope_error"
  label: "Section 4.1 (OLS slope)"
  grade: "extra hypothesis"
  back_translation: |
    For one covariate, under the sequence conditions C (one population of n subjects for each n,
    with nA(n) at most n of them treated by simple random sampling; fourth moments of a, b, and each
    covariate uniformly bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the
    means of a, b, a^2, b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and
    1), with group A as the sample: sqrt(n) (sample slope of a on z - population slope of a on z) is
    bounded in probability. The sample slope is 0 when z is constant in the sample. Here n is the
    population size.
- alias: "sec_4_1_rates"
  label: "Section 4.1 (OLS slope)"
  grade: "extra hypothesis"
  back_translation: |
    For one covariate, under the sequence conditions C (one population of n subjects for each n,
    with nA(n) at most n of them treated by simple random sampling; fourth moments of a, b, and each
    covariate uniformly bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the
    means of a, b, a^2, b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and
    1), with group A as the sample: sqrt(n) (mean_S z - zbar) and sqrt(n) (PLS regression estimator
    - abar) are bounded in probability, and so is n (OLS regression estimator - PLS regression
    estimator). Here n is the population size.
- alias: "sec_4_1_negligible"
  label: "Section 4.1 (OLS slope)"
  grade: "extra hypothesis"
  back_translation: |
    For one covariate, under the sequence conditions C (one population of n subjects for each n,
    with nA(n) at most n of them treated by simple random sampling; fourth moments of a, b, and each
    covariate uniformly bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the
    means of a, b, a^2, b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and
    1), with group A as the sample: sqrt(n) (OLS regression estimator - PLS regression estimator)
    tends to 0 in probability. No statement about the variance of either estimator is made. Here n
    is the population size.
- alias: "sec_4_2_consistency"
  label: "Section 4.2 (consistency)"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1), each of
    ATE_unadj - ATE_n, ATE_adj - ATE_n, and ATE_interact - ATE_n tends to 0 in probability.
    ATE_unadj is the difference of the arm means of the observed outcome; ATE_adj is the coefficient
    on T in least squares of Y on (1, T, z), and ATE_interact that on (1, T, z, T (z minus
    population mean of z)); either equals ATE_unadj when its Gram matrix is singular.
- alias: "condition_1"
  label: "Condition 1"
  grade: "matched"
  back_translation: |
    A field of C: there is L such that for every n the population means of a^4, b^4, and z_k^4 (each
    k) are all less than L.
- alias: "condition_2_gram"
  label: "Condition 2"
  grade: "matched"
  back_translation: |
    A field of C: (1/n) Z'Z, where Z has rows (1, z_i), converges to an invertible matrix H.
- alias: "condition_2_moments"
  label: "Condition 2"
  grade: "matched"
  back_translation: |
    A field of C: the population means of a, b, a^2, b^2, ab, the vector a z, and the vector b z
    each converge to a finite limit.
- alias: "condition_3"
  label: "Condition 3"
  grade: "matched"
  back_translation: |
    A field of the sequence conditions: nA(n)/n tends to p. The bounds 0 less than p and p less than
    1 are in condition_3_pos and condition_3_lt_one.
- alias: "condition_3_pos"
  label: "Condition 3"
  grade: "matched"
  back_translation: |
    A field of the sequence conditions: the limit p of nA(n)/n is strictly positive. With
    condition_3 and condition_3_lt_one it states that nA/n tends to a p with p strictly between 0
    and 1.
- alias: "condition_3_lt_one"
  label: "Condition 3"
  grade: "matched"
  back_translation: |
    A field of the sequence conditions: the limit p of nA(n)/n is strictly below 1.
- alias: "sec_4_2_2_Qa"
  label: "Section 4.2.2 (prediction errors)"
  grade: "matched"
  back_translation: |
    Q_a is the limit along n (limUnder, an arbitrary value if no limit exists) of (sum (z_i -
    zbar)(z_i - zbar)')^(-1) sum (z_i - zbar)(a_i - abar), with the inverse taken as 0 when the
    matrix is singular.
- alias: "sec_4_2_2_resid"
  label: "Section 4.2.2 (prediction errors)"
  grade: "matched"
  back_translation: |
    For an outcome x, covariates z, and a slope vector q, the prediction error of unit i is (x_i -
    mean x) - (z_i - mean z) . q. Taking q = Q_a or Q_b gives a* and b*.
- alias: "sec_4_2_2_cov"
  label: "Section 4.2.2 (prediction errors)"
  grade: "matched"
  back_translation: |
    The population covariance of x and y is (1/n) sum (x_i - mean x)(y_i - mean y), with divisor n.
- alias: "theorem_1"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1), avar(u, v) =
    (1-p)/p lim var a*(u) + p/(1-p) lim var b*(v) + 2 lim cov(a*(u), b*(v)). Then avar(Q_a, Q_b) is
    nonnegative and sqrt(n) (ATE_interact - ATE_n) converges in distribution to a centered Gaussian
    with variance avar(Q_a, Q_b) (possibly degenerate). Q_a and Q_b are the limits (a limUnder,
    which exists under C) of the population least squares slopes of a and b on z; x*(q) is the
    residual (x_i - mean x) - (z_i - mean z) q; var and cov divide by n, and lim var, lim cov are
    their limits along n (limUnder, existing under C). ATE_unadj is the difference of the arm means
    of the observed outcome; ATE_adj is the coefficient on T in least squares of Y on (1, T, z), and
    ATE_interact that on (1, T, z, T (z minus population mean of z)); either equals ATE_unadj when
    its Gram matrix is singular.
- alias: "corollary_1_1_clt"
  label: "Corollary 1.1"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): avar(0, 0) is
    nonnegative and sqrt(n) (ATE_unadj - ATE_n) converges in distribution to N(0, avar(0, 0)).
    avar(u, v) = (1-p)/p lim var a*(u) + p/(1-p) lim var b*(v) + 2 lim cov(a*(u), b*(v)).
- alias: "corollary_1_1_difference"
  label: "Corollary 1.1"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): avar(0, 0) -
    avar(Q_a, Q_b) = 1/(p (1-p)) lim var E, where E_i = (z_i - zbar) . Q_E and Q_E = (1-p) Q_a + p
    Q_b. avar(u, v) = (1-p)/p lim var a*(u) + p/(1-p) lim var b*(v) + 2 lim cov(a*(u), b*(v)). Q_a
    and Q_b are the limits (a limUnder, which exists under C) of the population least squares slopes
    of a and b on z; x*(q) is the residual (x_i - mean x) - (z_i - mean z) q; var and cov divide by
    n, and lim var, lim cov are their limits along n (limUnder, existing under C).
- alias: "corollary_1_1"
  label: "Corollary 1.1"
  grade: "matched"
  back_translation: |
    Under the sequence conditions (uniform fourth moments, convergent first and second moments with
    an invertible limit of Z'Z/n, and nA/n tending to p in (0, 1)), avar(Q_a, Q_b) is at most
    avar(0, 0), where avar(u, v) = (1-p)/p lim var a*(u) + p/(1-p) lim var b*(v) + 2 lim cov(a*(u),
    b*(v)). Strictness and equality are in corollary_1_1_helps and corollary_1_1_neutral.
- alias: "corollary_1_1_helps"
  label: "Corollary 1.1"
  grade: "matched"
  back_translation: |
    Under the sequence conditions (uniform fourth moments, convergent first and second moments with
    an invertible limit of Z'Z/n, and nA/n tending to p in (0, 1)), if Q_E = (1-p) Q_a + p Q_b is
    not the zero vector, then avar(Q_a, Q_b) is strictly below avar(0, 0), where avar(u, v) =
    (1-p)/p lim var a*(u) + p/(1-p) lim var b*(v) + 2 lim cov(a*(u), b*(v)).
- alias: "corollary_1_1_neutral"
  label: "Corollary 1.1"
  grade: "matched"
  back_translation: |
    Under the sequence conditions (uniform fourth moments, convergent first and second moments with
    an invertible limit of Z'Z/n, and nA/n tending to p in (0, 1)), if Q_E = (1-p) Q_a + p Q_b is
    the zero vector, then avar(Q_a, Q_b) = avar(0, 0).
- alias: "corollary_1_1_remark_i"
  label: "Corollary 1.1, remark (i)"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): for all fixed s
    and t, the population least squares slope of s a + t b on z converges to s Q_a + t Q_b. With s =
    1-p and t = p the limit is Q_E.
- alias: "corollary_1_1_remark_ii"
  label: "Corollary 1.1, remark (ii)"
  grade: "matched"
  back_translation: |
    For a nonempty population of n units and an assignment with nA treated units, zbar - zbar_A =
    ((n - nA)/n) (zbar_B - zbar_A) and zbar - zbar_B = -(nA/n) (zbar_B - zbar_A) (the mean of an
    empty group being 0).
- alias: "corollary_1_1_remark_iii"
  label: "Corollary 1.1, remark (iii)"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1), if (1-p) Q_a =
    -p Q_b then avar(Q_a, Q_b) = avar(0, 0), and for every vector d, (1-p) d . Q_a - (-p d) . Q_b =
    0, a deterministic identity between the limiting contributions of the two adjustments. avar(u,
    v) = (1-p)/p lim var a*(u) + p/(1-p) lim var b*(v) + 2 lim cov(a*(u), b*(v)).
- alias: "corollary_1_1_remark_iv"
  label: "Corollary 1.1, remark (iv)"
  grade: "weaker"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1) and limiting
    shares pA, pB both positive with pA + pB less than 1 (C itself is for a two-group design and
    plays no role beyond its moment limits). Define V(u, v) = (1-pA)/pA lim var a*(u) + (1-pB)/pB
    lim var b*(v) + 2 lim cov(a*(u), b*(v)). Then V(Q_a, Q_b) is at most V(0, 0). No central limit
    theorem connects V to an estimator under a three-group design.
- alias: "corollary_1_1_remark_iv_strict"
  label: "Corollary 1.1, remark (iv)"
  grade: "weaker"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1) and limiting
    shares pA, pB both positive with pA + pB less than 1 (C itself is for a two-group design and
    plays no role beyond its moment limits). Define V(u, v) = (1-pA)/pA lim var a*(u) + (1-pB)/pB
    lim var b*(v) + 2 lim cov(a*(u), b*(v)). If Q_a or Q_b is not 0, then V(Q_a, Q_b) is strictly
    below V(0, 0). No central limit theorem connects V to an estimator under a three-group design.
- alias: "corollary_1_2_clt"
  label: "Corollary 1.2"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): with Q = p Q_a +
    (1-p) Q_b, avar(Q, Q) is nonnegative and sqrt(n) (ATE_adj - ATE_n) converges in distribution to
    N(0, avar(Q, Q)). avar(u, v) = (1-p)/p lim var a*(u) + p/(1-p) lim var b*(v) + 2 lim cov(a*(u),
    b*(v)).
- alias: "corollary_1_2_difference"
  label: "Corollary 1.2"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): with Q = p Q_a +
    (1-p) Q_b, avar(Q, Q) - avar(Q_a, Q_b) = (2p-1)^2/(p (1-p)) lim var D, where D_i = (z_i - zbar)
    . (Q_a - Q_b). avar(u, v) = (1-p)/p lim var a*(u) + p/(1-p) lim var b*(v) + 2 lim cov(a*(u),
    b*(v)).
- alias: "corollary_1_2"
  label: "Corollary 1.2"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): avar(Q_a, Q_b)
    is at most avar(Q, Q), with Q = p Q_a + (1-p) Q_b. avar(u, v) = (1-p)/p lim var a*(u) + p/(1-p)
    lim var b*(v) + 2 lim cov(a*(u), b*(v)).
- alias: "corollary_1_2_eq"
  label: "Corollary 1.2"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): if p = 1/2 or
    Q_a = Q_b, then avar(Q_a, Q_b) = avar(Q, Q).
- alias: "corollary_1_2_lt"
  label: "Corollary 1.2"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): if p is not 1/2
    and Q_a is not Q_b, then avar(Q_a, Q_b) is strictly below avar(Q, Q).
- alias: "corollary_1_2_remark_i"
  label: "Corollary 1.2, remark (i)"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): for all fixed s
    and t, the population slope of s a + t b on z converges to s Q_a + t Q_b. With s = 1 and t = -1
    this is the slope of a - b, with limit Q_a - Q_b.
- alias: "corollary_1_2_remark_ii_slope"
  label: "Corollary 1.2, remark (ii)"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1) with a single
    covariate, Q_a = 10, and Q_b = 2: if p = 1/2 the pooled coefficient on z tends in probability to
    6, and if p = 9/10 it tends to 9.2.
- alias: "corollary_1_2_remark_ii_means"
  label: "Corollary 1.2, remark (ii)"
  grade: "regularity"
  back_translation: |
    For any finite population with group B nonempty and size of group A equal to r times the size of
    group B (r real), zbar - zbar_B = -r (zbar - zbar_A).
- alias: "corollary_1_2_remark_ii"
  label: "Corollary 1.2, remark (ii)"
  grade: "matched"
  back_translation: |
    Arithmetic: with adj(r, qa, qb) = qa + r qb, adj(1, 10, 2) = 12, adj(1, 6, 6) = 12, adj(9, 10,
    2) = 28, and adj(9, 9.2, 9.2) = 92. The statement itself mentions no estimator; qa + r qb is the
    net adjustment when zbar - zbar_A = 1 and zbar - zbar_B = -r.
- alias: "corollary_1_2_remark_iii"
  label: "Corollary 1.2, remark (iii)"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): sqrt(n) (ATE_tyr
    - ATE_interact) tends to 0 in probability, where ATE_tyr is the coefficient on T in weighted
    least squares of Y on (1, T, z) with weight (1-p_n)/p_n in group A and p_n/(1-p_n) in group B,
    p_n = nA/n, or the difference in means if the weighted Gram matrix is singular.
- alias: "corollary_1_2_remark_iii_wls"
  label: "Corollary 1.2, remark (iii)"
  grade: "side result"
  back_translation: |
    For a weight parameter between 0 and 1 and an invertible weighted Gram matrix, the coefficient
    vector used by ATE_tyr minimizes the sum over units of weight times squared residual of Y on (1,
    T, z).
- alias: "corollary_1_2_remark_iii_half"
  label: "Corollary 1.2, remark (iii)"
  grade: "matched"
  back_translation: |
    For every T, Y, and z, the tyranny estimator with weight parameter 1/2 equals ATE_adj.
- alias: "corollary_1_2_remark_v"
  label: "Corollary 1.2, remark (v)"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1) with a single
    covariate: if avar(0, 0) is strictly below avar(Q, Q), then p exceeds 3/4, or 1-p exceeds 3/4,
    or the absolute value of lim cov(z, p a + (1-p) b) is strictly below that of lim cov(z, a - b).
    avar(u, v) = (1-p)/p lim var a*(u) + p/(1-p) lim var b*(v) + 2 lim cov(a*(u), b*(v)).
- alias: "corollary_1_2_remark_v_not_sufficient"
  label: "Corollary 1.2, remark (v)"
  grade: "matched"
  back_translation: |
    There exist one-covariate populations and p satisfying the sequence conditions (uniform fourth
    moments, convergent first and second moments with an invertible limit of Z'Z/n, and nA/n tending
    to p in (0, 1)) with p above 3/4 for which avar(Q, Q) is strictly below avar(0, 0): the
    imbalance condition holds and adjustment does not hurt.
- alias: "corollary_1_2_remark_v_signed"
  label: "Corollary 1.2, remark (v)"
  grade: "side result"
  back_translation: |
    There exist one-covariate populations and p satisfying the sequence conditions (uniform fourth
    moments, convergent first and second moments with an invertible limit of Z'Z/n, and nA/n tending
    to p in (0, 1)) with p and 1-p both at most 3/4, signed lim cov(z, a - b) strictly below signed
    lim cov(z, p a + (1-p) b), and avar(0, 0) strictly below avar(Q, Q).
- alias: "theorem_2_adj"
  label: "Theorem 2"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): n times v_adj,
    the HC0 sandwich variance (no degrees-of-freedom factor; 0 when collinear) of the coefficient on
    T in Y on (1, T, z), tends in probability to (1/p) lim var a*(Q) + (1/(1-p)) lim var b*(Q), Q =
    p Q_a + (1-p) Q_b.
- alias: "theorem_2_interact"
  label: "Theorem 2"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): n times the HC0
    sandwich variance of the coefficient on T in the interacted regression (0 when collinear) tends
    in probability to (1/p) lim var a*(Q_a) + (1/(1-p)) lim var b*(Q_b).
- alias: "theorem_2_adj_difference"
  label: "Theorem 2"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): the first
    sandwich limit minus avar(Q, Q) equals lim var (a - b), and (1/n) sum ((a_i - b_i) - ATE_n)^2
    converges to that same number. avar(u, v) = (1-p)/p lim var a*(u) + p/(1-p) lim var b*(v) + 2
    lim cov(a*(u), b*(v)).
- alias: "theorem_2_interact_difference"
  label: "Theorem 2"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): the second
    sandwich limit minus avar(Q_a, Q_b) equals lim var (a*(Q_a) - b*(Q_b)), and (1/n) sum ((a_i -
    b_i) - ATE_n - (z_i - zbar) . (Q_a - Q_b))^2 converges to that same number. avar(u, v) = (1-p)/p
    lim var a*(u) + p/(1-p) lim var b*(v) + 2 lim cov(a*(u), b*(v)).
- alias: "theorem_2_conservative"
  label: "Theorem 2"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): avar(Q, Q) is at
    most the first sandwich limit and avar(Q_a, Q_b) is at most the second. avar(u, v) = (1-p)/p lim
    var a*(u) + p/(1-p) lim var b*(v) + 2 lim cov(a*(u), b*(v)).
- alias: "theorem_2_remark_v"
  label: "Theorem 2, remark (v)"
  grade: "regularity"
  back_translation: |
    If each group has at least two units, then for every Y the coefficient on T in the regression of
    Y on (1, T) is the difference in means, and its HC2 sandwich variance is s_A^2 / nA + s_B^2 /
    nB, with s^2 the within-group sample variance of Y (divisor group size minus 1).
- alias: "sec_6_conditions"
  label: "Section 6 (order of the bias)"
  grade: "side result"
  back_translation: |
    A specific sequence with one covariate (z is 1 on the first floor(n/2) units and -1 on the rest,
    with the first and last units pushed outward by 1/(n choose(n, floor(n/2)) ); a is the indicator
    of the first unit; b = 0; nA = floor(n/2)) satisfies the sequence conditions (uniform fourth
    moments, convergent first and second moments with an invertible limit of Z'Z/n, and nA/n tending
    to p in (0, 1)) with p = 1/2.
- alias: "sec_6_adj"
  label: "Section 6 (order of the bias)"
  grade: "counterexample"
  back_translation: |
    For that sequence, E[ATE_adj] - ATE_n tends to minus infinity, so under the sequence conditions
    (uniform fourth moments, convergent first and second moments with an invertible limit of Z'Z/n,
    and nA/n tending to p in (0, 1)) the bias of ATE_adj need not be of order 1/n.
- alias: "sec_6_interact"
  label: "Section 6 (order of the bias)"
  grade: "counterexample"
  back_translation: |
    For that sequence, E[ATE_interact] - ATE_n tends to minus infinity, so under the sequence
    conditions (uniform fourth moments, convergent first and second moments with an invertible limit
    of Z'Z/n, and nA/n tending to p in (0, 1)) the bias of ATE_interact need not be of order 1/n.
- alias: "sec_6_remark_ii"
  label: "Section 6, remark (ii)"
  grade: "regularity"
  back_translation: |
    Let subgroups be the values of a categorical variable, and m_s counts with 0 less than m_s and
    m_s strictly below the size of subgroup s for every s, such that some assignment has m_s treated
    units in each s. Under simple random assignment of sum m_s units, conditioned on each subgroup s
    having exactly m_s treated units, the expectation of the poststratified estimator (size-weighted
    differences in means within subgroups) equals mean(a) - mean(b).
- alias: "sec_6_remark_ii_unadj"
  label: "Section 6, remark (ii)"
  grade: "matched"
  back_translation: |
    There is a population of five units in two subgroups, with admissible counts m, and outcomes a,
    b for which the same conditional expectation of the difference in means differs from mean(a) -
    mean(b).
- alias: "sec_6_remark_iii"
  label: "Section 6, remark (iii)"
  grade: "matched"
  back_translation: |
    For a simple random sample of size n from N units (0 less than n, n at most N), one covariate,
    and any function q of the sample, E[mean_S y + q (zbar - mean_S z)] - ybar = -(E[q mean_S z] -
    E[q] E[mean_S z]).
- alias: "sec_6_remark_iii_fixed"
  label: "Section 6, remark (iii)"
  grade: "matched"
  back_translation: |
    For a simple random sample of size n from N units (0 less than n, n at most N) and a fixed q,
    E[mean_S y + q (zbar - mean_S z)] = ybar.
- alias: "sec_6_remark_iii_leading"
  label: "Section 6, remark (iii)"
  grade: "weaker"
  back_translation: |
    If sum (z_i - zbar) e_i = 0 and 0 less than n, n at most N, then E[(mean_S ((z - zbar) e) / var
    z) (zbar - mean_S z)] = (N/(N-1)) (-(1/var z) (1/n - 1/N) (1/N) sum e_i (z_i - zbar)^2), var z
    with divisor N (all terms 0 when var z = 0). This is the mean of a linearized error; nothing
    relates it to the bias of the OLS estimator.
- alias: "sec_6_remark_iv"
  label: "Section 6, remark (iv)"
  grade: "weaker"
  back_translation: |
    If sum (z_i - zbar) ea_i = 0, sum (z_i - zbar) eb_i = 0, and 0 less than nA, nA strictly below
    n, then the expectation of [mean_A((z - zbar) ea)/var z] (zbar - mean_A z) - [mean_B((z - zbar)
    eb)/var z] (zbar - mean_B z) equals (n/(n-1)) times -(1/var z) [(1/nA - 1/n) mean(ea (z -
    zbar)^2) - (1/(n - nA) - 1/n) mean(eb (z - zbar)^2)]. Nothing relates this linearized error to
    the bias of ATE_interact.
- alias: "sec_6_remark_v"
  label: "Section 6, remark (v)"
  grade: "matched"
  back_translation: |
    For 0 less than nA, nA strictly below n, and slope vectors qa, qb that do not depend on the
    assignment, the expectation under simple random assignment of [mean_A Y - (zbar_A - zbar) . qa]
    - [mean_B Y - (zbar_B - zbar) . qb] is mean(a) - mean(b).
- alias: "sec_7_3_leading"
  label: "Section 7.3 (leading term)"
  grade: "weaker"
  back_translation: |
    For one covariate, 0 less than n, n strictly below N, any a, b, z and any number q: the
    expectation over simple random assignment of -(mean_A z - mean_B z) sum_i (z_i - zbar) (Y_i -
    m_i - (z_i - zbar) q) / (N var z), with Y the observed outcome and m_i = mean(a) in group A and
    mean(b) in group B, equals (N/(N-1)) times -(1/N) (1/var z) (1/N) sum ((a_i - b_i) - ATE) (z_i -
    zbar)^2, where var z has divisor N and terms are 0 when var z = 0. This is the mean of a
    linearized error; nothing relates it to the bias of ATE_adj.
- alias: "sec_7_3_leading_const"
  label: "Section 7.3 (leading term)"
  grade: "matched"
  back_translation: |
    Under the same setting, if a_i - b_i is the same number for every unit, the expectation of that
    linearized error is 0, for every z and q.
- alias: "sec_7_3_conditions"
  label: "Section 7.3 (constant effect)"
  grade: "side result"
  back_translation: |
    A specific sequence with one covariate (z is 1 on the first floor(n/3) units and 0 on the rest,
    plus 1/(n choose(n, floor(n/3))) on the first unit; a = b = the indicator of the first unit; nA
    = floor(n/3)) satisfies the sequence conditions (uniform fourth moments, convergent first and
    second moments with an invertible limit of Z'Z/n, and nA/n tending to p in (0, 1)) with p = 1/3.
- alias: "sec_7_3_effect"
  label: "Section 7.3 (constant effect)"
  grade: "side result"
  back_translation: |
    In that sequence a_i - b_i = 0 for every n and every unit.
- alias: "sec_7_3_bias"
  label: "Section 7.3 (constant effect)"
  grade: "counterexample"
  back_translation: |
    For that sequence, which satisfies the sequence conditions (uniform fourth moments, convergent
    first and second moments with an invertible limit of Z'Z/n, and nA/n tending to p in (0, 1)) and
    has no treatment effect on any unit, E[ATE_adj] - ATE_n tends to minus infinity, so the bias
    need not be of order n^(-3/2).
- alias: "condition_4"
  label: "Condition 4"
  grade: "matched"
  back_translation: |
    For every n, the population means of a, b, and each covariate are 0.
- alias: "lemma_1"
  label: "Lemma 1"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): in either group
    g, the group mean of each product y1 y2 of potential outcomes, of each y times w_j, and of each
    w_j w_k, where w = (1, z), tends in probability to the limit of the corresponding population
    mean. Taking w_j = 1 gives the single variables.
- alias: "lemma_2"
  label: "Lemma 2"
  grade: "matched"
  back_translation: |
    For every T, Y, and z, let beta_adj be the coefficients on T and 1-T in the no-intercept
    regression of Y on (T, 1-T, z - zbar), or the two arm means if collinear. Then beta_adj =
    (mean_A Y - (zbar_A - zbar) . Q, mean_B Y - (zbar_B - zbar) . Q), where Q is the vector of
    coefficients on z - zbar in that regression (0 if collinear).
- alias: "lemma_3"
  label: "Lemma 3"
  grade: "regularity"
  back_translation: |
    If the Gram matrix of (T, 1-T, z - zbar, T (z - zbar)) is invertible, the coefficients on T and
    1-T in the regression of Y on those regressors are (mean_A Y - (zbar_A - zbar) . q_a, mean_B Y -
    (zbar_B - zbar) . q_b), with q_a, q_b the within-group slopes of Y on (1, z).
- alias: "lemma_3_collinear"
  label: "Lemma 3"
  grade: "matched"
  back_translation: |
    If the Gram matrix of (T, 1-T, z - zbar, T (z - zbar)) is not invertible, then for every Y the
    estimator beta_interact is (mean_A Y, mean_B Y). This is how beta_interact is defined in that
    case (slopes taken as 0).
- alias: "lemma_4"
  label: "Lemma 4"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): the coefficient
    vector on z in the pooled regression of Y on (1, T, z) (0 if collinear) tends in probability to
    Q = p Q_a + (1-p) Q_b.
- alias: "lemma_5"
  label: "Lemma 5"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): the within-group
    slope of Y on (1, z) (0 if collinear) tends in probability to Q_a in group A and to Q_b in group
    B.
- alias: "lemma_6"
  label: "Lemma 6"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): the 2 by 2
    matrix V with diagonal (1-p)/p lim var a*(Q) and p/(1-p) lim var b*(Q), and off-diagonal -lim
    cov(a*(Q), b*(Q)), is positive semidefinite, and sqrt(n) (beta_adj - (abar, bbar)) converges in
    distribution to the bivariate N(0, V).
- alias: "lemma_7"
  label: "Lemma 7"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): for each group g
    and fixed vector theta, the group mean of (y_g + z . theta)^2 tends in probability to the limit
    of its population mean.
- alias: "lemma_8"
  label: "Lemma 8"
  grade: "matched"
  back_translation: |
    For every T, Y, and z, v_adj (HC0 sandwich for the coefficient on T in Y on (1, T, z)) equals
    W_11 + W_22 - 2 W_12, with W the HC0 sandwich of the no-intercept regression of Y on (T, 1-T, z
    - zbar). Both sides are 0 when collinear.
- alias: "lemma_9"
  label: "Lemma 9"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1) (no assumption
    that means are zero): for each group, the group mean of the squared residuals from the
    regression of Y on (T, 1-T, z - zbar) tends in probability to lim var of a*(Q) (group A) or
    b*(Q) (group B).
- alias: "lemma_9_bounded"
  label: "Lemma 9"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): for each group
    and all entries j, k of w = (1, z), (1/n) times the sum over the group of e_i^2 w_ij w_ik is
    bounded in probability, e the residuals above.
- alias: "lemma_9_bounded_total"
  label: "Lemma 9"
  grade: "matched"
  back_translation: |
    Under the sequence conditions C (one population of n subjects for each n, with nA(n) at most n
    of them treated by simple random sampling; fourth moments of a, b, and each covariate uniformly
    bounded; (1/n) Z'Z, with rows (1, z_i), tends to an invertible matrix; the means of a, b, a^2,
    b^2, ab, az, and bz converge; nA/n tends to p with p strictly between 0 and 1): for all j, k,
    (1/n) sum over all units of e_i^2 w_ij w_ik is bounded in probability.
- alias: "lemma_9_design"
  label: "Lemma 9"
  grade: "side result"
  back_translation: |
    If all population means of a, b, and z are zero, the regressor matrix (T, 1-T, z - zbar) equals
    (T, 1-T, z).
```

## Proof sketches

```yaml
- label: "Section 2.1"
  sketch: |
    Potential outcomes and covariates are fixed functions on a finite population, `observed`
    builds `Y = a T + b (1 - T)`, `ate` is the difference of the population means, and
    `Populations.law` is the simple random sampling measure `creSubsetMeasure` with `nA n` treated.
- label: "Section 2.2"
  sketch: |
    `ateUnadj` is the difference of arm means, and `ateAdj` and `ateInteract` are coefficients on
    `T` from `multipleOlsEstimate`. Both return `ateUnadj` when the Gram matrix is singular, the
    supplement's convention.
- label: "Section 2.2 (poststratification)"
  sketch: |
    With indicator covariates and every subgroup by arm cell nonempty, the interacted regressors
    are full rank. The vector of coefficients built from cell means has residuals that are
    orthogonal to every regressor, because each regressor is constant on a cell and residuals sum
    to zero within it (`multipleOlsEstimate_eq_of_orthogonal`). Reading off the coefficient on `T`
    at the population mean of the indicators gives the stratum weighted differences in cell means.
- label: "Section 3 (regression estimators)"
  sketch: |
    Residuals of a regression with arm dummies sum to zero within each arm, so the fitted value
    passes through the arm means (`scaledCoef_treatment`, `interact_group_eq`), which writes each
    coefficient on `T` as a difference of adjusted arm means. `slopeInteract_eq` identifies the
    interacted slopes with the separate within arm slopes through a change of regressors
    (`multipleOlsEstimate_mul_right` and the PaperLib interaction regression). Unbiasedness with a
    fixed slope holds because the estimator is the sample mean of `y - q (z - z̄)`.
- label: "Section 4.1 (fixed slope)"
  sketch: |
    `regMean_eq_armMean` rewrites the estimator as the sample mean of `y - q (z - z̄)`, so its
    variance is the sampling formula for a sample mean (`integral_sq_sub_armMean_true`). The sum of
    squared prediction errors splits into its value at `q_PLS` plus `(q - q_PLS)^2` times the sum
    of squares of `z` (`sum_sq_residual_plsSlope`), which gives minimality. Strictness uses
    `n < N`, a nonconstant `z`, and `q_PLS` not zero.
- label: "Section 4.1 (OLS slope)"
  sketch: |
    The difference of the two estimators is the slope error times `z̄ - z̄_S` (`regMean_sub`).
    `sampleSlope_sub` writes the slope error through sample means of `(z - z̄) e`, `z`, and `e`,
    each within `O_p(1 / √n)` of its population value by Chebyshev (`Conditions.bounded_armMean`),
    divided by a sample variance with a positive limit. Multiplying the two rates gives
    `O_p(1 / n)` (`Conditions.bounded_ols_sub_pls`), hence `√n` times the difference tends to zero.
    The verdict is conditional because the Lean assumes Conditions 1 to 3, so the sampling fraction
    has a limit in `(0, 1)`, and it compares limit laws, not the variances of the two estimators.
- label: "Section 4.2 (consistency)"
  sketch: |
    Each of the three estimators has a `√n` limit law (`Conditions.clt_unadj`, `clt_adj`,
    `clt_interact`). Such a sequence is bounded in probability, so multiplying by `1 / √n` sends
    the estimation error to zero in probability (`tendstoInProbability_of_clt`).
- label: "Condition 1"
  sketch: |
    Condition 1 is the field `fourth` of `Conditions`, a uniform bound on the population fourth
    moments of `a`, `b`, and each covariate.
- label: "Condition 2"
  sketch: |
    Condition 2 is the fields `gram`, convergence of `n⁻¹ Z'Z` to an invertible matrix, and
    `moments`, convergence of the other population moments that the paper lists.
- label: "Condition 3"
  sketch: |
    Condition 3 is the field `share`, convergence of `nA n / n` to a limit strictly between zero
    and one.
- label: "Section 4.2.2 (prediction errors)"
  sketch: |
    `Populations.Qa` is the limit of the population slopes of `a` on `z`, `resid` is the centered
    outcome minus the centered linear prediction, and `popCov` is the covariance with divisor `n`.
- label: "Theorem 1"
  sketch: |
    Off an event of vanishing probability the estimator is a difference of arm means adjusted with
    the within arm slopes (`ateInteract_eq'`), which converge to `Q_a` and `Q_b`
    (`Conditions.tendsto_slopeInteract`). `Conditions.tendsto_adjMeans` applies the finite
    population central limit theorem, from PaperLib through
    `tendstoInDistribution_diffInMeans_of_fourth_moment`, to the outcomes adjusted with the limit
    slopes. Replacing the estimated slopes by their limits costs a product of an `O_p(1)` term and
    an `o_p(1)` term (`tendstoInDistribution_of_adjustment`).
- label: "Corollary 1.1"
  sketch: |
    The limit law of the difference in means is the case of zero slopes in
    `Conditions.clt_of_adjMean`. `IsLimit.avar_eq` writes every asymptotic variance as a quadratic
    form in the slopes, and algebra gives the difference `lim σ²_E / (p (1 - p))`
    (`Conditions.avar_unadj_sub`). The limit second moment matrix of the covariates is positive
    definite, so the difference is positive when `Q_E` is not zero (`Conditions.avar_lt_unadj`) and
    zero when it is (`Conditions.avar_eq_unadj`), which together give `Conditions.avar_le_unadj`.
- label: "Corollary 1.1, remark (i)"
  sketch: |
    The population slope is linear in the outcome (`popSlope_add_smul`), and the slopes of `a` and
    `b` converge to `Q_a` and `Q_b`. Hence the slope of `s a + t b` tends to `s Q_a + t Q_b`
    (`Conditions.tendsto_popSlope_comb`).
- label: "Corollary 1.1, remark (ii)"
  sketch: |
    The population total of a covariate is the sum of its totals in the two arms
    (`card_mul_fpMean`). Solving that identity for the difference between `z̄` and each arm mean
    gives the two multiples of `z̄_B - z̄_A` (`zbar_sub_zbarArm`).
- label: "Corollary 1.1, remark (iii)"
  sketch: |
    The hypothesis `(1 - p) Q_a = -p Q_b` says that `Q_E` is zero, so `Conditions.avar_eq_unadj`
    gives equal asymptotic variances. Taking the inner product of `Q_E = 0` with any vector shows
    that the limits of the two adjustments cancel.
- label: "Corollary 1.1, remark (iv)"
  sketch: |
    Only the two variance formulas are compared, and no limit theorem for three groups is proved.
    `Conditions.avarMulti_lt` expresses the difference between them by completing the square, as
    `x` times a quadratic form in `Q_a + Q_b / x` plus `y - 1 / x` times a form in `Q_b`, with
    `x = (1 - p_A) / p_A` and `y = (1 - p_B) / p_B`. Since `p_A + p_B < 1` gives `x y > 1`, the
    difference is positive unless both slopes vanish.
- label: "Corollary 1.2"
  sketch: |
    The pooled slope converges to `Q = p Q_a + (1 - p) Q_b` (`Conditions.tendsto_slopeAdj`), so
    `Conditions.clt_of_adjMean` gives the limit law of the usual adjustment. Expanding the two
    quadratic forms from `IsLimit.avar_eq` gives the difference
    `(2 p - 1)^2 lim σ²_D / (p (1 - p))` (`Conditions.avar_adj_sub`). It vanishes when `p = 1 / 2`
    or `Q_a = Q_b` and is otherwise positive by positive definiteness.
- label: "Corollary 1.2, remark (i)"
  sketch: |
    This is `Conditions.tendsto_popSlope_comb` with coefficients `1` and `-1`: the population slope
    is linear in the outcome, so the slope of `a - b` tends to `Q_a - Q_b`.
- label: "Corollary 1.2, remark (ii)"
  sketch: |
    Lemma 4 (`Conditions.tendsto_slopeAdj`) with `Q_a = 10` and `Q_b = 2` gives the pooled limits
    `6` at `p = 1 / 2` and `9.2` at `p = 9 / 10`. `zbar_sub_ratio` gives
    `z̄ - z̄_B = -r (z̄ - z̄_A)` when group `A` is `r` times as large as group `B`. The totals
    `12`, `28`, and `92` are then arithmetic (`pooled_example`).
- label: "Corollary 1.2, remark (iii)"
  sketch: |
    The weighted regression is least squares after scaling rows by the square roots of the weights
    (`tyrannyCoef_minimizes`), and its slope tends to `Q_E`. Off collinear assignments the
    difference from `ateInteract` is a sum of covariate imbalances times slope errors, and
    `zbar_sub_zbarArm` lets the two arms be combined into the `O_p(1)` imbalance of arm `A` times
    `(q - Q̂_a) + nA / (n - nA) (q - Q̂_b)`. That combination is `o_p(1)` because `Q_E` satisfies
    the corresponding identity with `Q_a` and `Q_b` (`Conditions.tendsto_tyranny_sub_interact`).
    At `p = 1 / 2` the weights are all one, giving equality with `ateAdj` (`ateTyranny_half`).
- label: "Corollary 1.2, remark (v)"
  sketch: |
    With one covariate, `avar_unadj_sub` and `avar_adj_sub` show that the usual adjustment is worse
    than none only if `Q ((4 p - 2) D - Q) > 0`, where `Q` and `D` are the slopes of the expected
    outcome and of `a - b`. Hence `|Q| < |4 p - 2| |D|`, which forces `p` outside `[1/4, 3/4]` or
    `|Q| < |D|` (`Conditions.imbalance_or_covariance`). A design with `p = 9 / 10` where adjustment
    helps shows the condition is not sufficient. With `p = 2 / 5`, `a = -5 z`, and `b = 5 z` the
    signed covariance version fails (`signed_covariance_false`).
- label: "Theorem 2"
  sketch: |
    Each regression is rewritten in arm dummies and centered covariates, and
    `RandomizedOLSLimits.tendstoInProbability_hcCovMatrix` gives the limit of `n` times the
    sandwich from the limit squared residuals in each arm, weighted by `1 / p` and `1 / (1 - p)`
    (`Conditions.tendsto_vAdj`, `tendsto_vInteract`). `Conditions.sandwich_sub` shows that this
    limit minus the asymptotic variance, for any slopes `u` and `v`, is the limit mean square of
    `(a - b) - ATE - (z - z̄)(u - v)`. Taking `u = v = Q` or `u = Q_a`, `v = Q_b` gives the two
    stated differences, and nonnegativity gives the inequalities.
- label: "Theorem 2, remark (v)"
  sketch: |
    For the regression of `Y` on `T` the fitted values are the arm means and the leverage of a unit
    is one over the size of its arm. Substituting these into the HC2 quadratic form
    (`hcCovMatrix_quadForm_eq`) and splitting the sum by arm gives each arm's sample variance over
    its size (`hc2_eq_neyman`).
- label: "Section 6 (order of the bias)"
  sketch: |
    The covariate is `1` in the first half and `-1` in the second, with the first and last units
    moved apart by `e = 1 / (n C(n, n/2))`, `a` marks the first unit, and `b = 0`; Conditions 1 to
    3 hold (`biasS_conditions`). When the first half is treated the covariate varies within arms
    only through `e`, so both estimates are at most `1 - 1 / (2 e)`, and otherwise they are at
    most `17`. That assignment has probability `1 / C(n, n/2)`, so each bias is at most
    `17 - n / 2` and tends to minus infinity (`tendsto_bias_adj`, `tendsto_bias_interact`). The
    printed rate `1 / n` therefore fails; no repair is proved.
- label: "Section 6, remark (ii)"
  sketch: |
    Conditioning on the subgroup counts gives the uniform law on assignments with those counts
    (`cond_creSubsetMeasure`), which is invariant under swapping units within a subgroup. So each
    treatment by subgroup cell mean is unbiased for the subgroup mean (`sum_cellMean`), and
    weighting by subgroup shares gives the average treatment effect (`integral_postStrat`). A five
    unit example has conditional mean `2 / 3` for the difference in means against an effect of
    `3 / 5` (`ateUnadj_conditionally_biased`).
- label: "Section 6, remark (iii)"
  sketch: |
    Writing the estimator as the sample mean of `y` plus `q (z̄ - z̄_S)` and using the unbiasedness
    of sample means gives bias `-cov(q, z̄_S)` (`bias_regMean`), which is zero for a fixed slope.
    For the leading term the Lean takes the linearized error, with the sample variance of `z`
    replaced by its population value, and computes its expectation from the covariance of two
    sample means (`integral_mul_sub_armMean_true`). The result is `N / (N - 1)` times the printed
    expression (`leading_bias`). No bound on the remainder is proved.
- label: "Section 6, remark (iv)"
  sketch: |
    The linearized error of the interacted estimator is the difference of the two one arm
    linearized errors. `leading_bias` handles arm `A`, and the same identity applied to the
    complement sample (`leading_bias_false`) handles arm `B`, giving the printed expression times
    `n / (n - 1)` (`leading_bias_interact`). Only this expectation is computed, not the remainder.
- label: "Section 6, remark (v)"
  sketch: |
    With fixed factors each adjusted arm mean is the arm mean of the outcome minus a linear
    combination of covariate imbalances. Arm means are unbiased for population means
    (`integral_armMean_true`, `integral_armMean_false`), so every imbalance has mean zero and the
    difference has mean `ate` (`integral_fixed_adjustment`).
- label: "Section 7.3 (leading term)"
  sketch: |
    `leading_bias_adj` rewrites the difference of the covariate means as `N / (N - n)` times
    `z̄_A - z̄`, and the numerator of the slope error as a constant plus `n` times the group mean of
    `(z - z̄) (a - b - ATE)`, so the pooled slope `q` cancels from the part that varies. The
    expectation is then the covariance of two group means under complete randomization
    (`integral_mul_sub_armMean_true`), which is `N / (N - 1)` times the printed term.
    `leading_bias_adj_const` follows because `a - b - ATE` is zero. No claim is made that the
    remainder is small.
- label: "Section 7.3 (constant effect)"
  sketch: |
    Counterexample `constS`: both outcomes equal the indicator of the first subject, a third are
    treated, and the covariate indicates the first third, with `1 / (n C(n, n / 3))` added for the
    first subject (`constS_conditions`, `constS_effect`). `constS_bound` shows that when the first
    third is treated the covariate barely varies within arms, the slope is huge, and the estimate
    is at most `1 - n C(n, n / 3) / 2`, while every other assignment gives at most 9. Averaging
    gives a bias of at most `9 - n / 2` (`constS_bias_le`, `tendsto_bias_adj_const`), so the step
    from a zero leading term to a bias of order `n^(-3/2)` fails. A repair needs a condition that
    controls the fitted slopes on rare assignments.
- label: "Condition 4"
  sketch: |
    `Populations.MeanZero` says that the population means of `a`, `b`, and the covariates vanish
    for every `n`.
- label: "Lemma 1"
  sketch: |
    Complete randomization has a law of large numbers within arms for variables with bounded second
    moments (`armLLN_creSubsetMeasure`, through `Conditions.tendsto_armMean`). The fourth moment
    bounds give bounded second moments of each product of outcomes and covariates, and Condition 2
    supplies the limits of their population means (`Conditions.groupMeans`).
- label: "Lemma 2"
  sketch: |
    When the regressors are full rank, the residuals sum to zero in each arm, so each arm's
    coefficient is its mean outcome adjusted by the pooled slope (`scaledCoef_treatment`), after
    the change to dummy and centered regressors (`coef_centered`). When they are collinear the
    slope is zero by convention and the formula returns the arm means (`betaAdj_eq`).
- label: "Lemma 3"
  sketch: |
    For full rank regressors, `interact_group_eq` expresses each arm coefficient as the arm mean
    adjusted by the interacted slope, and `slopeInteract_eq` identifies that slope with the slope
    of the regression within the arm, which gives the formula in `betaInteract_eq` for noncollinear
    assignments. When the regressors are collinear, `betaInteract_of_collinear` unfolds the
    definition of `betaInteract`, which follows the supplement's convention and takes the two arm
    means.
- label: "Lemma 4"
  sketch: |
    The pooled regression satisfies `RandomizedOLSLimits` (`Conditions.adjLimits`): the Gram matrix
    and cross moments converge in probability by the law of large numbers within arms, and `Q`
    solves the limit normal equations (`IsLimit.balance_adj`). The coefficient limit
    `tendstoInProbability_olsEstimate` then gives the slope (`Conditions.tendsto_slopeAdj`).
- label: "Lemma 5"
  sketch: |
    The interacted regression satisfies the same limit conditions (`Conditions.interactLimits`),
    so its slopes converge to `Q_a` and `Q_b`. Off a collinearity event of vanishing probability
    they equal the slopes of the regressions within each arm (`slopeInteract_eq`), which gives
    `Conditions.tendsto_slopeArm`.
- label: "Lemma 6"
  sketch: |
    For every pair of weights, `Conditions.tendsto_adjMeans` with the pooled slope gives a normal
    limit for that linear combination of the two adjusted arm means, with variance the quadratic
    form of `jointCov`. This also shows that `jointCov` is positive semidefinite, and the Cramér and
    Wold device (`TendstoInDistribution.multivariateGaussian_of_linear`) gives the joint law
    (`Conditions.clt_betaAdj`).
- label: "Lemma 7"
  sketch: |
    The fourth moments of `y + z θ` are bounded (`Conditions.exists_bound_adjusted`), so the law of
    large numbers within arms applies to its square (`Conditions.tendsto_armMean`). The population
    mean of the square converges because its variance and mean converge
    (`Conditions.tendsto_armMean_sq`).
- label: "Lemma 8"
  sketch: |
    The regressors `(T, 1 - T, z - z̄)` are an invertible change of `(1, T, z)`, so the sandwich
    matrix transforms by `hcCovMatrix_mul_right`. Reading off the entry for the coefficient on `T`
    gives `W11 + W22 - 2 W12` (`vAdj_eq`).
- label: "Lemma 9"
  sketch: |
    The mean squared residual in an arm is a continuous function of arm means of squares and cross
    products and of the fitted coefficient, which all converge (`Conditions.groupMeans`,
    `tendsto_groupCoef`), giving `Conditions.tendsto_armMean_residual`. For the weighted sums,
    bound each term by a function of the coefficient times fourth powers of the data, which is
    `O_p(1)` (`bounded_residual_moments`), and add the two arms
    (`bounded_residual_moments_total`). Condition 4 is replaced by centering the covariates in the
    regressors (`Populations.MeanZero.centeredDesign_eq`).
```

## Verification

- `scripts/axcheck.sh Lin2013`: 103 of 103 aliases use only the three standard axioms, none is
  flagged vacuous, and every sequence label has a witness.
- `scripts/check-witness-deps.py` passes for 21 of the 24 witnessed labels. It reports Conditions 1-3,
  whose aliases are structure fields that the index does not record; checked by hand,
  `Witness.conditions` proves them for the example from those fields.
- `tests/test_exact_lin_2013.py`: 14 tests in exact arithmetic. They check the group identities over
  all assignments of a small population, the variance comparisons, the sampling formulas, HC2,
  poststratification, the signed-covariance example, the leading terms of the bias, and the two
  counterexamples on bias (n = 4, 6, 8, 10 and n = 6, 9, 12, 15).
- An independent reviewer re-derived the findings from the source and the supplement's page images.
  The reviewer found the claims of Section 7.3, which the first version of this note had missed,
  the missing strict case of Corollary 1.1, the hypothesis on n/N in Section 4.1, and the two signs
  in the supplement. All are corrected here, and the reviewer checked the corrections.
- A second reviewer translated the 89 tagged statements back from the Lean without seeing the paper:
  62 matched, 10 regularity, 3 extra hypothesis, 5 weaker, 3 counterexample, and 6 side result.
