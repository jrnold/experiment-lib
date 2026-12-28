# Proof check: Deng, Knoblich & Lu, "Applying the Delta Method in Metric Analytics: A Practical Guide with Novel Ideas" (arXiv:1803.06336)

Lean: `ExperimentLib/Papers/DengKnoblichLu/` (namespace `ExperimentLib.DengKnoblichLu`).
Sorry-free; `#print axioms` on every alias in `Paper.lean` shows only `propext`,
`Classical.choice` and `Quot.sound`. Built by the `ExperimentLib.Papers.DengKnoblichLu.+` glob
in `lakefile.toml`. Python mirror: `tests/test_exact_deng_knoblich_lu.py` (exact `Fraction`
enumeration and algebra, floats only for square roots and the Edgeworth checks; 116 tests
pass). Linear: JRN-678. Zotero: `NGEAJV72`.

Source: arXiv v4 (latest on 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/1803.06336/src/delta-arxiv.tex`, licence arXiv
non-exclusive distribution 1.0 (so `formalPapers := .ineligible`). The paper has no numbered
theorems. Its numbered displays are eqs. (1)–(8): (1) the univariate Delta method, (2) Fieller's
interval, (3) the ratio linearization, (4) the Delta-method interval for a percent change, (5)
Donner's cluster variance, (6) the Delta-method cluster variance, (7) the quantile CLT, (8) the
cross-over mean model. It also has Algorithm 1 (Delta method with bias correction) and several
unnumbered claims, which I check below under their section.

Read from: LaTeX source (this backfill read `src/delta-arxiv.tex` and `src/mymacros.sty` on 2026-12-24 to
write the outline; the original check also used the LaTeX source, as the Source line records)

## Summary

The method is sound and the main formulas are right. The Delta-method variance of a ratio metric
(eqs. (3), (4), and (6)), Algorithm 1's variance, Donner's formula (5), the quantile limit (7), the
outer-interval reduction of Section 4, and the GLS formulas of Section 5 all check out. Lean proves
the ratio and percent-change CLTs, the asymptotic coverage of eq. (4) with estimated variances, the
quantile CLT for iid and clustered data, and the coverage of the outer interval. The ratio results
use an exact identity in place of the Taylor remainder: `ȳ/x̄ − μy/μx = (μx/x̄) W(x̄, ȳ)`, where `W`
is the paper's linearization. The same theorem with clusters as the iid unit is eq. (6) and the
unit-of-analysis argument.

I found two moderate errors, eight minor errors, and several nits.

Moderate:

1. **The bias correction has the wrong sign** (Section 2.2 and Algorithm 1). `bc` estimates the bias
   of `Ȳ/X̄`, and the paper adds it. In an exact two-point example the bias is `1/24` without
   correction, `17/216` with Algorithm 1's, and `1/216` with `bc` subtracted. *Lean*
   (`pestAlg_bias_example`, `pestText_bias_example`). Subtracting `bc` repairs the point estimate, but
   in simulation it lowers the coverage of the interval, so it is not advice for the interval.
2. **The Edgeworth interval is wrong in three ways** (Section 2.2). The coefficient is 36 times too
   large, the expansion omits the curvature of `y/x`, and the quantiles are put into the interval
   without inverting the statistic. *Exact Gamma laws, evaluated numerically*; not in Lean.

Minor:

3. The bias correction in the text divides by `(n x̄)²` where Algorithm 1 divides by `n x̄²`. *Lean*.
4. Fieller's interval (2) for the percent change is shifted by `−g/(1 − g)`. *Lean*.
5. Fieller's `g` is printed as `n s_x² t²/x̄²`; it should be `t² s_x²/(n x̄²)`. *Lean*.
6. Section 2.1's interval `Δ̂ ± z_α V̂ar(Δ̂)` should be `Δ̂ ± z_{α/2} √V̂ar(Δ̂)`. *Hand*.
7. Step 5 of the pre-adjusted outer interval drops a `1/√n`, which gives ranks outside the sample.
   *Lean*.
8. Section 3.3's "if and only if" fails in the "only if" direction. *Lean counterexample*.
9. `Σ_X = diag(Σ, Σ)` in Section 5.2 does not follow from random assignment. *Lean example*, and a
   simulation of the paper's own model.
10. Section 1.2 extends asymptotic normality to "any continuous transformation"; differentiability is
    needed. *Lean counterexample*.

Nits: Table 4's variances are ten times smaller than Table 3 implies (finding 11), and the slips in
finding 12.

The post-adjusted interval, and the consistency of the plug-in variance that the pre-adjusted interval
uses, are not proved. The simulations were not replicated in full.

## Paper outline

Written by a backfill on 2026-12-24, after the Lean, from the LaTeX alone.

```yaml
estimand: "the percent change Delta% = (mu_y - mu_x)/mu_x; also Delta = mu_y - mu_x, the cluster-level ratio mean bar Y = bar S / bar N, the quantile F^{-1}(p), and the cross-over effect Delta"
settings:
  two-groups:
    random: "the observations X_i and Y_i"
    fixed: "the means, variances, and covariance, and n"
    law: "i.i.d. sampling from a superpopulation; asymptotics in n"
    results: ["Equation (1)", "Section 2.1, variance of the difference", "Section 2.1, confidence interval", "Equation (2)", "Equation (3)", "Equation (4)", "Section 2.2, Edgeworth expansion", "Section 2.2, bias correction", "Algorithm 1"]
  clusters:
    random: "cluster parameters, sizes, and observations (mu_i, sigma_i, N_i, Y_ij)"
    fixed: "the number of clusters K and the law of the cluster triple"
    law: "two-level i.i.d. sampling; asymptotics in K"
    results: ["Equation (5)", "Section 3.2, ratio representation", "Equation (6)", "Section 3.3, weighted and unweighted means"]
  quantiles:
    random: "the observations X_i, i.i.d. or clustered"
    fixed: "p, F, and the quantile F^{-1}(p)"
    law: "i.i.d. from F with density f, then clusters as in Section 3; asymptotics in n"
    results: ["Equation (7)", "Section 4.2, outer confidence interval", "Section 4.2, pre-adjustment step 5"]
  within-subject:
    random: "presence indicators and values (I_it, X_it), and the random split into two groups"
    fixed: "the parameters theta and the covariance Sigma"
    law: "users i.i.d. with an unspecified missingness mechanism; asymptotics in the number of users"
    results: ["Section 5.2, data augmentation", "Equation (8)"]
  simulations:
    random: "simulated data sets"
    fixed: "the data-generating parameters of each study"
    law: "Monte Carlo under the models of Sections 2.3, 3.3, 4.3 and 5.3"
    results: ["Simulations"]
results:
  - label: "Section 1.2, central limit theorem"
    kind: "assumption"
    source: "cited: VanderVaart2000 (no theorem number given)"
    statement: |
      Let $X_1, \ldots, X_n$ be $n$ i.i.d. observations with finite mean $\mu$ and variance $\sigma^2 > 0.$ We let $\bar X$ denote the sample average, then as the sample size $n \rightarrow \infty,$ in distribution

      $$
      \sqrt{n}(\bar X -\mu) /\sigma \rightarrow N(0, 1).
      $$
      A common application of the central limit theorem is to construct the $100(1-\alpha)\%$ confidence interval of $\mu$ as
      $
      \bar{X} \pm z_{\alpha/2} \sigma/\sqrt{n},
      $
      where $z_{\alpha/2}$ is the $(\alpha / 2)$th quantile for $N(0, 1).$ This is arguably one of the most influential results of asymptotic statistics used in almost all scientific fields whenever an estimate with error bars is presented.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 2.1, two-group setting"
    kind: "assumption"
    source: "own"
    statement: |
      For illustration, let $X_1, \ldots, X_n$ be i.i.d. observations from the control group with mean $\mu_x$ and variance $\sigma_x^2,$  $Y_1, \ldots, Y_n$ i.i.d. observations from the treatment group with mean $\mu_y$ and variance $\sigma_y^2,$ and $\sigma_{xy}$ the covariance\footnote{For A/B testing where the treatment and control groups are independently sampled from a super population, $\sigma_{xy} = 0.$} between $X_i$'s and $Y_j$'s. Let $\bar X = \sum_{i=1}^n X_i / n$ and $\bar Y = \sum_{i=1}^n Y_i / n$ be two measurements of the same metric from the treatment and control groups, respectively, and their difference $\hat \Delta = \bar Y - \bar X$ is an unbiased estimate of the ATE $\Delta = \mu_y - \mu_x.$
    inherits: []
    depends_on: []
    readings:
      - choice: "The text defines sigma_xy as the covariance between the X_i and the Y_j, without saying which pairs covary."
        reading: "The pairs (X_i, Y_i) are i.i.d. with Cov(X_i, Y_i) = sigma_xy, and Cov(X_i, Y_j) = 0 for i != j."
        evidence: "The displayed Var(hat Delta) = (sigma_y^2 + sigma_x^2 - 2 sigma_xy)/n holds under this reading and not if every pair (i, j) has covariance sigma_xy."
      - choice: "X is first called the control group and Y the treatment group, then \"bar X and bar Y ... from the treatment and control groups, respectively\"."
        reading: "X is control and Y is treatment."
        evidence: "The first sentence and hat Delta = bar Y - bar X as the estimate of mu_y - mu_x fix it."
  - label: "Section 2.1, percent change"
    kind: "definition"
    source: "own"
    statement: |
      Instead, we focus on the \emph{relative} difference or percent change $\Delta\% = ( \mu_y-\mu_x ) / \mu_x,$ estimated by

      $\hat \Delta\% = (\bar Y - \bar X) / \bar X.$
    inherits: ["Section 2.1, two-group setting"]
    depends_on: []
    readings:
      - choice: "Division by mu_x and by bar X."
        reading: "mu_x != 0, and the estimate is read on bar X != 0."
        evidence: "The ratio is undefined otherwise."
  - label: "Equation (1)"
    kind: "result"
    source: "cited: textbook Delta method (rudin1964principles for the Taylor expansion; no theorem number given)"
    statement: |
      While an influential result, the central limit theorem in its basic form only applies to the average of i.i.d. random variables, and in practice our metrics are often more complex. To enjoy the blessing of big data, we employ the Delta method, which extends the normal approximations from the central limit theorem broadly. For illustration we only review the uni-variate case. For any random variable $T_n$ (the subscript indicates its dependency on $n,$ e.g., sample average) and constant $\theta$ such that
      $
      \sqrt{n}(T_n - \theta) \rightarrow N(0, 1)
      $
      in distribution as $n \rightarrow \infty,$ the Delta method allows us to extend its asymptotic normality to any continuous transformation $\phi(T_n).$ To be more specific, by using the fact that
      $T_n-\theta = O(1/\sqrt{n})$ and the first order Taylor expansion \citep{rudin1964principles}
      \begin{equation}
      \label{eq:dm}
      \phi(T_n)-\phi(\theta) = \phi'(\theta)(T_n-\theta) + O\{(T_n-\theta)^2\},
      \end{equation}
      we have in distribution
      $$
      \sqrt{n}
      \left\{
      \phi(T_n)-\phi(\theta)
      \right\}
      \rightarrow N
      \left\{
      0, \phi'(\theta)^2
      \right\}.
      $$
    inherits: []
    depends_on: []
    readings:
      - choice: "phi is called \"any continuous transformation\" while the display uses phi'."
        reading: "phi is differentiable at theta, with the quadratic remainder as printed."
        evidence: "The first-order Taylor expansion and the limit variance phi'(theta)^2 need it."
  - label: "Section 2.1, variance of the difference"
    kind: "result"
    source: "own"
    statement: |
      Because both $\bar X$ and $\bar Y$ are approximately normally distributed, their difference $\hat \Delta$ also follows an approximate normal distribution with mean $\Delta$ and variance

      $$
      \var( \hat \Delta) = ( \sigma_y^2 + \sigma_x^2 -2\sigma_{xy} ) / n.
      $$
    inherits: ["Section 2.1, two-group setting"]
    depends_on: []
    readings: []
  - label: "Section 2.1, confidence interval"
    kind: "result"
    source: "own"
    statement: |
      Consequently, the well-known 100(1-$\alpha$)\% confidence interval of $\Delta$ is
      $
      \hat \Delta \pm z_\alpha\times \widehat{\var}(\hat \Delta),
      $
      where $\widehat{\var}(\hat \Delta)$ is the finite-sample analogue of $\var(\hat \Delta),$ and can be computed using the sample variances and covariance of the treatment and control observations, denoted as $s_y^2,$ $s_x^2$ and $s_{xy}$ respectively.
    inherits: ["Section 2.1, two-group setting"]
    depends_on: ["Section 2.1, variance of the difference", "Section 1.2, central limit theorem"]
    readings: []
  - label: "Equation (2)"
    kind: "result"
    source: "cited: fieller1940biological, fieller1954some (no theorem number given)"
    statement: |
      To be specific, let $t_r(\alpha)$ denote the $(1-\alpha)$th quantile for the $t-$distribution with degree of freedom $r,$ and

      $
      g = n s_x^2 t_{\alpha / 2}^2(r) / \bar X^2,
      $
      then Fieller's interval of $\Delta\%$ is
      \begin{equation}
      \label{eq:fieller}
      \begin{split}
      \frac{1}{1-g}
      &\Bigg\{
      \frac{\bar Y}{\bar X} - 1
      -
      \frac{g s_{xy}}{s_x^2} \\
      &\pm
      \frac{t_{\alpha/2}(r)}{\sqrt{n} \bar X}
      \sqrt{
      s_y^2 - 2\frac{\bar Y}{\bar X}s_{xy} + \frac{\bar Y^2}{\bar X^2}s_x^2
      -
      g
      \left(
      s_y^2 - \frac{s_{xy}^2}{s_x^2}
      \right)
      }
      \Bigg\}
      \end{split}
      \end{equation}
    inherits: ["Section 2.1, two-group setting", "Section 2.1, percent change"]
    depends_on: []
    readings:
      - choice: "The degrees of freedom r are not given."
        reading: "r is the degrees of freedom of the variance estimate; the large-sample use takes t_{alpha/2}(r) to z_{alpha/2}."
        evidence: "The paragraph after equation (4) says t_{alpha/2}(r) -> z_{alpha/2}."
      - choice: "t_r(alpha) is the (1 - alpha)th quantile, so t_{alpha/2}(r) is the upper alpha/2 point."
        reading: "t = t_{alpha/2}(r) > 0."
        evidence: "The definition before the display."
  - label: "Equation (3)"
    kind: "result"
    source: "own"
    statement: |
      The Delta method provides a more intuitive alternative solution. Although they can be found in classic textbooks such as \citep{casella2002statistical}, this paper (as a practical guide) still provides all the relevant technical details. We let $T_n = (\bar Y, \bar X)$, $\theta = (\mu_y, \mu_x)$ and $\phi(x,y) = y / x.$ A multi-variate analogue of \eqref{eq:dm} suggests that

      $
      \phi(T_n)-\phi(\theta) \approx \nabla\phi(\theta) \cdot (T_n-\theta),
      $
      which implies that
      \begin{equation}
      \label{eq:taylor-expansion}
      \frac{Y}{X} - \frac{\mu_y}{\mu_x}
      \approx
      \frac{1}{\mu_x}(\bar Y - \mu_y) - \frac{\mu_y}{\mu_x^2}(\bar X - \mu_x)
      \end{equation}
      For $i = 1, \ldots, n,$ let
      $
      W_i =  Y_i / \mu_x - \mu_y X_i / \mu_x^2,
      $
      which are also i.i.d. observations. Consequently, we can re-write \eqref{eq:taylor-expansion} as
      $
      \bar Y / \bar X - \mu_y / \mu_x
      \approx
      \sum_{i=1}^n  W_i / n,
      $
    inherits: ["Section 2.1, two-group setting"]
    depends_on: []
    readings:
      - choice: "The left side of the display is written Y/X without bars."
        reading: "The left side is bar Y / bar X - mu_y / mu_x."
        evidence: "The next display repeats it with bars."
      - choice: "The approximation sign gives no error term."
        reading: "The right side is the first-order term, equal to the mean of the W_i."
        evidence: "The text rewrites it as sum_i W_i / n."
      - choice: "The text sets T_n = (bar Y, bar X) and phi(x, y) = y/x, which do not match in argument order."
        reading: "phi is the ratio of the Y coordinate to the X coordinate."
        evidence: "The display fixes it."
  - label: "Equation (4)"
    kind: "result"
    source: "own"
    statement: |
      leading to the Delta method based confidence interval
      \begin{equation}
      \label{eq:Deltaratio}
      \underbrace{
      \vphantom
      {
      \frac{z_{\alpha/2}}{\sqrt{n}\bar X}
      \sqrt{
      s_y^2
      - 2 \frac{\bar Y}{\bar X}s_{xy}
      + \frac{\bar Y^2}{\bar X^2}s_x^2
      }
      }
      \frac{\bar Y}{\bar X} - 1
      }_{\textrm{point estimate}}
      \pm
      \underbrace{
      \frac{z_{\alpha/2}}{\sqrt{n}\bar X}
      \sqrt{
      s_y^2
      - 2 \frac{\bar Y}{\bar X}s_{xy}
      + \frac{\bar Y^2}{\bar X^2}s_x^2
      }
      }_{\textrm{uncertainty quantification}}
      \end{equation}
      \eqref{eq:Deltaratio} is easier to implement than \eqref{eq:fieller}, and is in fact the limit of \eqref{eq:fieller} in the large sample case, because as $n \rightarrow \infty,$ we have

      $
      t_{\alpha/2}(r) \to z_{\alpha/2},
      $
      $
      g \to 0,
      $
      and
      $
      \var(\bar X)\sim O(1/n).
      $

      Although Fieller's confidence interval can be more accurate for small samples \citep{hirschberg2010geometric}, this benefit appears rather limited for big data.
    inherits: ["Section 2.1, two-group setting", "Section 2.1, percent change"]
    depends_on: ["Equation (3)", "Equation (2)", "Section 1.2, central limit theorem"]
    readings:
      - choice: "Coverage is claimed with no stated mode."
        reading: "sqrt(n)(bar Y / bar X - mu_y / mu_x) converges in distribution to N(0, (sigma_y^2 - 2 R sigma_xy + R^2 sigma_x^2)/mu_x^2), R = mu_y / mu_x, and the interval is its plug-in."
        evidence: "Section 2.2 derives it from the central limit theorem and the linearization."
  - label: "Section 2.2, Edgeworth expansion"
    kind: "result"
    source: "cited: hall2013bootstrap, boos2000large (no theorem number given)"
    statement: |
      Moreover, the Delta method can also be easily extended for a better approximation by using Edgeworth expansion \citep{hall2013bootstrap,boos2000large}. To be more specific, \eqref{eq:taylor-expansion} suggests that in distribution

      $
      \sqrt{n}
      \left(
      \bar Y / \bar X - \mu_y / \mu_x
      \right)
      / \sigma_w
      \rightarrow
      \nu,
      $
      whose cumulative distribution function
      $$
      F(t) = \Phi(t) - 6n^{-1/2}\kappa_w(t^2-1)\phi(t)
      $$

      contains a correction term in addition to $\Phi(t),$ the cumulative distribution function of the standard normal, and $\kappa_w$, the skewness of the $W_i$'s. By simply replacing the terms ``$\pm z_{\alpha/2}$'' in \eqref{eq:Deltaratio} with $\nu_{\alpha / 2}$ and $\nu_{1 - \alpha / 2},$ the $(\alpha / 2)$th and $(1 - \alpha / 2)$th quantiles of $\nu,$ respectively, we obtain the corresponding Edgeworth expansion based confidence interval.
    inherits: ["Section 2.1, two-group setting"]
    depends_on: ["Equation (3)", "Equation (4)"]
    readings: []
  - label: "Section 2.2, bias correction"
    kind: "result"
    source: "own"
    statement: |
      Finally, we can add a second-order bias correction term

      $
      ( \bar Y s_x^2 / \bar X - s_{xy}) / (n \bar X)^2
      $
      to the point estimate in \eqref{eq:Deltaratio}; the same correct term can be applied to the Edgeworth expansion based interval.
    inherits: ["Section 2.1, two-group setting"]
    depends_on: ["Equation (4)"]
    readings: []
  - label: "Algorithm 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{algorithm}
      \small
         \caption{\small Confidence interval for ratio: Delta method + bias correction}
          \begin{algorithmic}[1]
            \Function{deltaci}{$X = X_1, \ldots, X_n; Y_1, \ldots, Y_n;$ $\alpha = 0.05$}

              \State $\bar X = \textrm{mean}(X);$ $\bar Y = \textrm{mean}(Y);$
              \State $s_x^2 = \textrm{var}(X);$ $s_y^2 = \textrm{var}(Y);$ $s_{xy} = \textrm{cov}(X,Y);$

              \State bc =  $\bar Y / \bar X^3 \times s_x^2 / n - 1/\bar X^2 \times s_{xy}/ n$ \Comment{bias correction term}
              \State pest = $\bar Y / \bar X - 1$ + bc \Comment{point estimate}
              \State vest = $s_y^2 / \bar X^2 - 2 \times \bar Y / \bar X^3 * s_{xt} + \bar Y^2 / \bar X^4 * s_x^2$

              \State return: $\textrm{pest} \pm z_{1-\alpha/2} \times \sqrt{\textrm{vest} / n}$ \Comment{$100(1-\alpha)$ confidence interval}
             \EndFunction

      \end{algorithmic}
      \label{algo:delta-bc}
      \end{algorithm}
    inherits: ["Section 2.1, two-group setting", "Section 2.1, percent change"]
    depends_on: ["Equation (4)", "Section 2.2, bias correction"]
    readings:
      - choice: "The divisor of var and cov is not stated."
        reading: "s_x^2, s_y^2 and s_xy are sample moments of paired observations; either divisor, n or n - 1."
        evidence: "Section 2.1 calls them sample variances and covariance; no displayed identity depends on the divisor."
      - choice: "vest uses s_{xt}, which is not defined."
        reading: "s_{xt} is s_{xy}."
        evidence: "Line 3 of the algorithm defines s_{xy}, and equation (4) has it in this place."
  - label: "Section 3.1, cluster model"
    kind: "assumption"
    source: "own"
    statement: |
      We consider two average metrics\footnote{Pedantically, they are two measurements of the same metric. We often use metric to refer to both the metric itself (e.g. revenue-per-user) and measurements of the metric (e.g. revenue-per-user of the treatment group) and this distinction would be clear in the context.} of the treatment and control groups, assumed to be independent. Without loss of generality, we only focus on the treatment group with $K$ clusters. For $i = 1, \ldots, K,$ the $i$th cluster contains $N_i$ analysis unit level observations $Y_{ij}$ ($j=1,\dots,N_i$). Then the corresponding average metric is

      $
      \bar{Y} = \sum_{i,j}Y_{ij} \big/ \sum_i N_i.
      $
      We assume that within each cluster the observations $Y_{ij}$'s are i.i.d. with mean $\mu_i$ and variance $\sigma_i^2$, and across clusters $(\mu_i,\sigma_i,N_i)$ are also i.i.d.
    inherits: []
    depends_on: []
    readings:
      - choice: "N_i is called part of the i.i.d. triple and also fixed in the within-cluster statement."
        reading: "Given (mu_i, sigma_i, N_i), the Y_ij, j = 1..N_i, are i.i.d. with mean mu_i and variance sigma_i^2; the triples are i.i.d. across i."
        evidence: "The text states i.i.d. within cluster and i.i.d. triples across clusters."
  - label: "Equation (5)"
    kind: "result"
    source: "cited: donner1987statistical, klar2001current (no theorem number given)"
    statement: |
      Under strict assumptions, closed-form solutions for this problem exist \cite{donner1987statistical,klar2001current}. For example, when $N_i = m$ and $\sigma_i^2 = \sigma^2$ for all $i,$

      \begin{equation}
      \label{eq:donner}
          \var(\bar{Y}) = \frac{\sigma^2+\tau^2}{Km}\{1+(m-1)\rho\},
      \end{equation}
      where $\tau^2 = \var(\mu_i)$ is the \emph{between-cluster} variance and $\rho = \tau^2 / (\sigma^2+\tau^2)$ is the \emph{coefficient of intra-cluster correlation}, which quantifies the contribution of between-cluster variance to the total variance. To facilitate understanding of the variance formula \eqref{eq:donner}, two extreme cases are worth mentioning:
      \begin{enumerate}

      \item If $\sigma=0,$ then for each $i=1,\dots,K$ and all $j = 1, \ldots, N_i,$ $Y_{ij} = \mu_i.$ In this case, $\rho=1$ and $\var(\bar{Y})=\tau^2/K;$

      \item If $\tau=0$, then $\mu_i = \mu$ for all $i=1, \ldots, K,$ and therefore the observations $Y_{ij}$'s are in fact i.i.d. In this case, $\rho=0$ and \eqref{eq:donner} reduces to $\var(\bar{Y})=\sigma^2/(Km)$.

      \end{enumerate}
    inherits: ["Section 3.1, cluster model"]
    depends_on: []
    readings:
      - choice: "Var(bar Y) with random cluster means."
        reading: "N_i = m and sigma_i^2 = sigma^2 for all i, so Cov(Y_ij, Y_i'j') = 1{i = i'}(tau^2 + 1{j = j'} sigma^2), and the variance is unconditional over mu_i."
        evidence: "tau^2 = Var(mu_i) appears in the formula."
  - label: "Section 3.2, ratio representation"
    kind: "result"
    source: "own"
    statement: |
      On the contrary, the Delta method solves the problem directly from the metric definition. Re-write $\bar Y$ into

      $
      \sum_i (\sum_j Y_{ij}) / \sum_i N_i.
      $
      Let $S_i = \sum_j Y_{ij}$, and divide both the numerator and denominator by $K$,
      $$
      \bar{Y} = \frac{\sum_i S_i / K}{\sum_i N_i /K} = {\bar S}/{\bar N}.
      $$

      Albeit not an average of i.i.d. random variables, $\bar{Y}$ is a ratio of two averages of i.i.d. randomization unit level quantities \citep{Deng:2017}.
    inherits: ["Section 3.1, cluster model"]
    depends_on: []
    readings: []
  - label: "Equation (6)"
    kind: "result"
    source: "own"
    statement: |
      Therefore, by following \eqref{eq:taylor-expansion} in Section \ref{subsec:ratiometrics},

      \begin{align}
      \label{eq:varratio2}
      \var(\bar{Y})
      & \approx \frac{1}{K\mu_N^2}
      \left(
      \sigma_S^2 - 2\frac{\mu_S}{\mu_N} \sigma_{SN} + \frac{\mu_S^2}{\mu_N^2} \sigma_N^2
      \right).
      \end{align}

      Therefore, the variance of $\bar Y$ depends on the variance of a centered version of $S_i$ (by a multiple of $N_i$, not the constant $\e(S_i)$ as typically done). Intuitively, both the variance of the cluster size $N_i,$ and of the within-cluster sum of observations $S_i = \sum_j Y_{ij},$ contribute to \eqref{eq:varratio2}. In particular, $\sigma_N^2 = \var{N_i}$ is an important contributor of the variance of $\bar Y,$ leading to a practical recommendation for the experimenters -- it is desirable to make the cluster sizes homogeneous; otherwise it can be difficult to detect small treatment effects due to low statistical power.
    inherits: ["Section 3.1, cluster model"]
    depends_on: ["Section 3.2, ratio representation", "Equation (3)"]
    readings:
      - choice: "The approximation sign for Var(bar Y)."
        reading: "The right side is 1/K times the variance of the limit of sqrt(K)(bar S / bar N - mu_S / mu_N) as K grows, with mu_N != 0."
        evidence: "It is obtained from the linearization of equation (3), a large-sample approximation."
  - label: "Section 3.3, weighted and unweighted means"
    kind: "result"
    source: "own"
    statement: |
      This is different from the metrics defined as simple average of $Y_{ij}$ in the way that in the former all clusters are equally weighted and in the latter case bigger clusters have more weight. The two definitions will be the same if and only if either there is no heterogeneity, i.e. per-cluster means $\mu_i$ are all the same, or all clusters have the same size.
    inherits: ["Section 3.1, cluster model"]
    depends_on: []
    readings:
      - choice: "\"Either ... or\" with \"if and only if\"."
        reading: "sum_i mu_i N_i / sum_i N_i = sum_i mu_i / K holds iff all mu_i are equal or all N_i are equal."
        evidence: "The sentence states both directions."
  - label: "Section 4.1, quantile setting"
    kind: "assumption"
    source: "own"
    statement: |
      Suppose we have $n$ i.i.d. observations $X_1,\dots,X_n,$ generated by a cumulative distribution function $F(x) = P(X\le x)$ and a density function $f(x)$\footnote{We do not consider cases when $X$ has discrete mass, and $F$ will have jumps. In this case the quantile can take many values and is not well defined. In practice this case can be seen as continuous case with some discrete correction.}. The theoretical $p$th quantile for the distribution $F$ is defined as $F^{-1}(p)$. Let

      $
      X_{(1)}, \dots, X_{(n)}
      $

      be the ascending \emph{ordering} of the original observations. The sample quantile at $p$ is $X_{(np)}$ if $np$ is an integer. Otherwise, let $\lfloor np\rfloor$ be the floor of $np$, then the sample quantile can be defined as any number between $X_{(\lfloor np\rfloor)}$ and $X_{(\lfloor np\rfloor +1)}$ or a linear interpolation of the two\footnote{When p is 0.5, the 50\% quantile, or median, is often defined as the average of the middle two numbers if we have even number of observations.}. For simplicity here we use $X_{(\lfloor np\rfloor)},$ which will not affect any asymptotic results. It is a well-known fact that, if $X_1, \ldots, X_n$ are i.i.d. observations, following the central limit theorem and a rather straightforward application of the Delta method, the sample quantile is approximately normal \citep{casella2002statistical, VanderVaart2000}:
    inherits: []
    depends_on: []
    readings:
      - choice: "The sample quantile is allowed to be any value between two order statistics."
        reading: "The sample quantile is X_(floor(np))."
        evidence: "The text says it uses this for simplicity."
  - label: "Equation (7)"
    kind: "result"
    source: "cited: casella2002statistical, VanderVaart2000 (no theorem number given)"
    statement: |
      It is a well-known fact that, if $X_1, \ldots, X_n$ are i.i.d. observations, following the central limit theorem and a rather straightforward application of the Delta method, the sample quantile is approximately normal \citep{casella2002statistical, VanderVaart2000}:

      \begin{equation}
      \label{eq:quantileclt}
      \sqrt{n}
      \left\{
      X_{\lfloor np\rfloor} - F^{-1}(p)
      \right\}
      \rightarrow
      N
      \left[
      0, \frac{\sigma^2}{f \left\{F^{-1}(p)\right\}^2}
      \right],
      \end{equation}
      where
      $
      \sigma^2 = p(1-p).
      $
      However, unfortunately, in practice we rarely have i.i.d. observations. A common scenario is in search engine performance telemetry, where we receive an observation (e.g., page loading time) for each server request or page-view, while randomization is done at a higher level such as device or user. This is the same situation we have seen in Section~\ref{sec:cluster}, where $X_i$ are clustered. To simplify future notations, we let
      $
      Y_i = I \{ X_i \le F^{-1}(p) \},
      $
      where $I$ is the indicator function. Then \eqref{eq:varratio2} can be used to compute $\var(\bar Y)$, and \eqref{eq:quantileclt} holds in the clustered case with $\sigma^2 = n \var(\bar Y)$. This generalizes the i.i.d. case where $n\var(\bar Y) = p(1-p)$. Note that the Delta method is  instrumental in proving \eqref{eq:quantileclt} itself, but a rigorous proof involves a rather technical last step that is beyond our scope. A formal proof can be found in \citep{VanderVaart2000}.
    inherits: ["Section 4.1, quantile setting"]
    depends_on: ["Equation (6)", "Section 1.2, central limit theorem"]
    readings:
      - choice: "The display writes X_{floor(np)} without parentheses."
        reading: "It is the order statistic X_(floor(np))."
        evidence: "The preceding paragraph defines the sample quantile so."
      - choice: "No condition on f at the quantile is stated."
        reading: "f(F^{-1}(p)) > 0 with f continuous there, and 0 < p < 1."
        evidence: "The limit variance divides by f(F^{-1}(p))^2."
  - label: "Section 4.2, outer confidence interval"
    kind: "result"
    source: "cited: krewski1976distribution, meyer1987outer (no theorem number given); the clustered extension is the paper's own"
    statement: |
      One such method is called outer confidence interval (outer CI) \citep{krewski1976distribution,meyer1987outer}, which produces a closed-form formula for quantile confidence intervals using combinatorial arguments. Recall that

      $
      Y_i = I \{X_i \le F^{-1}(p) \}
      $
      and $\sum Y_i$ is the count of observations no greater than the quantile. In the aforementioned i.i.d. case, $\sum Y_i$ follows a binomial distribution. Consequently, when $n$ is large
      $
      \sqrt{n}(\bar Y-p) \approx N(0, \sigma^2)
      $
      where $\sigma^2 = p(1-p)$. If the quantile value
      $
      F^{-1}(p) \in [X_{(r)},X_{(r+1)}),
      $
      then $\bar Y = r/n$. The above equation can be inverted into a $100(1-\alpha)\%$ confidence interval for $r/n:$ $p \pm z_{\alpha/2}\sigma/\sqrt{n}$. This means with 95\% probability the true percentile is between the lower rank $L = n(p-z_{\alpha/2}\sigma/\sqrt{n})$ and upper rank $U = n(p+z_{\alpha/2}\sigma/\sqrt{n})+1$!

      The traditional outer CI depends on $X_i$ being i.i.d. But when there are clusters, $\sigma^2/n$ instead of being $p(1-p)/n$ simply takes a different formula \eqref{eq:varratio2} by the Delta method and the result above still holds. Hence the confidence interval for a quantile can be computed in the following steps:

      \begin{enumerate}
          \item fetch the quantile $X_{(\lfloor np\rfloor)}$
          \item compute $Y_i = I \{X_i \le X_{(\lfloor np\rfloor)}$\}
          \item compute $\mu_S$, ${\mu_N}$, $\sigma_S^2$, $\sigma_{SN}$, $\sigma_N^2$
          \item compute $\sigma$ by setting $\sigma^2/n$ equal to the result of equation~\eqref{eq:varratio2}
          \item compute $L,U = n(p \pm z_{\alpha/2}\sigma)$
          \item fetch the two ranks $X_{(L)}$ and $X_{(U)}$
      \end{enumerate}

      We call this outer CI with pre-adjustment.

      Along this line of thoughts, to make the algorithm more efficient, we noticed that \eqref{eq:quantileclt} also implies that the change from $X_i$ being i.i.d. to clustered only requires an adjustment to the numerator $\sigma$, which is a simple re-scaling step, and the correction factor does not depend on the unknown density function $f$ in the denominator. If the outer CI were to provide a good confidence interval in i.i.d. case, a re-scaled outer CI with the same correction term should also work for the clustered case, at least when $n$ is large. This leads to the outer CI with post-adjustment algorithm:

      \begin{enumerate}
          \item compute $L,U = n(p \pm z_{\alpha/2}\sqrt{p(1-p)/n})$
          \item fetch $X_{(\lfloor np\rfloor)}$, $X_{(L)}$ and $X_{(U)}$
          \item compute $Y_i = I \{X_i \le X_{(\lfloor np\rfloor)}$\}
          \item compute $\mu_S$, ${\mu_N}$, $\sigma_S^2$, $\sigma_{SN}$, $\sigma_N^2$
          \item compute $\sigma$ by setting $\sigma^2/n$ equal to the result of equation~\eqref{eq:varratio2}
          \item compute the correction factor $\sigma / \sqrt{p(1-p)}$ and apply it to $X_{(L)}$ and $X_{(U)}$
      \end{enumerate}
    inherits: ["Section 4.1, quantile setting"]
    depends_on: ["Equation (6)", "Equation (7)"]
    readings:
      - choice: "Whether the interval between the two order statistics is closed, and whether U carries the + 1."
        reading: "The covered event is X_(L) <= F^{-1}(p) < X_(U), with integer ranks in 1..n."
        evidence: "The display after \"can be inverted\" uses U = n(p + z sigma / sqrt n) + 1 and [X_(r), X_(r+1)); the two algorithms omit the + 1."
  - label: "Section 4.2, pre-adjustment step 5"
    kind: "result"
    source: "own"
    statement: |
      \item compute $\sigma$ by setting $\sigma^2/n$ equal to the result of equation~\eqref{eq:varratio2}
          \item compute $L,U = n(p \pm z_{\alpha/2}\sigma)$
    inherits: ["Section 4.1, quantile setting"]
    depends_on: ["Section 4.2, outer confidence interval"]
    readings: []
  - label: "Section 5.2, augmented data"
    kind: "definition"
    source: "own"
    statement: |
      We present a novel idea using the Delta method after \emph{data augmentation} without the need of modeling the missing data mechanism. Specifically, we use an additional indicator for the presence/absence status of a user in each period $t$. For user $i$ in period $t,$ let $I_{it} = 1$ if user $i$ appears in period $t$, and $0$ otherwise. For each user $i$ in period $t$, instead of one scalar metric value $(X_{it})$, we augment it to a vector $(I_{it}, X_{it})$. When $I_{it}=0$, i.e. user is missing, we define $X_{it}=0$. Under this simple augmentation, the metric value $\bar{X}_t$, taking the average over those non-missing measurements in period $t$, is the same as $\sum_i X_{it} / \sum_i I_{it}!$ In this connection,
    inherits: []
    depends_on: []
    readings:
      - choice: "bar X_t names both the metric over present users and the augmented mean over all users."
        reading: "In the ratio bar X_t / bar I_t, bar X_t = sum_i X_it / n and bar I_t = sum_i I_it / n over all n users appearing in any period, and the metric is the ratio."
        evidence: "The footnote and the sentence after the display divide both sums by the total number of users."
  - label: "Section 5.2, data augmentation"
    kind: "result"
    source: "own"
    statement: |
      Under this simple augmentation, the metric value $\bar{X}_t$, taking the average over those non-missing measurements in period $t$, is the same as $\sum_i X_{it} / \sum_i I_{it}!$ In this connection,

      \begin{equation*}
      \cov(\bar{X}_t, \bar{X}_{t^\prime}) = \cov\left(\frac{\sum_i X_{it}}{\sum_i I_{it}},\frac{\sum_{i} X_{it^\prime}}{\sum_i I_{it^\prime}}\right) = \cov\left( \frac{\bar{X}_t}{\bar{I}_t}, \frac{\bar{X}_{t^\prime}}{\bar{I}_{t^\prime}} \right)
      \end{equation*}
      where the last equality is by dividing both numerator and denominator by the same total number of users who have appeared in any of the two periods.\footnote{Actually, if there are more than two period, we can either use only users appeared in any of the two periods, or users appeared in any of all the periods. It is mathematically the same thing if we added more users and then treat them as not appeared in $I$ and $X$, i.e. $\bar{X}_t$ remains the same.} Thanks to the central limit theorem, the vector $(\bar{I}_t,\bar{X}_t,\bar{I}_{t^\prime},\bar{X}_{t^\prime})$ is also asymptotically (multivariate) normal with covariance matrix $\Sigma$, which can be estimated using sample variance and covariance because there is \emph{no missing data} after augmentation. In Section~\ref{sec:pDelta} we already applied the Delta method to compute the variance of a ratio of metrics by taking the first order Taylor expansion. Here, we can expand the two ratios to their first order linear form
      $
      (\bar{X}_t-\mu_{X_t}) / \mu_{I_t}
      -
      \mu_{X_t}(\bar{I}_t - \mu_{I_t}) / \mu_{I_t}^2,
      $
      where $\mu_X$ and $\mu_I$ are the means of $X$ and $I$ and the expansion for $t'$ is similar. $\cov(\bar{X}_t,\bar{X}_{t'})$ can then be computed using $\Sigma$.
    inherits: ["Section 5.2, augmented data"]
    depends_on: ["Equation (3)"]
    readings:
      - choice: "Cov of two ratios is written with an equals sign and then computed by linearization."
        reading: "Cov(bar X_t, bar X_t') is approximated by the covariance of the two first-order linear forms, computed from the covariance matrix Sigma of the four means."
        evidence: "The text says to expand the two ratios to first order and compute using Sigma."
      - choice: "Independence across users is not stated."
        reading: "The vectors (I_it, X_it, I_it', X_it') are i.i.d. across users with mu_{I_t} != 0."
        evidence: "The central limit theorem and sample covariances are applied to them."
  - label: "Section 5.2, cross-over design"
    kind: "assumption"
    source: "own"
    statement: |
      We can apply this to the general case of a within-subject study. Without loss of any generality and with the benefit of a concrete solution, we only discuss a cross-over design here. Other designs including more periods are the same in principle. In a cross-over design, we have two groups I and II. For group I, we assign them to the treatment for the first period and control for the second. For group II, the assignment order is reversed. We often pick the two groups using random selection, so each period is an A/B test by itself.

      Let $\bar{X}_{it}, i=1,2, t=1,2$ be the metric for group $i$ in period $t$. Let $\bX = (\bar{X}_{11},\bar{X}_{12},\bar{X}_{21},\bar{X}_{22})$. We know
      $
      \bX \sim N (\bmu, \Sigma_\bX)
      $
      for a mean vector $\bmu$ and covariance matrix $\Sigma_\bX$. $\Sigma_\bX$ has the form $\text{diag}(\Sigma, \Sigma)$ since the two groups are independent with the same distribution. With the help of the Delta method, we can estimate $\Sigma$ from the data and treat it as a constant covariance matrix (hence $\Sigma_\bX$). Our model concerns the mean vector $\bmu(\btheta)$ using other parameters which represent our interest. In a cross-over design, $\btheta = (\theta_1, \theta_2, \Delta)$ where the first two are baseline means for the two periods and our main interest is the treatment effect $\Delta$. (We assume there is no treatment effect for group I carried over to the 2nd period. To study carry over effect, a more complicated design needs to be employed.) In this parameterization,
      \begin{equation}\label{eq:comodel}
      \bmu(\btheta) = (\theta_1+\Delta, \theta_2, \theta_1, \theta_2+\Delta)\ .
      \end{equation}
    inherits: ["Section 5.2, augmented data"]
    depends_on: ["Section 5.2, data augmentation"]
    readings:
      - choice: "bar X is said to be normal."
        reading: "bar X is approximately N(mu, Sigma_X) for large samples, with Sigma_X = diag(Sigma, Sigma) invertible and treated as known."
        evidence: "The text says Sigma is estimated and treated as constant."
  - label: "Equation (8)"
    kind: "result"
    source: "own"
    statement: |
      The maximum likelihood estimator and Fisher information theory \citep{VanderVaart2000} paved a general way for us to estimate $\btheta$ as well as the variance of the estimators for various mean vector models. For example, if we want to model the relative change directly, we just need to change the addition of $\Delta$ into multiplication of $(1+\Delta)$. Notice the model we are fitting here is very small, almost a toy example from a text book. All the heavy lifting is in computing $\Sigma_\bX$ which is dealt with by the Delta method where all computations are trivially distributed. When $\bmu(\btheta) = M \btheta$ is linear as in the additive cross-over model above,
      $
      \hat{\btheta} = (M^T\Sigma_\bX^{-1}M)^{-1}M^T\Sigma_\bX^{-1}\bX
      $
      and $\var(\widehat{\btheta}) =  I^{-1}$ where the Fisher Information $I = M^T\Sigma_\bX^{-1} M$.
    inherits: ["Section 5.2, cross-over design"]
    depends_on: []
    readings:
      - choice: "Whether the variance of hat theta is exact or asymptotic."
        reading: "For known Sigma_X and E bar X = M theta, the GLS estimator is unbiased with covariance (M^T Sigma_X^{-1} M)^{-1}."
        evidence: "Sigma_X is treated as a constant and the model is linear."
  - label: "Simulations"
    kind: "result"
    source: "own"
    statement: |
      We report the corresponding coverage rates in Table \ref{tab:coverage}, from which we can draw several conclusions. For big data ($n \ge 200$), all methods achieve nominal (i.e., $\approx 95\%$) coverage rates for all simulation models. For small data ($n \le 50$), although Fieller's interval seems more accurate for some simulation models (e.g., normal), other methods perform comparably, especially after the bias correction. For simplicity in implementation and transparency in applications, we recommend Algorithm \ref{algo:delta-bc}, which uses the Delta method based interval \eqref{eq:Deltaratio} with the bias correction.

      Not surprisingly, the naive method under-estimates the true variance -- we had treated the correlated observations as independent. Both the Delta method and the mixed effect model produced satisfactory variance estimates. However, although both the naive and the Delta method correctly estimated $\e(Y)$, the mixed effect estimator is severely biased. This shouldn't be a big surprise if we look deeper into the model

      We found that when the sample contains 1000 or more clusters, all methods provide good coverage. Pre- and post-adjustment outer CI results are both very close to the much more computationally expensive bootstrap (in our un-optimized simulations, the outer CI method was $\approx$20 times faster than bootstrap). When the sample size was smaller than 1000 clusters, bootstrap was noticeably inferior to outer CI. For all sample sizes, pre-adjustment provided slightly larger coverage than post-adjustment, and this difference increased for smaller samples. In addition, because adjustment tends to result in increased confidence intervals, unadjusted ranks are more likely to have the same value as the quantile value, and thus post-adjustment is more likely to underestimate the variance in that case. In conclusion, post-adjustment outer CI works very well for large sample sizes $N_u \ge 1000$ and reasonably well for smaller samples, but has slightly inferior coverage compared to pre-adjustment. For big data, outer CI with post-adjustment is recommended due its efficiency, while for median to small sample sizes, outer CI with pre-adjustment is preferred if accuracy is paramount.

      We found both methods provide good variance estimation and the mixed effect model shows smaller variance. However, mixed effect also displays an upward bias in the ATE estimate while the Delta method closely tracks the true effect. To further understand the difference between the two, we separate the data into two groups: users with complete data, and users who only appear in one period (incomplete group). We run the mixed effect model for the the two groups separately. Note that in the second group each user only appears once in the data, so the model is essentially a linear model. Our working hypothesis is the following: because the mixed effect model assumes a fixed treatment effect, the effect for the complete and incomplete groups must be the same. The mixed effect model can take advantage of this assumption and construct an estimator by weighted average of the two estimates from the two groups, with the optimal weight inversely proportional to their variances. Table ~\ref{tab:co2} shows the weighted average estimator is indeed very close to mixed effect model for both estimate and variance. The weighted average is closer to the complete group because the variance there is much smaller than that of the incomplete group since within-subject comparison significantly reduces noise. This explains why the mixed effect model can produce misleading results in within-subject analysis whenever missing data patterns can be correlated with the treatment effect. The Delta method, on the other hand, offers a flexible and robust solution.
    inherits: []
    depends_on: []
    readings: []
symbols:
  - name: "bar X, bar Y"
    meaning: "two-group sample means in Section 2; bar Y is the cluster-data mean over analysis units in Section 3; bar X_t is a per-period metric in Section 5"
  - name: "X_i, Y_i"
    meaning: "control and treatment observations in Section 2; in Section 4, X_i is an observation and Y_i = I{X_i <= F^{-1}(p)}"
  - name: "Delta"
    meaning: "mu_y - mu_x in Section 2; the cross-over treatment effect in Section 5"
  - name: "sigma^2"
    meaning: "a within-cluster variance in equation (5); p(1-p), or n Var(bar Y) with clusters, in Section 4"
  - name: "z_{alpha/2}"
    meaning: "called the (alpha/2)th quantile of N(0,1) in Section 1.2; the intervals need the upper alpha/2 point, the 1 - alpha/2 quantile, as in Algorithm 1"
  - name: "phi"
    meaning: "the link function of the Delta method in Sections 1 and 2; the standard normal density in the Edgeworth display"
  - name: "g"
    meaning: "Fieller's g, printed as n s_x^2 t^2 / bar X^2 (see the findings)"
```

## Setting as formalized

- `ratioW μx μy x y = (y − (μy/μx) x)/μx` is the paper's `Wᵢ`. Sample means are
  `smean X n = n⁻¹ ∑_{k<n} Xₖ`.
- The asymptotic results take pairs `(Xₖ, Yₖ)` iid across `k` (`iIndepFun` of the pairs and
  `IdentDistrib` to the first pair), measurable, with `X₀, Y₀ ∈ L²` and `E X₀ ≠ 0`. Any
  covariance between `Xₖ` and `Yₖ` is allowed, as in the paper's `σxy`; independent treatment and
  control groups of equal size are the case `σxy = 0`. The limit is a random variable `Z` with
  `HasLaw Z (gaussianReal 0 σ²_W)`.
- The ratio statistic uses Lean's `y/0 = 0`. The proofs show the statistic agrees with
  `(μx/X̄ₙ) √n W̄ₙ` once `X̄ₙ ≠ 0`, which holds for all large `n` almost surely.
- Coverage statements read "`100(1 − α)%` confidence interval" as asymptotic: the probability of
  covering tends to `P(|N(0, 1)| ≤ z)`, which is `1 − α` at `z = z_{α/2}`.
- Eq. (5) comes from the two-level model (`donner_two_level`): a σ-algebra `𝒢` holds the cluster
  parameters; given `𝒢` the observations are pairwise independent with mean `μᵢ` and variance `σ²`,
  and the `μᵢ` are pairwise independent with variance `τ²`. The law of total covariance gives
  `Cov(Yᵢⱼ, Yᵢ'ⱼ') = 1{i = i'}(τ² + 1{j = j'}σ²)` (`covariance_two_level`).
- Order statistics allow ties: `orderStat x r` is the least observation `v` with
  `#{i : xᵢ ≤ v} ≥ r`. The Python mirror checks it equals the `r`th element of the sorted list.
- With clusters, the quantile results pool the observations of the first `K` clusters and let `K`
  grow. `F(s) = E S(s)/E N` is the population fraction of observations at or below `s`, where `S(s)`
  counts them in one cluster. The paper's `σ²/n` is eq. (6)'s variance, written `τ²/K`; the statement
  normalizes by `√K`, which avoids the random total sample size `n`.
- The outer interval uses the integer ranks `L = ⌈n(p − h)⌉` and `U = ⌊n(p + h)⌋ + 1`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (1) | univariate Delta method | correct for differentiable `φ`; "any continuous" is false (finding 10) | `delta_univariate`, `delta_continuous_counterexample` |
| §2.1 | `Var Δ̂ = (σy² + σx² − 2σxy)/n`, mean `Δ`, normal limit | correct | `variance_diff_means`, `integral_diff_means`, `diff_means_clt`, `variance_sub_eq`, `cov_mean_mean_iid` |
| §2.1 | interval `Δ̂ ± z_α V̂ar(Δ̂)` | wrong scale and quantile (finding 6) | not formalized |
| Eq. (2) | Fieller's interval for `Δ%` | ratio interval correct; `g` and the `− 1` wrong (findings 4, 5) | `fieller_mem_iff`, `fiellerQuad_eq`, `fiellerQ_nonneg`, `printed_center_sub`, `printed_center_ne`, `printed_g_eq` |
| Eq. (3) | `Ȳ/X̄ − μy/μx ≈ (Ȳ − μy)/μx − μy(X̄ − μx)/μx²` | correct; exact form proved | `linearized_ratio_eq_ratioW`, `ratio_sub_eq`, `ratioW_mean` |
| Eq. (4) | Delta-method interval for `Δ%` | correct (variance exact, CLT and asymptotic coverage proved) | `variance_ratioW`, `variance_mean_ratioW`, `ratio_clt`, `pct_change_clt`, `ratio_ae_tendsto`, `eq4_interval_coverage` |
| §2.2 | Edgeworth CDF and interval | coefficient, curvature, and direction wrong (finding 2) | not formalized; Python check |
| §2.2 | bias correction `(ȳ s_x²/x̄ − s_xy)/(n x̄)²` | sign wrong (finding 1), denominator wrong (finding 3) | `pestText_bias_example`, `E_second_order_term`, `bias_text_eq`, `bias_text_ne_alg`, `ratio_sub_second_order` |
| Algorithm 1 | `bc`, `pest`, `vest` | `pest` adds `bc` where it should subtract it (finding 1); `vest` correct apart from `s_{xt}` for `s_{xy}` | `pestAlg_bias_example`, `E_second_order_term`, `vestAlg_eq_ratio_variance`, `delta_interval_coverage` |
| Eq. (5) | Donner's `Var Ȳ = (σ² + τ²)(1 + (m − 1)ρ)/(K m)` and the two extreme cases | correct | `donner_two_level`, `covariance_two_level`, `variance_cluster_mean`, `donner_eq`, `donner_sigma_zero`, `donner_tau_zero` |
| §3.2 | `Ȳ = S̄/N̄`, a ratio of iid cluster means | correct | `clusterMean_eq_ratio` |
| Eq. (6) | Delta-method cluster variance | correct (CLT with clusters as the unit) | `cluster_clt`, `clusterVar_eq_of_const_size` |
| §3.3 | weighted equals unweighted iff homogeneous or equal sizes | "only if" false (finding 8) | `weighted_eq_unweighted_iff`, `weighted_eq_unweighted_counterexample` |
| Eq. (7) | quantile CLT, iid and clustered | correct when `F' > 0` at the quantile | `quantile_clt_iid`, `quantile_clt_clustered` |
| §4.2 | outer interval from ranks `L, U` | partial: coverage proved for iid data, and for clustered data with any consistent variance estimate | `outerCI_ranks_iff`, `outerCI_coverage_iid`, `outerCI_coverage_clustered`, `orderStat_le_iff`, `outerCI_iff`, `outerCI_event_eq` |
| §4.2 | pre-adjustment step 5 `n(p ± zσ)` | drops `1/√n` (finding 7) | `printed_ranks_example`; repaired: `outerCI_coverage_clustered` |
| §5.2 | `X̄ₜ = ∑ Xᵢₜ/∑ Iᵢₜ = X̄ₜ/Īₜ` after augmentation | correct | `augmented_mean_eq` |
| §5.2 | `Cov(X̄ₜ, X̄ₜ')` from the linearizations and `Σ` | correct | `cov_ratioW` |
| §5.1 | `Var(X̄ₜ − X̄ₜ₋₁) = Var + Var − 2 Cov` | correct | `variance_sub_eq` |
| Eq. (8) and §5.2 | GLS `θ̂ = (MᵀΣ⁻¹M)⁻¹MᵀΣ⁻¹X̄`, `Var θ̂ = I⁻¹` | correct for the given `Σ_X`; the form `diag(Σ, Σ)` is an assumption (finding 9) | `gls_mean_cov`, `gls_unique_minimizer`, `crossoverW_eq_gls`, `crossover_estimator`, `crossover_common_cov_fails`, `gls_unbiased`, `gls_cov`, `crossover_unbiased`, `crossover_var`, `crossover_equal_var` |

## Findings

### 1. The bias correction has the wrong sign (moderate)

Section 2.2 says to "add" the second-order term to the point estimate, and Algorithm 1 sets
`pest = Ȳ/X̄ − 1 + bc`. The exact expansion `ȳ/x̄ − R = W − W(x̄ − μx)/μx + W(x̄ − μx)²/(μx x̄)`
(`ratio_sub_second_order`) has a middle term with mean `(R σx² − σxy)/(n μx²)` for iid pairs
(`E_second_order_term`). `bc` is its plug-in, so `bc` estimates the bias of `Ȳ/X̄` and should be
subtracted.

*Lean and exact enumeration.* For `X` uniform on `{1, 2}`, `Y = 1`, and `n = 2`, the bias of eq. (4)'s
point estimate is `1/24`. Adding `bc` makes it `17/216`; subtracting `bc` leaves `1/216`
(`pestAlg_bias_example`). Adding the text's version makes it `13/216` (`pestText_bias_example`).
*Exact computation.* For `X ~ Exp(1)`, `Y = 1`, and `n = 20` the bias is `1/19`, and the second-order
term is `1/20`.

The third term of the expansion is `O_p(n^{-3/2})`, but its mean is not bounded without moment
conditions on `1/x̄`, so there is no general theorem here about the bias of `ȳ/x̄`.

**The repair is for the point estimate, not for the interval.** To first order the sign does not matter
to the interval: it has the same asymptotic coverage with `bc` added, subtracted, or left out
(`delta_interval_coverage`, Lean). At small `n` subtracting `bc` gave the lowest coverage in
simulation. Coverage of the nominal 95% interval, for
the Poisson and Bernoulli models of Section 2.3 (*simulation*, 4 million draws, the re-derivation
reviewer's script `~/data/experiment-lib/logs/jrn-714/batch-6/deng-knoblich-lu-checks.py`, part D,
rerun with the same seed):

| Model, `n` | eq. (4) | `+ bc` (paper) | `− bc` |
|---|---|---|---|
| Poisson, 20 | .9269 | .9299 | .9185 |
| Poisson, 50 | .9410 | .9420 | .9374 |
| Bernoulli, 20 | .9386 | .9442 | .9313 |
| Bernoulli, 50 | .9484 | .9479 | .9455 |

The eq. (4) column differs from the paper's Table 1 by up to .005, so this does not reproduce the
paper's code exactly.

### 2. The Edgeworth interval is wrong in three ways (moderate)

None of this is in Lean. The numbers below come from exact Gamma laws evaluated in floating point
(`test_edgeworth_*` in the mirror), except the last table.

**The coefficient.** The one-term Edgeworth expansion of a standardized mean with skewness `κ` is
`Φ(t) − κ(t² − 1)φ(t)/(6√n)`. The paper prints `6n^{-1/2}κ`, 36 times as much. With `κ = 2` and
`n = 20` the printed `F(0)` is `1.57`, so `F` is not a distribution function.

**The curvature.** The paper expands the linearized `W̄` only. The ratio is a smooth function of two
means, and its `n^{-1/2}` term also has a contribution from the curvature of `y/x`. With
`ρ = Cov(W, X)/(μx σ_w)`, the expansion of `√n (Ȳ/X̄ − R)/σ_w` is
`F(t) = Φ(t) − n^{-1/2} φ(t) [−ρ + (κ_w/6 − ρ)(t² − 1)]` (*hand derivation*, from the mean `−ρ/√n`
and the third cumulant `(κ_w − 6ρ)/√n` of the second-order expansion). For `Y = 1` and `X ~ Exp(1)`,
where the law is exact, the maximal errors on `[−2.5, 2.5]` are:

| `n` | normal | paper's form, coefficient repaired | with curvature |
|---|---|---|---|
| 20 | .0575 | .0687 | .0149 |
| 50 | .0361 | .0428 | .0061 |
| 200 | .0179 | .0211 | .0015 |
| 2000 | .0056 | .0066 | .0002 |

In this example the paper's correction is worse than no correction at every `n`.

**The direction.** `ν` is the law of `T = √n (R̂ − R)/σ_w`. Inverting `ν_{α/2} ≤ T ≤ ν_{1−α/2}` gives
`[R̂ − ν_{1−α/2} se, R̂ − ν_{α/2} se]`. The paper replaces `± z` in `R̂ ± z se` by `ν_{α/2}` and
`ν_{1−α/2}`, which gives `[R̂ + ν_{α/2} se, R̂ + ν_{1−α/2} se]`. For the mean of `n` exponentials with
`σ` known and `ν` exact, the printed recipe covers with probability `.9433` at `n = 20` and `.9475` at
`n = 50`; the inverted interval covers with probability `.95`.

Flipping the sign is not the repair, because the paper's interval estimates `σ_w`. The studentized
statistic has a different expansion, `Φ(t) + κ(2t² + 1)φ(t)/(6√n)` for a mean, whose skewness has the
opposite sign, so there the printed direction happens to help. Coverage for the mean of exponentials
with the estimated `σ` (*simulation*, 4 million draws, part C of the same script):

| `n` | `± z` | printed direction | inverted | studentized expansion |
|---|---|---|---|---|
| 20 | .9045 | .9126 | .8882 | .8953 |
| 50 | .9293 | .9333 | .9216 | .9285 |

The recipe is wrong for the statistic it names and uses the wrong expansion for the one it is applied
to. I did not derive the studentized expansion for the ratio.

### 3. The bias correction in the text has an extra `1/n` (minor)

The text gives `(Ȳ s_x²/X̄ − s_xy)/(n X̄)²`; Algorithm 1 gives
`Ȳ s_x²/(n X̄³) − s_xy/(n X̄²) = (Ȳ s_x²/X̄ − s_xy)/(n X̄²)`, the right magnitude. The text's term is
Algorithm 1's over `n` (*Lean*, `bias_text_eq`, `bias_text_ne_alg`). The label is graded moderate
because of finding 1.

### 4. Fieller's interval for the percent change is shifted (minor)

Eq. (2) prints

`(1/(1 − g)) { Ȳ/X̄ − 1 − g s_xy/s_x² ± (t/(√n X̄)) √(…) }`.

Fieller's set for the ratio `ρ = μy/μx` is `{ρ : (Ȳ − ρX̄)² ≤ t²(v₂₂ − 2ρv₁₂ + ρ²v₁₁)}` with
`v = Σ̂/n`. Completing the square (`fiellerQuad_eq`) gives the interval
`c ± h`, `c = (R − g v₁₂/v₁₁)/(1 − g)`, `h = (t/|X̄|)√Q/(1 − g)` (`fieller_mem_iff`), which
matches eq. (2) without the `− 1`. The percent change is `ρ − 1`, so its interval is `c ± h − 1`.
With Fieller's `g` (not the printed one, finding 5), the printed centre is `(c − 1) − g/(1 − g)`
(`printed_center_sub`), different whenever `g` is neither 0 nor 1 (`printed_center_ne`). The error is
`O(1/n)`, so it does not affect the paper's large-sample comparison, but a reader who implements eq. (2)
for small `n` gets an interval shifted down by about `g`. *Lean*; the Python mirror also checks `c ± h`
against the roots of the quadratic.

`fieller_mem_iff` needs `g < 1` (otherwise Fieller's set is unbounded or empty) and a positive
semidefinite `v` (which gives `Q ≥ 0`, `fiellerQ_nonneg`). The paper does not state the `g < 1`
condition; it is standard.

### 5. Fieller's `g` carries `n` instead of `1/n` (minor)

The paper defines `g = n s_x² t²_{α/2}(r)/X̄²`. Fieller's `g` is `t² V̂ar(X̄)/X̄² = t² s_x²/(n X̄²)`. The
printed value is `n²` times this (*Lean*, `printed_g_eq`). It therefore grows with `n` when `σx > 0`,
against the "`g → 0`" that follows eq. (4) (*hand*).

### 6. Section 2.1's interval uses the variance (minor)

The interval `Δ̂ ± z_α × V̂ar(Δ̂)` should be `Δ̂ ± z_{α/2} √V̂ar(Δ̂)`. As printed its half-width is of
order `1/n`, against a standard error of order `1/√n`, so its coverage tends to 0. *Hand derivation*;
not formalized.

### 7. Step 5 of the pre-adjusted interval drops a `1/√n` (minor)

Step 4 defines `σ²/n` as eq. (6)'s variance, and the display above the steps has
`L = n(p − z_{α/2}σ/√n)`. Step 5 has `L, U = n(p ± z_{α/2}σ)`. For iid data with `n = 10000`,
`p = .95`, and `z = 1.96`, step 5 gives the ranks 5228 and 13772 in a sample of 10000, where the display
gives about 9457 and 9543. *Lean* (`printed_ranks_example` proves the bounds) and Python.
`outerCI_coverage_clustered` proves the coverage of the interval with the `1/√n`, for any consistent
estimate of the clustered variance, and `outerCI_coverage_iid` does so for iid data.

### 8. The weighted and unweighted means (minor)

Section 3.3 says the cluster-weighted mean `∑ Nᵢ μᵢ/∑ Nᵢ` and the double average `∑ μᵢ/K` "will be
the same if and only if either there is no heterogeneity ... or all clusters have the same size".
They are equal exactly when `∑ᵢ (Nᵢ − N̄)(μᵢ − μ̄) = 0` (`weighted_eq_unweighted_iff`), for which
neither condition is necessary. Counterexample: `N = (1, 2, 3)`, `μ = (0, 1, 0)` gives `1/3` both ways
(*Lean*, `weighted_eq_unweighted_counterexample`). The "if" direction holds. In expectation over
clusters the same holds with `Cov(N, μ) = 0`. The paper's point, that the mixed effect estimate is
biased for the page-level mean when size and effect are correlated, is right, and its simulation has
that correlation. The paper's ground truth `E(Ȳ) = 0.667` is
`E[Nμ]/E[N] = 5.45/8.1667 = 327/490 ≈ 0.66735`, checked exactly in the Python mirror.

### 9. `Σ_X = diag(Σ, Σ)` is an assumption (minor)

Section 5.2 says `Σ_X` has the form `diag(Σ, Σ)` "since the two groups are independent with the same
distribution". The groups are treated in different periods, so their metrics have the same covariance
matrix only if treatment leaves the second moments unchanged, for example when the effect is a constant
shift. If treatment changes the variance from 1 to 2, with no covariance between periods, then
`Σ_I = diag(2, 1)` and `Σ_II = diag(1, 2)`. The weights computed from `Σ_I` for both groups claim the
variance `4/3`, and their variance is `5/3` (*Lean*, `crossover_common_cov_fails`).

In the model of Section 5.3 the effect varies across users. Estimating `Σ` from group I alone claims a
standard error of `.1364` where the true one is `.1748` (*simulation*, part E of the script). The matrix
`diag(Σ_I, Σ_II)` gives `.1568`, and so does a pooled `Σ`, so the paper's own numbers are not affected.
The repair is `Σ_X = diag(Σ_I, Σ_II)`; the GLS formulas hold for any known `Σ_X`.

### 10. "Any continuous transformation" (minor)

Section 1.2 says the Delta method extends asymptotic normality "to any continuous transformation
`φ(Tₙ)`". For `φ(x) = |x|`, `θ = 0`, and `Tₙ = g/√n` with `g ~ N(0, 1)`, the limit is `|N(0, 1)|`, and no
normal law is a limit (*Lean*, `delta_continuous_counterexample`). The display that follows uses
`φ'(θ)`, so the intended hypothesis is differentiability, and I grade the result as stated with that
reading. `delta_univariate` needs only a derivative at `θ`, not the quadratic remainder printed in
eq. (1).

### 11. Table 4's variances (nit)

Table 3 reports a standard error of `.1261` for the mixed effect model, a variance of `.0159`. Table 4
reports the variance of the same model as `.00161`. The incomplete-group model has variance about `.098`
in the reviewer's simulation (part G), against the table's `.01133`. A common factor does not change the
weights, so the table's weighted estimate is unaffected. *Arithmetic and simulation.*

### 12. Smaller slips (nit)

- Section 1.2 calls `z_{α/2}` the `(α/2)`th quantile, which is negative; the intervals need the upper
  point.
- Section 2.1 says `X̄` and `Ȳ` are from "the treatment and control groups, respectively", the reverse
  of the sentence before. It calls `σxy` the covariance between "`Xᵢ`'s and `Yⱼ`'s"; the variance
  formula needs iid pairs with that covariance within a pair only.
- Eq. (3)'s left side is printed `Y/X`, without bars, and Algorithm 1's `vest` has `s_{xt}` for
  `s_{xy}`.
- Section 1.3 says the Delta method "provides unbiased estimates" with clusters; a ratio estimate has a
  bias of order `1/K`, which Section 2.2 itself corrects.
- The mixed effect paragraph of Section 3.2 writes `N_j` for `N_i`.
- Eq. (7) writes `X_{⌊np⌋}` for `X_{(⌊np⌋)}`.
- Both algorithms of Section 4.2 omit the `+ 1` that the display above them has in `U`.
- Step 6 of the post-adjusted interval, "apply [the correction factor] to `X_(L)` and `X_(U)`", has to
  mean scaling the distances `X_(L) − X̂` and `X_(U) − X̂`, not the endpoints.

Remark: eq. (4) and Algorithm 1 need groups of equal size. With independent groups of sizes `n_x` and
`n_y`, use `s_y²/n_y + R̂² s_x²/n_x`.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| All moment and limit results | Measurability; `X₀, Y₀ ∈ L²` | Moments and limits | Regularity: the paper assumes means and variances |
| Section 2, eq. (6) | The pairs are iid across the index | CLT, strong law | The outline's reading of "covariance between `Xᵢ`'s and `Yⱼ`'s"; the paper's `Var Δ̂` needs it |
| Eqs. (3), (4), (6), Algorithm 1 | `μx ≠ 0` (`E N ≠ 0`) | The ratio is defined | Implied by the percent change |
| Eq. (1) | `φ` measurable, differentiable at `θ` | The limit | Finding 10; no quadratic remainder is needed |
| Eq. (2) | `g < 1`, `v₁₁ > 0`, `t ≥ 0`, `v₁₂² ≤ v₁₁v₂₂` | Fieller's set is a bounded interval | The first is not stated in the paper; the rest hold for sample moments |
| Eq. (4) coverage, Algorithm 1 coverage | `Var(Y − R X) > 0` | The limit is not degenerate | Regularity |
| Eq. (5) | Standard Borel sample space; `σ² + τ² ≠ 0` | Conditional independence in Lean; `ρ` is defined | Regularity |
| Eq. (7), iid | `0 < p < 1`; `F` differentiable at the quantile with `F' > 0` | The limit variance divides by `f²` | The outline's reading; the paper only assumes a density |
| Eq. (7), clustered | `F(s) = E S(s)/E N` differentiable at `q` with `F'(q) > 0`, `N ∈ L²`, `τ > 0`, and `(Nᵢ, Sᵢ(q), Sᵢ(s))` iid across clusters for each `s` | As above | Regularity: the paper's iid clusters give the last |
| Section 4.2 | `z ≥ 0`, `0 < p < 1` | The ranks fall in `1..n` for large `n` | Regularity |
| Section 4.2, clustered | `τ̂ → τ` in probability | Slutsky | **Not proved for the paper's plug-in**, hence `partialProof` |
| Eq. (8) | `Σ_X` positive definite, `M` of full column rank, `E X̄ = Mθ`, `Cov X̄ = Σ_X` | GLS is defined | Regularity: the paper inverts both matrices |
| Eq. (8), cross-over formulas | `Σ_X = diag(Σ, Σ)` | The paper's form | Finding 9 |

## What is formalized

- **The Delta method (Section 1.2).** `delta_univariate`, from PaperLib's Fréchet delta method, and the
  counterexample to the continuous case.
- **Ratio and percent change (Section 2).** The mean, variance, and limit of `Δ̂`; the exact linearization
  identity; the exact second-order expansion; the variance of `W` and of `W̄ₙ` for iid pairs; the mean
  of the second-order term; Algorithm 1's variance; Fieller's interval for the ratio and its two errors;
  and the exact bias of the printed estimates in a two-point example. Asymptotically, `ratio_ae_tendsto`
  (strong consistency), `ratio_clt` and `pct_change_clt`, and the coverage of eq. (4) and Algorithm 1
  with sample moments (`eq4_interval_coverage`, `delta_interval_coverage`). No Taylor remainder is needed
  because `ȳ/x̄ − R = (μx/x̄) W(x̄, ȳ)` exactly.
- **Clusters (Section 3).** `clusterMean_eq_ratio` and `cluster_clt` are the unit-of-analysis
  argument: the analysis-unit mean is a ratio of randomization-unit means, and the CLT holds with
  the cluster as the iid unit and eq. (6)'s variance. `donner_two_level` is eq. (5) from the two-level
  model. `clusterVar_eq_of_const_size` is only the algebra of the reduction of eq. (6) to eq. (5), with
  `Cov(S, N) = Var N = 0` and `Var S = mσ² + m²τ²` put in by hand.
- **Quantiles (Section 4).** The order-statistic and count duality, the quantile CLT for iid and clustered
  data, and the coverage of the outer interval. The reduction of the coverage event to `L ≤ n Ȳ < U` is
  pointwise in the data, so it holds under any dependence; this is what lets the paper replace
  `p(1 − p)/n` by eq. (6)'s variance.
- **Missing data (Section 5).** The augmentation identity, the covariance of two linearized ratios
  (`cov_ratioW`), and the mean, covariance, and least-squares characterization of the GLS estimate, with
  the cross-over estimate made explicit.

## What is not formalized, and why

- **Consistency of the pre-adjusted interval's variance estimate.** The paper evaluates eq. (6) at the
  indicators `1{Xᵢ ≤ X₍⌊np⌋₎}`, with the quantile estimated. `outerCI_coverage_clustered` takes any
  consistent `τ̂`. The consistency should follow from the monotonicity of the counts and the quantile CLT
  (suspected, not proved).
- **The post-adjusted interval.** It rescales the distances to the estimated quantile, so its coverage
  needs the joint limit of three order statistics. Not attempted.
- **The Edgeworth expansion** (finding 2). PaperLib has the one-term expansion for iid sums, from which
  the coefficient could be proved. Not attempted. No expansion for a smooth function of means was found.
- **The bias of `Ȳ/X̄` in general**: it needs moment bounds on `1/X̄`. Only the mean of the second-order term
  and the two-point example are proved.
- **The interval of Section 2.1** (finding 6). The limit of `Δ̂` is proved; the interval, printed or
  repaired, is not.
- **Simulations** (Tables 1 to 5) and the comparisons with mixed effect models: empirical, not
  mathematical.

## Upstream search

Log: `~/data/experiment-lib/logs/upstream-search/2026-12-24-deng-knoblich-lu-rederiv.txt`
(`scripts/find-upstream.py`, by the re-derivation reviewer). File names below are in PaperLib unless
stated.

| Ingredient | Verdict | Evidence |
|---|---|---|
| CLT and strong law for iid sums, Slutsky | present, used | Mathlib `tendstoInDistribution_inv_sqrt_mul_sum_sub`, `strong_law_ae_real`, `TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const` |
| Delta method | present, used for eq. (1) | `Statistics/Asymptotic/DeltaMethod.lean` (`tendstoInDistribution_smul_fderiv_of_hasFDerivAt`). `ratio_clt` keeps its own proof: the exact ratio identity needs only the univariate CLT |
| Law of total covariance | present, used for eq. (5) | `Probability/Moments/ConditionalCovariance.lean` (`integral_condCov_add_covariance_condExp`), `Probability/Independence/ConditionalFactorization.lean` (`CondIndepFun.condCov_ae_eq_zero`) |
| GLS minimality | present, used for eq. (8) | `Statistics/Bayesian/UniversalKriging.lean` (`glsResidualSq_eq_glsEstimator_iff`) |
| GLS mean and covariance | present, reproved | `Statistics/LinearModel/GeneralizedLeastSquares.lean` (`integral_glsEstimator`, `cov_glsEstimator`). Its import `GaussianProjection` declares `Submodule.IsOrtho.starProjection_sup`, as does a TauCeti module this library loads, so the two cannot be in one environment |
| Order statistic and count duality | present, not used | `Data/Fintype/OrderStatistic.lean` (`orderStatistic_le_iff`). `orderStat_le_iff` predates the search and duplicates it, with 1-indexed ranks as in the paper |
| Quantile CLT | partial | `Statistics/Estimation/QuantileRegression/MedianAsymptotics.lean` (`koenker_median_bahadur_kiefer`) has the median only. Proved here for any `p` from the count duality, iid and clustered |
| Edgeworth expansion of an iid mean | present, not used | `Probability/CentralLimitTheorem/EdgeworthExpansion.lean` (`tendsto_sqrt_mul_sSup_abs_measureReal_iid_sum_sub_edgeworthOneTermCDF`), `Edgeworth/Expansion.lean` (`exists_edgeworth_exponential_witness`) |
| Edgeworth expansion of a smooth function of means, or of a studentized mean | absent | Terms `Edgeworth`, `Cornish.?Fisher`, `smooth function model` in the log |
| Fieller's interval | absent | Term `Fieller` in the log matches this folder only |

## Review

Independent re-derivation from the LaTeX, a fresh-context back-translation of the Lean, and a check of
the outline, all on 2026-12-24 (reports `deng-knoblich-lu-*` in
`~/data/experiment-lib/logs/jrn-714/batch-6/`). The re-derivation confirmed every earlier finding and
added the curvature and direction of finding 2, findings 9 to 11, and most of finding 12. In applying the
reviews I proved eqs. (1), (5), (7), and (8) from the paper's models, the coverage results, and the
two-point bias example. The Lean added then, and its grades and sketches below, were written by the same
agent. A separate reader (2026-12-24) checked the new grades and disputed two (`alg_1_coverage` and
`step_5_repaired`), now corrected. The sketches had no second reader.

## Statement grades

The entries for the aliases that existed on 2026-12-24 are by an independent fresh-context grader, who
read the Lean before the paper. The entries for the aliases added in applying the reviews are by the
agent that wrote them, checked by a separate reader, as are the changes of older entries from `weaker` to `side result` where a new
alias now proves the paper's claim.

```yaml
- alias: eq_1
  label: "Equation (1)"
  grade: regularity
  back_translation: |
    T_n random variables, theta and d real, phi: R -> R Borel measurable with derivative d
    at theta, Z ~ N(0,1). If sqrt(n)(T_n - theta) converges in distribution to Z, then
    sqrt(n)(phi(T_n) - phi(theta)) converges in distribution to d Z, and d Z has law N(0,
    d^2). No bound on the remainder and no condition d != 0 is assumed.
- alias: eq_1_continuous
  label: "Equation (1)"
  grade: side result
  back_translation: |
    With g ~ N(0,1) and T_n = g/sqrt(n): |x| is continuous; sqrt(n)(T_n - 0) converges in
    distribution to N(0,1); and for no real m and v ≥ 0 does sqrt(n)(|T_n| - |0|) converge
    in distribution to N(m, v). So continuity of phi alone is not enough in eq. (1).
- alias: sec_2_1_var
  label: "Section 2.1, variance of the difference"
  grade: side result
  back_translation: |
    For any X, Y in L2 of a probability space: Var(Y - X) = Var Y + Var X - 2 Cov(X, Y).
- alias: sec_2_1_cov_mean
  label: "Section 2.1, variance of the difference"
  grade: side result
  back_translation: |
    Hypotheses: pairs (A_k, B_k), all in L2, mutually independent across k and identically
    distributed. For every natural n: Cov( (1/n) sum_{k<n} A_k , (1/n) sum_{k<n} B_k ) =
    Cov(A_0, B_0) / n.
- alias: sec_2_1_var_diff
  label: "Section 2.1, variance of the difference"
  grade: regularity
  back_translation: |
    Pairs (X_k, Y_k), k in N, are mutually independent, each distributed as (X_0, Y_0), with
    arbitrary dependence within a pair, and all are in L2. For every natural n: Var(Ybar_n -
    Xbar_n) = (Var Y_0 + Var X_0 - 2 Cov(X_0, Y_0))/n (both sides are 0 at n = 0).
- alias: sec_2_1_unbiased
  label: "Section 2.1, variance of the difference"
  grade: regularity
  back_translation: |
    (X_k, Y_k) identically distributed and in L2 (independence is not used). For n ≥ 1:
    E(Ybar_n - Xbar_n) = E Y_0 - E X_0.
- alias: sec_2_1_clt
  label: "Section 2.1, variance of the difference"
  grade: regularity
  back_translation: |
    Pairs (X_k, Y_k), k in N, are mutually independent, each distributed as (X_0, Y_0), with
    arbitrary dependence within a pair, and all are in L2. If Z has law N(0, Var Y_0 + Var
    X_0 - 2 Cov(X_0, Y_0)), then sqrt(n)((Ybar_n - Xbar_n) - (E Y_0 - E X_0)) converges in
    distribution to Z.
- alias: eq_2_fieller
  label: "Equation (2)"
  grade: repair
  back_translation: |
    Reals x, y, v11, v12, v22, t, rho. Put g = t^2 v11 / x^2; c = (y/x - g v12/v11)/(1 - g);
    Q = v22 - 2(y/x)v12 + (y/x)^2 v11 - g (v22 - v12^2/v11); h = (t/|x|) sqrt(Q) / (1 - g).
    If x != 0, v11 > 0, t ≥ 0, g < 1 and v12^2 ≤ v11 v22, then (y - rho x)^2 - t^2 (v22 - 2
    rho v12 + rho^2 v11) ≤ 0 if and only if |rho - c| ≤ h. This is deterministic algebra
    about the quadratic; no coverage statement. The set is for the ratio y/x; the percent
    change is that ratio minus 1.
- alias: eq_2_quad
  label: "Equation (2)"
  grade: side result
  back_translation: |
    With g = t^2 v11 / x^2, c and Q as in eq_2_fieller: if x != 0, v11 != 0 and g != 1, then
    for every real rho, (y - rho x)^2 - t^2 (v22 - 2 rho v12 + rho^2 v11) = x^2 (1 - g) [
    (rho - c)^2 - t^2 Q / (x^2 (1 - g)^2) ].
- alias: eq_2_Q_nonneg
  label: "Equation (2)"
  grade: side result
  back_translation: |
    With g = t^2 v11 / x^2: if x != 0, v11 > 0, g ≤ 1 and v12^2 ≤ v11 v22, then Q = v22 -
    2(y/x)v12 + (y/x)^2 v11 - g (v22 - v12^2/v11) ≥ 0.
- alias: eq_2_printed_shift
  label: "Equation (2)"
  grade: side result
  back_translation: |
    With g = t^2 v11 / x^2, c as in eq_2_fieller, and c_p := (y/x - 1 - g v12/v11)/(1 - g):
    if g != 1 then c_p = (c - 1) - g/(1 - g). Here g is Fieller's g = t^2 v11/x^2, not the
    printed g; only the centre is compared.
- alias: eq_2_printed_ne
  label: "Equation (2)"
  grade: counterexample
  back_translation: |
    With g, c, c_p as in eq_2_printed_shift: if g != 1 and g != 0, then c_p != c - 1. Here g
    is Fieller's g = t^2 v11/x^2, not the printed g; only the centre is compared.
- alias: eq_2_printed_g
  label: "Equation (2)"
  grade: side result
  back_translation: |
    For reals n, x, sx2, t with n != 0: n sx2 t^2 / x^2 = n^2 * ( t^2 (sx2/n) / x^2 ).
- alias: eq_3
  label: "Equation (3)"
  grade: side result
  back_translation: |
    For reals mx != 0, my, x, y: (y - my)/mx - (my/mx^2)(x - mx) = W(x, y), where W(x, y) :=
    (y - (my/mx) x)/mx.
- alias: eq_3_exact
  label: "Equation (3)"
  grade: regularity
  back_translation: |
    For reals mx != 0, x != 0, my, y: y/x - my/mx = (mx/x) W(x, y), with W as in eq_3.
- alias: eq_3_mean
  label: "Equation (3)"
  grade: side result
  back_translation: |
    For any reals mx, my, any finite set s of naturals and real sequences x, y: W( (sum_s
    x_k)/|s| , (sum_s y_k)/|s| ) = (sum_s W(x_k, y_k))/|s|.
- alias: eq_4_var
  label: "Equation (4)"
  grade: side result
  back_translation: |
    For X, Y in L2 of a probability space and any reals mx != 0, my: Var W(X, Y) = (Var Y -
    2 (my/mx) Cov(X,Y) + (my/mx)^2 Var X)/mx^2, where W(X,Y) = (Y - (my/mx) X)/mx.
- alias: eq_4_var_mean
  label: "Equation (4)"
  grade: side result
  back_translation: |
    Hypotheses: pairs (X_k, Y_k), k in N, of real random variables on a probability space,
    every X_k and Y_k in L2, the pairs mutually independent and each distributed as (X_0,
    Y_0). Dependence within a pair is arbitrary. For any reals mx != 0, my and every natural
    n: Var W(Xbar_n, Ybar_n) = (Var Y_0 - 2 (my/mx) Cov(X_0,Y_0) + (my/mx)^2 Var X_0)/(n
    mx^2).
- alias: eq_4_ratio_clt
  label: "Equation (4)"
  grade: regularity
  back_translation: |
    Hypotheses: pairs (X_k, Y_k), k in N, of real random variables on a probability space,
    X_0 and Y_0 in L2, the pairs mutually independent and each distributed as (X_0, Y_0).
    Dependence within a pair is arbitrary. All X_k, Y_k are measurable. mx != 0. Z is a real
    random variable on any probability space with law N(0, s2), where s2 = (Var Y_0 - 2 R
    Cov(X_0,Y_0) + R^2 Var X_0) / mx^2, with mx = E X_0, my = E Y_0, R = my/mx (the Lean
    takes the nonnegative part of s2; s2 is a variance of (Y - R X)/mx, so this changes
    nothing; s2 = 0 gives the point mass at 0). Xbar_n, Ybar_n are the means over k < n
    (same n for both). Conclusion: sqrt(n) (Ybar_n/Xbar_n - my/mx) converges in distribution
    to Z as n -> infinity.
- alias: eq_4_pct_clt
  label: "Equation (4)"
  grade: regularity
  back_translation: |
    Hypotheses: pairs (X_k, Y_k), k in N, of real random variables on a probability space,
    X_0 and Y_0 in L2, the pairs mutually independent and each distributed as (X_0, Y_0).
    Dependence within a pair is arbitrary. All X_k, Y_k are measurable. mx != 0. Z is a real
    random variable on any probability space with law N(0, s2), where s2 = (Var Y_0 - 2 R
    Cov(X_0,Y_0) + R^2 Var X_0) / mx^2, with mx = E X_0, my = E Y_0, R = my/mx (the Lean
    takes the nonnegative part of s2; s2 is a variance of (Y - R X)/mx, so this changes
    nothing; s2 = 0 gives the point mass at 0). Xbar_n, Ybar_n are the means over k < n
    (same n for both). Conclusion: sqrt(n) ( (Ybar_n - Xbar_n)/Xbar_n - (my - mx)/mx )
    converges in distribution to Z.
- alias: eq_4_consistent
  label: "Equation (4)"
  grade: side result
  back_translation: |
    Hypotheses: X_0, Y_0 in L2; pairs (X_k, Y_k) mutually independent and identically
    distributed; E X_0 != 0. Conclusion: almost surely Ybar_n/Xbar_n -> E Y_0 / E X_0.
- alias: eq_4_coverage
  label: "Equation (4)"
  grade: regularity
  back_translation: |
    Pairs (X_k, Y_k), k in N, are mutually independent, each distributed as (X_0, Y_0), with
    arbitrary dependence within a pair; all are measurable, X_0 and Y_0 are in L2, mx = E
    X_0 != 0, R = E Y_0/mx, and Var Y_0 - 2 R Cov(X_0,Y_0) + R^2 Var X_0 > 0. With s_x^2,
    s_y^2, s_xy the sample moments with divisor n - 1, for every real z the probability that
    |(Ybar/Xbar - 1) - (E Y_0 - mx)/mx| ≤ z/(sqrt(n)|Xbar|) sqrt(s_y^2 - 2(Ybar/Xbar) s_xy +
    (Ybar/Xbar)^2 s_x^2) tends to P(|N(0,1)| ≤ z).
- alias: sec_2_2_bias_text
  label: "Section 2.2, bias correction"
  grade: side result
  back_translation: |
    Define biasText(n,x,y,sx2,sxy) := (y sx2/x - sxy)/(n x)^2 and biasAlg(n,x,y,sx2,sxy) :=
    (y/x^3) sx2/n - (1/x^2) sxy/n. For reals with n != 0 and x != 0: biasText = biasAlg / n.
- alias: sec_2_2_bias_ne
  label: "Section 2.2, bias correction"
  grade: side result
  back_translation: |
    At n = 2, x = y = sx2 = 1, sxy = 0: biasText != biasAlg (the values are 1/4 and 1/2),
    with the definitions of sec_2_2_bias_text.
- alias: sec_2_2_second_order
  label: "Section 2.2, bias correction"
  grade: side result
  back_translation: |
    For reals mx != 0, x != 0, my, y, with W = W(x,y) = (y - (my/mx) x)/mx: y/x - my/mx = W
    - W (x - mx)/mx + W (x - mx)^2 / (mx x).
- alias: sec_2_2_second_order_mean
  label: "Section 2.2, bias correction"
  grade: repair
  back_translation: |
    Hypotheses: pairs (X_k, Y_k), k in N, of real random variables on a probability space,
    every X_k and Y_k in L2, the pairs mutually independent and each distributed as (X_0,
    Y_0). Dependence within a pair is arbitrary. mx = E X_0 != 0, my = E Y_0. For every
    natural n: E[ - W(Xbar_n, Ybar_n) (Xbar_n - mx)/mx ] = ( (my/mx) Var X_0 - Cov(X_0,Y_0)
    ) / (n mx^2).
- alias: sec_2_2_bias_example
  label: "Section 2.2, bias correction"
  grade: counterexample
  back_translation: |
    Two independent draws (n = 2) of X uniform on {1, 2}, with Y = 1, so the target is (1 -
    3/2)/(3/2) = -1/3. Sample moments use the divisor n - 1. The estimate Ybar/Xbar - 1 has
    bias 1/24, and Ybar/Xbar - 1 + (Ybar s_x^2/Xbar - s_xy)/(n Xbar)^2, the correction as
    printed in the text, has bias 13/216.
- alias: alg_1_vest
  label: "Algorithm 1"
  grade: side result
  back_translation: |
    For reals x != 0, y, sx2, sxy, sy2: sy2/x^2 - 2 (y/x^3) sxy + (y^2/x^4) sx2 = (sy2 - 2
    (y/x) sxy + (y/x)^2 sx2)/x^2.
- alias: alg_1_bc
  label: "Algorithm 1"
  grade: repair
  back_translation: |
    Hypotheses: pairs (X_k, Y_k), k in N, of real random variables on a probability space,
    every X_k and Y_k in L2, the pairs mutually independent and each distributed as (X_0,
    Y_0). Dependence within a pair is arbitrary. mx = E X_0 != 0, my = E Y_0. For every
    natural n: E[ - W(Xbar_n, Ybar_n) (Xbar_n - mx)/mx ] = ( (my/mx) Var X_0 - Cov(X_0,Y_0)
    ) / (n mx^2).
- alias: alg_1_bias_example
  label: "Algorithm 1"
  grade: counterexample
  back_translation: |
    Two independent draws (n = 2) of X uniform on {1, 2}, with Y = 1, so the target is (1 -
    3/2)/(3/2) = -1/3. Sample moments use the divisor n - 1. With bc = (Ybar/Xbar^3) s_x^2/n
    - (1/Xbar^2) s_xy/n, the estimate Ybar/Xbar - 1 + s bc has bias 1/24 for s = 0, 17/216
    for s = 1 (the algorithm's pest), and 1/216 for s = -1.
- alias: alg_1_coverage
  label: "Algorithm 1"
  grade: regularity
  back_translation: |
    Hypotheses as in eq_4_coverage. For all real z and s, the probability that |Ybar/Xbar -
    1 + s bc - (E Y_0 - mx)/mx| ≤ z sqrt(vest/n) tends to P(|N(0,1)| ≤ z), where bc and vest
    are the algorithm's (with s_xy for s_xt) computed from sample moments with divisor n -
    1. The limit does not depend on s.
- alias: eq_5_algebra
  label: "Equation (5)"
  grade: side result
  back_translation: |
    For reals s2, tau2, K, m with s2 + tau2 != 0: ((s2 + tau2)/(K m)) (1 + (m - 1) tau2/(s2
    + tau2)) = (s2 + m tau2)/(K m).
- alias: eq_5_two_level
  label: "Equation (5)"
  grade: regularity
  back_translation: |
    A standard Borel probability space, a sub-sigma-algebra G, Y_ij (i < K, j < m)
    measurable and in L2, random variables mu_i, and reals s2, tau2 with s2 + tau2 != 0.
    Almost surely E[Y_ij | G] = mu_i and Var(Y_ij | G) = s2; distinct Y_ij, Y_i'j' are
    conditionally independent given G; the mu_i are pairwise independent with variance tau2.
    Then Var(sum_ij Y_ij/(K m)) = (s2 + tau2)/(K m) (1 + (m - 1) tau2/(s2 + tau2)).
- alias: eq_5_cov
  label: "Equation (5)"
  grade: side result
  back_translation: |
    Same model as eq_5_two_level, without s2 + tau2 != 0. Cov(Y_ij, Y_i'j') = tau2 + s2 if
    (i,j) = (i',j'), tau2 if i = i' and j != j', and 0 if i != i'.
- alias: eq_5
  label: "Equation (5)"
  grade: side result
  back_translation: |
    K, m naturals; Y_ij (i < K, j < m) in L2 of a probability space; reals s2, tau2 such
    that for all i, j, i', j': Cov(Y_ij, Y_i'j') = tau2 + s2 if (i,j) = (i',j'), tau2 if i =
    i' and j != j', and 0 if i != i'. Then Var( sum_i sum_j Y_ij / (K m) ) = (s2 + m
    tau2)/(K m).
- alias: eq_5_sigma_zero
  label: "Equation (5)"
  grade: side result
  back_translation: |
    For reals tau2 != 0, m != 0 and any K: tau2/(tau2 + 0) = 1, and ((0 + tau2)/(K m)) (1 +
    (m - 1) tau2/(0 + tau2)) = tau2/K.
- alias: eq_5_tau_zero
  label: "Equation (5)"
  grade: side result
  back_translation: |
    For reals s2 != 0, K, m: ((s2 + 0)/(K m)) (1 + (m - 1) * 0/(s2 + 0)) = s2/(K m).
- alias: sec_3_2_ratio
  label: "Section 3.2, ratio representation"
  grade: matched
  back_translation: |
    For every natural K, sizes N_i in N and reals y_ij (j < N_i): (sum_{i<K} sum_j
    y_ij)/(sum_{i<K} N_i) = ( (sum_{i<K} sum_j y_ij)/K ) / ( (sum_{i<K} N_i)/K ).
- alias: eq_6
  label: "Equation (6)"
  grade: regularity
  back_translation: |
    Hypotheses: pairs (X_k, Y_k), k in N, of real random variables on a probability space,
    X_0 and Y_0 in L2, the pairs mutually independent and each distributed as (X_0, Y_0).
    Dependence within a pair is arbitrary. All X_k, Y_k are measurable. mx != 0. Z is a real
    random variable on any probability space with law N(0, s2), where s2 = (Var Y_0 - 2 R
    Cov(X_0,Y_0) + R^2 Var X_0) / mx^2, with mx = E X_0, my = E Y_0, R = my/mx (the Lean
    takes the nonnegative part of s2; s2 is a variance of (Y - R X)/mx, so this changes
    nothing; s2 = 0 gives the point mass at 0). (Here X_i plays the cluster size and Y_i the
    cluster total.) Conclusion: sqrt(K) ( (sum_{i<K} Y_i)/(sum_{i<K} X_i) - my/mx )
    converges in distribution to Z as K -> infinity.
- alias: eq_6_const_size
  label: "Equation (6)"
  grade: side result
  back_translation: |
    Reals sS2, muS, K, m, s2, tau2 with m != 0 and sS2 = m s2 + m^2 tau2: (1/(K m^2)) (sS2 -
    2 (muS/m) * 0 + (muS/m)^2 * 0) = (s2 + m tau2)/(K m). The two zeros stand where Cov(S,N)
    and Var N would be; no random variables appear.
- alias: sec_3_3_iff
  label: "Section 3.3, weighted and unweighted means"
  grade: repair
  back_translation: |
    K ≥ 1, reals N_i, mu_i (i < K) with sum N_i != 0. Then (sum N_i mu_i)/(sum N_i) = (sum
    mu_i)/K if and only if sum_i (N_i - Nbar)(mu_i - mubar) = 0, where Nbar, mubar are plain
    averages.
- alias: sec_3_3_counterexample
  label: "Section 3.3, weighted and unweighted means"
  grade: counterexample
  back_translation: |
    For N = (1,2,3) and mu = (0,1,0): (sum N_i mu_i)/(sum N_i) = (sum mu_i)/3, and N_1 !=
    N_2, and mu_1 != mu_2.
- alias: eq_7_iid
  label: "Equation (7)"
  grade: regularity
  back_translation: |
    X_k iid real random variables, 0 < p < 1, q real, F(s) = P(X_0 ≤ s) with F(q) = p and
    derivative f > 0 at q. For every real t: P(sqrt(n)(X_(floor(np)) - q) ≤ t) tends to N(0,
    p(1-p)/f^2)((-infinity, t]) as n -> infinity. Here X_(r) is the r-th order statistic of
    X_0, ..., X_{n-1}.
- alias: eq_7_clustered
  label: "Equation (7)"
  grade: regularity
  back_translation: |
    Clusters i in N have random sizes N_i and observations Y_ij, j < N_i; S_i(s) = #{j < N_i
    : Y_ij ≤ s}. N_0 is in L2 with E N_0 != 0; N_i and S_i(s) are measurable; for every s
    the triples (N_i, S_i(q), S_i(s)) are iid across i. F(s) = E S_0(s)/E N_0 has F(q) = p >
    0 and derivative f > 0 at q, and tau > 0 with tau^2 = (Var S_0(q) - 2p Cov(N_0, S_0(q))
    + p^2 Var N_0)/(E N_0)^2. Let M be the number of observations in the first K clusters
    and x_(r) their order statistics. For every real t: P(sqrt(K)(x_(floor(Mp)) - q) ≤ t)
    tends to N(0, tau^2/f^2)((-infinity, t]) as K -> infinity.
- alias: sec_4_2_duality
  label: "Section 4.2, outer confidence interval"
  grade: side result
  back_translation: |
    For x in R^n: count(q) := #{i : x_i ≤ q}; x_(r) := the least x_i with count(x_i) ≥ r (0
    if none). For 1 ≤ r ≤ n and every real q: x_(r) ≤ q if and only if r ≤ count(q).
- alias: sec_4_2_outer
  label: "Section 4.2, outer confidence interval"
  grade: side result
  back_translation: |
    For x in R^n: count(q) := #{i : x_i ≤ q}; x_(r) := the least x_i with count(x_i) ≥ r (0
    if none). For 1 ≤ L ≤ n, 1 ≤ U ≤ n and every real q: (x_(L) ≤ q and q < x_(U)) if and
    only if (L ≤ count(q) < U).
- alias: sec_4_2_event
  label: "Section 4.2, outer confidence interval"
  grade: side result
  back_translation: |
    For x in R^n: count(q) := #{i : x_i ≤ q}; x_(r) := the least x_i with count(x_i) ≥ r (0
    if none). For any set Omega, map X: Omega -> R^n, 1 ≤ L, U ≤ n and real q: the set {w :
    X(w)_(L) ≤ q < X(w)_(U)} equals the set {w : L ≤ #{i : X_i(w) ≤ q} < U}. No probability
    or coverage level appears.
- alias: sec_4_2_ranks
  label: "Section 4.2, outer confidence interval"
  grade: side result
  back_translation: |
    x in R^n, n ≥ 1, q real, h ≥ 0, 0 < p - h, p + h < 1. With L = ceil(n(p - h)) and U =
    floor(n(p + h)) + 1: (x_(L) ≤ q and q < x_(U)) if and only if |#{i : x_i ≤ q}/n - p| ≤
    h.
- alias: sec_4_2_coverage_iid
  label: "Section 4.2, outer confidence interval"
  grade: weaker
  back_translation: |
    X_k iid, P(X_0 ≤ q) = p with 0 < p < 1, z ≥ 0. With h = z sqrt(p(1-p))/sqrt(n), L =
    ceil(n(p - h)), and U = floor(n(p + h)) + 1, P(X_(L) ≤ q < X_(U)) tends to P(|N(0,1)| ≤
    z) as n -> infinity. This is the iid part of the claim.
- alias: sec_4_2_coverage_clustered
  label: "Section 4.2, outer confidence interval"
  grade: weaker
  back_translation: |
    Clusters as in eq_7_clustered, with only the pairs (N_i, S_i(q)) iid across i, both in
    L2, E N_0 != 0, p = E S_0(q)/E N_0 in (0,1), tau > 0 as in eq_7_clustered, and z ≥ 0.
    tauhat_K is any sequence of random variables tending to tau in probability. With M the
    pooled sample size of K clusters, h = z tauhat_K/sqrt(K), L = ceil(M(p - h)), and U =
    floor(M(p + h)) + 1, P(x_(L) ≤ q < x_(U)) tends to P(|N(0,1)| ≤ z). The consistency of
    tauhat_K is a hypothesis, and the post-adjusted interval does not appear.
- alias: step_5_repaired
  label: "Section 4.2, pre-adjustment step 5"
  grade: repair
  back_translation: |
    K iid clusters with square-integrable size N_k and count S_k of observations ≤ q, E N_0 ≠ 0,
    p = E S_0/E N_0 in (0, 1), and z ≥ 0. tau^2 is the Delta-method variance of the ratio of
    sums, and tauhat_K is a consistent estimate of tau (a hypothesis). With n the total number of
    observations, the pooled order statistics at the ranks n(p +- z tauhat_K/sqrt(K)), rounded and
    with the + 1 in the upper one, cover q with probability tending to P(|N(0,1)| ≤ z).
- alias: step_5_printed
  label: "Section 4.2, pre-adjustment step 5"
  grade: counterexample
  back_translation: |
    With n = 10000, p = 0.95, sigma = sqrt(p(1-p)), and z = 1.96: n(p - z sigma) < 5300 and
    n(p + z sigma) > n, while 9457 < n(p - z sigma/sqrt(n)) and n(p + z sigma/sqrt(n)) <
    9543.
- alias: sec_5_2_augment
  label: "Section 5.2, data augmentation"
  grade: matched
  back_translation: |
    For a finite set s, a decidable predicate 'present' and x: s -> R: (sum of x over
    present i in s)/(number present) = ( (sum_{i in s} x_i 1[present i])/|s| ) / ( (sum_{i
    in s} 1[present i])/|s| ).
- alias: sec_5_2_cov
  label: "Section 5.2, data augmentation"
  grade: regularity
  back_translation: |
    I, X, I', X' in L2 of a probability space; reals a, b, a', b' with a != 0, a' != 0. With
    W = (X - (b/a) I)/a and W' = (X' - (b'/a') I')/a': Cov(W, W') = [ Cov(X,X') - (b'/a')
    Cov(X,I') - (b/a) Cov(I,X') + (b/a)(b'/a') Cov(I,I') ] / (a a').
- alias: eq_8_gls
  label: "Equation (8)"
  grade: regularity
  back_translation: |
    Finite index sets; S positive definite, M with trivial kernel, theta a vector, X a
    random vector with coordinates in L2, E X = M theta, and Cov X = S. With A = (M^T S^-1
    M)^-1 M^T S^-1: E(A X) = theta and Cov(A X) = (M^T S^-1 M)^-1. Normality is not used.
- alias: eq_8_mle
  label: "Equation (8)"
  grade: regularity
  back_translation: |
    S positive definite, M with trivial kernel, x a vector, b != A x with A as in eq_8_gls.
    Then (x - M A x)^T S^-1 (x - M A x) < (x - M b)^T S^-1 (x - M b). The normal likelihood
    itself does not appear; it is a decreasing function of this quadratic form.
- alias: eq_8_unbiased
  label: "Equation (8)"
  grade: side result
  back_translation: |
    Finite index sets m, k; real matrices M (m x k) and S (m x m) with det(M^T S^-1 M) a
    unit (S^-1 is the zero matrix if S is singular). Then (M^T S^-1 M)^-1 M^T S^-1 M =
    identity. No random vector or expectation appears.
- alias: eq_8_cov
  label: "Equation (8)"
  grade: side result
  back_translation: |
    M, S as above with S symmetric, det S a unit and det(F) a unit, F = M^T S^-1 M, A = F^-1
    M^T S^-1: A S A^T = F^-1. No random vector, variance, or likelihood appears.
- alias: eq_8_crossover_gls
  label: "Equation (8)"
  grade: side result
  back_translation: |
    a > 0 and c^2 < ab. For the 4 x 3 matrix M with M(th1, th2, D) = (th1 + D, th2, th1, th2
    + D) and S = diag(Sigma, Sigma), Sigma = [[a, c], [c, b]], the third coordinate of (M^T
    S^-1 M)^-1 M^T S^-1 x is w . x, with w = (b+c, -(a+c), -(b+c), a+c)/(a+b+2c), for every
    x in R^4.
- alias: eq_8_crossover_estimator
  label: "Equation (8)"
  grade: side result
  back_translation: |
    a > 0 and c^2 < ab; X a random vector in R^4 with coordinates in L2, mean (th1 + D, th2,
    th1, th2 + D), and covariance diag(Sigma, Sigma) as in eq_8_crossover_gls. With w as
    there: E(w . X) = D and Var(w . X) = 2(ab - c^2)/(a + b + 2c).
- alias: eq_8_crossover
  label: "Equation (8)"
  grade: side result
  back_translation: |
    Reals a, b, c with a + b + 2c != 0, w := (b+c, -(a+c), -(b+c), a+c)/(a+b+2c). For all
    th1, th2, D: w . (th1 + D, th2, th1, th2 + D) = D. The weights w are defined directly;
    eq_8_crossover_gls shows that they are the GLS weights.
- alias: eq_8_crossover_var
  label: "Equation (8)"
  grade: side result
  back_translation: |
    With w := (b+c, -(a+c), -(b+c), a+c)/(a+b+2c) and a + b + 2c != 0: (a w1^2 + 2c w1 w2 +
    b w2^2) + (a w3^2 + 2c w3 w4 + b w4^2) = 2(ab - c^2)/(a + b + 2c). The weights w are
    defined directly; eq_8_crossover_gls shows that they are the GLS weights, and no random
    variables appear.
- alias: eq_8_equal_var
  label: "Equation (8)"
  grade: side result
  back_translation: |
    For reals a, c with a + c != 0: the weights w evaluated at b = a equal (1/2, -1/2, -1/2,
    1/2). Only this direction is stated, not the converse.
- alias: eq_8_common_cov
  label: "Equation (8)"
  grade: side result
  back_translation: |
    With w = crossover weights at a = 2, b = 1, c = 0: the formula 2(ab - c^2)/(a+b+2c) is
    4/3, and (2 w1^2 + w2^2) + (w3^2 + 2 w4^2) = 5/3. The second is the variance of w . X
    when the groups have covariances diag(2,1) and diag(1,2).
```

## Proof sketches

```yaml
- label: "Equation (1)"
  sketch: |
    PaperLib's Fréchet delta method (`tendstoInDistribution_smul_fderiv_of_hasFDerivAt`) with
    the scale `√n` gives `√n (φ(Tₙ) − φ(θ)) ⇒ φ'(θ) Z`, and `φ'(θ) Z` is `N(0, φ'(θ)²)` by
    scaling (`hasLaw_const_mul_gaussian`). The paper's route is a Taylor expansion with a
    quadratic remainder; the Lean needs only the derivative at `θ`. For `φ(x) = |x|` and `Tₙ =
    g/√n`, `√n |Tₙ|` equals `|g|`. A normal limit would have to equal the law of `|g|`, which
    gives no mass to the negative half-line and no mass to any point. A normal law with positive
    variance fails the first, and a point mass fails the second.
- label: "Section 2.1, variance of the difference"
  sketch: |
    For iid pairs `Ȳ − X̄` is the linearization `W` with `μx = μy = 1`, so `variance_diff_means`
    is `variance_mean_ratioW` at those values: independence across indices leaves the diagonal
    covariances (`cov_mean_mean_iid`), and dividing by `n²` gives `(σy² + σx² − 2σxy)/n`.
    `integral_diff_means` is linearity of the integral. `diff_means_clt` applies Mathlib's CLT
    to the iid differences `Yₖ − Xₖ`, whose variance is `variance_sub_eq`.
- label: "Equation (2)"
  sketch: |
    Fieller's set is the sublevel set of a quadratic in `ρ`. `fiellerQuad_eq` completes the
    square as `x̄² (1 − g) ((ρ − c)² − h²)`, and `fiellerQ_nonneg` writes the radicand as `(1 −
    g)(v₂₂ − v₁₂²/v₁₁) + (v₁₂ − R v₁₁)²/v₁₁`, which is nonnegative for a positive semidefinite
    `v` and `g ≤ 1`. So for `g < 1` the set is `|ρ − c| ≤ h` (`fieller_mem_iff`). The printed
    centre is `(c − 1) − g/(1 − g)` by algebra (`printed_center_sub`), which differs from `c −
    1` when `g` is neither 0 nor 1. The printed `g` is `n²` times `t²(s_x²/n)/x̄²`
    (`printed_g_eq`).
- label: "Equation (3)"
  sketch: |
    With `W(x, y) = (y − (μy/μx) x)/μx`, the paper's first-order term is `W(x̄, ȳ)` and `ȳ/x̄ −
    μy/μx = (μx/x̄) W(x̄, ȳ)` holds exactly when `x̄ ≠ 0`, so no Taylor remainder is needed. `W`
    is linear, so its value at the sample means is the mean of the `Wᵢ` (`ratioW_mean`).
- label: "Equation (4)"
  sketch: |
    `cov_ratioW` expands the covariance of two linearizations by bilinearity, which gives `Var
    W`, and `cov_mean_mean_iid` divides it by `n` for the mean. For the limit, Mathlib's CLT
    (`tendstoInDistribution_inv_sqrt_mul_sum_sub`) applies to `√n W̄ₙ`, the strong law
    (`strong_law_ae_real`) gives `μx/X̄ₙ → 1`, and Slutsky combines them. The ratio statistic
    agrees almost surely with that product once `X̄ₙ ≠ 0`. The percent change differs from the
    ratio by the constant 1 on the same event, and consistency is the strong law applied to the
    numerator and the denominator. For the coverage (`eq4_interval_coverage`, a case of
    `delta_interval_coverage`), the sample covariance is strongly consistent
    (`sampleCov_ae_tendsto`, the strong law applied to the products), so the estimated standard
    deviation converges. `tendsto_measure_abs_le` then turns `√n (R̂ − R) ⇒ N(0, σ²)` and `σ̂ →
    σ` into the probability of `|√n (R̂ − R)| ≤ z σ̂`, by Slutsky and the portmanteau theorem.
- label: "Section 2.2, bias correction"
  sketch: |
    `ratio_sub_second_order` is the exact identity `ȳ/x̄ − R = W − W (x̄ − μx)/μx + W (x̄ −
    μx)²/(μx x̄)`. `W` has mean zero, and `E_second_order_term` gives the middle term the mean
    `(R σx² − σxy)/(n μx²)`, the leading bias of `Ȳ/X̄`. The paper adds an estimate of it, which
    moves the estimate the wrong way: in `pestText_bias_example`, a sum over the four samples of
    the two-point law, the bias rises from `1/24` to `13/216`. `bias_text_eq` is algebra: the
    text's `(n x̄)²` gives Algorithm 1's term divided by `n`, and `bias_text_ne_alg` evaluates
    both at `n = 2`. Lean does not bound the third term of the identity in general.
- label: "Algorithm 1"
  sketch: |
    `vestAlg_eq_ratio_variance` clears denominators to match `vest` with equation (4)'s
    variance. For the bias term, `E W = 0` at the true means, so the mean of `−W̄ (X̄ − μx)/μx`
    is `−Cov(W̄, X̄)/μx`; `cov_mean_mean_iid` and `Cov(W, X) = (σxy − R σx²)/μx` give `(R σx² −
    σxy)/(n μx²)` (`E_second_order_term`). `bc` is its plug-in, so it should be subtracted.
    `pestAlg_bias_example` sums over the four samples of a two-point law: the bias is `1/24`
    with no correction, `17/216` as printed, and `1/216` with `bc` subtracted.
    `delta_interval_coverage` shows that `√n bc → 0` almost surely, so any multiple of `bc`
    leaves the asymptotic coverage unchanged.
- label: "Equation (5)"
  sketch: |
    `covariance_two_level` splits each covariance by PaperLib's law of total covariance, `Cov(U,
    V) = E Cov(U, V | 𝒢) + Cov(E[U | 𝒢], E[V | 𝒢])`. The conditional part is `σ²` on the
    diagonal and zero otherwise, by conditional independence; the other part is `Cov(μᵢ, μᵢ')`,
    which is `τ²` within a cluster and zero between clusters. `variance_cluster_mean` expands
    the variance of the total as a double sum and gets `(σ² + mτ²)/(Km)`, and `donner_eq`
    rewrites it in the intra-cluster correlation form. The two extreme cases are substitutions.
- label: "Section 3.2, ratio representation"
  sketch: |
    Dividing the numerator and the denominator by the number of clusters leaves the ratio
    unchanged; with no clusters both sides are zero by convention.
- label: "Equation (6)"
  sketch: |
    `cluster_clt` is `ratio_clt` read with the cluster size as the denominator variable and the
    cluster total as the numerator, after cancelling `K` in the two sample means. For equal
    sizes, `clusterVar_eq_of_const_size` sets the size variance and covariance to zero by hand,
    takes `σS² = mσ² + m²τ²` as given, and simplifies to equation (5).
- label: "Section 3.3, weighted and unweighted means"
  sketch: |
    The centred cross-product `∑ (Nᵢ − N̄)(μᵢ − μ̄)` equals `∑ Nᵢμᵢ − (∑ Nᵢ)(∑ μᵢ)/K`, so it
    vanishes exactly when the weighted and plain means agree. Sizes `(1, 2, 3)` with means `(0,
    1, 0)` have zero cross-product although neither sizes nor means are constant, which refutes
    the printed "only if".
- label: "Equation (7)"
  sketch: |
    The proof is the count duality, not a Bahadur representation. `orderStat_le_iff` turns `√K
    (x₍⌊Mp⌋₎ − q) ≤ t` into `⌊Mp⌋ ≤ #{x ≤ q + t/√K}`, that is, `0 < ∑ᵢ (Sᵢ(q + t/√K) − p Nᵢ) +
    1`. Replacing `Sᵢ(q + t/√K)` by `Sᵢ(q)` changes the sum over `√K` by a term whose mean tends
    to `E N · f t`, by the derivative of `F` (`tendsto_sqrt_mul_sub`). Its variance tends to
    zero, because the increments are monotone in `t`, dominated by `Nᵢ`, and small in mean
    (`tendsto_integral_sq_of_dominated`). Mathlib's CLT for `Sᵢ(q) − p Nᵢ` and Slutsky give the
    limit of the sum, and the probability that it is positive is the normal distribution
    function. The iid case takes `Nᵢ = 1`, where `τ² = p(1 − p)`.
- label: "Section 4.2, outer confidence interval"
  sketch: |
    `orderStat_le_iff` says `x₍ᵣ₎ ≤ q` holds exactly when `r ≤ #{i : xᵢ ≤ q}`. At the ranks
    `⌈n(p − h)⌉` and `⌊n(p + h)⌋ + 1` this makes coverage the event `|Ȳ − p| ≤ h`
    (`outerCI_ranks_iff`), for any joint law. `outerCI_coverage` combines a normal limit for `√K
    (Ȳ − p)` with a consistent `τ̂` through `tendsto_measure_abs_le`; the ranks fall in the
    sample with probability tending to one. For iid data the limit is the CLT for the
    indicators, and for clusters it is `cluster_clt` with the cluster counts. The consistency of
    the paper's plug-in variance is a hypothesis, and the post-adjusted interval is not treated.
- label: "Section 4.2, pre-adjustment step 5"
  sketch: |
    `printed_ranks_example` brackets `√(.95 · .05)` between `.2179` and `.218` and evaluates
    both versions of the ranks at `n = 10000`: the printed upper rank exceeds `n`, because `z σ`
    is not divided by `√n`. The repair is `outerCI_coverage_clustered`, where the half-width `z σ/√n`
    gives asymptotic coverage `P(|N(0, 1)| ≤ z)` by the count duality and the ratio CLT for
    the cluster counts.
- label: "Section 5.2, data augmentation"
  sketch: |
    The sum over present users equals the sum of the augmented values and their number equals
    the sum of the indicators; dividing both by the number of users changes nothing.
    `cov_ratioW` gives the covariance of the two linearized ratios by bilinearity of covariance.
- label: "Equation (8)"
  sketch: |
    `gls_mean_cov` uses linearity of the mean and bilinearity of the covariance for `A X̄`,
    then the matrix identities `A M = 1` and `A Σ Aᵀ = (MᵀΣ⁻¹M)⁻¹` (`gls_unbiased`,
    `gls_cov`). `gls_unique_minimizer` is PaperLib's
    characterization of the minimizer of the generalized residual sum of squares, which is the
    normal maximum likelihood estimate. For the cross-over model, `crossoverW_eq_gls` identifies
    the explicit weights with the GLS row for `Δ`, and `crossover_estimator` gives the mean `Δ`
    and the variance `2(ab − c²)/(a + b + 2c)` by bilinearity of covariance.
    `crossover_common_cov_fails` evaluates these weights when the two groups have different
    covariances.
```
