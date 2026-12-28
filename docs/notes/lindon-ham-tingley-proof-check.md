# Proof check: Lindon, Ham, Tingley & Bojinov, "Anytime-Valid Inference in Linear Models and Regression-Adjusted Causal Inference" (arXiv:2210.08589)

Lean: `ExperimentLib/Papers/LindonHamTingley/` (namespace `ExperimentLib.LindonHamTingley`).
Sorry-free; `scripts/axcheck.sh` passes on all 66 aliases in `Paper.lean` (53 results and 13
witnesses), which use only `propext`, `Classical.choice`, and `Quot.sound`. `Paper.lean` indexes the
numbered results by the paper's numbering. Python mirror: `tests/test_exact_lindon_ham_tingley.py`
(33 tests; exact `Fraction` arithmetic for the linear algebra, mpmath at 50 digits for the integrals
and expansions, scipy quadrature for Theorem 4.5, and one Monte Carlo for Corollary 4.4).

Source: arXiv v5 (7 July 2025), LaTeX source in `~/data/experiment-lib/papers/2210.08589/src/main.tex`
(line numbers below refer to it), with the PDF beside it. The v5 document is titled as above and
has four authors; the arXiv listing still carries the title "Anytime-Valid Linear Models and
Regression Adjusted Causal Inference in Randomized Experiments". Licence: arXiv non-exclusive
distribution licence 1.0 (so `formalPapers := .ineligible`). Results share one counter per
section: Lemma 3.1 to Theorem 3.4, Theorem 4.1 to Proposition 4.7, Lemma 5.1 to Theorem 5.5, and
Lemmas 6.1 and 6.2 in the main text; Theorem A.1, Corollary A.2, Lemmas B.1 to B.5, and Lemmas
C.1 to C.3 in the supplement. Equations run (1) to (52).

Read from: LaTeX source (`src/main.tex`, arXiv v5); the outline below was backfilled from it on
2026-12-24. The original check also used the LaTeX source, as the source paragraph and its line
numbers show.

## Summary

The anytime-valid F-test at the center of the paper is correct for one tested coefficient, and Lean
now proves it from the Gaussian model. With any number of nuisance coefficients, the closed form (9)
is the ratio of marginal likelihoods (Theorem 4.1), and under every null distribution it is a
martingale with mean one from the first time the design has full rank and a positive residual degree
of freedom, so it reaches `1/α` with probability at most `α`. Inverting it gives a confidence
sequence (Corollary 4.3). Lean replaces the two theorems the paper cites for this step (Wijsman's
representation and Stein's theorem) by a direct right-Haar computation. Lemma 3.1 is proved in full,
from the group action. Theorem 5.5 is also proved in full, as are the classical F-test facts of
Theorem A.1 and Corollary A.2, after correcting an exponent in A.1. The g-prior statistic `G_n` of
eq. (17) is the Bayes factor with prior `Φ_n = (g/n)Z̃'Z̃`, and the delayed start of eq. (18) is
right (247 observations for `g = 10⁴` and 27 for `g = 10²`; computed, mirror test).

What is wrong, most severe first:

1. **Corollary 4.4 is false as printed (major).** The test of a contrast `Eδ = 0` keeps the design
   `Z̃† = Z̃E'`, the residual on `C(X)` alone. It should be the residual on `C([X, ZN])`, which
   differs unless `E Z̃'Z̃ N = 0`. Lean shows that the printed process is not a supermartingale
   under some distribution in the null, for any filtration, and proves that the corrected process is
   a martingale for one contrast of any number of coefficients. In a simulation the printed
   statistic exceeds `1/α` in more than half of the runs under the null.
2. **The recipe for a nonzero point null `Eδ = e₀` subtracts the wrong vector (moderate).** The
   paper replaces `Y` by `Y - ZE'e₀`. That is right only when `EE'e₀ = e₀`. With `E = 2`, `e₀ = 1`,
   and the true value `δ = 1/2`, a true null becomes a coefficient of `-3/2`. The right vector is
   `ZE'(EE')⁻¹e₀`. Lean proves the counterexample and the repair.
3. **The error term of Theorem 4.6 is wrong (moderate).** The proof drops a second-order
   log-determinant term of order `‖R_n‖²`, which is not `O(R_n/n)`. The leading terms are right and
   `log E_n - log G_n → 0` survives. Lean proves the exact error at `ξ̂ = 0`; the case `ξ̂ ≠ 0` rests
   on high-precision numerics.
4. **Three variance formulas in Sections 5 and 7 are wrong (minor).** The standard error `se(τ̂)`
   lacks the square root on `(W'W)⁻¹_ττ`, `rse(τ̂)` multiplies matrices that do not conform, and the
   homoskedastic plug-in after Theorem 5.4 has a spurious factor `n`. Exact computation.
5. **The proof of Theorem 5.5 asserts its key step (minor).** It states `F(1) ≥ 0` with no argument.
   The step is true and the theorem holds: Lean proves both.
6. **Theorem A.1 drops an exponent (minor).** The likelihood ratio is `(1 + (d/ν)f)^{n/2}`, not
   `1 + (d/ν)f`. Lean counterexample (`4` against `2`) and repair. The test is unchanged.
7. **The proof of Lemma C.3 swaps convex and concave (minor).** For `λ < 1/2` the printed argument
   does not give the bound. The lemma is true; Lean proves it from Bernoulli's inequality.
8. **The proof of Theorem 4.5 maximizes an approximation (minor).** The theorem is true by a hand
   argument from the exact first-order condition (finding 8); it is not formalized.
9. **Nits**, listed in finding 9.

Not proved: the GROW/REGROW optimality and the invariant sufficiency claimed in Theorem 4.1, the
forms of Theorem 4.1 and Corollary 4.3 for `d > 1`, Corollary 4.4 for `k > 1`, and the asymptotic
results 4.2, 4.5, 5.2, 5.4, B.3, C.1, and C.2.

## Paper outline

```yaml
estimand: "The coefficients of interest $\\bdelta$ of the linear model (and contrasts $\\bE\\bdelta$); in Section 6 the average treatment effect $\\tau^\\star = \\mathbb{E}[y_i(1) - y_i(0)]$."
settings:
  invariance:
    random: "The outcome sequence Y_n; under a Bayesian alternative also the parameter drawn from its prior"
    fixed: "The group G, the invariant parameter and the statistics m_n"
    law: "A G-invariant parametric family with a simple null and alternative for the invariant statistics"
    results: ["Invariance setup", "Lemma 3.1", "Definition 3.2", "Lemma 3.3", "Theorem 3.4"]
  gaussian-linear-model:
    random: "Y_n; under the Bayesian alternative also delta"
    fixed: "The design X_n, Z_n and the nuisance parameters beta and sigma^2"
    law: "y_i independent N(x_i' beta + z_i' delta, sigma^2), with delta ~ N(0, sigma^2 Phi^{-1}) under the mixture alternative and fixed under Theorems 4.2 and 4.5"
    results: ["Model (7)", "OLS and F statistic", "Section 4 hypotheses", "Theorem 4.1", "Theorem 4.2", "Corollary 4.3", "Corollary 4.4", "Contrast point null", "Theorem 4.5", "Theorem 4.6", "Equation (18)", "Theorem A.1", "Corollary A.2", "Lemma B.3"]
  robust-iid:
    random: "(w_i, eps_i), i.i.d."
    fixed: "gamma, the contrast matrix E and g"
    law: "Any i.i.d. law with E[eps w] = 0 and the stated moments"
    results: ["Section 5 model", "Proposition 5.2", "Proposition 5.3", "Theorem 5.4", "Lemma C.1", "Lemma C.2"]
  gaussian-sequence:
    random: "G_i"
    fixed: "mu, Sigma and g"
    law: "i.i.d. N(mu, Sigma)"
    results: ["Lemma 5.1"]
  randomized-experiment:
    random: "Units (covariates and potential outcomes) and treatment T_i"
    fixed: "The assignment probability rho"
    law: "Simple random sampling with T_i ~ Bernoulli(rho) and SUTVA"
    results: ["Section 6 setup", "Lemma 6.1", "Lemma 6.2"]
  deterministic:
    random: "Nothing; identities and inequalities"
    fixed: "All quantities"
    law: "None"
    results: ["Equation (23)", "Proposition 4.7", "Theorem 5.5", "Lemma B.1", "Lemma B.2", "Lemma B.4", "Lemma B.5", "Lemma C.3"]
results:
  - label: "Section 2 definitions"
    kind: "definition"
    source: "own"
    statement: |2-
      Consider a set of probability measures $\mathcal{P}$ with a subset $\mathcal{H}_0 \subset \mathcal{P}$ defining a null hypothesis.
      An $e$-\textit{variable} \citep{grunwald} relative to a collection of distributions $\mathcal{H}_0$ is a nonnegative random variable satisfying
      $\mathbb{E}_P[E] \leq 1$ for all $P \in \mathcal{H}_0$.

      A \textit{conditional} $e$-\textit{variable} $C_n$ on a sample space equipped with a filtration $\mathcal{F}_n$, is a nonnegative $\mathcal{F}_n$-measurable random variable satisfying
      $\mathbb{E}_P[C_n | \mathcal{F}_{n-1}] \leq 1$ for all $ P \in \mathcal{H}_0$.
      A sequence $(E_n)_{n=1}^\infty$ adapted to $\mathcal{F}_n$ is a \textit{test martingale} \citep{shafer} relative to $H_0$ if $E_n$ is a nonnegative supermartingale for all $P \in \mathcal{H}_0$.

      A test martingale is actually a stronger condition than necessary to obtain the former time-uniform Type-I error guarantee.
      Instead, it suffices to show that for all $P \in \mathcal{H}_0$ there exists a $P$-nonnegative supermartingale $(M_n^P)_{n=1}^\infty$ such that $E_n\leq M_n^P$ $\forall n \in \mathbb{N}$ $P$-almost surely.
      Such a process is called an $e$-\textit{process} \citep{grunwaldramdas}.
      A $p$-\textit{process} $(p_n)_{n=1}^\infty$ is a sequence of nonnegative random variables satisfying $\mathbb{P}_P[\exists n \in \mathbb{N} : p_n\leq \alpha ] \leq \alpha$ for all $P \in \mathcal{H}_0$, and is readily obtained using $p_n = 1/E_n$.
      Similarly, the stopped process $p_\tau$ is a $p$-\textit{variable} (more commonly $p$-\textit{value}).
      A \textit{confidence sequence} $(C_n^\alpha)_{n=1}^\infty$ for a sequence of estimands $(\theta_n)_{n=1}^\infty$ is a sequence of sets satisfying $\mathbb{P}_P[\theta_n \in C_n^\alpha\,\, \forall n\in\mathbb{N}] \geq 1-\alpha$ for all $P \in \mathcal{H}_0$, providing a time-uniform $1-\alpha$ \textit{coverage} guarantee.
    inherits: []
    depends_on: []
    readings: []
  - label: "Invariance setup"
    kind: "definition"
    source: "own"
    statement: |2-
      Now consider a sequence $(y_i)_{i=1}^\infty$ of i.i.d. outcomes from $P_{\theta}$ for some $\theta \in \Theta$ and let $\bY_n = (y_1, \dots, y_n) \in \mathbb{R}^n$ denote first $n$ outcomes.
      A statistic $m_n(\bY_n)$ is said to be \textit{invariant} if $m_n(g \bY_n) = m_n(\bY_n)$ for all $g \in G$.
      The \textit{orbit} of $\bY_n$ is the set $\mathcal{O}(\bY_n) = \{g\bY_n : g \in G\}$.
      A \textit{maximal invariant} statistic is an invariant statistic that is constant on orbits and assigns a unique value to each orbit i.e., $m(\bY_n')=m(\bY_n)$ $\Rightarrow$ $\bY_n' = g\bY_n$ for some $g \in G$.

      Consider testing $H_0: \xi = \xi_0$ against either a frequentist alternative $H_1: \xi = \xi_1$ or a Bayesian alternative $H_1: \xi \sim \Pi$.
      In either case the only free parameters are the nuisance parameters $\rho$, so we can write $H_0: \bY_n \sim P_\rho$ vs $H_1: \bY_n \sim Q_\rho$ for some $\rho \in \mathrm{P}$ ($Q_\rho$ is the Bayes marginal for the Bayesian alternative)\footnote{Note we refrain from introducing additional notation to distinguish between the probability measures for single outcomes $P$, vectors $P^{(n)}$, and sequences $P^{(\infty)}$, as it is clear from the context.}.
      If $m_n(\bY_n)$ is a maximal invariant then we can simply write $m_n(\bY_n) \sim P$ and $m_n(\bY_n) \sim Q$ (dropping the index $\rho$) as the distribution of $m_n(\bY_n)$ is unaffected by $\rho$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Model (7)"
    kind: "assumption"
    source: "own"
    statement: |2-
      Consider a sequence of observations from the parametric (relaxed later) linear model
      \begin{equation}
      \label{eq:base_model}
          y_i| \bbeta, \bdelta, \sigma^2 \overset{iid}\sim N(\bx_i'\bbeta + \bz_i'\bdelta,\sigma^2),
      \end{equation}
      with $\bbeta \in \mathbb{R}^{p}$ and $\bdelta \in \mathbb{R}^d$.
      The parameterization in  \eqref{eq:base_model} splits the parameters into those of interest, $\bdelta$, and those that are nuisance, $\rho = (\bbeta,\sigma^2)$.
      In matrix notation, $\bY_n|\bbeta, \bdelta, \sigma^2 \sim N(\bX_n\bbeta + \bZ_n\bdelta, \sigma^2 \bI_n)$, which we write concisely as $\bY_n| \bgamma, \sigma^2 \sim N(\bW_n \bgamma, \sigma^2 \bI_n)$ where $\bW_n = [\bX_n, \bZ_n]$ and $\bgamma' = [\bbeta', \bdelta']$.
      Let $\mathcal{C}(\bA) = \{\sum_{i} c_i \bA_i : c_i \in \mathbb{R}, \bA_i = \bA \be_i\}$ denote the column space of a matrix $\bA$, $\mathcal{C}(\bA)^\perp$ the orthogonal complement of $\mathcal{C}(\bA)$, and $P_\bA = \bA (\bA ' \bA)^{-1}\bA'$ the orthogonal projection operator onto $\mathcal{C}(\bA)$.

      Let $s^2_n(\bY_n) = \bY_n'(\bI_n-\pwn)\bY_n / \nu_n$ where $\nu_n = n-p-d$ denote the linear model estimator of $\sigma^2$.
    inherits: []
    depends_on: []
    readings:
      - choice: "Rank of the design and sample size"
        reading: "W_n has full column rank and n > p + d"
        evidence: "The projection formula inverts A'A, and nu_n = n - p - d is used as degrees of freedom."
      - choice: "Whether the covariates are random"
        reading: "The Gaussian law of Y_n is conditional on the design X_n, Z_n"
        evidence: "The model is written as the law of Y_n given the parameters with the design matrices entering only the mean; Theorems 4.2 and 4.6 then ask for almost sure limits of the Gram matrix."
  - label: "OLS and F statistic"
    kind: "definition"
    source: "own"
    statement: |2-
      Recall in a classical linear model theory the sampling distribution of the ordinary least squares estimator for $\bdelta$ is $\hat{\bdelta}_n | \sigma^2 \sim N(\bdelta, \sigma^2(\tilde{\bZ}_n'\tilde{\bZ}_n)^{-1})$, where $\tilde{\bZ}_n'\tilde{\bZ}_n = \bZ_n'(\pwn - \pxn)\bZ_n=\bZ_n'(\bI_n - \pxn)\bZ_n$.
      Let $s^2_n(\bY_n) = \bY_n'(\bI_n-\pwn)\bY_n / \nu_n$ where $\nu_n = n-p-d$ denote the linear model estimator of $\sigma^2$.
      We can estimate the parameter $\bxi$ via $\hat{\bxi}_n = \hat{\bdelta}_n / \sqrt{s^2_n(\bY_n)}$ and form the $F$-statistic
      \begin{equation}
          F_n = \frac{\hat{\bxi}_n \tilde{\bZ}_n'\tilde{\bZ}_n \hat{\bxi}_n}{d}= \frac{\bY_n(\pwn - \pxn) \bY_n / d}{ \bY_n (\bI_n - \pwn) \bY_n / (n-p-d) },
      \end{equation}
      which has a noncentral $F$-distribution $F_n | \bxi \sim F(d, \nu_n, \bxi' \tilde{\bZ}_n'\tilde{\bZ}_n\bxi)$ (see Appendix \ref{app:classicalftest} for a review).
    inherits: ["Model (7)"]
    depends_on: []
    readings: []
  - label: "Section 4 hypotheses"
    kind: "assumption"
    source: "own"
    statement: |2-
      Without loss of generality we take the null hypothesis $H_0: \bdelta = \bdelta_0 = \bzero$ as a test for nonzero $\bdelta_0$ can be obtained by applying the resulting test to $\bY_n - \bZ_n\bdelta_0$.
      To apply invariance arguments we redefine the parameters as $(\bbeta, \sigma, \bxi)$, where $\bxi = \bdelta / \sigma$ are the standardized coefficients and $\rho = (\bbeta,\sigma)$ are the nuisance parameters, so that the null becomes $H_0: \bxi = \bxi_0 = 0$.

      A null hypothesis on the vector $H_0: \bdelta = \bdelta_0$ implies a collection of null probability measures $\mathcal{H}_0 = \mathcal{N}_{\bdelta_0}$.
      It is pedagogically easier to first consider Bayesian alternatives with $\bdelta \sim N(\bzero, \sigma^2 \bPhi^{-1})$ and then frequentist point alternatives in Section \ref{sec:simple_alternative}.
      Let $p(\bY_n | \bbeta, \sigma^2)$ and $q(\bY_n | \bbeta, \sigma^2)$ denote $N(\bX_n \bbeta, \sigma^2 \bI_n)$ and Bayes marginal $N(\bX_n\bbeta, \sigma^2 (\bI_n+\bZ_n\bPhi^{-1}\bZ_n'))$ densities, respectively.
      Let $t_{\nu_n}(\cdot | \bzero, \bSigma)$ denote a multivariate $t$-density with $\nu_n$ degrees of freedom and mean $\bzero$ and covariance $\bSigma$.
    inherits: ["Model (7)"]
    depends_on: []
    readings:
      - choice: "Whether Sigma in t_nu(. | 0, Sigma) is a covariance or a scale matrix"
        reading: "Sigma is the scale matrix of the multivariate t density"
        evidence: "The text says covariance, but only the scale reading makes eq. (10) equal eq. (9)."
  - label: "Section 5 model"
    kind: "assumption"
    source: "own"
    statement: |2-
      In this section we relax the assumption of Gaussian homoskedastic residuals. Specifically, consider the linear model
       $y_i = \bw_i'\bgamma + \varepsilon_i$ under the weaker assumption that $(\bw_i, \varepsilon_i)$ are i.i.d.\ with $\mathbb{E}[\varepsilon_i \bw_i]=0$ and $\mathbb{E}[\varepsilon_i \bw_i \bw_i'] = \bSigma$.

      Let $k = p + d$ and $\bE \in \mathbb{R}^{r\times k}$ full row rank matrix of linear hypotheses, then $\sqrt{n}\bE(\hat{\bgamma}_n - \bgamma) \overset{d}{\rightarrow} N(\bzero, \bSigma_{\bE})$ and $n (\hat{\gamma}_n - \bgamma)'\bE ' \bSigma_{\bE}^{-1} \bE (\hat{\bgamma}_n - \bgamma) \overset{d}{\rightarrow} \chi^2_r$ where $\bSigma_{\bE} = \bE\bOmega_{\bW}^{-1}\bSigma \bOmega_{\bW}^{-1}\bE'$.
    inherits: []
    depends_on: []
    readings:
      - choice: "Which of the two definitions of Sigma holds"
        reading: "Sigma = E[eps_i^2 w_i w_i']"
        evidence: "The opening sentence and the proof of Proposition 5.2 omit the square; Proposition 5.3, Theorem 5.4 and the limit law of the OLS estimator need it."
  - label: "Equation (23)"
    kind: "definition"
    source: "own"
    statement: |2-
      The heteroskedasticity robust $e$-process $E_n$ from equation \eqref{eq:robust_e_variable} provides an asymptotic ``$t$'' confidence sequence $C_n^\alpha = \{ \bgamma \in \mathbb{R}^k : Q_n  / r \leq R(g,n,\alpha)\}$,
      which differs from the asymptotic \textit{Gaussian} (``Robbins'') confidence sequence $C_n^{G,\alpha} = \{ \bgamma \in \mathbb{R}^k : Q_n  / r \leq R^G(g,n,\alpha)\}$,  used by \citet{asymptoticcs}, where
      \begin{equation}
          \label{eq:radii}
              R(g,n,\alpha) = \frac{\nu_n}{r} \frac{1 - \left(\frac{\alpha^{\frac{2}{r}} g}{n+g}\right)^{\frac{r}{\nu_n + r}}}{\max\left(0, \left(\frac{\alpha^{\frac{2}{r}} g}{n+g}\right)^{\frac{r}{\nu_n + r}} - \frac{g}{n+g}\right)},\hspace{0.5cm}
              R^G(g, n, \alpha) = \frac{g + n}{n} \log\left(\frac{g+n}{\alpha^{\frac{2}{r}}g}\right).
      \end{equation}
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 6 setup"
    kind: "assumption"
    source: "own"
    statement: |2-
      In a potential outcomes framework we observe $y_i = T_i y_i(1) + (1-T_i)y_i(0)$, where $y_i(1)$ and $y_i(0)$ are the potential outcomes under treatment and control respectively and $T_i \sim \text{Bernoulli}(\rho)$ is a binary treatment indicator with assignment probability $\rho$.
      The goal of many randomized experiments is to perform inference on the average treatment effect $\mathbb{E}[y_i(1) - y_i(0)]$ and conditional average treatment effects $\mathbb{E}[y_i(1) - y_i(0) | \bm_i]$.
      In this section we make the stable unit treatment value assumption (SUTVA) and assume simple random sampling with one outcome per unit.
    inherits: []
    depends_on: []
    readings:
      - choice: "How the treatment depends on the unit"
        reading: "T_i is independent of (m_i, y_i(0), y_i(1))"
        evidence: "The section is about randomized experiments, and the formulas for tau* and eta* in Lemma 6.1 need it."
  - label: "Lemma 3.1"
    kind: "result"
    source: "own"
    statement: |2-
          \label{lem:invariant_lr}
      Let $(m_i(\bY_i))_{i=1}^\infty$ be a sequence of invariant statistics. The likelihood ratio
      \begin{equation}
          \label{eq:simple_lr}
          E_n \coloneqq \frac{q(m_1(\bY_1), \dots, m_n(\bY_n))}{p(m_1(\bY_1), \dots, m_n(\bY_n))}
      \end{equation}
      is a test martingale for $H_0$ with respect to the filtration $\mathcal{F}_n = \sigma(m_i(\bY_i) : i\leq n)$.
      If $m_i(\bY_i)$ are maximally invariant, then equation \eqref{eq:simple_lr} simplifies to
      \begin{equation}
          \label{eq:simple_mi_lr}
          E_n = \frac{q(m_n(\bY_n))}{p(m_n(\bY_n ))}.
      \end{equation}
    inherits: ["Section 2 definitions", "Invariance setup"]
    depends_on: []
    readings:
      - choice: "Which null and alternative laws p and q are"
        reading: "p and q are the laws of the invariant statistics, which do not depend on rho"
        evidence: "The paragraph before the lemma says the distribution of the maximal invariant is unaffected by rho."
  - label: "Definition 3.2"
    kind: "definition"
    source: "cited: Grünwald, de Heide and Koolen 2021"
    statement: |2-
          \label{def:grow}
      Let $\mathcal{E}_0 = \{T_n : \mathbb{E}_{P_\rho}[T_n] \leq 1 \,\forall \rho \in \mathrm{P}\}$ denote the set of $e$-variables for $\{P_\rho\}_{\rho \in \mathrm{P}}$. The growth rate optimal in the worst case (GROW) $e$-variable $E_n$ for $\{P_\rho\}_{\rho \in \mathrm{P}}$ against $\{Q_\rho\}_{\rho \in \mathrm{P}}$ satisfies
      \begin{equation}
          \label{eq:grow}
          \inf_{\rho}\mathbb{E}_{Q_\rho}[\log E_n] = \sup_{T_n \in \mathcal{E}_0} \inf_{\rho}\mathbb{E}_{Q_\rho}[\log T_n],
      \end{equation}
      and the relatively GROW $e$-variable $E_n$ satisfies
      \begin{equation}
          \label{eq:regrow}
          \inf_{\rho}\{\mathbb{E}_{Q_\rho}[\log E_n] - \sup_{T_n' \in \mathcal{E}_0}[ \mathbb{E}_{Q_\rho} \log T_n']\} = \sup_{T_n \in \mathcal{E}_0}\inf_{\rho}\{\mathbb{E}_{Q_\rho}[\log T_n] - \sup_{T_n' \in \mathcal{E}_0} \mathbb{E}_{Q_\rho} [\log T_n']\}
      \end{equation}
    inherits: ["Invariance setup"]
    depends_on: []
    readings: []
  - label: "Lemma 3.3"
    kind: "result"
    source: "cited: Andersson 1982"
    statement: |2-
      Let $\pi(\rho)$ denote the corresponding right-Haar prior for the group $G$, then
      \begin{equation}
          \label{eq:wijsman}
          \frac{q(m_n(\bY_n))}{p(m_n(\bY_n ))} = \frac{\int q_\rho(\bY_n)\pi(\rho)d\rho}{\int p_\rho(\bY_n)\pi(\rho)d\rho},
      \end{equation}
    inherits: ["Invariance setup"]
    depends_on: []
    readings: []
  - label: "Theorem 3.4"
    kind: "result"
    source: "cited: Hall, Wijsman and Ghosh 1965"
    statement: |2-
      Under the assumptions of \citet[Section ~II.3]{hall}, if $S_n$ is sufficient for $\theta$, and $m_n^s(S_n)$ is a maximal invariant under the induced group action on $S_n$, then $m_n^s(S_n)$ is sufficient for the invariant parameter $\xi$ and
      \begin{equation}
          \label{eq:stein_mi_lr}
          E_n = \frac{q(m_n(\bY_n))}{p(m_n(\bY_n ))} = \frac{q(m^s_n(S_n))}{p(m^s_n(S_n))}.
      \end{equation}
    inherits: ["Invariance setup"]
    depends_on: []
    readings: []
  - label: "Theorem 4.1"
    kind: "result"
    source: "own"
    statement: |2-
          Under the linear model in \eqref{eq:base_model} with right-Haar prior $\pi(\bbeta,\sigma^2) \propto 1/\sigma^2$, the process
          \begin{equation}
              \label{eq:main_e_variable}
                  \begin{split}
                      E_n \coloneqq& \frac{\int q(\bY_n| \bbeta, \sigma^2) \pi(\bbeta, \sigma^2)  d\bbeta d\sigma^2}{\int p(\bY_n| \bbeta, \sigma^2) \pi(\bbeta, \sigma^2) d\bbeta d\sigma^2}\\
                      =&\sqrt{\frac{\det(\bPhi)}{\det(\bPhi + \tilde{\bZ}_n'\tilde{\bZ}_n)}} \frac{\left(1+\frac{\hat{\bxi}_n'(\tilde{\bZ}_n'\tilde{\bZ}_n - \tilde{\bZ}_n'\tilde{\bZ}_n(\bPhi + \tilde{\bZ}_n'\tilde{\bZ}_n)^{-1}\tilde{\bZ}_n'\tilde{\bZ}_n)\hat{\bxi}_n}{\nu_n}\right)^{-\frac{\nu_n + d}{2}}}{\left(1+\frac{\hat{\bxi}_n'\tilde{\bZ}_n'\tilde{\bZ}_n\hat{\bxi}_n}{\nu_n}\right)^{-\frac{\nu_n + d}{2}}},
                  \end{split}
              \end{equation}
              is a test martingale and also the GROW/REGROW $e$-variable for $H_0: \bdelta = \bzero$ against $H_1: \bdelta \sim N(\bzero, \sigma^2\bPhi^{-1})$. The statistic $\hat{\bxi}_n =  \hat{\bdelta}_n/ \sqrt{s^2_n}$ is invariantly sufficient and $E_n$ can be written
              \begin{equation}
                  \label{eq:e_lr}
                  E_n = \frac{t_{\nu_n}(\hat{\bxi}_n| \bzero, \bPhi^{-1} + (\tilde{\bZ}_n'\tilde{\bZ}_n)^{-1})}{t_{\nu_n}(\hat{\bxi}_n| \bzero, (\tilde{\bZ}_n'\tilde{\bZ}_n)^{-1})}.
              \end{equation}
    inherits: ["Model (7)", "OLS and F statistic", "Section 4 hypotheses"]
    depends_on: ["Lemma 3.1", "Lemma 3.3", "Theorem 3.4", "Definition 3.2", "Lemma B.1"]
    readings: []
  - label: "Theorem 4.2"
    kind: "result"
    source: "own"
    statement: |2-
          Suppose $\frac{1}{n}\bW_n'\bW_n$ converges almost surely to a positive definite matrix $\bOmega_{\bW}$, then the sequential test is consistent with asymptotic growth rate
          \begin{equation}
              \frac{\log E_n}{n} \overset{a.s.}{\rightarrow} \frac{1}{2} \log(1 + \bxi'\bOmega_{\tilde{\bZ}}\bxi),
          \end{equation}
          where $\bOmega_{\tilde{\bZ}}$ is the almost sure limit of $\frac{1}{n}\tilde{\bZ}_n'\tilde{\bZ}_n$.
    inherits: ["Model (7)", "OLS and F statistic", "Section 4 hypotheses"]
    depends_on: ["Theorem 4.1", "Lemma B.3", "Lemma B.4"]
    readings:
      - choice: "Which truth the limit is under"
        reading: "Y_n follows model (7) with the true standardized coefficient xi"
        evidence: "The limit is stated in xi, and the proof uses the errors of the linear model."
  - label: "Corollary 4.3"
    kind: "result"
    source: "own"
    statement: |2-
          Define $E_n^{\bdelta_0} \coloneqq E_n^{\bdelta_0}(\bY_n) = E_n(\bY_n - \bZ_n \bdelta_0)$, then $E_n^{\bdelta_0}$ is a test martingale for testing $H_0: \bdelta=\bdelta_0$.
          Define $p^{\bdelta_0}_n = 1/E^{\bdelta_0}_n$, then $p_n$ is a sequential $p$-value satisfying $\mathbb{P}_P[\exists n \in \mathbb{N}: p^{\bdelta_0}_n \leq \alpha^{-1}] \leq \alpha$ for all $P \in \mathcal{H}_0$. Define $C_n^\alpha =  \lbrace \bdelta \in \mathbb{R}^d : E^{\bdelta}_n \leq \alpha^{-1}\rbrace = \lbrace \bdelta \in \mathbb{R}^d : p^{\bdelta}_n > \alpha\rbrace$.
          Then
          \begin{equation*}
          \label{eq:confidence_set}
                      C_n^\alpha =\left\{ \bdelta \in \mathbb{R}^d : \|\bdelta - \hat{\bdelta}_n(\bY_n)\|^2_{\bA_n}\leq \nu_n s^2_n(\bY_n)\left(1-\left(\frac{\alpha^2 \det (\bPhi)}{\det(\bPhi + \tilde{\bZ}_n'\tilde{\bZ}_n)} \right)^{\frac{1}{\nu_n + d}}\right)\right\},\\
          \end{equation*}
          where
          \begin{equation*}
              \bA_n = \left(\left(\frac{\alpha^2 \det (\bPhi)}{\det(\bPhi + \tilde{\bZ}_n'\tilde{\bZ}_n)} \right)^{\frac{1}{\nu_n + d}}-1\right)\tilde{\bZ}_n'\tilde{\bZ}_n +\tilde{\bZ}_n'\tilde{\bZ}_n(\bPhi + \tilde{\bZ}_n'\tilde{\bZ}_n)^{-1}\tilde{\bZ}_n'\tilde{\bZ}_n,
          \end{equation*}
          is a confidence sequence satisfying $\mathbb{P}_P[\bdelta \in C_n^\alpha \text{ for all } n\in\mathbb{N}]\geq 1-\alpha$ for all $P$.
    inherits: ["Model (7)", "Section 4 hypotheses"]
    depends_on: ["Theorem 4.1", "Section 2 definitions"]
    readings:
      - choice: "The printed bound p_n <= alpha^{-1}"
        reading: "P[exists n: p_n <= alpha] <= alpha"
        evidence: "Section 2 defines a p-process this way, and p_n <= 1/alpha has probability near one."
      - choice: "Point null in the test-martingale claim"
        reading: "H0 is delta = delta_0"
        evidence: "E^{delta_0}_n is the statistic of Theorem 4.1 applied to Y_n - Z_n delta_0."
  - label: "Corollary 4.4"
    kind: "result"
    source: "own"
    statement: |2-
      Under the linear model in \eqref{eq:base_model} and a full row rank matrix $\bE \in \mathbb{R}^{k \times d}$, then the process
      \begin{equation}
          E_n=\sqrt{\frac{\det(\bPhi)}{\det(\bPhi + \tilde{\bZ}_n^{\dagger '}\tilde{\bZ}_n^\dagger)}} \frac{\left(1+\frac{\hat{\bxi}_n^{\dagger '}(\tilde{\bZ}_n^{\dagger '}\tilde{\bZ}_n^\dagger - \tilde{\bZ}_n^{\dagger '}\tilde{\bZ}_n^\dagger(\bPhi + \tilde{\bZ}_n^{\dagger '}\tilde{\bZ}_n^\dagger)^{-1}\tilde{\bZ}_n^{\dagger '}\tilde{\bZ}_n^\dagger)\hat{\bxi}_n}{\nu_n}\right)^{-\frac{\nu_n + k}{2}}}{\left(1+\frac{\hat{\bxi}_n^{\dagger '}\tilde{\bZ}_n^{\dagger '}\tilde{\bZ}_n^\dagger\hat{\bxi}_n^\dagger}{\nu_n}\right)^{-\frac{\nu_n + k}{2}}},
      \end{equation}
      is a test martingale for testing $H_0: \bE\bdelta = \bzero$, where $\tilde{\bZ}_n^\dagger = \tilde{\bZ}_n\bE' = (\bI-\pxn)\bZ_n\bE'$, $\hat{\bxi}_n^\dagger =\hat{\bdelta}_n^\dagger / \sqrt{s^2_n}$, $\hat{\bdelta}_n^\dagger = (\tilde{\bZ}_n^{\dagger '}\tilde{\bZ}_n^{\dagger})^{-1} \tilde{\bZ}_n^{\dagger ' }\bY_n$ .
    inherits: ["Model (7)", "Section 4 hypotheses"]
    depends_on: ["Theorem 4.1"]
    readings:
      - choice: "The unmarked xi_n in the numerator of the display"
        reading: "It is xi_n^dagger"
        evidence: "The matrices around it are k by k, so only the k vector conforms."
      - choice: "Dimension of Phi"
        reading: "Phi is a k by k positive definite matrix"
        evidence: "It is added to the k by k matrix formed from the daggered design."
  - label: "Contrast point null"
    kind: "result"
    source: "own"
    statement: |2-
      As before, a test of $\bE\bdelta = \be_0$ can be obtained by replacing $\bY_n$ with $\bY_n - \bZ_n\bE'\be_0$.
    inherits: ["Model (7)", "Section 4 hypotheses"]
    depends_on: ["Corollary 4.4"]
    readings:
      - choice: "Which contrasts E are allowed"
        reading: "Any E of full row rank"
        evidence: "It is the assumption of Corollary 4.4, which the sentence extends; E E' = I is never assumed."
      - choice: "The appendix replaces Y by Y - Z e_0"
        reading: "Y - Z E' e_0"
        evidence: "e_0 has k entries and Z has d columns, so the appendix version does not conform unless k = d."
  - label: "Theorem 4.5"
    kind: "result"
    source: "own"
    statement: |2-
          Let $\Phi^{\star}_n$ be the value of $\Phi$ that maximizes $\mathbb{E}[\log E_n]$, where the expectation is with respect to the frequentist alternative $\hat{\xi}_n \sim t_{\nu_n}^{nc}(\xi^\star, 1 / \|\tilde{\bZ_n}\|_2^2)$.
          Under the assumption $\|\tilde{\bZ}_n\|_2^2 = \Omega(n)$, then $\underset{n\rightarrow \infty}{\lim} \Phi^\star_n = (\xi^{\star})^{-2}$.
    inherits: ["Model (7)", "Section 4 hypotheses"]
    depends_on: ["Theorem 4.1"]
    readings:
      - choice: "Dimension of delta"
        reading: "d = 1"
        evidence: "The sentence before the theorem says the result is for the univariate case."
  - label: "Theorem 4.6"
    kind: "result"
    source: "own"
    statement: |2-
          Let $E_n$ be defined as in Theorem \ref{thm:bayesian_lm_e_variable} with $\bPhi = g\bOmega_{\tilde{\bZ}}$. Define for any $g\in\mathbb{N}$
          \begin{equation}
              \label{eq:zellner_e_process}
              G_n = \left(\frac{g}{g+n}\right)^{\frac{d}{2}}\left(\frac{1 + \frac{g}{g+n} \frac{d}{\nu_n} F_n}{1+\frac{d}{\nu_n} F_n}\right)^{-\frac{\nu_n + d}{2}}.
          \end{equation}
          Under the assumption $\frac{1}{n}\tilde{\bZ}_n'\tilde{\bZ}_n \overset{a.s.}{\rightarrow} \bOmega_{\tilde{\bZ}}$, then the approximation error is
          $$|\log E_n - \log G_n| = \frac{1}{2}\Tr(\bOmega_{\tilde{\bZ}}^{-1}\bR_n) - \frac{g}{2}\bxi_n'\bR_n\bxi_n + O_{a.s.}\left(\frac{\bR_n}{n}\right),$$
          where $\bR_n = \bOmega_{\tilde{\bZ}} - \frac{1}{n}\tilde{\bZ}_n'\tilde{\bZ}_n.$
    inherits: ["Model (7)", "OLS and F statistic", "Section 4 hypotheses"]
    depends_on: ["Theorem 4.1", "Lemma B.3", "Lemma B.4", "Lemma B.5"]
    readings:
      - choice: "The undefined xi_n"
        reading: "xi_n is the estimate hat xi_n"
        evidence: "The proof sets F_n = xi_n' Z'Z xi_n / d, which is the F statistic only for the estimate."
      - choice: "Range of g"
        reading: "g > 0"
        evidence: "The statement says g in N; the text after it says g > 0 is real valued."
  - label: "Equation (18)"
    kind: "result"
    source: "own"
    statement: |2-
      Second, the tuning parameter $g$ can be chosen to minimize the confidence region at a particular sample size $n$, independent of the covariates. The confidence set $C_n^\alpha$ from corollary \ref{cor:nonasymp_cs_F} with $\bPhi = \frac{g}{n}\tilde{\bZ}_n'\tilde{\bZ}_n$ reduces to
      \begin{equation}
          \label{eq:F_confidence_sequence}
          \begin{split}
              C_n^\alpha &= \{\bdelta \in \mathbb{R}^d : F_n^\bdelta \leq R(g,n,\alpha)\},\\
              \text{where } R(g,n,\alpha) &= \frac{\nu_n}{d} \frac{1 - \left(\frac{\alpha^2 g^d}{(n+g)^d}\right)^{\frac{1}{\nu_n + d}}}{\max\left(0, \left(\frac{\alpha^2 g^d}{(n+g)^d}\right)^{\frac{1}{\nu_n + d}} - \frac{g}{n+g}\right)},
          \end{split}
      \end{equation}
      and $F_n^\bdelta = (\bdelta - \hat{\bdelta}_n)'\tilde{\bZ}_n'\tilde{\bZ}_n(\bdelta - \hat{\bdelta}_n) / (d s_n^2)$ is the $f$-statistic for testing the null $\bdelta$.
      For a given $n$ and $\alpha$, the value of $g$ that provides the smallest confidence set can be determined by numerically minimizing the bound on the $f$-statistic $R(g,n,\alpha)$.
    inherits: ["Model (7)", "OLS and F statistic", "Section 4 hypotheses"]
    depends_on: ["Corollary 4.3"]
    readings: []
  - label: "Proposition 4.7"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{equation}
          \label{eq:subregression}
          \begin{split}
              \bY &= \bX\bbeta + \bZ\bdelta + \bvarepsilon,\\
              \bY &= \bX^\star\bbeta^\star + \bZ_1\bdelta_1 + \bvarepsilon',
          \end{split}
      \end{equation}
      where $\bZ = [\bZ_1, \bZ_2]$, $\bdelta' = (\bdelta_1', \bdelta_2')$ and where the second regression has absorbed $\bdelta_2$ via $\bX^\star = [\bX, \bZ_2]$ and $\bbeta^\star = [\bbeta', \bdelta_2']$.
      A default prior procedure is marginalization consistent if the prior on the subvector $\bdelta_1$, obtained as the marginal of the default prior on the encompassing vector $\bdelta$, is exactly the same as the prior one would obtain by applying the procedure to $\bdelta_1$ directly.

          Consider the regressions in equation \eqref{eq:subregression} and let $\tilde{\bZ} = (\bI - \bP_{\bX})\bZ$ and $\tilde{\bZ}_1^\star = (\bI - \bP_{\bX^\star})\bZ$. Then $((\tilde{\bZ}'\tilde{\bZ})^{-1})_{11} = (\tilde{\bZ}_1^{\star ' }\tilde{\bZ}_1^\star)^{-1}$
    inherits: ["Model (7)"]
    depends_on: []
    readings:
      - choice: "The printed Z_1^star = (I - P_{X^star}) Z"
        reading: "Z_1^star = (I - P_{X^star}) Z_1"
        evidence: "The proof ends with Z_1'(I - P_{X^star}) Z_1."
  - label: "Lemma 5.1"
    kind: "result"
    source: "own"
    statement: |2-
      Let $(\bG_i)_{i=1}^n$ be a sequence of i.i.d.\ $N(\bmu, \bSigma)$ random vectors in $\mathbb{R}^k$, then for any $g > 0$
      \begin{equation}
          E_n \coloneqq \left(\frac{g}{g + n}\right)^{\frac{k}{2}}e^{\frac{1}{2}\frac{n}{g+n}Q_n},
      \end{equation}
      where $Q_n = n(\bar{\bG}_n-\bmu) \bSigma^{-1}(\bar{\bG}_n-\bmu) \sim \chi^2_k$ and $\bar{\bG} = \frac{1}{n}\sum_{i=1}^n \bG_i$, is a nonnegative supermartingale.
    inherits: ["Section 2 definitions"]
    depends_on: []
    readings:
      - choice: "Missing transpose and filtration"
        reading: "Q_n = n (Gbar_n - mu)' Sigma^{-1} (Gbar_n - mu), with Sigma positive definite, a supermartingale for the filtration generated by the G_i"
        evidence: "The stated chi-square law requires the quadratic form, and the proof conditions on the past observations."
  - label: "Proposition 5.2"
    kind: "result"
    source: "cited: Einmahl 1989"
    statement: |2-
      Under the assumptions $\mathbb{E}[\varepsilon_i \bw_i] = 0$, $\mathrm{Cov}(\varepsilon_i\bw_i) = \bSigma \in \mathbb{R}^{k\times k}$, and
          $\mathbb{E}\bigl[\|\varepsilon_i\bw_i\|^s\bigr] \leq \infty$ for some $s > 3$.
          Then on a sufficiently rich probability space there is a sequence $(\bG_i)_{i=1}^\infty$ of i.i.d.\ Gaussian random vectors $\bG_i\sim N(\bzero,\bSigma)$, such that
          \begin{equation}
              \bigl\|\,\sum_{i=1}^n \varepsilon_i \bw_i - \sum_{i=1}^n \bG_i\,\bigr\|=O_{a.s.}\!\bigl(n^{\alpha}\bigr)
          \end{equation}
          for some $0<\alpha<\tfrac12$.
    inherits: ["Section 5 model"]
    depends_on: ["Lemma C.1"]
    readings:
      - choice: "The moment condition printed with <="
        reading: "E[||eps_i w_i||^s] < infinity"
        evidence: "A bound by infinity is no condition."
  - label: "Proposition 5.3"
    kind: "result"
    source: "own"
    statement: |2-
          Let
                  $\bSigma = \mathbb{E}[\varepsilon_i^2 \bw_i \bw_i']$, $\hat{\varepsilon}_{in} = y_i - \bw_i'\hat{\bgamma}_n$ and
                  $\hat{\bSigma}_n = \frac{1}{n-p-d}\sum_{i=1}^n \hat{\varepsilon}_{in}^2 \bw_i \bw_i'$.
      Under the assumptions $\hat{\bOmega}_{\bW_n}\overset{a.s.}{\rightarrow} \bOmega_{\bW}$ and $\mathbb{E}[\bw_i\varepsilon_i] = 0$, then $\hat{\bgamma}_n \overset{a.s.}\rightarrow \bgamma$. Under additional assumptions $\mathbb{E}[\|\bw_i\|^4] < \infty$, $\mathbb{E}[|\varepsilon_i|\|\bw_i\|^3]<\infty$,  then $\hat{\bSigma}_n \overset{a.s.}{\rightarrow} \bSigma$ and $\hat{\bSigma}_{\bE}=\bE\hat{\bOmega}_{\bW}^{-1}\hat{\bSigma}_n\hat{\bOmega}_{\bW}^{-1}\bE'$ is a strongly consistent estimator of $\bSigma_{\bE}$.
    inherits: ["Section 5 model"]
    depends_on: []
    readings:
      - choice: "Sampling assumption"
        reading: "(w_i, y_i) are i.i.d."
        evidence: "The section assumes it and the proof applies the strong law."
  - label: "Theorem 5.4"
    kind: "result"
    source: "own"
    statement: |2-
          Let $\{(y_i,\bw_i)\}_{i=1}^\infty$ be a sequence of i.i.d.\ outcomes where $y_i = \bw_i'\bgamma + \varepsilon_i$ such that $\mathbb{E}[\bw_i\varepsilon_i] = 0$, $\mathbb{E}[\varepsilon_i^2 \bw_i \bw_i'] = \bSigma$, $\mathbb{E}[\bw_i \bw_i'] = \bOmega_{\bW}$, $\mathbb{E}[\|\bw_i\varepsilon_i\|^s]< \infty$ for some $s
      > 3$, $\mathbb{E}[\|\bw_i\|^4]< \infty$, $\mathbb{E}[|\varepsilon_i|\|\bw_i\|^3]<\infty$, and $\mathbb{E}[\bw_i y_i] < \infty$.
          For any full row rank matrix $\bE \in \mathbb{R}^{r \times k}$ and $g > 0 $ define
          \begin{equation}
              \label{eq:robust_e_variable}
              E_n := \left(\frac{g}{g+n}\right)^{\frac{r}{2}}\left(\frac{1 + \frac{g}{g+n} \frac{r}{\nu_n} \frac{Q_n}{r}}{1+\frac{r}{\nu_n} \frac{Q_n}{r}}\right)^{-\frac{\nu_n + r}{2}}.
          \end{equation}
          where $Q_n = n(\hat{\bgamma}_n )'\bE'\hat{\bSigma}_{\bE}^{-1}\bE (\hat{\bgamma}_n - \bgamma)$, $\hat{\bSigma}_{\bE}=(\bE\hat{\bOmega}_{\bW_n}^{-1}\hat{\bSigma}_n \hat{\bOmega}_{\bW_n}^{-1}\bE')$, $\hat{\bSigma}_n = \frac{1}{n-p-d}\sum_{i=1}^n(y_i - \bw_i'\hat{\bgamma}_n)^2 \bw_i \bw_i'$ and $\hat{\bOmega}_{\bW_n} = \frac{1}{n}\bW_n'\bW_n$. The process $(E_n)_{n=1}^\infty$ is an asymptotic $e$-process.
    inherits: ["Section 5 model", "Section 2 definitions"]
    depends_on: ["Lemma 5.1", "Proposition 5.2", "Proposition 5.3", "Lemma C.2"]
    readings:
      - choice: "The first factor of Q_n lacks - gamma"
        reading: "Q_n = n (hat gamma_n - gamma)' E' Sigma_E^{-1} E (hat gamma_n - gamma)"
        evidence: "Step 4 of the proof defines Q_n this way."
  - label: "Theorem 5.5"
    kind: "result"
    source: "own"
    statement: |2-
          For any $\alpha \in (0,1)$ and $g > 0$, $R(g,n,\alpha) > R^G(g,n,\alpha)$ for all $n \in \mathbb{N}$ and $\underset{n\rightarrow \infty}{\lim}R(g,n,\alpha) / R^G(g,n,\alpha) \rightarrow 1$.
    inherits: ["Equation (23)"]
    depends_on: ["Lemma C.3"]
    readings:
      - choice: "Which n are meant by all n in N"
        reading: "All n with nu_n = n - k > 0"
        evidence: "The proof sets nu_n = n - k, and the radius divides by nu_n + r."
  - label: "Lemma 6.1"
    kind: "result"
    source: "own"
    statement: |2-
      Consider the population least squares defined as
      \begin{equation}
          \label{eq:population_least_squares}
          \begin{split}
              \bgamma^\star &\coloneqq (\alpha^\star, \bzeta^\star, \tau^\star, \beeta^\star) \\
              &= \underset{\alpha, \bzeta, \tau, \beeta}{\arg\min}\, \mathbb{E}\left[ (y_i - \alpha - (\bm_i - \bmu_m)'\bzeta - (T_i-\rho) \tau - T_i(\bm_i - \bmu_m)'\beeta)^2\right].
          \end{split}
      \end{equation}
      where $\alpha$ is an intercept, $T_i \sim \text{Bernoulli}(\rho)$ is a treatment indicator with assignment probability $\rho$, $\bm_i - \bmu_m$ are centered pre-treatment covariates,
      and $T_i(\bm_i - \bmu_m)$ is an interaction term. Write the regression as $y_i - \bw_i'\bgamma$. Under the assumption $\bOmega_{\bW}=\mathbb{E}[\bw_i\bw_i]'$ is positive definite and $\mathbb{E}[\bw_i y_i]$ is finite, then
      $\bgamma{\star} = \bOmega_{\bW}^{-1}\mathbb{E}[\bw_i \by_i]$. In particular $\alpha^{\star} = \mathbb{E}[y_i] = \rho\mathbb{E}[y_i(1)] + (1-\rho)\mathbb{E}[y_i(0)]$ and $\bzeta^{\star}=\bOmega_{\bm}^{-1} \mathbb{E}[(\bm_i - \bmu_{\bm})y_i(0)]$, while
      \begin{equation*}
      \begin{split}
          \tau^{\star} =& \mathbb{E}[y_i(1) - y_i(0)]\\
          \beeta^{\star} =& \bOmega_{\bm}^{-1}\mathbb{E}[(\bm_i - \bmu_{\bm})y_i(1)] - \bOmega_{\bm}^{-1}\mathbb{E}[(\bm_i - \bmu_{\bm})y_i(0)],
      \end{split}
      \end{equation*}
      where $\bOmega_{\bm} = \mathbb{E}[(\bm_i - \bmu_m)(\bm_i - \bmu_m)']$.
    inherits: ["Section 6 setup"]
    depends_on: []
    readings:
      - choice: "The printed E[w_i w_i]'"
        reading: "Omega_W = E[w_i w_i']"
        evidence: "The least squares solution needs the outer product."
  - label: "Lemma 6.2"
    kind: "result"
    source: "own"
    statement: |2-
          Define $\varepsilon_i = y_i - \bw_i'\bgamma^\star$, then $\mathbb{E}[\bw_i \varepsilon_i] = \bzero$
    inherits: ["Section 6 setup"]
    depends_on: ["Lemma 6.1"]
    readings: []
  - label: "Theorem A.1"
    kind: "result"
    source: "own"
    statement: |2-
      The likelihood ratio can be expressed
      \begin{equation}
          \Lambda(\bY) = 1+ \frac{d}{n-p-d}f(\bY)
      \end{equation}
      where the $f$-statistic is defined as
      \begin{equation}
      \label{eq:fstatistic}
             f(\bY)= \frac{\frac{\bY'(\pw-\px)\bY}{d}}{\frac{\bY'(\bI-\pw)\bY}{n-p-d}} =\frac{\hat{\bdelta}(\bY)\tilde{\bZ}'\tilde{\bZ}\hat{\bdelta}(\bY)}{d s^2(\bY)}= \frac{\bt(\bY)'\bt(\bY)}{d}.
      \end{equation}
      Then $\Lambda(\bY) > c_\alpha$ $\iff$ $f(\bY) > f_\alpha$ for some $f_\alpha > 0$.
      The distributions of the $f$-statistic under $H_1$ and $H_0$ are
      \begin{equation}
          \begin{split}
              f(\bY)|\bbeta, \bdelta, \sigma^2, H_1 &\sim F (d, n-p-d, \bdelta'\tilde{\bZ}'\tilde{\bZ}\bdelta/\sigma^2) \\
              f(\bY)|\bbeta, \sigma^2, H_0 &\sim F (d, n-p-d, 0) \\
          \end{split}
      \end{equation}
      Rejecting when $f(Y) > f_\alpha$, with $f_\alpha$ denoting the $1-\alpha$ quantile $F (d, n-p-d,0)$ yields a fixed-$n$ test with Type-I error probability $\alpha$.
      \label{thm:classicalf}
    inherits: ["Model (7)"]
    depends_on: []
    readings: []
  - label: "Corollary A.2"
    kind: "result"
    source: "own"
    statement: |2-
      A $1-\alpha$ confidence set for $\bdelta$ is provided by
      \begin{equation}
          \label{eq:classicalconfidenceset}
          \mathcal{C}_\alpha(\bY) := \{\bdelta : (\hat{\bdelta}(\bY)-\bdelta)'\tilde{\bZ}'\tilde{\bZ}(\hat{\bdelta}(\bY)-\bdelta) \leq d s^2(\bY) f_\alpha\},
      \end{equation}
    inherits: ["Model (7)"]
    depends_on: ["Theorem A.1"]
    readings: []
  - label: "Lemma B.1"
    kind: "result"
    source: "own"
    statement: |2-
          $$\|\bY - \bW \bgamma\|_2^2 =\|\bX(\bbeta - \tilde{\bbeta})\|_2^2+\|\tilde{\bZ}(\hat{\bdelta} - \bdelta)\|_2^2+\|(\bI-\pw)\bY\|_2^2$$
      where $\tilde{\bbeta} = \hat{\bbeta}+(\bX'\bX)^{-1}\bX'\bZ(\hat{\bdelta}-\bdelta)$.
    inherits: ["Model (7)"]
    depends_on: []
    readings: []
  - label: "Lemma B.2"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{equation*}
      \begin{split}
          &(\bW'\bW)^{-1} =
         \begin{pmatrix}
          \bX'\bX & \bX'\bZ \\
          \bZ'\bX & \bZ'\bZ \\
      \end{pmatrix}^{-1}\\
      &=
      \begin{pmatrix}
          (\bX'\bX)^{-1} + (\bX'\bX)^{-1} \bX'\bZ (\tilde{\bZ}'\tilde{\bZ})^{-1} \bZ'\bX (\bX'\bX)^{-1} & -(\bX'\bX)^{-1} \bX'\bZ \tilde{\bZ}'\tilde{\bZ}^{-1} \\
          -\tilde{\bZ}'\tilde{\bZ}^{-1} \bZ'\bX (\bX'\bX)^{-1} & \tilde{\bZ}'\tilde{\bZ}^{-1} \\
      \end{pmatrix}.
      \end{split}
      \end{equation*}
          \label{lem:block_inverse}
    inherits: ["Model (7)"]
    depends_on: []
    readings: []
  - label: "Lemma B.3"
    kind: "result"
    source: "own"
    statement: |2-
          Suppose $\frac{1}{n}\bW_n'\bW_n$ converges almost surely to a positive definite matrix $\bOmega_{\bW}$ and $\mathbb{E}[\varepsilon_i \bw_i ]=0$, then $\hat{\bgamma}_n \overset{a.s.}{\rightarrow} \bgamma$ and $s^2_n  \overset{a.s.}{\rightarrow} \sigma^2$ and $\frac{1}{n}\tilde{\bZ}_n'\tilde{\bZ}_n \overset{a.s.}{\rightarrow} \bOmega_{\tilde{\bZ}} = \bOmega_{\bZ} - \bOmega_{\bZ\bX}\bOmega_{\bX}^{-1}\bOmega_{\bX \bZ}$, where
      \begin{equation*}
              \bOmega_\bW = \begin{pmatrix}
              \bOmega_{\bX} & \bOmega_{\bX\bZ} \\
              \bOmega_{\bZ\bX} & \bOmega_{\bZ} \\
          \end{pmatrix}
      \end{equation*}
    inherits: ["Model (7)"]
    depends_on: []
    readings: []
  - label: "Lemma B.4"
    kind: "result"
    source: "cited: Harville 2008, Theorem 18.2.16"
    statement: |2-
      For a matrix $\bT$ with $\|\bT\| < 1$
      $$\left(\bI - \bT\right)^{-1} = \sum_{k=0}^\infty \bT^k$$
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma B.5"
    kind: "result"
    source: "own"
    statement: |2-
      For a matrix $\bT$ with $\|\bT\| < 1$
      $$\log \det(\bI - \bT) = -\sum_{k=1}^\infty \frac{1}{k}\Tr(\bT^k)$$
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma C.1"
    kind: "result"
    source: "cited: Einmahl 1989"
    statement: |2-
          Let $(\bX_i)_{i=1}^\infty$ be an i.i.d.\ sequence of random vectors in $\mathbb{R}^k$ with $\mathbb{E}[\bX_1] = 0$, $\mathrm{Cov}(\bX_1) = \Sigma \in \mathbb{R}^{k\times k}$, and
          $\mathbb{E}\bigl[\|X_1\|^s\bigr] \leq \infty$ for some $s > 3$.
          Then on a sufficiently rich probability space there is a sequence $(\bG_i)_{i=1}^\infty$ of i.i.d.\ Gaussian random vectors $\bG_i\sim N(\bzero,\bSigma)$, such that

          \begin{equation}
              \bigl\|\,\sum_{i=1}^n \bX_i - \sum_{i=1}^n \bG_i\,\bigr\|=O_{a.s.}\!\bigl(n^{\alpha}\bigr)
          \end{equation}
          for some $0<\alpha<\tfrac12$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma C.2"
    kind: "result"
    source: "own"
    statement: |2-
      Define,
      \begin{equation}
          \begin{split}
              E_n^S &\coloneqq  \left(\frac{g}{g + n}\right)^{\frac{r}{2}}e^{\frac{1}{2}\frac{n}{g+n}n\bar{\bG}_n \bSigma_{\bdelta}^{-1}\bar{\bG}_n},\\
              E_n^G &\coloneqq  \left(\frac{g}{g + n}\right)^{\frac{r}{2}}e^{\frac{1}{2}\frac{n}{g+n}n(\hat{\bgamma}_n-\bgamma)'\bE'\bSigma_{\bE}^{-1}\bE(\hat{\bgamma}_n-\bgamma)},
          \end{split}
      \end{equation}
      Then $E_n$ is an asymptotic $e$-process with $\log E_n^S / \log E_n^G \rightarrow 1$ almost surely.
    inherits: ["Section 5 model"]
    depends_on: ["Lemma 5.1", "Proposition 5.2"]
    readings:
      - choice: "Which process E_n is in the conclusion"
        reading: "E_n^G"
        evidence: "The displayed ratio compares E_n^S with E_n^G, the only two processes defined."
  - label: "Lemma C.3"
    kind: "result"
    source: "own"
    statement: |2-
      $(v^{\lambda} - v^{1-\lambda}) \leq (1-\lambda)(1-v)$ for $v \in (0,1)$ and $\lambda \in (0,1)$
    inherits: []
    depends_on: []
    readings: []
symbols:
  - name: "nu_n"
    meaning: "Residual degrees of freedom n - p - d; written n - k with k = p + d in Section 5 and Appendix C."
  - name: "xi"
    meaning: "Standardized coefficient delta / sigma; hat xi_n = hat delta_n / s_n. The text before Corollary 4.3 and some proofs write s_n^2 for s_n, or xi_n for hat xi_n."
  - name: "Phi"
    meaning: "Prior precision of delta / sigma: delta ~ N(0, sigma^2 Phi^{-1})."
  - name: "Sigma"
    meaning: "E[eps^2 w w'] in Section 5 (also printed without the square); elsewhere a generic covariance or t scale matrix."
  - name: "Z tilde"
    meaning: "(I - P_X) Z, the residual of Z on the nuisance design; daggered versions in Corollary 4.4."
  - name: "E"
    meaning: "The e-process E_n, the contrast matrix bold E, and the expectation."
  - name: "alpha"
    meaning: "The test level; also the intercept in Section 6 and the strong approximation exponent in Proposition 5.2."
  - name: "rho"
    meaning: "The nuisance parameter vector in Section 3; the treatment probability in Section 6."
  - name: "R"
    meaning: "The radius R(g, n, alpha); the matrix R_n = Omega - Z'Z/n in Theorem 4.6; an orthogonal matrix in Appendix B."
  - name: "Q_n"
    meaning: "The Gaussian quadratic form in Lemma 5.1 (centered at mu); the OLS Wald statistic in Theorem 5.4."
```

## Setting as formalized

- **Lemma 3.1.** `InvariantStatistic.lean` states the lemma as the paper does. A group `G` acts on
  the outcome space, coordinate by coordinate; the null laws `P ρ` on outcome sequences are images
  of one another under the group; `m n` is an invariant function of the first `n + 1` outcomes. The
  statistic `invariantLR` is the Radon-Nikodym derivative of the law of `(m_1, …, m_n)` under the
  alternative against its law under the null. `invariant_lr_testMartingale` is eq. (1), and
  `invariant_lr_eq_maximal` is eq. (2). `InvariantLR.lean` keeps the abstract form used for the
  linear model: `IsLRProcess 𝒢 P₀ Q E` says that `E` is adapted, nonnegative, and integrable and
  that `∫_s E_n dP₀ = Q(s)` for `s ∈ 𝒢_n`.
- **Linear model.** `lmLaw x z b δ σ` is the law of the infinite sequence `Σ_j b_j x_j + δ z + σ ε`
  with i.i.d. standard Gaussian `ε` and fixed regressor sequences. `olsBF φ x z n y` is eq. (9) for
  the first `n` rows. `FullRank x z n₀` says that the first `n₀` rows of `[X, z]` have full column
  rank. The filtration `invFil` is generated by the events of the first `n` outcomes that are
  invariant under `y ↦ c y + X b` with `c > 0`, the paper's group.
- **Theorem 4.1, closed form.** `V` is any real inner product space (the paper's `ℝⁿ`), the design
  `X : ℝ^p →ₗ V` is injective, and `Y, Z ∈ V`. Residuals are characterized without projections:
  `IsResidual K z r` says `z - r ∈ K` and `r ⊥ K`. The marginal likelihoods `margAlt` and
  `margNull` are iterated Bochner integrals in the paper's order (`β`, then `δ`, then `σ² = t`). A
  Bochner integral of a non-integrable function is `0` in Lean, so the proof evaluates every
  integral to a positive value (`gaussConst_pos`, `sigmaInt_one`). `bayesFactor φ m ν ξ` is eq. (9)
  for `d = 1` with `m = ‖Z̃‖²`, `ν = n - p - 1`, and `ξ = δ̂/s`.
- **Corollary 4.4.** `printedBF φ x Z e` is the printed statistic for one contrast `e` of `d`
  coefficients. The repair `contrast_testMartingale` uses the nuisance design `[X, ZN]`
  (`augDesign`), where the vectors `N` span everything orthogonal to `e`, and the column `Z e`.
- **Theorem A.1 and Corollary A.2.** `supLikelihood` takes the supremum of the Gaussian likelihood
  over mean vectors in a subspace and variances `t > 0`; `K₀ = C(X)` and `K₁ = C(W)`. The laws are
  for `Y ~ N(μ, σ²I)` on `EuclideanSpace ℝ ι`, for any `d`.
- **Theorem 5.5.** `tRadius` is eq. (23) as an extended real, `⊤` where the printed denominator is
  zero (the delayed start). `r`, `k`, and `n` are real.
- **Lemma 5.1.** Johari et al.'s `IsIIDNormal` and `dataFiltration`, with `k = 1`.
- **Lemmas 6.1 and 6.2.** One covariate; a unit drawn with weights `p` (`Σ p = 1`) and a treatment
  `T ~ Bernoulli(ρ)` drawn independently of the unit (`popEx`). General distributions need the same
  algebra with integrals.

## What is formalized

| Paper | Statement | Verdict | Severity | Lean |
|---|---|---|---|---|
| Lemma 3.1, eqs. (1) and (2) | likelihood ratio of invariant statistics is a test martingale | as stated | none | `invariant_lr_testMartingale`, `invariant_lr_eq_maximal`, `martingale_lr_of_invariant`, `IsLRProcess.martingale`, `IsLRProcess.ville` |
| Theorem 4.1, eqs. (9) and (10) | closed form, t-density ratio, test martingale, GROW | partial: `d = 1`, no optimality or sufficiency claim | nit | `margAlt_div_margNull_eq_bayesFactor`, `bf_closedForm`, `bayesFactor_eq_tDens_ratio`, `isLRProcess_olsBF`, `olsBF_testMartingale` |
| Corollary 4.3 | p-value, confidence sequence, closed form | partial: `d = 1` | nit | `bayesFactor_le_inv_iff`, `olsBF_cs_coverage`, `IsLRProcess.pValue_typeI`, `confSet_coverage` |
| Corollary 4.4 | contrasts `Eδ = 0` | corrected; repair for `k = 1` (finding 1) | major | `printed_not_supermartingale`, `printed_counterexample`, `contrast_testMartingale`, `printedQuad_counterexample`, `printed_not_residual`, `sq_mul_correctedGram_eq_classicalQuad`, `correctedGram_eq_residual` |
| Contrast point null (line 461) | `Eδ = e₀` by shifting `Y` | corrected (finding 2) | moderate | `shift_eq_iff`, `printed_shift_counterexample`, `corrected_shift` |
| Theorem 4.6, eq. (17) | `G_n` and its approximation error | partial: `d = 1`, exact error at `ξ̂ = 0` (finding 3) | moderate | `gPriorBF_eq_bayesFactor`, `log_bayesFactor_sub_gPriorBF_zero` |
| Equation (18) | confidence set `F_n ≤ R(g, n, α)`, delayed start | partial: `d = 1` | none | `gPrior_cs_iff`, `gPrior_cs_all` |
| Proposition 4.7 | marginalization consistency | partial: `d₁ = d₂ = 1` | nit | `gram_inv_zero_zero_eq_inv_norm_sq` |
| Lemma 5.1, eq. (20) | Gaussian mixture supermartingale | partial: `k = 1`, proved a martingale | nit | `martingale_gaussMixE`, `gaussMixE_eq_normalMixLR` |
| Proposition 5.3 | strong consistency of `γ̂_n`, `Σ̂_n`, `Σ̂_E` | as stated | nit | `ae_tendsto_olsHat`, `ae_tendsto_meatHat`, `ae_tendsto_sandwich` |
| Theorem 5.5, eq. (23) | `R > R^G` and `R/R^G → 1` | as stated (finding 5) | minor | `gaussRadius_lt_tRadius`, `tendsto_tRadius_div_gaussRadius`, `radius_gap_endpoint_pos` |
| Lemma 6.1, eq. (24) | population least squares | partial: one covariate, finitely supported population | nit | `popEx_lsResStar_sq_le`, `popEx_lsRes_sq_eq` |
| Lemma 6.2 | `E[wε] = 0` | partial: same setting | none | `lsResStar_orthogonal` |
| Theorem A.1, eqs. (27) and (28) | likelihood ratio, F laws, size | corrected (finding 6); the rest holds for any `d` | minor | `printed_lrStat_counterexample`, `lrStat_eq_one_add_fStat_pow`, `lrStat_eq`, `lt_lrStat_iff`, `hasLaw_fStat_null`, `hasLaw_fStat_alt`, `fTest_size` |
| Corollary A.2 | classical confidence set | as stated, any `d`, exact coverage | none | `fConfSet_coverage` |
| Lemma B.1 | residual sum of squares in three squares | partial: `d = 1` | none | `norm_sub_sub_smul_sq_eq` |
| Lemma B.2 | block inverse | specialization of Mathlib | nit | `Matrix.invOf_fromBlocks₁₁_eq` |
| Lemma B.4 | Neumann series | specialization of Mathlib | none | `inverse_one_sub_eq_tsum` |
| Lemma B.5 | `log det(I - T) = -Σ Tr(T^k)/k` | partial: `d = 1` | none | `hasSum_neg_log_one_sub` |
| Lemma C.3 | `v^λ - v^{1-λ} ≤ (1 - λ)(1 - v)` | as stated; the printed proof fails for `λ < 1/2` (finding 7) | minor | `rpow_sub_rpow_one_sub_le` |

Changes from the first version of this note: Theorem 5.5 went from not formalized, moderate, to as
stated, minor, because the missing step has a short proof. Corollary A.2 went from not formalized to
as stated. Theorem 5.4 stays not formalized and went from nit to minor, for finding 4. "Contrast
point null" is a new label.

## Findings

### 1. Corollary 4.4 is false as printed (major)

Corollary 4.4 (lines 452 to 459) tests `H₀: Eδ = 0` with Theorem 4.1's statistic, using
`Z̃† = Z̃E' = (I - P_X)ZE'` and `δ̂† = (Z̃†'Z̃†)⁻¹Z̃†'Y`. The proof (lines 1214 to 1262) rewrites
the model with `X† = [X, ZN]`, where `N` spans the null space of `E`, and then claims
`(I - P_{X†})ZE' = (I - P_X)ZE'` because the components `ZE'` and `ZN` are orthogonal. `E'` and `N`
are orthogonal in `ℝ^d`, but the columns `Z̃E'` and `Z̃N` are orthogonal in `ℝⁿ` only when
`E Z̃'Z̃ N = 0`. Otherwise `Z̃E'` is not the residual of `ZE'` on `C(X†)` (Lean,
`printed_not_residual`). The final identity of the proof,
`δ̂'ME'(EME')⁻¹EMδ̂ = δ̂'E'(EM⁻¹E')⁻¹Eδ̂` with `M = Z̃'Z̃`, is false for the same reason: at
`M = [[2, 1], [1, 1]]`, `E = (1, 0)`, and `δ̂ = (0, 1)` the two sides are `1/2` and `0` (Lean,
`printedQuad_counterexample`).

The test-martingale claim itself fails (Lean, `printed_not_supermartingale`). Take any design of full
rank with `n > p + d`, any contrast `e ≠ 0`, and any `δ₀` with `e'δ₀ = 0` for which the residuals of
`Z e` and `Z δ₀` on `C(X)` are not orthogonal at time `n + 1`. Then for every `β` and `σ` there is a
`v` such that under `δ = v δ₀`, which satisfies the null, the printed statistic has mean above one
at `n + 1`, and a larger mean there than at `n`. A supermartingale has nonincreasing means, so the
process is not a supermartingale for any filtration. The reason is that as `v` grows, the printed
`ξ̂†` diverges and the statistic tends to its supremum `(φ/(φ + ‖Z̃e‖²))^{-ν/2}`, which exceeds one and
increases with `n`. `printed_counterexample` gives an explicit case: an intercept, the columns
`(1, -1, 0, 0, …)` and `(1, 0, -1, 0, …)`, the contrast `δ₁ = 0`, and `n = 4, 5`. A mean above one
also rules out an e-variable at that time. The mirror test checks the limit values at 50 digits, and
a simulation (`test_cor_4_4_printed_test_over_rejects`, `n = 40`, `δ = (0, 3)`, correlation about
0.8, `φ = 1`, `α = 0.05`) finds the statistic above `1/α` in more than half of 200 runs, where
Markov's inequality would allow at most `α` for an e-value.

Repair: use the true residual `(I - P_{[X, ZN]})ZE'` and `δ̂† = (EE')⁻¹Eδ̂`, that is, Theorem 4.1
applied to the reparameterized model. For `k = 1` and any `d`, Lean proves that this process is a
martingale with mean one under every `δ` with `e'δ = e₀`, and that it reaches `1/α` with
probability at most `α` (`contrast_testMartingale`; the point null uses the shift of finding 2). For
`d = 2` Lean also shows that its quadratic form is the classical numerator `(Eδ̂)²/(EM⁻¹E')`
(`sq_mul_correctedGram_eq_classicalQuad`, `correctedGram_eq_residual`). The case `k > 1` is not
proved.

Two nits in the printed statement: the numerator of the display uses `ξ̂_n` where it means `ξ̂†_n`,
and `Φ` is `d × d` where the reparameterized model needs a `k × k` prior precision.

Severity: a reader who implements the corollary gets a statistic with no type I error control.

### 2. The recipe for a nonzero contrast null subtracts the wrong vector (moderate)

After Corollary 4.4 the paper says that a test of `Eδ = e₀` is obtained by replacing `Y` with
`Y - ZE'e₀` (line 461); the appendix writes `Y - Ze₀` (line 1236), which does not conform unless
`k = d`. The paper asks only that `E` have full row rank. The shift changes `δ` to `δ - E'e₀`, so
under `Eδ = e₀` the shifted contrast is `(I - EE')e₀`, which is zero exactly when `EE'e₀ = e₀`
(Lean, `shift_eq_iff`). Counterexample (Lean, `printed_shift_counterexample`): `d = k = 1`, `E = 2`,
`e₀ = 1`, and `δ = 1/2`. The null is true, the shifted coefficient is `-3/2`, and the shifted
contrast is `-3`. By Theorem 4.2's growth rate, a valid test of the shifted null then rejects with
probability tending to one (by hand).

Repair (Lean, `corrected_shift`): subtract `ZE'(EE')⁻¹e₀`. For every `E` of full row rank, `Eδ = e₀`
holds exactly when the shifted contrast is zero. The mirror test checks both on random `2 × 3`
contrasts in exact arithmetic. The severity is moderate because it affects a secondary use, and it is
invisible when the rows of `E` are orthonormal, as for a single coefficient.

### 3. The error term of Theorem 4.6 is wrong (moderate)

Theorem 4.6 (lines 554 to 563) states
`|log E_n - log G_n| = ½ Tr(Ω⁻¹R_n) - (g/2) ξ_n'R_nξ_n + O_{a.s.}(R_n/n)` with `R_n = Ω - Z̃'Z̃/n`.
The proof (lines 1324 to 1384) expands `-½ log det(I - (n/(g+n))Ω⁻¹R_n)` by Lemma B.5 and keeps only
the `k = 1` term. The `k = 2` term is `¼ Tr(((n/(g+n))Ω⁻¹R_n)²)`, of order `‖R_n‖²`. With i.i.d. rows
`R_n` is of order `√(log log n / n)` by the law of the iterated logarithm, so `‖R_n‖²` is much larger
than `R_n/n`; the theorem itself assumes only `R_n → 0`.

Basis. Lean (`log_bayesFactor_sub_gPriorBF_zero`, `d = 1`): at `ξ̂ = 0`, with `Φ = gω` and
`Z̃'Z̃ = n(ω - R)`, `log E_n - log G_n = -½ log(1 - x)` exactly, with `x = nR/((g+n)ω)`, and this is at
least `½x + x²/4`. By hand, the difference from the printed leading term is then at least
`x²/4 - gR/(2(g+n)ω)`, which is not `O(R/n)` when `nR → ∞`. For `ξ̂ ≠ 0` the evidence is numerical
(`test_thm_4_6_remainder_is_second_order`): for `ξ̂ = 0.3`, `g = 5`, `ω = 1/4`, `n ∈ {10⁵, 10⁷}`, and
`R ∈ {10⁻², 10⁻³}`, the difference minus the printed leading terms is within 25% of `(R/ω)²/4` and
more than `100 R/n`. The same computation supports the two printed leading terms, including the sign
of `-(g/2)ξ'Rξ`. Since `R_n → 0` almost surely, the conclusion that `G_n` approximates `E_n` survives
(by hand).

Nits: the left side carries an absolute value but the right side is signed; `ξ_n` is undefined (it is
`ξ̂_n`); the theorem says "for any `g ∈ ℕ`" for `g > 0`. The proof's log-determinant line writes
`-½ Σ_k` for `+½ Σ_k` (the final display has the right sign), the series in `b_n` enters with `+`
instead of `-` (cancelled by a dropped sign in the `k = 1` term of `T_n`), and it writes `I_n` for
`I_d`.

### 4. Three variance formulas in Sections 5 and 7 are wrong (minor)

- **Line 743, `se`.** The paper prints `se(τ̂) = √(s²) (W'W)⁻¹_ττ`. It should be
  `√(s² [(W'W)⁻¹]_ττ)`. In a balanced design the printed value is too small by a factor of order
  `√n`.
- **Line 743, `rse`.** The paper prints `√([(W'W)⁻¹W'Σ̂W(W'W)⁻¹]_ττ)`, but `Σ̂` is `(p+d) × (p+d)`
  and `W'` is `(p+d) × n`, so the product does not conform. The version that agrees with `Q_n` of
  Theorem 5.4 is `√(n[(W'W)⁻¹Σ̂(W'W)⁻¹]_ττ)`.
- **Line 661.** The paper says that Theorem 5.4 reduces to the F-statistic with
  `Σ̂_n = n s²Ω̂_W`. It should be `s²Ω̂_W`; the printed choice gives `Q_n/r = F_n/n`.

Basis: exact arithmetic on a regression with three columns
(`test_section_5_homoskedastic_plug_in_has_a_spurious_n`, `test_section_7_standard_errors`). They are
recorded under Theorem 5.4, which has the severity minor for this reason: the theorem's own
statistic is right, but a reader may copy these formulas. I did not have the paper's simulation code,
so I cannot say which formulas it uses.

### 5. The proof of Theorem 5.5 asserts its key step (minor)

Theorem 5.5 (lines 675 to 678) claims `R(g, n, α) > R^G(g, n, α)` for all `n` and `R/R^G → 1`. The
proof (lines 1675 to 1729) reduces the inequality to `F(b) > 0` on an interval ending at `1`, shows
that `F` is convex and decreasing there (with Lemma C.3), and so needs `F(1) ≥ 0`. It computes `F(1)`
in three lines and writes "`≥ 0`" with no argument. With `λ = r/(ν + r)` and `v = g/(n + g)`,
`F(1)/(ν + r) = (1-λ)(1-v)(1-v^λ) + λ(v^λ - v) log v`, whose second term is negative.

The step is true. Put `v = e^{-2a}` and `S(x) = sinh(x)/x`. Then `F(1) > 0` is
`S(a) S(λa) > S((1-λ)a)`, which holds because `S` is increasing and greater than one on `(0, ∞)`.
Lean proves the step (`radius_gap_endpoint_pos`), the inequality for every `n > k`
(`gaussRadius_lt_tRadius`), and the limit (`tendsto_tRadius_div_gaussRadius`). The mirror test checks
the reduction to `S` at 50 digits.

Slips in the same proof: the interval is written `(v^{(ν+r)/r}, 1)` three times, where the first
mention, `(v^{ν/(ν+r)}, 1)`, is right; the third line of `F(1)` divides by `ν + r` where it should
multiply; and the remainder of `R` is `O(log² n/n)`, not `O(log n/n)` (by hand; the limit is
unaffected). "For all `n ∈ ℕ`" should read `n > k`, since `ν_n = n - k` must be positive.

### 6. Theorem A.1 drops an exponent (minor)

Theorem A.1 (lines 896 to 915) states `Λ(Y) = 1 + (d/(n-p-d)) f(Y)`. Profiling out the variance gives
`sup_t (2πt)^{-n/2} exp(-‖r‖²/(2t)) = (n/(2πe‖r‖²))^{n/2}`, so
`Λ = (‖(I - P_X)Y‖²/‖(I - P_W)Y‖²)^{n/2} = (1 + (d/ν) f)^{n/2}` (Lean, `lrStat_eq`,
`lrStat_eq_one_add_fStat_pow`). Lean counterexample (`printed_lrStat_counterexample`): in `ℝ⁴` with
`C(X) = span{e₀}`, `C(W) = span{e₀, e₁}`, and `Y = e₁ + e₂`, `Λ = 4` while `1 + (d/ν)f = 2`.

The rest of the theorem holds, and Lean proves it for any `d`: `Λ > c_α` exactly when `f > f_α`, with
`c_α = (1 + (d/ν)f_α)^{n/2}` (`lt_lrStat_iff`); `f` is `F(d, n-p-d)` under the null
(`hasLaw_fStat_null`) and noncentral `F` with noncentrality `δ'Z̃'Z̃δ/σ²` under the alternative
(`hasLaw_fStat_alt`); and the test has size exactly `α` (`fTest_size`). The proof also writes
`β̂ = (X'X)X'Y` without the inverse.

### 7. The proof of Lemma C.3 swaps convex and concave (minor)

Lemma C.3 (lines 1653 to 1676) claims `v^λ - v^{1-λ} ≤ (1-λ)(1-v)` on `(0, 1)²`. The proof studies
`f(v) = v^λ - v^{1-λ} - (1-λ)(1-v)` with `f(0) < 0 = f(1)` and
`f''(v) = λ(1-λ) v^{-(λ+1)}(1 - v^{2λ-1})`. For `λ > 1/2` it calls `f` "strictly concave" although
`f'' > 0`; the argument that follows (down, then up to `0`) is the convex one and is right. For
`λ < 1/2` it writes "`2λ - 1 > 0`" and calls `f` "strictly convex", but `f'' < 0`: `f` is concave, and
a concave function with `f(0) < 0 = f(1)` can be positive in between. Theorem 5.5 uses the lemma with
`λ = r/(ν + r)`, which is below `1/2` exactly when `ν > r`; for smaller `ν` it is in the case where
the printed argument works.

The lemma is true. Lean (`rpow_sub_rpow_one_sub_le`) proves it for `v ∈ (0, 1]` and `λ ∈ [0, 1]` from
Bernoulli's inequality `v^λ ≤ 1 + λ(v - 1)` and `v ≤ v^{1-λ}`. The mirror test checks the sign of
`f''` on both sides of `1/2` (`test_lemma_C_3_printed_curvature_is_swapped`).

### 8. The proof of Theorem 4.5 maximizes an approximation (minor)

Theorem 4.5 (lines 529 to 533) says that the maximizer `Φ*_n` of `E[log E_n]` under the noncentral t
alternative tends to `ξ*⁻²`. The proof (lines 1274 to 1322) expands `E[log E_n]` with an `O(n⁻²)`
remainder, maximizes the leading term in closed form, and takes the limit. It does not show that the
exact maximizer tracks the approximate one.

The theorem is true for `ξ* ≠ 0` by the following hand argument, which is not formalized. Write
`m = ‖Z̃_n‖²`, `a = φ/(φ + m)`, `F = m ξ̂²`, and `X = aF/ν`. Then
`d/dφ E[log E_n] = m/(2φ(φ+m)) · (1 - (ν+1) E[X/(1+X)])`. Since `E[X/(1+X)]` is strictly increasing in
`a`, the maximizer is the unique root of `E[X/(1+X)] = 1/(ν+1)`. The bounds
`X - X² ≤ X/(1+X) ≤ X` and the first two moments of `F` give `a* m ξ*² → 1`, so
`φ* = a*m/(1 - a*) → ξ*⁻²`. This replaces an earlier remark here that a standard argmax argument
suffices: uniform convergence on compact sets does not by itself keep the maximizer bounded.
Numerically (`test_thm_4_5_second_moment_and_limit`, `ξ* = 0.4`), the root approaches `6.25`, within
0.02 at `n = 1000`. Nit: the second moment in the proof (line 1307) has `λ² + 6λ + 4` for
`λ² + 6λ + 3`, which enters only the `O(n⁻²)` term (exact computation).

### 9. Nits

All rest on reading the LaTeX and hand derivation unless a Lean name is given.

- Section 2 (line 236): the definitions of a test martingale and an e-process omit `E[M_1] ≤ 1`.
  Without it the constant process `100` qualifies and Ville's bound fails. Lemma 3.1 in Lean proves
  the mean bound as well.
- Section 4 (line 398): `Σ` in `t_ν(· | 0, Σ)` is called the covariance; eq. (10) needs it to be the
  scale matrix. Line 467: `s²/σ² ~ χ²_ν` should be `ν s²/σ² ~ χ²_ν`.
- Theorem 4.1 (Appendix B): the maximal-invariance counterexample (lines 1092 to 1100) needs the
  orthogonal matrix `R` to map `C(W)^⊥` to itself, or `δ̂` changes; the group needs `c > 0`, or `ξ̂`
  changes sign; the summary space includes `s² = 0`, where `ξ̂` is undefined. The first display of the
  direct calculation (line 1012) integrates `q` in the denominator where it means `p`, and the
  `β`-integral (line 1028) drops the square on the norm.
- Theorem 4.2 (proof, lines 1186 to 1212): `ξ_n` for `ξ̂_n`.
- Corollary 4.3 (lines 433 to 449): the text before it writes `(δ̂_n - δ₀)/s²_n` for `/s_n` and
  `H₀: δ₀ ≠ 0` for a nonzero point null; the corollary writes `p_n ≤ α^{-1}` for `p_n ≤ α`; and
  `{E ≤ 1/α}` and `{p > α}` differ on the boundary `E = 1/α`.
- Proposition 4.7 (lines 592 to 596): `Z̃₁* = (I - P_{X*})Z` should be `(I - P_{X*})Z₁`, and the next
  sentence writes `Φ = (g/n)(Z̃'Z̃)⁻¹` for the precision `(g/n)Z̃'Z̃`.
- Lemma 5.1 (lines 620 to 627): `Q_n` lacks a transpose; the process is a martingale, not only a
  supermartingale (Lean for `k = 1`, `martingale_gaussMixE`). Its proof drops a `½` and mixes `E`/`M`
  and `d`/`k`.
- Proposition 5.2 (lines 631 to 640): the moment condition reads `≤ ∞` for `< ∞`. The opening of
  Section 5 (line 604), the proof (line 1513), and the text after Lemma 6.2 write `Σ = E[εᵢwᵢwᵢ']`
  for `E[εᵢ²wᵢwᵢ']`.
- Proposition 5.3 (proof, lines 1516 to 1534): the inverse sample Gram converges to `Ω_W⁻¹`, not
  `Ω_W`, and `Σ̂_n` is normalized by `1/n` in the proof but `1/(n - p - d)` in the statement.
- Theorem 5.4 (lines 651 to 660): `Q_n` omits `- γ` in its first factor.
- Lemma 6.1 (lines 699 to 720): `Ω_W = E[wᵢwᵢ]'` for `E[wᵢwᵢ']`, and `γ{⋆}` for `γ⋆`.
- Lemma B.2 (lines 1122 to 1135): `Z̃'Z̃⁻¹` for `(Z̃'Z̃)⁻¹`.
- Lemma C.2 (lines 1552 to 1574): the proof divides by `E^G_n` where it means `log E^G_n` and writes
  `d/2` for `r/2`; the statement's "`E_n`" is `E^G_n`.

### Proposition 5.3 in Lean (JRN-689)

Proposition 5.3 is now proved (`StrongConsistency.lean`), with the paper's proof. The setting is
Section 5's: observations `Zᵢ = (wᵢ, yᵢ)` with `wᵢ : ι → ℝ` for any finite index type (so any
number `k = p + d` of regressors, not only `d = 1`), pairwise independent and identically
distributed, `Ω_W = E[ww']` invertible (the paper assumes positive definite), and a coefficient
`γ` with `E[w(y − w'γ)] = 0`.

- `ae_tendsto_olsHat`: `γ̂_n = Ω̂_n⁻¹ (1/n)∑ wᵢyᵢ → γ` almost surely. Mathlib's
  `strong_law_ae_real` (Etemadi: pairwise independence, identical distribution, integrability)
  gives each entry of `Ω̂_n` and of `(1/n)∑ wᵢyᵢ`; Mathlib's `continuousAt_matrix_inv` gives
  `Ω̂_n⁻¹ → Ω_W⁻¹`; the normal equations `E[wy] = Ω_W γ` identify the limit. Hypotheses: `w_j w_l`
  and `w_j y` integrable. The second follows from the first and the integrability of `wε` that
  `E[wε] = 0` presupposes, so nothing is added to the printed statement; the paper's separate
  assumption `Ω̂_n → Ω_W` is a consequence here.
- `ae_tendsto_meatHat`: `Σ̂_n = (n − c)⁻¹ ∑ (yᵢ − wᵢ'γ̂_n)² wᵢwᵢ' → Σ = E[ε²ww']` almost surely
  for every constant `c`, so for both the statement's `n − p − d` and the proof's `n`. The squared
  residual expands exactly (`resid_add_sq_mul`, `meatHat_eq`) into sample means of `ε²w_jw_l`,
  `εw_mw_jw_l` and `w_mw_{m'}w_jw_l` times polynomials in `γ̂_n − γ`, and each mean converges by
  the strong law. The moment hypotheses are entrywise integrability of those products, which
  follows from the printed `E‖w‖⁴ < ∞`, `E[|ε| ‖w‖³] < ∞` and the finiteness of `Σ`; the paper
  bounds the cross terms by norms instead, which needs the same moments.
- `ae_tendsto_sandwich`: `Σ̂_E = E Ω̂_n⁻¹ Σ̂_n Ω̂_n⁻¹ E' → E Ω_W⁻¹ Σ Ω_W⁻¹ E'` almost surely, by
  continuity of matrix multiplication.

Verdict `asStated` (it was `notFormalized`), severity `nit` unchanged: the nits listed above (the
inverse Gram limit written `Ω_W`, the two normalizers) do not affect the result. Upstream used:
Mathlib `ProbabilityTheory.strong_law_ae_real`, `continuousAt_matrix_inv`, and
`NormedRing.inverse_continuousAt`. No martingale strong law is needed, since the data are i.i.d.

## Remarks

- **Centering in Section 6.** The regressors use the population covariate mean `μ_m`, which the paper
  does not say how to obtain. Replacing it by the sample mean breaks the i.i.d. rows of Section 5,
  and in the interacted regression the sandwich then omits a term `η'Ω_m η/n` (by hand). An extreme
  case, in exact arithmetic (`test_section_6_sample_centering_gives_zero_standard_error`): with
  `y(1) = m` and `y(0) = 0`, the regression with sample centering fits exactly, so `τ̂` is the sample
  mean of `m` and every residual, hence the robust standard error, is zero. This is a caution about
  use, not an error in Lemma 6.1. Section 7 fits no interaction, so its examples are unaffected.
- Theorem 4.1 in Lean is the closed form for any injective design: the `β`-integral is
  `t^{p/2} C_X` with `C_X = ∫ exp(-‖Xu‖²/2) du > 0` (`integral_beta`, `gaussConst_pos`), which
  cancels in the ratio, so the paper's `det(X'X)^{-1/2}` never needs computing.
- Lemma 5.1 proves more than it states: for `k = 1` the process is the normal mixture likelihood
  ratio with mixing distribution `N(μ, σ²/g)`, hence a martingale (`gaussMixE_eq_normalMixLR`).
- Lemma 6.1 needs the treatment to be independent of `(m, y(0), y(1))`, which randomization
  supplies; `popEx` builds it in. The risk decomposition `popEx_lsRes_sq_eq` also gives uniqueness
  of `γ*` when `Ω_W` is positive definite.
- Theorem 4.2 checks by hand: the `(1/n) log det` terms vanish, `b_n = ξ'Φξ/ν_n + O(n⁻²)`, and
  `a_n → ξ'Ωξ`, as printed.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Lemma 3.1 | every null law is the image of `P ρ₀` under some group element | makes the law of an invariant statistic the same for every `ρ` | implied by the setting: the paper says the law of the maximal invariant is unaffected by `ρ` |
| Lemma 3.1, eq. (2) | outcomes in a standard Borel space; statistics in countably separated spaces | the σ-algebra of a maximal invariant must contain those of the earlier statistics | regularity |
| Theorem 4.1, test martingale | `FullRank` at `n₀`, `n₀ > p + 1`, and `n ≥ n₀` | `ξ̂_n` and `ν_n > 0` are undefined before that | implied by the setting (the outline's reading of model (7)) |
| Theorem 4.1, test martingale | fixed regressor sequences | the model is stated given the design | implied by the setting |
| Corollary 4.3 | same as Theorem 4.1; `cor_4_3_pValue` and `cor_4_3_coverage` take the likelihood-ratio property | abstract forms; `thm_4_1_lr` supplies the property for `d = 1` | proved for `d = 1` |
| Corollary 4.4, failure | residuals of `Z e` and `Z δ₀` not orthogonal at `n + 1`; full rank at `n` | without it the printed design is the right one | condition of the counterexample; `printed_counterexample` satisfies it |
| Corollary 4.4, repair | `N` spans every vector orthogonal to `e`; `FullRank` of `[X, ZN, Ze]` at `n₀` | the paper's reparameterization | stated in the paper's proof |
| Contrast point null, repair | `E` has linearly independent rows | `EE'` must be invertible | stated (Corollary 4.4) |
| Theorem 4.6 at `ξ̂ = 0` | `0 ≤ R < ω` | the logarithm's argument is positive | special case; verdict partial |
| Proposition 5.3 | entrywise integrability of `ε²ww'`, `εwww`, `wwww` | the strong law for each mean | follows from the printed moments |
| Theorem 5.5 | `n > k` for the inequality | `ν_n = n - k` divides | omitted by the paper ("for all `n ∈ ℕ`"); recorded as a reading |
| Lemma 6.1, Lemma 6.2 | finitely supported population, one covariate with nonzero variance | explicit formulas for `γ*` | special case; verdict partial |
| Theorem A.1 | both residuals nonzero | `Λ` and `f` are ratios | regularity (probability one) |
| Corollary A.2 | `δ̂` satisfies the normal equations; `[X, Z]` has the rank `p + d` | definition of `δ̂` | implied by the setting |
| Lemma C.3 | `v ∈ (0, 1]` and `λ ∈ [0, 1]` | wider than printed | none added |

## What is not formalized, and why

- **Definition 3.2 and the GROW/REGROW claim of Theorem 4.1** (Grünwald, de Heide & Koolen 2021;
  Pérez-Ortiz et al. 2022, cited). LMLExplore proves GROW for the t-test with one coefficient and no
  nuisance regressors (see "Upstream search"). Carrying it over needs the residual coordinates and an
  identification with `bayesFactor`, and it does not state REGROW. I did not attempt it.
- **Lemma 3.3 and Theorem 3.4** (Wijsman and Stein, cited): not proved in general. The instance of
  Lemma 3.3 that the paper uses, for `d = 1`, is `lintegral_mul_dirStat`.
- **The invariant sufficiency of `ξ̂_n`** in Theorem 4.1.
- **Lemma B.3 and Theorem 4.2.** They need no further hypothesis: the errors are i.i.d. Gaussian, so
  each coordinate of `W'ε/n` is Gaussian with variance at most `C/n`, its tail probabilities are
  summable, and Borel-Cantelli gives almost sure convergence for any fixed design (by hand). An
  earlier version of this note said that the step needs an extra assumption, which was wrong. They
  are left out as asymptotic results not needed for the finite-sample claims.
- **Theorem 4.5**: finding 8 gives the hand argument.
- **Proposition 5.2, Theorem 5.4, Lemma C.1, and Lemma C.2** rest on Einmahl's strong approximation,
  which nothing upstream provides in the needed form.
- **Larger dimensions**: `d > 1` in Theorem 4.1, Corollary 4.3, eq. (18), Lemma B.1, and Lemma B.5;
  `k > 1` in Corollary 4.4; general blocks in Proposition 4.7 (checked in exact arithmetic by the
  mirror test); and vector covariates in Lemma 6.1.
- The examples of Section 7, the supplement's comparisons, and the figures.

## Upstream search

Log: `~/data/experiment-lib/logs/upstream-search/2026-12-24-lindon-ham-tingley.txt`
(`scripts/find-upstream.py`, terms quoted below). I read the upstream statements named here; only
those marked "used" are compiled in this folder.

- **Central F law: present, used.** TauCeti `fisherSnedecorMeasure` and
  `HasLaw.fisherSnedecor_starProjection_ratio`
  (`TauCeti/Probability/Distributions/FisherSnedecor/Gaussian.lean`), and
  `quantile_fisherSnedecorMeasure_spec` (`FisherSnedecor/Quantile.lean`). An earlier version of this
  note said the library has no t or F distributions, which was wrong.
- **Noncentral F law: present, used.** TauCeti `noncentralFMeasure` and
  `hasLaw_noncentralF_of_noncentralChiSquared` (`NoncentralF/Basic.lean`), and
  `HasLaw.norm_sq_starProjection_add_smul_stdGaussian_div_sq` (`NoncentralChiSquared/Projection.lean`).
- **Student t laws: present, not used.** TauCeti `StudentT/`, `NoncentralT/`, and `MultivariateT/`.
  Eq. (10) needs only the density formula, which `tDens` writes out.
- **Isotropic Gaussian vectors: present, used.** TauCeti's `Gaussian/Density.lean` and
  `Gaussian/Projection.lean` in `RightHaar.lean` and `TestMartingale.lean`. PaperLib's
  `GeneralizedLeastSquares` and `GaussianProjection` declare a name that clashes with TauCeti's
  projection files, so this folder does not import them.
- **Wijsman's representation: partial.** LMLExplore `tTestBayesFactor_ae_eq_rnDeriv_normalize`
  (`LMLExplore/EValues/TTest.lean`) proves it for the scale group alone: the right-Haar Bayes factor
  of the t-test is the likelihood ratio of the direction `Y/‖Y‖`. It lacks nuisance regressors and
  the martingale property across `n`, so `lintegral_mul_dirStat` proves the needed identity directly.
  Other hits for `Wijsman` are a hyperspace topology; `right.?Haar` finds nothing closer.
- **GROW: partial.** LMLExplore `isEVar_tTestBayesFactor_and_isGreatest_iInf_eintegral_log` (same
  file), under `E log(1 + |δ|) < ∞`, for the same setting. REGROW against composite alternatives is
  treated in `LMLExplore/EValues/Numeraire/Grow.lean`, whose statements I did not check against
  Theorem 4.1. Terms `P.rez-Ortiz`, `growth.?rate.?optimal`.
- **Maximal invariants: partial.** TauCeti `GroupTheory/GroupAction/MaximalInvariant.lean` has the
  algebraic notion; Lemma 3.1 needs the generated σ-algebras, which `comap_statVec_eq` proves.
- **Stein's theorem on invariant sufficiency: absent.** Terms `invariant.?sufficien|Stein.?s? theorem`
  and `Hall`; the hits are other theorems (Lovász-Stein, Stein interpolation, Lyapunov).
- **Einmahl's strong approximation: partial.** PaperLib has univariate finite-horizon couplings under
  an exponential moment (`truncatedGaussianMixtureKernel_exp_moments`,
  `Probability/Concentration/KmtStageOne.lean`) and the empirical-process coupling
  `komlos_major_tusnady_empirical_bridge` (`KmtEmpiricalBridge.lean`). Proposition 5.2 needs vectors,
  only `2 + δ` moments, and an almost sure rate along the whole sequence. Terms `Einmahl`,
  `strong approximation|strong invariance`, `Koml.s|KMT`. The partial-sum
  theorem that these files prepare, `komlos_major_tusnady_strong_coupling`, is named in a docstring
  but not declared in this PaperLib version. Neither file uses `megatheorem`, so the earlier remark
  here that PaperLib's KMT rests on an axiom is out of date (text search, not `#print axioms`).
- **Matrix log-determinant series: partial.** PaperLib `neg_logOf_charpolyRev`
  (`LinearAlgebra/Matrix/LogDetTrace.lean`) proves it for formal power series, not as a convergent sum
  for `‖T‖ < 1`. Terms `log.?det`, `charpolyRev`.
- **Strong law, block inverse, Neumann and logarithm series, Bernoulli's inequality: present, used**,
  from Mathlib. Ville's inequality (`ville_prob`) and the normal-mixture martingale
  (`normalMixLR_martingale`) are this library's own.

## Statement grades

Graded on 2026-12-24 by a reviewer who read only the Lean. The entries for the aliases added while
applying that review (Lemma 3.1's `lemma_3_1_invariant` and `lemma_3_1_maximal`, the test-martingale
aliases of Theorem 4.1 and Corollaries 4.3 and 4.4, "Contrast point null", Theorem 5.5, Corollary A.2,
and four aliases of Theorem A.1) were written by the agent that proved them; an independent
reader then checked them and agreed with every grade. The proving agent also regraded `lemma_3_1'` from weaker to side result, now that the
full lemma is proved, and updated the wording of `cor_4_3_pValue`, `cor_4_3_coverage`, and `thm_A_1`. The repairs of
Corollary 4.4 are for one contrast, as finding 1 says.

```yaml
- alias: "lemma_3_1_invariant"
  label: "Lemma 3.1"
  grade: "regularity"
  back_translation: |
    A group G acts on a measurable space by measurable maps; m_n are measurable functions of the first
    n + 1 outcomes with m_n(g y) = m_n(y); P_rho and Q are probability measures on outcome sequences, and
    each P_rho is the image of P_rho0 under some g acting on every coordinate. Let E_n be the density of
    the law of (m_0, ..., m_n) under Q against its law under P_rho0, evaluated at the data. Then E_n is
    the same function computed from any P_rho, it is a nonnegative supermartingale under P_rho for the
    filtration generated by (m_0, ..., m_n), its mean is at most 1, and
    P_rho(exists n: E_n ≥ 1/alpha) ≤ alpha for alpha > 0.
- alias: "lemma_3_1_maximal"
  label: "Lemma 3.1"
  grade: "regularity"
  back_translation: |
    In the same setting, with outcomes in a standard Borel space, statistics in countably separated
    spaces, and each m_n a maximal invariant (m_n(y) = m_n(y') implies y' = g y): for every n and rho,
    P_rho-almost surely E_n equals the density of the law of m_n alone under Q against its law under
    P_rho0, evaluated at m_n.
- alias: "lemma_3_1'"
  label: "Lemma 3.1"
  grade: "side result"
  back_translation: |
    Let P_rho be probability measures, P0 a measure, Q a probability measure, G a filtration on N,
    and E adapted, nonnegative, P0-integrable with int_s E_n dP0 = Q(s) for s in G_n. If every
    P_rho agrees with P0 on every G_n, then under every P_rho, E is a martingale with E[E_n] = 1,
    E_n ≥ 0, and P_rho(exists n: E_n ≥ 1/alpha) ≤ alpha. The abstract
    form of the lemma: invariance enters through the agreement hypothesis, which lemma_3_1_invariant
    derives from the group action.
- alias: "lemma_3_1_martingale"
  label: "Lemma 3.1"
  grade: "side result"
  back_translation: |
    For a finite measure P, any measure Q, and a likelihood-ratio process E of Q against P on a
    filtration G, E is a (G, P)-martingale.
- alias: "lemma_3_1_ville"
  label: "Lemma 3.1"
  grade: "side result"
  back_translation: |
    For probability measures P, Q, a likelihood-ratio process E, and alpha > 0,
    P(exists n: E_n ≥ 1/alpha) ≤ alpha.
- alias: "thm_4_1"
  label: "Theorem 4.1"
  grade: "weaker"
  back_translation: |
    One tested column Z, injective nuisance design X with p columns, Y, Z in a real inner product
    space, ry, rz the residuals on range X, rz ≠ 0, m = |rz|^2, dhat = ⟨ry,rz⟩/m,
    RSS = |ry - dhat rz|^2 > 0, nu = n - p - 1 > 0 (n a real number), phi > 0. The ratio of the
    marginal likelihoods (flat prior on beta, delta ~ N(0, t/phi), prior dt/t on t = sigma^2) over
    the null (delta = 0) equals
    sqrt(phi/(phi+m)) (1 + xi^2 (m - m^2/(phi+m))/nu)^(-(nu+1)/2) / (1 + xi^2 m/nu)^(-(nu+1)/2),
    xi = dhat/sqrt(RSS/nu). No martingale, GROW, or invariant sufficiency claim.
- alias: "thm_4_1_kernel"
  label: "Theorem 4.1"
  grade: "side result"
  back_translation: |
    For phi, m, nu, rss > 0 and real dhat, the ratio of the delta- and t-integrals of the kernel
    t^(-(nu+1)/2) exp(-(m (dhat - delta)^2 + rss)/(2t)) (against N(0, t/phi) and dt/t, over the same
    at delta = 0) equals the closed form of eq. (9) with xi = dhat/sqrt(rss/nu).
- alias: "thm_4_1_eq_10"
  label: "Theorem 4.1"
  grade: "weaker"
  back_translation: |
    For phi, m, nu > 0 and any xi, the closed form B(phi, m, nu, xi) equals
    t_nu(xi; 1/phi + 1/m) / t_nu(xi; 1/m), t_nu(.; v) the centred Student-t density with squared
    scale v. One tested coefficient.
- alias: "thm_4_1_lr"
  label: "Theorem 4.1"
  grade: "weaker"
  back_translation: |
    One tested column z, p nuisance columns, full column rank in the first n0 > p + 1 rows, phi, sigma >
    0. On the events of the first n ≥ n0 outcomes that are invariant under y → c y + X b (c > 0), the
    closed form of eq. (9) integrates under N(X b, sigma^2 I) to the probability of the event when
    y = d z + e with d ~ N(0, 1/phi) and e standard Gaussian; it is adapted, nonnegative, and integrable.
- alias: "thm_4_1_testMartingale"
  label: "Theorem 4.1"
  grade: "weaker"
  back_translation: |
    Same setting. Under every null law N(X b, sigma^2 I), the closed form of eq. (9) for n ≥ n0 is a
    martingale for that filtration, strictly positive, with mean 1, and
    P(exists n ≥ n0: E_n ≥ 1/alpha) ≤ alpha. One tested coefficient; no GROW/REGROW or sufficiency
    claim.
- alias: "cor_4_3"
  label: "Corollary 4.3"
  grade: "weaker"
  back_translation: |
    For phi, m, nu, alpha, s > 0, reals dhat, delta, and c = (alpha^2 phi/(phi+m))^(1/(nu+1)):
    B(phi, m, nu, (dhat - delta)/s) ≤ 1/alpha iff
    (delta - dhat)^2 ((c-1) m + m^2/(phi+m)) ≤ nu s^2 (1 - c). One tested coefficient; no coverage
    claim.
- alias: "cor_4_3_cs"
  label: "Corollary 4.3"
  grade: "weaker"
  back_translation: |
    Same setting, true coefficients (b, delta) and scale sigma, alpha > 0. With probability at most alpha
    there is an n ≥ n0 with E_n(y - delta z) > 1/alpha, that is, with delta outside
    {d : E_n(y - d z) ≤ 1/alpha}. One tested coefficient.
- alias: "cor_4_3_pValue"
  label: "Corollary 4.3"
  grade: "weaker"
  back_translation: |
    Assuming E is a likelihood-ratio process of Q against the probability measure P, strictly
    positive, and alpha > 0: P(exists n: 1/E_n ≤ alpha) ≤ alpha. The likelihood-ratio property is a
    hypothesis; thm_4_1_lr proves it for one tested coefficient.
- alias: "cor_4_3_coverage"
  label: "Corollary 4.3"
  grade: "weaker"
  back_translation: |
    For a family E_delta of processes, a true value theta such that E_theta is a likelihood-ratio
    process of Q against P, and alpha > 0: with C_n = {delta : E_delta,n ≤ 1/alpha},
    P(exists n: theta not in C_n) ≤ alpha. The likelihood-ratio property is a
    hypothesis; thm_4_1_lr proves it for one tested coefficient.
- alias: "cor_4_4_not_supermartingale"
  label: "Corollary 4.4"
  grade: "counterexample"
  back_translation: |
    Nuisance columns X, columns Z with d coefficients, [X, Z] of full column rank in the first n > p + d
    rows, a contrast e ≠ 0, delta0 with e'delta0 = 0, and residuals of Z e and Z delta0 on C(X) that are
    not orthogonal at n + 1. For every b and sigma > 0 there is a v with e'(v delta0) = 0 such that under
    N(X b + v Z delta0, sigma^2 I) the printed statistic of Corollary 4.4 has mean above 1 at n + 1 and a
    smaller mean at n; and it is not a supermartingale from n on, for any filtration.
- alias: "cor_4_4_explicit"
  label: "Corollary 4.4"
  grade: "counterexample"
  back_translation: |
    With an intercept, the columns (1,-1,0,0,...) and (1,0,-1,0,...), the contrast e = (1,0), sigma = 1,
    and any phi > 0, there is a v such that under delta = (0, v) the printed statistic has mean above 1
    at n = 5 and a smaller mean at n = 4.
- alias: "cor_4_4_repair_martingale"
  label: "Corollary 4.4"
  grade: "repair"
  back_translation: |
    One contrast e ≠ 0 of d coefficients, vectors N whose span contains everything orthogonal to e, and
    [X, Z N, Z e] of full column rank in the first n0 rows, with n0 larger than the number of its columns.
    For every b, delta with e'delta = e0, and sigma > 0, eq. (9) with nuisance design [X, Z N], tested
    column Z e, and outcomes y - (e0/e'e) Z e is, for n ≥ n0, a martingale with mean 1, and it
    reaches 1/alpha with probability at most alpha. One contrast (k = 1).
- alias: "cor_4_4_counterexample"
  label: "Corollary 4.4"
  grade: "side result"
  back_translation: |
    At M = [[2,1],[1,1]], e = (1,0), delta = (0,1): the statistic (e'M delta / e'Me)^2 e'Me equals
    1/2, the classical numerator (e.delta)^2 / (e'M^-1 e) equals 0, e'MN ≠ 0 for N = (-e2, e1),
    and the function e'M delta / e'Me equals 1/2. Arithmetic only; no law, mean, or martingale.
- alias: "cor_4_4_step_fails"
  label: "Corollary 4.4"
  grade: "side result"
  back_translation: |
    If rn is the residual of zn on K and ⟨re, rn⟩ ≠ 0, then re is not the residual of any ze on
    K + span{zn}.
- alias: "cor_4_4_repair"
  label: "Corollary 4.4"
  grade: "repair"
  back_translation: |
    For a > 0, ac - b^2 > 0, e ≠ 0 in R^2 and any delta in R^2:
    (e.delta / |e|^2)^2 (e'Me - (e'MN)^2 / N'MN) = (e.delta)^2 / (e'M^-1 e). One contrast of two
    coefficients; algebra only, no martingale claim.
- alias: "cor_4_4_repair_gram"
  label: "Corollary 4.4"
  grade: "repair"
  back_translation: |
    With r1, r2 the residuals of z1, z2 on K, M their Gram matrix, e in R^2 with -e2 r1 + e1 r2 ≠ 0,
    and w the residual of e1 z1 + e2 z2 on K + span{-e2 z1 + e1 z2}:
    |w|^2 = e'Me - (e'MN)^2 / N'MN.
- alias: "contrast_null_iff"
  label: "Contrast point null"
  grade: "side result"
  back_translation: |
    For a matrix E and delta with E delta = e0: E (delta - E'e0) = 0 if and only if E E' e0 = e0.
- alias: "contrast_null_counterexample"
  label: "Contrast point null"
  grade: "counterexample"
  back_translation: |
    E = [2] has full row rank, E (1/2) = 1, 1/2 - E' 1 = -3/2, and E (1/2 - E' 1) = -3.
- alias: "contrast_null_repair"
  label: "Contrast point null"
  grade: "repair"
  back_translation: |
    For E with linearly independent rows, any Z, delta, e0, and w: subtracting Z E'(EE')^-1 e0 from
    w + Z delta gives w + Z delta* with delta* = delta - E'(EE')^-1 e0, and E delta = e0 if and only if
    E delta* = 0.
- alias: "thm_4_6"
  label: "Theorem 4.6"
  grade: "side result"
  back_translation: |
    For g, n, m, nu > 0 and any xi, G_n of eq. (17) with d = 1 and F = xi^2 m equals the closed
    form of eq. (9) with prior precision phi = (g/n) m.
- alias: "thm_4_6_remainder"
  label: "Theorem 4.6"
  grade: "weaker"
  back_translation: |
    For g, n, omega > 0, 0 ≤ R < omega, x = nR/((g+n) omega), at xi = 0 and d = 1:
    log E_n - log G_n = -(1/2) log(1 - x), and x/2 + x^2/4 ≤ -(1/2) log(1 - x). No limit or order
    statement.
- alias: "eq_18"
  label: "Equation (18)"
  grade: "weaker"
  back_translation: |
    d = 1. For g, n, m, nu, alpha > 0 with c = (alpha^2 g/(n+g))^(1/(nu+1)) > g/(n+g):
    G_n(F = xi^2 m) ≤ 1/alpha iff xi^2 m ≤ nu (1 - c) / max(0, c - g/(n+g)).
- alias: "eq_18_delayed"
  label: "Equation (18)"
  grade: "weaker"
  back_translation: |
    d = 1. For g, n, m, nu > 0, 0 < alpha ≤ 1 and c ≤ g/(n+g): G_n(F = xi^2 m) ≤ 1/alpha for
    every xi.
- alias: "prop_4_7'"
  label: "Proposition 4.7"
  grade: "weaker"
  back_translation: |
    Single columns z1, z2 with residuals r1, r2 on K, r2 ≠ 0, nonsingular Gram matrix, and w the
    residual of z1 on K + span{z2}: the (1,1) entry of the inverse Gram matrix of (r1, r2) is
    1/|w|^2.
- alias: "lemma_5_1'"
  label: "Lemma 5.1"
  grade: "weaker"
  back_translation: |
    k = 1. For iid N(mu, s2) observations, s2 > 0 and g > 0,
    E_n = (g/(g+n))^(1/2) exp((1/2)(n/(g+n)) n (mean_n - mu)^2 / s2) is a martingale for the natural
    filtration, nonnegative, with E[E_0] = 1.
- alias: "lemma_5_1_closedForm"
  label: "Lemma 5.1"
  grade: "side result"
  back_translation: |
    For g, s2 ≠ 0, E_n of eq. (20) with k = 1 equals the normal-mixture likelihood ratio with
    mixing variance s2/g.
- alias: "prop_5_3_ols"
  label: "Proposition 5.3"
  grade: "regularity"
  back_translation: |
    For pairwise independent, identically distributed (w_i, y_i) with w w' and w y integrable,
    Omega_W = E[w w'] nonsingular, and E[w (y - w'gamma)] = 0: the OLS estimator converges to gamma
    almost surely.
- alias: "prop_5_3_meat"
  label: "Proposition 5.3"
  grade: "regularity"
  back_translation: |
    Under the same conditions, with eps^2 w w', eps w w w, and w w w w integrable entrywise, and
    any constant c: (n - c)^(-1) sum_{i<n} (y_i - w_i'gammahat_n)^2 w_i w_i' converges to
    E[eps^2 w w'] almost surely.
- alias: "prop_5_3_sandwich"
  label: "Proposition 5.3"
  grade: "regularity"
  back_translation: |
    Under the same conditions, for any finite matrix E:
    E Omegahat^-1 Sigmahat Omegahat^-1 E' converges to E Omega_W^-1 Sigma Omega_W^-1 E' almost
    surely.
- alias: "thm_5_5"
  label: "Theorem 5.5"
  grade: "matched"
  back_translation: |
    For real g > 0, 0 < alpha < 1,
    r > 0, 0 ≤ k < n: R^G(g, n, alpha) < R(g, n, alpha), where R
    is eq. (23) with nu = n - k, read as infinity when its denominator is 0.
- alias: "thm_5_5_ratio"
  label: "Theorem 5.5"
  grade: "matched"
  back_translation: |
    For g > 0, 0 < alpha < 1,
    r > 0, and any k: R(g, n, alpha) is finite for all large n, and
    R(g, n, alpha)/R^G(g, n, alpha) tends to 1 as n tends to infinity.
- alias: "thm_5_5_step"
  label: "Theorem 5.5"
  grade: "side result"
  back_translation: |
    For v and l in (0, 1): 0 < (1 - l)(1 - v^l)(1 - v) + (v^l - v) log(v^l).
- alias: "lemma_6_1'"
  label: "Lemma 6.1"
  grade: "weaker"
  back_translation: |
    Finitely supported population, one covariate, independent T ~ Bernoulli(rho), rho in [0,1],
    covariate variance nonzero: the explicit gamma* = (alpha*, zeta*, tau*, eta*) of the lemma
    minimizes E[(y - w'gamma)^2], and E[y] = alpha* = rho E y(1) + (1 - rho) E y(0).
- alias: "lemma_6_1_risk"
  label: "Lemma 6.1"
  grade: "side result"
  back_translation: |
    Same model (weights summing to one, any rho): for every gamma,
    E[(y - w'gamma)^2] = E[(y - w'gamma*)^2] + E[(w'gamma* - w'gamma)^2].
- alias: "lemma_6_2'"
  label: "Lemma 6.2"
  grade: "weaker"
  back_translation: |
    Same model, one covariate, finite population: with eps = y - w'gamma*, E[w eps] = 0 for each of
    the four regressors 1, m - mu, T - rho, T (m - mu).
- alias: "thm_A_1_false"
  label: "Theorem A.1"
  grade: "counterexample"
  back_translation: |
    In R^4, K0 = span{e0}, K1 = span{e0, e1}, Y = e1 + e2: the Gaussian likelihood ratio with n = 4
    equals 4, while 1 + (1/2) f = 2 for f the F expression at r0 = Y, r1 = e2 (the residuals of Y,
    as the proof shows), d = 1, nu = 2.
- alias: "thm_A_1"
  label: "Theorem A.1"
  grade: "repair"
  back_translation: |
    For n, d, nu > 0, K0 ≤ K1, nonzero residuals r0, r1 of Y: the likelihood ratio equals
    (1 + (d/nu) f)^(n/2), f = (|r0 - r1|^2/d) / (|r1|^2/nu).
- alias: "thm_A_1_lr"
  label: "Theorem A.1"
  grade: "repair"
  back_translation: |
    For n > 0 and nonzero residuals r0, r1 of Y on K0, K1: the likelihood ratio equals
    (|r0|^2/|r1|^2)^(n/2).
- alias: "thm_A_1_equiv"
  label: "Theorem A.1"
  grade: "repair"
  back_translation: |
    For n, d, nu > 0, a cutoff c ≥ 0, and nonzero residuals of Y on K0 ≤ K1: the likelihood ratio
    exceeds (1 + (d/nu) c)^(n/2) if and only if f > c.
- alias: "thm_A_1_null"
  label: "Theorem A.1"
  grade: "matched"
  back_translation: |
    For Y ~ N(mu, sigma^2 I) with mu in K0 ≤ K1, dim K1 = dim K0 + d, and n = dim K1 + nu, with
    d, nu > 0 and sigma ≠ 0: f has the central F(d, nu) law.
- alias: "thm_A_1_alt"
  label: "Theorem A.1"
  grade: "matched"
  back_translation: |
    Same setting with mean mu + s, mu in K0 and s in K1: f has the noncentral F(d, nu) law with
    noncentrality |(I - P_K0) s|^2 / sigma^2.
- alias: "thm_A_1_size"
  label: "Theorem A.1"
  grade: "matched"
  back_translation: |
    Same null setting, 0 < alpha < 1: the probability that f exceeds the 1 - alpha quantile of F(d, nu)
    is alpha.
- alias: "cor_A_2"
  label: "Corollary A.2"
  grade: "matched"
  back_translation: |
    For Y ~ N(mu + Z delta, sigma^2 I) with mu in K0, rank conditions as above for K1 = K0 + range Z, and
    dhat a least squares coefficient: the set of d' with |(I - P_K0) Z (dhat - d')|^2 ≤ d s^2 f_alpha
    contains delta with probability exactly 1 - alpha.
- alias: "lemma_B_1'"
  label: "Lemma B.1"
  grade: "weaker"
  back_translation: |
    One tested column, ry, rz residuals on K, rz ≠ 0, k in K, dhat = ⟨ry,rz⟩/|rz|^2:
    |Y - k - delta Z|^2 = |(Y - ry) - delta (Z - rz) - k|^2 + |rz|^2 (dhat - delta)^2
    + |ry - dhat rz|^2.
- alias: "lemma_B_2"
  label: "Lemma B.2"
  grade: "matched"
  back_translation: |
    Over a commutative ring, for invertible A, invertible Schur complement S = D - C A^-1 B, and
    invertible block matrix [[A,B],[C,D]], the inverse is
    [[A^-1 + A^-1 B S^-1 C A^-1, -A^-1 B S^-1], [-S^-1 C A^-1, S^-1]].
- alias: "lemma_B_4'"
  label: "Lemma B.4"
  grade: "matched"
  back_translation: |
    In a normed ring with summable geometric series, if |t| < 1 then the inverse of 1 - t is
    sum_{k≥0} t^k.
- alias: "lemma_B_5"
  label: "Lemma B.5"
  grade: "weaker"
  back_translation: |
    For real t with |t| < 1, sum_{k≥0} t^(k+1)/(k+1) = -log(1 - t). Scalar case only.
- alias: "lemma_C_3'"
  label: "Lemma C.3"
  grade: "matched"
  back_translation: |
    For 0 < v ≤ 1 and 0 ≤ lambda ≤ 1: v^lambda - v^(1-lambda) ≤ (1 - lambda)(1 - v).
```

## Proof sketches

```yaml
- label: "Lemma 3.1"
  sketch: |
    Each null law is the image of a reference law under a group element, and `(m_1, …, m_n)` is
    invariant, so its law under every `P_ρ` is the same (`map_statVec_eq`). The density of the
    alternative's law against it integrates to at most `Q(s)` over events `s` of the statistics, with
    equality on the absolutely continuous part, which gives a nonnegative supermartingale with mean at
    most one; Ville's inequality gives the crossing bound. For eq. (2), a maximal invariant on a standard
    Borel space generates the same σ-algebra as `(m_1, …, m_n)` (`comap_statVec_eq`), so the two densities
    agree almost surely. The abstract form `IsLRProcess` is used for the linear model.
- label: "Theorem 4.1"
  sketch: |
    For one tested coefficient, `norm_sub_sub_smul_sq_eq` splits the sum of squares, and the flat
    integral over `β` is `t^{p/2} C_X` with `C_X > 0`, which cancels in the ratio. `integral_delta`
    completes the square against the `N(0, t/φ)` prior, and the integrals over `t = σ²` are Gamma
    integrals, giving eq. (9); eq. (10) is algebra on the Student-t constants. For the test martingale,
    averaging over the scale group (`scale_average`) shows that eq. (9), as a function of the residual
    vector, integrates scale-invariant functions under the null to their value under the mixture
    alternative (`lintegral_mul_dirStat`). So it is the likelihood ratio on the invariant events of the
    first `n` outcomes (`isLRProcess_olsBF`), hence a martingale with mean one. Optimality and invariant
    sufficiency are not proved.
- label: "Corollary 4.3"
  sketch: |
    Subtracting `δ z` from the outcomes turns the true law into a null law (`lmLaw_shift`), so
    `olsBF_testMartingale` bounds by `α` the probability that the true `δ` ever leaves
    `{d : E_n(Y - d z) ≤ 1/α}`. The p-value bound is Ville's inequality for `1/E_n`. For the closed form,
    `bayesFactor ≤ 1/α` rearranges, with `c = (α²φ/(φ+m))^{1/(ν+1)}`, to a quadratic inequality in
    `δ - δ̂`. All for one tested coefficient.
- label: "Corollary 4.4"
  sketch: |
    The printed design is the residual on `C(X)` only, which is not orthogonal to `C([X, ZN])` when
    `E M N ≠ 0`. Under a null value `v δ₀` with `v → ∞` the printed estimate diverges while the residual
    variance does not depend on `v`, so by dominated convergence the mean of the printed statistic tends
    to its supremum `(φ/(φ + ‖Z̃e‖²))^{-ν/2}`. That limit exceeds one and strictly increases with `n`, so for
    some `v` the mean increases from `n` to `n + 1`, which no supermartingale allows. The repair writes
    `Z δ` as `Z N` times nuisance coefficients plus a multiple of `Z e`; after the shift, the law is a null
    law of the linear model with design `[X, ZN]`, and `olsBF_testMartingale` applies.
- label: "Contrast point null"
  sketch: |
    The shift replaces `δ` by `δ - E'e₀`, so the shifted contrast is `e₀ - EE'e₀`, which vanishes only if
    `EE'e₀ = e₀`; `E = 2`, `e₀ = 1`, `δ = 1/2` leaves `-3`. With independent rows `EE'` is invertible, and
    `E E'(EE')⁻¹e₀ = e₀`, so subtracting `E'(EE')⁻¹e₀` reduces `Eδ = e₀` to a zero contrast.
- label: "Theorem 4.6"
  sketch: |
    With the data-dependent prior precision `(g/n) m`, the closed form of Theorem 4.1 is exactly
    `G_n` (`gPriorBF_eq_bayesFactor`). At `ξ̂ = 0` both statistics are square roots, so
    `log E_n − log G_n = −½ log(1 − x)` with `x = nR/((g+n)ω)`, and the series of `−log(1 − x)`
    bounds it below by `½x + x²/4`. The `x²` term is the second-order log-determinant term that
    the printed remainder `O(R_n/n)` leaves out. The asymptotic expansion at general `ξ̂` is not
    proved.
- label: "Equation (18)"
  sketch: |
    Since `G_n` is the Bayes factor with prior precision `(g/n)m`, `bayesFactor_le_iff` turns
    `G_n ≤ 1/α` into `F (c − g/(n+g)) ≤ ν (1 − c)` with `c = (α²g/(n+g))^{1/(ν+1)}`. If
    `c > g/(n+g)`, dividing gives `F ≤ R(g, n, α)`; if `c ≤ g/(n+g)` and `α ≤ 1`, the left side is
    nonpositive and the right side nonnegative, so every parameter value is in the set.
- label: "Proposition 4.7"
  sketch: |
    For two single columns, `fwl_residual` identifies the residual of `z₁` on `C([X, z₂])` as
    `r₁ − (⟨r₁,r₂⟩/‖r₂‖²) r₂`, with squared norm `‖r₁‖² − ⟨r₁,r₂⟩²/‖r₂‖²`. The `(1,1)` entry of
    the two by two inverse Gram matrix, written out by the adjugate formula, is the reciprocal of
    that number.
- label: "Lemma 5.1"
  sketch: |
    For scalar observations, eq. (20) equals the normal-mixture likelihood ratio with mixing law
    `N(μ, σ²/g)` (`gaussMixE_eq_normalMixLR`). The library's `normalMixLR_martingale` then gives a
    nonnegative martingale with mean one, which is stronger than the supermartingale claimed.
- label: "Proposition 5.3"
  sketch: |
    Mathlib's `strong_law_ae_real` gives each entry of the sample Gram matrix and cross moment, and
    continuity of the matrix inverse with the normal equations gives `γ̂_n → γ`. For the meat,
    `meatHat_eq` expands the squared residual exactly into sample means of `ε²w_jw_l`,
    `εw_mw_jw_l`, and `w_mw_m'w_jw_l` times powers of `γ̂_n − γ`; each mean converges and the
    factor `n/(n − c)` tends to one. The sandwich limit follows by continuity of matrix products.
    The paper bounds the cross terms by norms instead of expanding entrywise.
- label: "Theorem 5.5"
  sketch: |
    The inequality is `(1-l)(1-u)(1-v) + (u-v) log u > 0` at `v = g/(n+g)`, `l = r/(ν+r)`, and `u` the
    level in eq. (23), which lies in `(v, v^l]`. At the endpoint `u = v^l`, writing `v = e^{-2a}`, it follows
    from `sinh((1-l)a) ≤ (1-l) sinh a` (convexity) and `la < sinh(la)`; Lemma C.3 and monotonicity carry it
    to the interior. Before the delayed start the radius is infinite and there is nothing to prove. For
    the ratio, `ν(1 - c)` is asymptotic to `r log n` and the denominator tends to one, as does
    `R^G/log n`.
- label: "Lemma 6.1"
  sketch: |
    For one covariate and a finite population, the explicit coefficients make the residual
    orthogonal to all four regressors (`lsResStar_orthogonal`). `risk_decomp` expands the risk of
    any coefficients around them, the cross terms vanish, and what remains is
    `E[ε²] + E[(w'(γ* − γ))²]`, minimized at `γ*`.
- label: "Lemma 6.2"
  sketch: |
    Each of the four moments `E[wε]` is expanded as a finite sum over units and the two treatment
    values. The centered covariate has mean zero, and substituting the formulas for `α*`, `ζ*`,
    `τ*`, and `η*` makes each expression vanish.
- label: "Theorem A.1"
  sketch: |
    Profiling out the variance gives a maximized likelihood `(n/(2π‖r‖²))^{n/2} e^{−n/2}` for mean
    vectors in a subspace with residual `r` (`supLikelihood_eq`), so `Λ = (‖r₀‖²/‖r₁‖²)^{n/2}`.
    Pythagoras, `‖r₀‖² = ‖r₀ − r₁‖² + ‖r₁‖²`, turns this into `(1 + (d/ν)f)^{n/2}`. The printed
    identity omits the exponent: in `ℝ⁴` with `Y = e₁ + e₂` the ratio is `4` but
    `1 + (d/ν)f = 2`. Because the
    right side is increasing in `f`, the two tests agree. The residual difference is the projection of `Y`
    on `C(X)^⊥ ∩ C(W)`, orthogonal to `C(W)^⊥`, so TauCeti's laws of Gaussian projections give the central
    and noncentral F laws, and the quantile's defining property gives the size.
- label: "Corollary A.2"
  sketch: |
    The statistic at the true value, `f(Y - Zδ)`, is the ratio of the mean squares of two orthogonal
    projections of the centered Gaussian vector, so it is `F(d, ν)`. The set contains `δ` exactly when
    this ratio is at most the `1 - α` quantile (the residual is almost surely nonzero), which has
    probability `1 - α`.
- label: "Lemma B.1"
  sketch: |
    Write `Y − Xβ − δZ` as a vector in `C(X)` plus `r_Y − δ r_Z`, which is orthogonal to `C(X)`, and
    split `r_Y − δ r_Z` into `r_Y − δ̂ r_Z` plus `(δ̂ − δ) r_Z`, orthogonal by the choice of `δ̂`.
    Pythagoras twice gives the three squares, for one tested column.
- label: "Lemma B.2"
  sketch: |
    This is Mathlib's `Matrix.invOf_fromBlocks₁₁_eq`, the block inverse through the Schur
    complement of the upper left block; nothing further is proved.
- label: "Lemma B.4"
  sketch: |
    This is Mathlib's `NormedRing.inverse_one_sub`: for `‖T‖ < 1` the inverse of `1 − T` is the sum
    of the geometric series.
- label: "Lemma B.5"
  sketch: |
    Only the scalar case is proved, from Mathlib's `Real.hasSum_pow_div_log_of_abs_lt_one`. The
    matrix log-determinant series is not formalized.
- label: "Lemma C.3"
  sketch: |
    Bernoulli's inequality gives `v^λ ≤ 1 + λ(v − 1)`, and `v ≤ v^{1−λ}` because `v ≤ 1`.
    Subtracting gives `v^λ − v^{1−λ} ≤ (1 − λ)(1 − v)`. This replaces the printed curvature
    argument, which swaps convex and concave.
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.LindonHamTingley.Paper` and
  `scripts/axcheck.sh LindonHamTingley` pass (66 aliases, none vacuous, no missing witness).
- The mirror test passes (33 tests).
- Review on 2026-12-24 (JRN-714): an independent re-derivation from the LaTeX confirmed findings 1, 3,
  and 5 to 9 and found findings 2 and 4, and a separate reviewer back-translated and graded the 34
  aliases that existed then. The Lean added afterwards has been built and checked for axioms, but not
  independently reviewed.
