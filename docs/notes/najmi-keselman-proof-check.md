# Proof check: Najmi and Keselman, "Optimal Variance Reduction in Randomized Experiments" (arXiv:2608.23615v1)

Source: arXiv 2608.23615v1 (dated August 21, 2026). LaTeX source at
`~/data/experiment-lib/papers/2608.23615/src/main.tex`; compiled locally to
`~/data/experiment-lib/papers/2608.23615/build/main.pdf` to confirm the printed numbering. Licence:
arXiv non-exclusive distribution license 1.0, so the paper is not eligible for formal-papers.
Zotero 28MZCUG2, Linear issue JRN-752.

Read from: LaTeX source

The paper has separate lemma and theorem counters, so the printed numbering (checked against
the compiled `.aux` file and the page images of pages 6 and 10) is: Lemma 1 (the optimal common
adjustment), an unnumbered Definition of `VarDM` (Section 3.1), Theorem 1 (the delta-method rule),
Lemma 2 (independent sums), Theorem 2 (sample means of `⌈nλ⌉` draws), Corollary 2.1 (the case
`λ = 1`), Theorem 3 (the general adjusted estimator), and Theorem 4 (invariance under a
reparameterization). Linear issue JRN-752 numbers them with one shared counter (Theorem 2 for the
delta method, Lemma 3, Theorem 4 for sample means, Theorem 5, Theorem 6); this note uses the
paper's own labels. One unnumbered claim is also in scope because it is wrong: the "constraint"
of Section 4.1, equation (16), which Section 5.4 uses to call one adjusted metric a failure.

## Summary

Najmi and Keselman (2026) give the asymptotically optimal covariate adjustment for a smooth
metric `f(Ȳ₁, Ȳ₀)` of two independent arms, adjusted as `h(Ȳ₁, Ȳ₀, Ḡ₁, Ḡ₀)` with
`h(a, b, c, c) = f(a, b)`. Their main result (Theorem 3) is correct: the limiting variance is
`λ₁⁻¹ Var(v_a Y(1) - v_g g(X)) + λ₀⁻¹ Var(v_b Y(0) + v_g g(X))`, it is minimized when
`v_g g(X) = F*(X) = (1 - γ) v_a E[Y(1) | X] - γ v_b E[Y(0) | X]`, and a scalar adjustment attains
the minimum. Everything is formalized in Lean without a multivariate central limit theorem: the
proof linearizes `h` around the centre using tightness of each coordinate, and reduces to two
independent scalar sample means.

Two findings. First, Theorem 3's closing sentence understates the cost of a suboptimal scalar
adjustment: the increase is `(1/λ₁ + 1/λ₀) Var(v_g g(X) - F*(X))`, not `Var(v_g (g(X) - g*(X)))`;
with equal arms the printed penalty is too small by a factor of 2. The proof's own last display
has the factor, so the statement disagrees with its proof (corrected, minor). Second, the
"constraint" (16) of Section 4.1 does follow from the optimality display, but it is not necessary
for optimality: the minimizers are exactly the adjustments with `v_g g(X) = F*(X) + c` for a
constant `c`, and taking expectations loses `c`. So an `h` for which no `g` satisfies (16) is not
thereby excluded from the minimum: the paper's own failure case (Section 5.4, log ratios) attains
it with `g = F* + 1` (false, counterexample, moderate). Lemma 2's proof combines two marginal limits
with the continuous mapping theorem, which needs their joint convergence; independence supplies it
(minor proof gap). The nonzero-derivative hypotheses of Theorems 1, 3 and 4 are never used
(remarks).

## Paper outline

```yaml
estimand: "\\delta = f(\\mu_1, \\mu_0) with \\mu_w = E Y(w), and its adjusted estimator h(\\bar Y_1, \\bar Y_0, \\bar G_1, \\bar G_0)"
settings:
  superpopulation:
    random: "the experimental units: i.i.d. draws of (X, Y(0), Y(1)); the treatment set T holds i.i.d. draws of (X, Y(1)), the control set C i.i.d. draws of (X, Y(0)), and the two sets are independent"
    fixed: "the adjustment function g, chosen without the experiment data; the arm sizes |T| = ceil(n lambda_1) and |C| = ceil(n lambda_0) along the index n"
    law: "one population law of (X, Y(0), Y(1)); finite second moments of Y(0), Y(1) and g(X) taken as regularity"
    results: ["Lemma 1", "Theorem 3", "Theorem 4", "Section 4.1, constraint (16)"]
  asymptotic-sequences:
    random: "each term A_n of a sequence of random variables (vectors in Theorem 1)"
    fixed: "the centering constant theta_A and the scaling sqrt(n)"
    law: "arbitrary; only the laws of the A_n matter, and the joint law of (A_n, B_n) in Lemma 2"
    results: ["Definition (VarDM)", "Theorem 1", "Lemma 2", "Theorem 2", "Corollary 2.1"]
results:
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    statement: |
      Let $X \in \real^p$ be a random vector and $Y_0,Y_1 \in \real$ be random scalar variables
      jointly distributed with $X$. Define $J(f)$ to be a scalar functional as follows
      \begin{align*}
          J(f) = \frac{1}{w_1} \Var\left(Y_1 - f(X)\right) + \frac{1}{w_0} \Var\left(Y_0 - f(X)\right)
      \end{align*}
      Then $J(f)$ has minimum at
      \begin{align*}
          f^*(x) &= (1-\eta) \E[Y_1 | X = x] + \eta \E[Y_0 | X=x]
      \end{align*}
      where $\eta = w_1/(w_1 + w_0)$. Moreover
      \begin{align*}
          J(f) = J(f^*) + \left(\frac{1}{w_1} + \frac{1}{w_0} \right)
          \Var \left(f(X) - f^*(X) \right)
      \end{align*}
    inherits: []
    depends_on: []
    readings:
      - choice: "the sign of the weights w_1, w_0"
        reading: "w_1 > 0 and w_0 > 0"
        evidence: "they are arm sizes |T|, |C| in equation (3) and lambda_1, lambda_0 > 0 in Theorem 3; with w_1 w_0 < 0 the functional is unbounded below"
      - choice: "which functions f are allowed"
        reading: "measurable f with Var f(X) finite, and Y_0, Y_1 with finite variance"
        evidence: "J(f) is a sum of variances, which the statement treats as finite numbers"
      - choice: "what E[Y_w | X = x] means"
        reading: "any measurable version phi_w with phi_w(X) = E[Y_w | sigma(X)] almost surely"
        evidence: "the proof only uses E[Y_w | X] as a random variable; versions differ on a null set of X-values, which changes no variance"
  - label: "Definition (VarDM)"
    kind: "definition"
    source: "own"
    statement: |
      Let $\seq{A}$ be a sequence of random variables such that
      \begin{align*}
          A_n &\xrightarrow{\mathcal{P}} \theta_A \\
          \sqrt{n}(A_n -\theta_A) &\xrightarrow{\mathcal{D}} X_A
      \end{align*}
      for some constant $\theta_A$ and some random variable $X_A$ for which $\E X_A = 0$ and
      $\Var{X_A}$ exists, then by definition
      \begin{align*}
          \VarDM \seq{A} := \Var{X_A}
      \end{align*}
      Otherwise $\VarDM\seq{A}$ is undefined.
    inherits: []
    depends_on: []
    readings:
      - choice: "whether VarDM is a limit of n Var(A_n) or the variance of the limit law"
        reading: "the variance of the limit law of sqrt(n)(A_n - theta_A); no moments of A_n are assumed"
        evidence: "the definition says so directly, and Theorem 2's proof computes Var of the limit (1/sqrt(lambda)) U"
      - choice: "whether it is well defined"
        reading: "it is: theta_A is the in-probability limit and the law of X_A is the weak limit, both unique, so Var X_A depends only on the sequence"
        evidence: "uniqueness of limits in probability and in distribution"
      - choice: "\"Var X_A exists\" for a vector A (Theorem 1 applies VarDM to vectors)"
        reading: "X_A has finite second moment; VarDM is then its covariance, determined by the variances Var(c^T X_A) of its linear functionals"
        evidence: "Theorem 1's proof writes VarDM{A} = Sigma and VarDM{c^T A} = c^T Sigma c"
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      Let $\seq{A}$ be a sequence of random variables such that $A_n \xrightarrow{\mathcal{P}} \theta_A$
      and $\VarDM \seq{A}$ exists. Let $h$ be a differentiable function such that
      $h'(\theta_A) \neq 0$ and is defined. Then
      \begin{align*}
          \VarDM \seq{h(A)}  &= \VarDM \seq{h'(\theta_A)^T A}
      \end{align*}
    inherits: ["Definition (VarDM)"]
    depends_on: ["Definition (VarDM)"]
    readings:
      - choice: "what the equation asserts"
        reading: "both sides exist and are equal (to h'(theta_A)^T Sigma h'(theta_A))"
        evidence: "the proof computes both and concludes their equality"
      - choice: "dimension of A"
        reading: "A_n takes values in a finite-dimensional real vector space and h is real-valued"
        evidence: "the h'(theta_A)^T notation and Theorem 3's use with the four-block vector"
  - label: "Lemma 2"
    kind: "result"
    source: "own"
    statement: |
      Let $\seq{A}$ and $\seq{B}$ be sequences of random variables such that $A_n$ and $B_n$ are
      independent. If $\VarDM \seq{A}$ and $\VarDM \seq{B}$ both exist then for any scalar
      constants $a$ and $b$
      \begin{align*}
          \VarDM \seq{a A + b B} &= a^2 \VarDM \seq{A} + b^2 \VarDM \seq{B}
      \end{align*}
    inherits: ["Definition (VarDM)"]
    depends_on: ["Definition (VarDM)"]
    readings:
      - choice: "independence"
        reading: "A_n and B_n are independent for each n (nothing across different n)"
        evidence: "the statement; Theorem 3 applies it to the treatment and control means at the same n"
      - choice: "what the equation asserts"
        reading: "VarDM{aA + bB} exists and equals the right side; for vectors, as covariances"
        evidence: "the proof derives existence from the limit a X_A + b X_B"
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      Let $X$ be a random variable obeying the Central Limit Theorem.
      Let $\lambda$ be a positive scalar.
      If $\mean{X}_n$ is the sample mean of $\lceil n \lambda \rceil$ independent realizations of
      $X$ then
      \begin{align*}
          \VarDM \seq{\mean{X}} &= \frac{1}{\lambda}\Var X
      \end{align*}
    inherits: ["Definition (VarDM)"]
    depends_on: ["Definition (VarDM)"]
    readings:
      - choice: "\"obeying the Central Limit Theorem\""
        reading: "X has finite variance (the i.i.d. Lindeberg-Levy CLT applies)"
        evidence: "the proof applies the CLT to i.i.d. realizations with Var X = Sigma"
      - choice: "how the samples for different n are related"
        reading: "the first ceil(n lambda) terms of one i.i.d. sequence"
        evidence: "VarDM depends only on the law of each A_n, so any coupling gives the same answer"
      - choice: "dimension of X"
        reading: "real-valued"
        evidence: "the theorem is applied only to scalars v_a^T Y(1) - v_g^T g(X) in Theorem 3's proof"
  - label: "Corollary 2.1"
    kind: "result"
    source: "own"
    statement: |
      If $\mean{X}_n$ is the sample mean of $n$ independent realizations of $X$ then
      \begin{align*}
          \VarDM \seq{\mean{X}} &= \Var X
      \end{align*}
    inherits: ["Theorem 2"]
    depends_on: ["Theorem 2"]
    readings:
      - choice: "assumptions on X"
        reading: "those of Theorem 2: X has finite variance"
        evidence: "the corollary is Theorem 2 with lambda = 1, as the proof says"
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |
      Let $Y(1), Y(0) \in \real^p$ be random variables with expectation $\mu_1$, $\mu_0$
      respectively. Let $\diff(a,b)$ be a differentiable function with non-zero derivative at
      $(\mu_1, \mu_0)$. We use the notation $\diffprimea$ and $\diffprimeb$ to denote the partial
      derivatives of $\diff$ with respect to its first and second argument.
      $\diffprimea(a,b)$, $\diffprimeb(a,b) \in \real^p$.
      Let $X$ be a random variable and $g(x) \in \real^q$ be a function defined over its domain
      such that $\E g(X) = \mu_g$.
      Let $\diffadj(a, b, c, d)$ be a differentiable function such that for all $a, b, c$
      \begin{align*}
          \diffadj(a, b, c, c) &= \diff(a, b)
      \end{align*}
      and that $\diffadj$ has non-zero partial derivatives at $(\mu_1, \mu_0, \mu_g, \mu_g)$. We
      denote partial derivatives of $\diffadj$ with respect to its four arguments as
      $\diffadjprimea$, $\diffadjprimeb$, $\diffadjprimec$ and $\diffadjprimed$.
      These derivatives are vectors in $\real^p$, $\real^p$, $\real^q$ and $\real^q$ respectively.

      Let $T$ and $C$ be sets of iid samples of $(X, Y(1))$ and $(X, Y(0))$.
      Let $\mean{Y}_1$, $\mean{G}_1$ be the sample averages of $Y(1), g(X)$ in $T$
      and $\mean{Y}_0$, $\mean{G}_0$ be the sample averages of $Y(0), g(X)$ in $C$.

      Define
      \begin{align}
          \metricadj &= \diffadj(\mean{Y}_1, \mean{Y}_0, \mean{G}_1, \mean{G}_0)
      \end{align}
      Let the size of $T$, $C$ be $\lceil n \lambda_1\rceil$ and $\lceil n \lambda_0\rceil$
      respectively, where $\lambda_1,\lambda_0 > 0$.
      $\seq{\mean{Y}_1}$, $\seq{\mean{Y}_0}$, $\seq{\mean{G}_1}$, $\seq{\mean{G}_0}$,
      $\seq{\metricadj}$ are sequences induced by $n$.

      Then $\VarDM\seq{\metricadj}$ exists and is minimized over choice of $g = g^*$
      \begin{align*}
      v_g ^T g^*(x)  &= (1 - \gamma) v_a ^T \E[Y(1)|X=x]
                      - \gamma v_b ^T \E[Y(0)|X=x]
      \end{align*}
      where $\gamma = \lambda_1/(\lambda_1 + \lambda_0)$ and
      \begin{align}
      v_a &= \diffprimea(\mu_1, \mu_0) \\
      v_b &= \diffprimeb(\mu_1, \mu_0) \\
      v_g &= \diffadjprimed(\mu_1, \mu_0, \mu_g, \mu_g)
      \end{align}
      Furthermore, the minimum can be achieved for scalar $g$ (i.e., $q=1$).
      Finally, the use of scalar $g \neq g^*$ results in additional variance
      $\Var(v_g (g(X) - g^*(X))$.
    inherits: ["Definition (VarDM)"]
    depends_on: ["Lemma 1", "Theorem 1", "Lemma 2", "Theorem 2"]
    readings:
      - choice: "\"is minimized over choice of g = g*\" when v_g depends on g through mu_g"
        reading: "every admissible g has VarDM{M_adj(g)} at least VarDM{M_adj(g*)} for any g* that satisfies the display with its own v_g; existence of such a g* is not asserted"
        evidence: "Section 4.1 says that for some h no g satisfies the display"
      - choice: "the sampling model"
        reading: "T holds the first ceil(n lambda_1) of an i.i.d. sequence with the law of (X, Y(1)), C the first ceil(n lambda_0) of an i.i.d. sequence with the law of (X, Y(0)), all draws mutually independent"
        evidence: "Section 1: units are sampled from a population and independently assigned"
      - choice: "\"additional variance Var(v_g(g(X) - g*(X)))\" when g and g* have different v_g"
        reading: "the increase VarDM{M_adj(g)} - VarDM{M_adj(g*)}, compared with Var(F - F*) where F = v_g(g)^T g(X) and F* = v_g(g*)^T g*(X)"
        evidence: "equation (g_suboptim) and Section 6.2 compare the scalar adjustments v_g g"
      - choice: "\"the minimum can be achieved for scalar g\""
        reading: "the scalar g = F* with the additive h(a, b, c, d) = f(a, b) - c + d attains the lower bound that Lemma 1 gives for every (g, h)"
        evidence: "the proof's remark that VarDM depends on g only through v_g^T g, and Section 4.1's additive h, for which a solution always exists"
      - choice: "moments"
        reading: "Y(0), Y(1) and g(X) have finite second moments"
        evidence: "needed for the CLT that Theorem 2 invokes; the paper leaves it implicit"
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      Let the quantities and conditions be as defined in Theorem \eqref{theorem:General}.
      Let $t$ be any differentiable scalar function such that
      $t'(\delta) \neq 0$ for $\delta = f(\mu_1, \mu_0) = \diffadj(\mu_1, \mu_0, \mu_g, \mu_g)$.
      Let
      \begin{align*}
          \tmetricadj &= t(\metricadj)
      \end{align*}
      If $g$ minimizes $\VarDM\seq{\metricadj}$ then it also minimizes $\VarDM\seq{\tmetricadj}$.
    inherits: ["Theorem 3"]
    depends_on: ["Theorem 1", "Lemma 2", "Theorem 3"]
    readings:
      - choice: "the class over which g minimizes"
        reading: "the admissible adjustments of Theorem 3 (measurable g with g(X) square integrable), with h fixed"
        evidence: "the theorem refers to Theorem 3's quantities"
  - label: "Section 4.1, constraint (16)"
    kind: "result"
    source: "own"
    statement: |
      However, there is one constraint that can eliminate certain choices of $\diffadj$ and $g$.
      Taking expectations on both sides of Equation \eqref{eq:g_optim} leads to
      \begin{align}
          v_g ^T \mu_g &= (1-\gamma) v_a ^T \E Y(1) - \gamma v_b ^T \E Y(0)
      \end{align}
      where $v_g$ depends on $\mu_g$ and $\diffadj$ while $v_a$ and $v_b$ do not. For certain
      choices of $\diffadj$, there may be no choice of $g$ that can satisfy Equation
      \eqref{eq:constraint_optim_g}.
    inherits: ["Theorem 3"]
    depends_on: ["Theorem 3", "Lemma 1"]
    readings:
      - choice: "what \"eliminate\" claims"
        reading: "an h for which no g satisfies (16) cannot reach the minimum of Theorem 3; Section 5.4 calls such an h a failure case"
        evidence: "Section 5.4 introduces its example as \"a failure case, one in which Equation (16) is not satisfied\""
symbols:
  - name: "eta, gamma"
    meaning: "eta = w_1/(w_1 + w_0) in Lemma 1; gamma = lambda_1/(lambda_1 + lambda_0) in Theorem 3 (= |T|/(|T| + |C|) in Section 1). The weight (1 - gamma) goes on the treatment arm."
  - name: "v_g^T g*(x)"
    meaning: "the scalar adjustment F = v_g^T g(X); everything in Theorem 3 depends on g only through it"
  - name: "VarDM"
    meaning: "the variance of the sqrt(n) limit law, not a limit of n Var(A_n)"
```

## Findings

### F1. Theorem 3: the penalty of a suboptimal scalar adjustment is missing a factor (corrected, minor)

Printed: "the use of scalar `g ≠ g*` results in additional variance `Var(v_g (g(X) - g*(X)))`".
Lemma 1 with `w₁ = λ₁`, `w₀ = λ₀` gives the increase as
`(1/λ₁ + 1/λ₀) Var(v_g g(X) - F*(X))`. The proof of Theorem 3 has this right: its last display
(equation `eq:g_suboptim`, `main.tex` line 631) is `VarDM{M_adj} = VarDM{M*_adj} + (1/λ₁ + 1/λ₀)
Var(v_g (ĝ(X) - g(X)))`, with the factor (and with `ĝ`, `g` where the statement has `g`, `g*`).
Only the theorem's closing sentence drops the factor, so the statement disagrees with its own
proof; Section 6.2 also uses the version with the factor. Verified in Lean: `asymptoticVariance_adjustedEstimator_eq_add` proves the corrected
identity in general, and `penalty_counterexample` (X standard normal, `Y = (1 + X, 1)` in both
arms, `f(a, b) = a₀ - b₀`, additive `h`, `λ₁ = λ₀ = 1`) shows the increase for `g = 0` is 2
while the printed penalty is 1. The Python mirror checks the same numbers exactly. Severity minor:
a local slip in a secondary sentence; the repair is the proof's own display.

### F2. Constraint (16) of Section 4.1 is not necessary (falseCounterexample, moderate)

The paper's literal sentences are true: taking expectations of the optimality display does give
(16), and in Section 5.4 no `g` satisfies it. What is false is the claim the paper draws from it,
that (16) "can eliminate certain choices" of `h`, so that an `h` with no `g` satisfying (16) is a
"failure case" that cannot reach the minimum of Theorem 3 (the outline records this reading). The
verdict rests on that reading. The paper itself concedes the freedom that defeats it: in the
ratio-of-variances subsection it writes "Since our `h` is invariant to an additive constant in
`g(x)` we can simplify".

Printed: taking expectations of the optimality condition gives
`v_g μ_g = (1 - γ) v_a E Y(1) - γ v_b E Y(0)`, a constraint that "can eliminate certain choices
of `h` and `g`"; Section 5.4 calls the log-ratio adjustment a failure case because no `g`
satisfies it. But the minimizers of the variance are exactly the `g` with
`v_g g(X) = F*(X) + c` almost surely for some constant `c` (Lemma 1's decomposition: the penalty
is a variance, blind to constants; Lean `asymptoticVariance_adjustedEstimator_eq_min_iff`), so
(16) holds only for `c = 0` and is not necessary. In the failure case `v_g = 1/μ_g`; for any
`μ_g > 0` the choice `g = μ_g (F* + 1 - E F*)` has mean `μ_g` and `v_g g = F* + 1 - E F*`, so it
attains the optimum, while the left side of (16) is 1 and the right side is 0. Verified in Lean:
`constraint_16_counterexample` takes the paper's `f` and `h` at a Gaussian population with
`Y = 1 + X`, `Z = 1` in both arms, where `F* = X` and `g = X + 1`, and proves that `g` minimizes
`VarDM` over every admissible `(h', g')` for the same `f`, that `v_g μ_g = 1`, and that the right
side of (16) is 0. The Lean `h` uses `Real.log`, which Mathlib extends to all reals
(`log x = log |x|`, `log 0 = 0`), and the Gaussian data make the sample means negative with
positive probability. That is harmless: Theorem 3 needs `h` only to be measurable and
differentiable at the centre `(μ₁, μ₀, μ_g, μ_g)`, here `(1, 1, 1, 1)`, where `log` is smooth,
and the paper's `VarDM` depends only on the limit law, which sees `h` near the centre. The general
argument above is checked by hand. The equation `v_g g(X) = F*(X) + c` is solvable for `g` only
because `v_g ≠ 0`; with `v_g = 0` the adjustment would not enter `VarDM` at all. Severity moderate: a secondary
claim is false and leads Section 5.4 to reject an adjustment that is optimal; Theorem 3 survives.

### F3. Lemma 2: the proof needs joint convergence (asStated, minor)

The proof writes `A_n →D X_A`, `B_n →D X_B` and concludes `a A_n + b B_n →D a X_A + b X_B` "by
the continuous mapping theorem". Two slips: the limits are of `√n (A_n - θ_A)` and
`√n (B_n - θ_B)`, and the continuous mapping theorem needs the pair to converge jointly, which
marginal convergence does not give. Independence of `A_n` and `B_n` supplies it: the
characteristic function of the pair factorizes, so the sum converges by Lévy's theorem. The Lean
proof (`HasAsymptoticLaw.add_of_indepFun`) takes this route. The statement is true as printed.

### F4. Unneeded nonzero-derivative hypotheses (remarks)

Theorem 1 assumes `h'(θ_A) ≠ 0`, Theorem 3 assumes nonzero derivatives of `f` and of `h`, and
Theorem 4 assumes `t'(δ) ≠ 0`. None is used: with a zero derivative the limit law is the point
mass at 0, whose variance is 0, and both sides of each identity are 0. The Lean statements drop
these hypotheses. The paper may want them to exclude degenerate limits, but its definition of
`VarDM` covers them. Theorem 4's proof also cites Lemma 2 with `b = 0` where Theorem 1 alone
suffices (nit, folded into this remark).

### F5. Readings, not errors

Theorem 3's "minimized over choice of `g = g*`" is read as: every admissible adjustment has
`VarDM` at least that of any `g*` satisfying the display with its own `v_g`. The paper does not
claim such a `g*` exists for every `h` (Section 4.1 says it may not). The scalar achievability
claim is read through the additive `h(a, b, c, d) = f(a, b) - c + d` with `g = F*`, for which
`v_g = 1`; Lean proves it as `hasAsymptoticVariance_additive_optimal`.

## Assumption ledger

Every hypothesis the paper does not state, with where it enters the Lean.

- **Finite second moments** (all results): `MemLp Y₁ 2`, `MemLp Y₀ 2`, `MemLp (g ∘ X) 2`
  (`IsAdjustment.memLp_g`), and finite variance in Theorem 2. The paper's "obeys the Central Limit
  Theorem" and "`Var X_A` exists" presuppose them. Regularity.
- **Measurability**: `h` and `g` are measurable (`IsAdjustment.measurable_h`, `measurable_g`), the
  covariate map `X` is measurable where conditional expectations given `X` appear, and `h` in
  Theorem 1 is measurable. The paper's expressions (probabilities of events in `h(A_n)`)
  presuppose them. Regularity.
- **`HasAsymptoticLaw` bundles** almost-everywhere measurability of each `A_n`, convergence in
  probability to `θ`, convergence in distribution of `√n (A_n - θ)`, and a limit law with finite
  second moment and mean 0. These are the paper's definition of `VarDM`, plus the measurability
  that convergence in distribution presupposes.
- **Differentiability**: `h` is (Fréchet) differentiable at the single point
  `(μ₁, μ₀, μ_g, μ_g)`, and `f` at `(μ₁, μ₀)`; the paper says "differentiable". Weaker than
  printed.
- **Sampling model** (`IsTwoArmSample`): the treatment draws `T k` and control draws `C k`
  (`k : ℕ`) are mutually independent, `T k` has the law of `(X, Y(1))` and `C k` that of
  `(X, Y(0))` under one population law, and the arms at index `n` are the first `⌈n λ₁⌉` and
  `⌈n λ₀⌉` draws. The paper says "sets of iid samples"; `VarDM` depends only on the law of each
  `M_n`, so the coupling across `n` is immaterial. Reading recorded in the outline.
- **Versions of conditional expectations**: `E[v_a Y(1) | X = x]` is any measurable `φ₁` with
  `φ₁(X) = E[v_a Y(1) | σ(X)]` almost surely (and likewise `φ₀`). Reading recorded in the outline.
- **Weights positive**: `w₁, w₀ > 0` in Lemma 1 and `λ₁, λ₀ > 0` (the latter stated in Theorem 3).
- **Dimensions**: responses in `Fin p → ℝ`, covariate features in `Fin q → ℝ`, the covariate in any
  measurable space. The paper's `X ∈ ℝ^p` in Lemma 1 is not needed.

## What is formalized

All labels in scope are formalized. General results are in subject folders, since other
papers on regression adjustment and delta-method variances can use them.

- `ExperimentLib/Statistics/Asymptotics/AsymptoticVariance.lean`: `HasAsymptoticLaw`,
  `HasAsymptoticVariance` and `asymptoticVariance` (the definition of `VarDM`), uniqueness, and
  the delta method for variances (Theorem 1).
- `ExperimentLib/Statistics/Asymptotics/IndependentSum.lean`: Lemma 2, for vectors.
- `ExperimentLib/Statistics/Asymptotics/SampleMean.lean`: Theorem 2 and Corollary 2.1.
- `ExperimentLib/Statistics/Asymptotics/BoundedInProbability.lean`: tightness, its closure under
  products, and the delta-method remainder `√n (h(A_n) - h(θ) - L(A_n - θ)) → 0` in probability.
- `ExperimentLib/Statistics/Regression/OptimalCommonAdjustment.lean`: Lemma 1, with the sharper
  characterization of the minimizers (`F* + c`).
- `ExperimentLib/Statistics/Regression/AdjustedEstimator.lean`: Theorem 3 in general
  (`p`-dimensional responses, `q`-dimensional `g`), the corrected penalty, the characterization of
  minimizers, scalar achievability, and Theorem 4.
- `ExperimentLib/Papers/NajmiKeselman/Examples.lean`: witnesses on Gaussian instances (i.i.d.
  draws built with `Measure.infinitePi`), the penalty counterexample (F1), and the
  constraint (16) counterexample on the paper's failure case (F2).
- `ExperimentLib/Papers/NajmiKeselman/Paper.lean`: metadata and tagged aliases.

## What is not formalized, and why

Nothing in the numbered results. Not in scope: the applications of Sections 5 to 7 (additive,
multiplicative and ratio metrics, and the fitting algorithms), which instantiate Theorem 3; the
failure case of Section 5.4 is formalized through constraint (16). Finite-sample claims about
estimating `g` from data are heuristic in the paper and are not formalized.

## Upstream search

Searches: `scripts/find-upstream.py`, logs
`~/data/experiment-lib/logs/upstream-search/2026-12-17-najmi-keselman.txt`,
`2026-12-17-najmi-keselman-2.txt` and `2026-12-17-najmi-keselman-3.txt` (same folder).

- **Asymptotic variance as the variance of the limit law (`VarDM`)**: absent. Terms
  `asymptotic variance`, `VarDM`, `delta method`, `limit law` (logs 1 and 2); PaperLib's
  `Statistics/Asymptotics/DeltaMethod.lean` proves convergence in distribution, not a variance
  functional. New definition in `Statistics/Asymptotics/AsymptoticVariance.lean`.
- **Delta method (Theorem 1)**: partial. PaperLib `DeltaMethod.lean` has the univariate and
  multivariate delta method for convergence in distribution, stated for a Gaussian limit and
  with a private remainder lemma `tendsto_measure_smul_sub_fderiv_ge`; the general limit law and
  the variance identity are new. The remainder argument is adapted from PaperLib (Apache-2.0,
  attributed in `BoundedInProbability.lean`), and `tendstoInDistribution_norm_tight` is used.
- **Independent sums converge jointly (Lemma 2)**: partial. The nearest declaration is PaperLib
  `tendstoInDistribution_prod` (`Statistics/Resampling/BootstrapPercentile.lean`, found by the
  reviewer): joint convergence of `(X₁ n, X₂ n)` on the product spaces `Ω₁ n × Ω₂ n` under
  product measures, for finite-dimensional inner-product spaces. Lemma 2 has `A_n` and `B_n` on
  one space, independent; using it would need a transfer from the joint law to the product law
  and a detour through `EuclideanSpace`, and the module is not built in this repo's cache. The
  Lean proof instead multiplies characteristic functions (`IndepFun.charFun_map_fun_add_eq_mul`)
  and applies Lévy's continuity theorem. Terms `independent`, `joint convergence`,
  `characteristic function`, `TendstoInDistribution.prod` (log 2).
- **Sample-mean CLT with `⌈nλ⌉` draws (Theorem 2)**: partial. Mathlib's
  `tendstoInDistribution_inv_sqrt_mul_sum_sub` is the i.i.d. CLT for `n` draws; the random-index
  version is PaperLib `Probability/CentralLimitTheorem/AnscombeRenyi.lean` (Anscombe–Rényi), more
  general than needed. The deterministic subsequence `⌈nλ⌉` with the `√(n/⌈nλ⌉)` rescaling is
  proved directly with Slutsky (`tendstoInDistribution_of_tendstoInMeasure_sub`,
  `TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const`).
- **Multivariate CLT**: present. PaperLib
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian`
  (`Probability/CentralLimitTheorem/MultivariateDelta.lean`) is the i.i.d. CLT in
  `EuclideanSpace ℝ ι` (found under `multivariate (CLT|central limit)`, log 3; Mathlib has none).
  Not used: the module imports PaperLib's Lindeberg–Feller development and TauCeti and is not in
  the build cache, its limit is stated through TauCeti's covariance matrix in `EuclideanSpace`
  rather than `Fin p → ℝ`, and Theorem 3's four blocks come from two independent arms of
  different sizes `⌈nλ₁⌉`, `⌈nλ₀⌉`, so it would still need the `⌈nλ⌉` rescaling and a joint
  limit across arms. The proof needs only tightness of each coordinate
  (`BoundedInProbability.pi`) and two scalar CLTs, which Mathlib provides.
- **Bounded in probability / tightness**: partial. Causalean and PaperLib define `O_p`-style
  notions for their settings (`bounded in probability`, `tight(ness)?`, log 3); none with
  closure under finite products for sequences of `ℝ`-valued maps in the form needed. New file
  `Statistics/Asymptotics/BoundedInProbability.lean`.
- **Optimal common adjustment (Lemma 1)**: partial. This repo's
  `Statistics/Regression/ControlVariate*.lean` and `Results/Bipartite/CupedVar.lean`, and PaperLib
  `Probability/MonteCarlo/ControlVariate.lean`, treat a single arm and a linear control variate;
  PaperLib `Statistics/Causal/RegressionAdjustment*.lean` treats Lin's linear regression
  adjustment. None treats the two-arm weighted cost over all square-integrable functions.
  PaperLib `ConditionalCovariance.lean`'s `integral_mul_sub_condExp_eq_zero` (orthogonality of a
  conditional-expectation residual) is used.
- **General adjusted estimator (Theorems 3 and 4)**: absent. Terms `covariate adjustment`,
  `regression adjustment`, `Lin estimator`, `CUPED`, `Najmi|Keselman` (logs 1 and 3); the matches
  are linear adjustments (Ting and Hung, Lu et al., Deng et al. in this repo) with a known `g`.
  New file `Statistics/Regression/AdjustedEstimator.lean`.

## Statement grades

By the independent back-translation grader (step 9), who read the Lean before the paper.

```yaml
- alias: "lemma_1"
  label: "Lemma 1"
  grade: "regularity"
  back_translation: |
    Let X be a measurable map from a probability space into any measurable space, Y1 and Y0
    square integrable, w1, w0 > 0, eta = w1/(w1 + w0), and phi1, phi0 measurable functions with
    phi_w(X) = E[Y_w | sigma(X)] almost surely (versions of x -> E[Y_w | X = x]). Put
    fstar = (1 - eta) phi1 + eta phi0 and J(f) = Var(Y1 - f(X))/w1 + Var(Y0 - f(X))/w0. Then for
    every measurable f with f(X) square integrable,
    J(f) = J(fstar) + (1/w1 + 1/w0) Var(f(X) - fstar(X)), and J(fstar) <= J(f).
    Added: w's positive, square integrability, measurability of X and f. X need not be in R^p.
- alias: "lemma_1_sigma"
  label: "Lemma 1"
  grade: "regularity"
  back_translation: |
    For any sub-sigma-algebra m of the ambient one, F square integrable and m-measurable
    (a.e.), Fstar = (1 - eta) E[Y1 | m] + eta E[Y0 | m]: J(F) = J(Fstar) +
    (1/w1 + 1/w0) Var(F - Fstar), and J(Fstar) <= J(F). The case m = sigma(X) is Lemma 1.
- alias: "lemma_1_iff"
  label: "Lemma 1"
  grade: "matched"
  back_translation: |
    Under the sigma-algebra hypotheses, J(F) = J(Fstar) if and only if F = Fstar + c almost
    surely for some real constant c. Sharper than the paper, which claims only the minimum at
    fstar.
- alias: "def_varDM"
  label: "Definition (VarDM)"
  grade: "regularity"
  back_translation: |
    A real sequence A_n has VarDM equal to v when there are a real theta and a probability law
    nu on R such that each A_n is a.e. measurable, A_n -> theta in probability,
    sqrt(n)(A_n - theta) converges in distribution to nu, nu has finite second moment and mean
    zero, and v = Var(nu) (Var of the identity under nu). The paper's X_A is a random variable
    with E X_A = 0 and Var X_A finite, only its law matters, and mean 0 plus finite variance
    is the same as mean 0 plus finite second moment. Added: a.e. measurability of A_n (which
    the two convergence notions presuppose). Scalar only: the vector-valued VarDM (covariance
    Sigma, used as a hypothesis in Theorem 1) is HasAsymptoticLaw, which is not tagged here but
    is what thm_1 takes. The default value 0 of `asymptoticVariance` when no such v exists
    is Lean bookkeeping; every statement that uses it also proves existence.
- alias: "def_varDM_unique"
  label: "Definition (VarDM)"
  grade: "matched"
  back_translation: |
    If a real sequence has asymptotic variance v and also v', then v = v' (the centre theta
    is the in-probability limit, the law is the limit in distribution of sqrt(n)(A_n - theta),
    both unique). The paper uses this implicitly: VarDM is "defined" as a function of the
    sequence.
- alias: "thm_1"
  label: "Theorem 1"
  grade: "regularity"
  back_translation: |
    Let A_n be random vectors in a Banach space with asymptotic law nu around theta (A_n -> theta
    in probability, sqrt(n)(A_n - theta) -> nu, nu centred with finite second moment). Let
    h be a real function that is Borel measurable and Frechet differentiable at theta with
    derivative L. Then h(A_n) and L(A_n) each have asymptotic variance Var(L; nu), the
    quadratic form L Sigma L^T. No condition L != 0, and h need be differentiable only at
    theta. Added: measurability of h (implied by the paper's "differentiable function").
    Dropping h'(theta) != 0 only strengthens the theorem (zero derivative gives the point mass
    at 0, variance 0 on both sides).
- alias: "lemma_2"
  label: "Lemma 2"
  grade: "matched"
  back_translation: |
    If A_n and B_n are real sequences with asymptotic variances vA and vB, and A_n is
    independent of B_n for every n, then for all reals a, b the sequence a A_n + b B_n has
    asymptotic variance a^2 vA + b^2 vB (in particular it has one). Same hypotheses as the
    paper; the proof routes through characteristic functions because joint convergence needs
    independence, which the paper's one-line continuous-mapping step skips.
- alias: "lemma_2_law"
  label: "Lemma 2"
  grade: "matched"
  back_translation: |
    For A_n, B_n with values in a finite-dimensional inner-product space, A_n independent of
    B_n for each n, with asymptotic laws nuA at thetaA and nuB at thetaB: a A_n + b B_n has
    asymptotic law the image of nuA x nuB under (x, y) -> a x + b y, centred at
    a thetaA + b thetaB. The vector and law form of Lemma 2, which proves more than the scalar
    statement.
- alias: "thm_2"
  label: "Theorem 2"
  grade: "regularity"
  back_translation: |
    Let X_0, X_1, ... be independent, identically distributed real random variables with
    finite variance, and r > 0. The mean of the first ceil(n r) of them has asymptotic variance
    Var(X_0)/r. "Obeying the CLT" is read as finite variance; the paper's "ceil(n lambda)
    independent realizations" is read as a prefix of one i.i.d. sequence (only the law of each
    A_n matters). Lean's n = 0 mean (empty sum) is 0, irrelevant to limits.
- alias: "thm_2_law"
  label: "Theorem 2"
  grade: "regularity"
  back_translation: |
    Under the same hypotheses, that mean has asymptotic law N(0, Var X_0 / r) centred at
    E X_0. This is the content of the paper's proof, stated as a law.
- alias: "cor_2_1"
  label: "Corollary 2.1"
  grade: "regularity"
  back_translation: |
    For i.i.d. real X_k with finite variance, the mean of the first n has asymptotic variance
    Var(X_0).
- alias: "thm_3"
  label: "Theorem 3"
  grade: "regularity"
  back_translation: |
    Two-arm model: independent draws T_k ~ (X, Y(1)) and C_k ~ (X, Y(0)) from one population law
    (Y in R^p, X in any measurable space), arm sizes ceil(n r1) and ceil(n r0), r1, r0 > 0.
    Y(1), Y(0) square integrable. g : X-space -> R^q measurable with g(X) square integrable.
    h : R^p x R^p x R^q x R^q -> R measurable, Frechet differentiable at
    (mu1, mu0, mu_g, mu_g) with derivative L, and h(a, b, c, c) = f(a, b) for all a, b, c.
    f differentiable at (mu1, mu0) with derivative Lf; v_a = Lf restricted to the first block,
    v_b to the second, v_g = the fourth partial of L. Then h(Ybar1, Ybar0, Gbar1, Gbar0) has
    asymptotic variance Var(v_a Y(1) - v_g g(X))/r1 + Var(v_b Y(0) + v_g g(X))/r0. Weaker
    than printed on differentiability (only at the centre) and drops the nonzero-derivative
    hypotheses (strengthening); adds measurability and second moments.
- alias: "thm_3_law"
  label: "Theorem 3"
  grade: "regularity"
  back_translation: |
    Under the same hypotheses, h(Ybar1, ...) has an asymptotic law centred at f(mu1, mu0)
    whose variance is the same expression.
- alias: "thm_3_cancel"
  label: "Theorem 3"
  grade: "side result"
  back_translation: |
    If h(a, b, c, c) = f(a, b) for all a, b, c and h has derivative L at a point (a0, b0, c0, c0),
    then the third partial of L equals minus the fourth. The proof step (antisym).
- alias: "thm_3_lower"
  label: "Theorem 3"
  grade: "regularity"
  back_translation: |
    Under the hypotheses of thm_3, with X measurable and phi1, phi0 measurable with
    phi1(X) = E[v_a Y(1) | sigma(X)], phi0(X) = E[v_b Y(0) | sigma(X)], and
    Fstar = (1 - gamma) phi1 - gamma phi0, gamma = r1/(r1 + r0): the asymptotic variance of the
    adjusted estimator is at least Var(v_a Y(1) - Fstar(X))/r1 + Var(v_b Y(0) + Fstar(X))/r0.
    This bound holds for every admissible (h, g) at once, so it is the minimum when attained.
- alias: "thm_3_min"
  label: "Theorem 3"
  grade: "regularity"
  back_translation: |
    If (h', g', L') is admissible for f (possibly with a different q' and a different h) and
    v_g' g'(X) = Fstar(X) almost surely, then its asymptotic variance is at most that of every
    admissible (h, g, L) for f. This is "minimized over g = g*" read as sufficiency, with
    existence of such an admissible (h', g') a hypothesis (the paper does not claim it for
    every h; thm_3_scalar supplies one). Quantifies over h too, so it contains the paper's
    fixed-h case.
- alias: "thm_3_iff"
  label: "Theorem 3"
  grade: "regularity"
  back_translation: |
    An admissible (h, g) attains the lower bound of thm_3_lower if and only if
    v_g g(X) = Fstar(X) + c almost surely for some real constant c. Sharper than the paper
    (the paper's display is the case c = 0 and is only sufficient). Adds measurability of X.
- alias: "thm_3_scalar"
  label: "Theorem 3"
  grade: "regularity"
  back_translation: |
    With q = 1, the scalar covariate map g = Fstar (measurable) and the additive
    h(a, b, c, d) = f(a, b) - c + d, the adjusted estimator has asymptotic variance equal to
    the lower bound. Together with thm_3_lower this says the global minimum is attained by a
    scalar g. Read as an existence statement over (h, g): the same h need not work for a given
    vector-valued h. Adds measurability of f and phi.
- alias: "thm_3_penalty"
  label: "Theorem 3"
  grade: "repair"
  back_translation: |
    For every admissible (h, g) under the hypotheses of thm_3_lower, the asymptotic variance
    equals the lower bound plus (1/r1 + 1/r0) Var(v_g g(X) - Fstar(X)). Graded against finding
    F1, not the printed sentence (penalty Var(v_g(g - g*)) without the factor).
- alias: "thm_3_penalty_counterexample"
  label: "Theorem 3"
  grade: "counterexample"
  back_translation: |
    Population X ~ N(0, 1) with Y(1) = Y(0) = (1 + X, 1); f(a, b) = a_0 - b_0; additive
    h(a, b, c, d) = f(a, b) - c + d (so v_g = 1 on a scalar g); r1 = r0 = 1. The optimal scalar
    is g* = Fstar = 1 + X. The asymptotic variance with g = 0 minus that with g = g* is 2,
    while Var(g - g*) = Var(-(1 + X)) = 1, the printed penalty. Type-checks against the
    printed statement because v_g = 1 for this h.
- alias: "thm_4"
  label: "Theorem 4"
  grade: "regularity"
  back_translation: |
    Under the hypotheses of thm_3 (no X-measurability needed), for t : R -> R measurable
    and differentiable at delta = f(mu1, mu0) with derivative t', t(M_n) has asymptotic
    variance t'^2 times that of M_n, where M_n is the adjusted estimator. delta and t' do not
    depend on (h, g). Drops t'(delta) != 0 (strengthening); adds measurability of t, implied
    by "differentiable".
- alias: "thm_4_min"
  label: "Theorem 4"
  grade: "regularity"
  back_translation: |
    If two admissible adjustments (h, g) and (h', g') for f satisfy
    VarDM(M(h, g)) <= VarDM(M(h', g')), then the same holds for t(M) with t as in thm_4.
    So a minimizer of VarDM{M} minimizes VarDM{t(M)}; (h', g') ranges over all admissible
    adjustments, containing the paper's fixed-h comparison.
- alias: "sec_4_1_constraint"
  label: "Section 4.1, constraint (16)"
  grade: "counterexample"
  back_translation: |
    Population X ~ N(0, 1), responses (Y, Z) = (1 + X, 1) in both arms (so mu1 = mu0 = (1, 1),
    all in the domain of log); f = (log a_0 - log a_1) - (log b_0 - log b_1); h the paper's
    log-ratio adjustment (log a_0 - log a_1 - log c_0) - (log b_0 - log b_1 - log d_0), which
    cancels; g(x) = x + 1 (mean mu_g = 1, so v_g = 1/mu_g = 1); r1 = r0 = 1. Then for every
    q' and every admissible (h', g', L') for this f, VarDM(h, g) <= VarDM(h', g'), so g attains
    the global minimum; and v_g mu_g = 1 while (1 - gamma) v_a mu1 - gamma v_b mu0 = 0, so (16)
    fails. Hence (16) is not necessary for optimality. All hypotheses are the paper's
    Section 5.4 failure case (f, h, derivative at the means, positive means). A first conjunct,
    added after grading, states that VarDM(h, g) exists and equals
    Var(v_a Y(1) - v_g g(X)) + Var(v_b Y(0) + v_g g(X)).
```

## Proof sketches

By the independent re-derivation reviewer (step 9).

```yaml
- label: "Lemma 1"
  sketch: |
    Put S = (1 - eta) E[Y1 | m] + eta E[Y0 | m] and D = S - F, with F measurable for m (m = sigma(X)).
    Expanding Var(Y_w - F) = Var(Y_w - S) + 2 Cov(Y_w - S, D) + Var(D), the weighted sum of the two
    cross terms is w1^-1 Cov(Y1 - S, D) + w0^-1 Cov(Y0 - S, D), which equals
    Cov(w1^-1 (Y1 - E[Y1|m]) + w0^-1 (Y0 - E[Y0|m]), D) because the weights of S were chosen so that
    (w1^-1 + w0^-1) S = w1^-1 E[Y1|m] + w0^-1 E[Y0|m]; this is zero since conditional-expectation
    residuals are uncorrelated with square-integrable m-measurable D (`covariance_sub_condExp_eq_zero`,
    from PaperLib's `integral_mul_sub_condExp_eq_zero`). What remains is
    J(F) = J(S) + (1/w1 + 1/w0) Var(F - S), so S minimizes J, and J(F) = J(S) iff Var(F - S) = 0 iff
    F = S + c almost surely (`ae_eq_integral_of_variance_eq_zero`). The covariate form takes
    m = comap X and versions phi_w of E[Y_w | X = x]. This is a direct orthogonal decomposition, not the
    paper's binary-variable U argument with the law of total variance; the two give the same identity.
- label: "Definition (VarDM)"
  sketch: |
    `HasAsymptoticLaw P A theta nu` bundles a.e. measurability, A_n -> theta in probability,
    sqrt(n) (A_n - theta) -> nu in distribution, and nu square integrable with mean 0;
    `HasAsymptoticVariance` is Var nu. Consistency is automatic: tightness of sqrt(n) (A_n - theta)
    (`tendstoInDistribution_norm_tight`) and sqrt(n) -> infinity force A_n -> theta in measure
    (`tendstoInMeasure_of_tendstoInDistribution_sqrt`). Uniqueness: the centre is unique because limits
    in probability are a.e. unique (`tendstoInMeasure_ae_unique`), and then the two limit laws coincide
    by uniqueness of the distributional limit (`tendstoInDistribution_unique`), so the variance is
    determined. `asymptoticVariance` returns this variance when it exists and 0 otherwise.
- label: "Theorem 1"
  sketch: |
    Given a law nu for sqrt(n) (A_n - theta) and h measurable with Frechet derivative L at theta,
    PaperLib's delta method (`tendstoInDistribution_smul_fderiv_of_hasFDerivAt`) gives
    sqrt(n) (h(A_n) - h(theta)) -> nu.map L in distribution. The image law is square integrable and
    centred (`memLp_map_clm`, `integral_map_clm`), consistency is automatic as for the Definition, so
    h(A_n) has the asymptotic law nu.map L at h(theta); the linear case (h = L) gives the same law for
    L(A_n). The variance of nu.map L is Var of L under nu (`variance_id_map_clm`), i.e. h'(theta)^T
    Sigma h'(theta) with Sigma the covariance of nu, so VarDM{h(A)} = VarDM{h'(theta)^T A}. L = 0 is
    allowed (point mass at 0), so no nonzero-derivative hypothesis is needed.
- label: "Lemma 2"
  sketch: |
    Write Z_n = sqrt(n) (A_n - thetaA) and W_n = sqrt(n) (B_n - thetaB). Since A_n and B_n are
    independent, so are a Z_n and b W_n, and the characteristic function of a Z_n + b W_n is the
    product of those of a Z_n and b W_n (`IndepFun.charFun_map_fun_add_eq_mul`). Each factor converges
    (continuous mapping on the marginal limits), so the product converges pointwise to the
    characteristic function of the image of nu_A x nu_B under (x, y) -> a x + b y
    (`charFun_linCombLaw`), and Levy's continuity theorem gives convergence in distribution to that
    law. It is square integrable and centred, and its variance is a^2 Var nu_A + b^2 Var nu_B
    (`variance_linCombLaw`, independence in the product measure). The printed proof omits the
    sqrt(n) scaling and combines two marginal limits by the continuous mapping theorem, which needs
    joint convergence; independence supplies it through characteristic functions.
- label: "Theorem 2"
  sketch: |
    Let N(n) = ceil(n r), which tends to infinity. Mathlib's i.i.d. CLT
    (`tendstoInDistribution_inv_sqrt_mul_sum_sub`) along N(n) gives
    N(n)^(-1/2) (sum of N(n) draws - N(n) mu) -> N(0, Var X). Then
    sqrt(n) (mean - mu) = sqrt(n / N(n)) * (that statistic), and the deterministic factor tends to
    r^(-1/2) (`tendsto_div_ceil`), hence in probability, so Slutsky
    (`continuous_comp_prodMk_of_tendstoInMeasure_const`) gives the limit N(0, Var X) scaled by
    r^(-1/2), with variance Var X / r (`ceilMeanLaw`, `variance_ceilMeanLaw`). The paper's route is the
    same; the Lean statement reads "obeys the CLT" as finite variance.
- label: "Corollary 2.1"
  sketch: |
    Theorem 2 with r = 1, since ceil(n) = n, so the mean of n draws has asymptotic variance Var X
    (`hasAsymptoticVariance_sampleMean`).
- label: "Theorem 3"
  sketch: |
    Let Z_n = (Ybar1, Ybar0, Gbar1, Gbar0) and beta its population centre. Each coordinate of
    sqrt(n) (Z_n - beta) is a rescaled i.i.d. mean with an asymptotic law (Theorem 2), so the vector is
    bounded in probability (`BoundedInProbability.pi`), and differentiability of h at beta gives
    sqrt(n) (h(Z_n) - h(beta) - L(Z_n - beta)) -> 0 in probability
    (`tendstoInMeasure_sqrt_smul_sub_fderiv`, adapted from PaperLib's delta-method remainder). The
    cancellation h(a,b,c,c) = f(a,b) gives partial_c h = -partial_d h and partial_a h, partial_b h equal
    to those of f (`partialC_eq_neg_partialD`, `partialA_partialB_eq`), so L(Z_n - beta) is the
    treated-arm mean of v_a Y(1) - v_g g(X) plus the independent control-arm mean of
    v_b Y(0) + v_g g(X), up to centring. Theorem 2 per arm and Lemma 2
    (`HasAsymptoticLaw.add_of_indepFun`) give the law, with variance
    VarDM = Var(v_a Y(1) - F)/lambda1 + Var(v_b Y(0) + F)/lambda0, F = v_g g(X);
    `HasAsymptoticLaw.of_tendstoInMeasure_sub` transfers it to h(Z_n). No multivariate CLT is used
    (PaperLib has one, `tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian`, for n
    draws; the tightness route needs only scalar CLTs). Lemma 1 with weights lambda1, lambda0,
    Y1 -> v_a Y(1), Y0 -> -v_b Y(0) then gives VarDM = VarDM(F*) + (1/lambda1 + 1/lambda0) Var(F - F*)
    (`asymptoticVariance_adjustedEstimator_eq_add`): a lower bound, minimizers exactly F = F* + c, and
    for the additive h(a,b,c,d) = f(a,b) - c + d the scalar g = F* attains it. The printed last sentence
    omits the factor (1/lambda1 + 1/lambda0): with lambda1 = lambda0 = 1, X = +-1, Y = 1 + X in both
    arms, f = a - b, g = 0 against F* = 1 + X, VarDM rises by 2 while Var(v_g (g - g*)) = 1; the
    paper's own (g_suboptim) and Section 6.2 carry the factor.
- label: "Theorem 4"
  sketch: |
    Theorem 3 gives M_n = h(Z_n) an asymptotic law centred at delta = f(mu1, mu0), a value independent of
    the adjustment (h, g). For t measurable with t'(delta) = t', Theorem 1 gives
    VarDM{t(M)} = t'^2 VarDM{M} (`hasAsymptoticVariance_comp_adjustedEstimator`). The factor t'^2 is
    the same for every competitor (h', g'), so multiplying the inequality
    VarDM{M(h, g)} <= VarDM{M(h', g')} by t'^2 >= 0 preserves it
    (`asymptoticVariance_comp_adjustedEstimator_le`). t'(delta) = 0 is allowed, and then both sides
    are 0.
- label: "Section 4.1, constraint (16)"
  sketch: |
    By the decomposition of Theorem 3 the minimizers are exactly the adjustments with v_g g(X) = F*(X) + c
    for a constant c (`asymptoticVariance_adjustedEstimator_eq_min_iff`), so taking expectations gives
    v_g mu_g = E F* + c, and (16) is the special case c = 0; it is not necessary. In the paper's
    log-ratio case (h adjusts by -log Gbar1 + log Gbar0, v_g = 1/mu_g) at X ~ N(0,1),
    Y = 1 + X, Z = 1 in both arms, F* = X, so g = X + 1 has mu_g = 1, v_g g = F* + 1, hence attains the
    minimum over every admissible (h', g') for the same f (`constraint_16_counterexample`), while
    v_g mu_g = 1 and the right side of (16) is (1 - gamma) v_a mu1 - gamma v_b mu0 = 0. The same holds
    for any mu_g > 0 with g = mu_g (F* + 1 - E F*), and, checked outside Lean, on a bounded positive
    population (Monte Carlo, `mc_theorem3_and_16.py`). The paper's arithmetic (no g satisfies (16)) is
    right; the implication that such an h cannot reach the optimum is what fails.
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.NajmiKeselman.Paper`: builds with no `sorry`
  and no warnings (log `~/data/experiment-lib/logs/najmi-keselman/build-paper.log`).
- `scripts/axcheck.sh NajmiKeselman`: 31 of 31 aliases use only `propext`, `Classical.choice`,
  `Quot.sound`; none vacuous; every sequence label has a witness (log `axcheck.log`, same folder).
- `scripts/check-witness-deps.py --only NajmiKeselman`: see the report; each witness applies its
  label's theorem (the Theorem 3 and Theorem 4 witnesses apply the theorems to a two-arm Gaussian
  experiment built with `Measure.infinitePi`).
- Python mirror `tests/test_exact_najmi_keselman.py` (exact `Fraction` arithmetic): Lemma 1's
  decomposition and invariance under constants on 200 random finite populations; Theorem 3's
  formula against the exact `n Var` of the linear estimator; F1's numbers (increase 2, printed
  penalty 1); F2's numbers (`F* = X`, `g = X + 1` attains `J(F*)`, (16) reads `1 = 0`).
- Review: independent step-9 review by Sonnet on 2026-12-17/18, in two fresh-context passes: a
  re-derivation from the LaTeX source (with exact and Monte Carlo checks of Lemma 1, Theorem 3,
  F1 and F2), and a back-translation of every tagged statement. Both confirmed every finding,
  verdict and severity. Their reports are in `~/data/experiment-lib/reviews/najmi-keselman/`
  (`rederivation.md`, `grades.md`); the review's upstream search log is
  `~/data/experiment-lib/logs/upstream-search/2026-12-17-najmi-keselman-review.txt`. Applied
  from the review: F1 now says the proof has the factor and only the statement drops it; F2 says
  which claim is refuted and cites the paper's invariance remark; the multivariate CLT is present
  upstream (PaperLib); the constraint (16) counterexample states that its variance exists.

## Upstream results used

- Mathlib: `tendstoInDistribution_inv_sqrt_mul_sum_sub` (i.i.d. CLT),
  `tendstoInDistribution_of_tendstoInMeasure_sub`,
  `TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const` (Slutsky), Lévy's
  continuity theorem, `IndepFun.charFun_map_fun_add_eq_mul`, `iIndepFun.indepFun_finset₀`,
  `iIndepFun.precomp`, `iIndepFun_infinitePi`, `Measure.infinitePi_map_eval`, `IdentDistrib`
  API, `variance_add`, `covariance_add_left`, `ae_eq_integral_of_variance_eq_zero`,
  `condExp_neg`, `condExp_of_stronglyMeasurable`, `eval_integral`, the Gaussian moment lemmas, and
  `Real.hasDerivAt_log`.
- PaperLib `Statistics/Asymptotics/DeltaMethod.lean`: `tendstoInDistribution_norm_tight`; the
  private remainder lemma `tendsto_measure_smul_sub_fderiv_ge` adapted (Apache-2.0, attributed in
  `BoundedInProbability.lean`).
- PaperLib `Probability/ConditionalCovariance.lean`: `integral_mul_sub_condExp_eq_zero`.
