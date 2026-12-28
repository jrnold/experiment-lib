# Proof check: Berger & Hsu, "Bioequivalence trials, intersection–union tests and equivalence confidence sets" (Statistical Science 1996), with Berger, "Multiparameter hypothesis testing and acceptance sampling" (Technometrics 1982)

Lean: `ExperimentLib/Papers/BergerHsu/` (namespace `ExperimentLib.BergerHsu`; the index
is `ExperimentLib.BergerHsu.Paper`). It has no `sorry`. The 53 result aliases and 2 witness aliases
of `Paper.lean` use only `propext`, `Classical.choice`, and `Quot.sound`. The glob
`ExperimentLib.Papers.BergerHsu.+` is in `lakefile.toml`. Python mirror:
`tests/test_exact_berger_hsu.py`, with exact `Fraction` checks of Theorems 1, 2, 4, and 5, the TOST in
the pivotal model, the intervals (8), (16), (18)–(19), and (21), and the algebra of (24), (26), and
(27); and floating-point checks of Tables 1 and 2, `F(b)`, `α*`, Chow and Shao's `α′`, the size of the
test recommended on p. 298, the region `R₂`, and the Section 6.2 sizes. Linear: JRN-685.

Sources. Berger & Hsu (1996), Statistical Science 11(4), 283–319, DOI 10.1214/ss/1032280304
(Zotero `SAYZL62Q`), downloaded from Project Euclid, where it is free to read under the Institute of
Mathematical Statistics' copyright with no open licence; so the paper is ineligible for
formal-papers. The PDF, a text extraction and a `SOURCE.txt` are in
`~/data/experiment-lib/papers/berger-hsu-1996/`. The article is pages 283–303; the
discussion and rejoinder (303–319) are not checked. Berger (1982), Technometrics 24(4), 295–300,
DOI 10.2307/1267823 (Zotero `F6H226E4`), is paywalled on JSTOR and Taylor & Francis and was not
read. Its Theorems 1 and 2 are checked as Berger & Hsu restate them in Section 3; Berger & Hsu's
Theorem 2 is their generalization of Berger's Theorem 2, so anything Berger (1982) states
differently is unchecked. The results index has one `paper_metadata` per module, so `Paper.lean`
carries Berger & Hsu's metadata and records Berger (1982) in its header.

Read from: PDF text extraction (the nearest allowed value; there is no LaTeX source and no arXiv
version). The review of 2026-12-24 read the page images `page-01.png` to `page-21.png` of the
published PDF (printed pages 283 to 303), not the extracted text, and the outline below is
transcribed from them. Every finding that depends on a printed symbol was checked on the page images:
(27) on p. 300, (22) on pp. 297 and 298, `R₂` on p. 290, and (7) and (16) on pp. 285, 294, and 295.
Whether the original check read the extracted text or the page images is unrecorded.

## Summary

The intersection–union theory is right, and Lean proves it in more generality than printed. Theorem 1
(an IUT of level-`α` tests is level `α`) holds for any index set, any joint law, and non-measurable
rejection regions. Theorem 2 (size exactly `α` when one test's rejection probability tends to `α` along
a sequence on which the others tend to `1`) holds as printed. The TOST has size exactly `α` and rejects
with probability strictly below `α` at every null point. The size results hold for any pivotal
location–scale family, including the multiparameter TOSTs of Section 6.1 and the unequal-tailed test of
interval (21). The interval (16) has coverage `1 − α` away from `0` and `1` at `0`, and the region (24)
has coverage exactly `1 − α` at every `θ ≠ 0`.

What is wrong, most severe first:

1. **Equation (22) and the test recommended on p. 298 (moderate; Lean).** With `S` about the sample
   mean, Chow and Shao's `T_L` is `√((n* − 2)/(n* − 1))` times a `t_{n*−1}` variable, not a `t_{n*−1}`
   variable. The size `α′` of their test is `0.013` to `0.016`, not `0.016` to `0.017`, and the
   recommended replacement, with critical value `t_{α,n*−1}`, has size `0.042` at `n* = 10` instead
   of `0.05`. A reader who used it would get a valid but conservative test. The repair is the critical
   value `t_{α,n*−1} √((n* − 2)/(n* − 1))`.
2. **Section 6.2 (moderate; Lean, conditional on an unread paper).** The IUT of the size-`α` TOST and
   Liu and Chow's variance test "is a size-α test". It is level `α`, but if the variance test is an IUT
   of two one-sided `F` tests on independent variance estimates, its size is strictly below `α` at every
   fixed sample size. We did not read Liu and Chow (1992a).
3. **Equation (27) (minor; Lean).** The formula lacks a minus sign. At `Δ = 1`, `v = 2`, `d_u = −1/2` it
   gives `d_l = −3/4`, and the text requires `d_l ≥ 0`. As printed, the equation for the arc endpoints
   has no root, so the test of Section 4.2 can't be computed from it.
4. **Section 4.2, `R₂` (minor; hand derivation and numerical computation).** `R₂` is called unbiased for
   (6), but its power tends to `0` at `θ = −3Δ` as `σ_D → 0`. The test `R₁ ∩ R₂` is not affected.
5. **Section 4.2, `α*` (minor; Lean).** The paper says `α = 0.05 > α*` for `r ≥ 4`, but
   `α*(4) = 1/2 − 5√2/16 ≈ 0.058`.

The rest are typos and cross-reference slips. Table 2 reproduces in full, and in Table 1 the TOST
entries at `σ_D = 0.04` to `0.30` and the "New" entries at `σ_D = 0.08` to `0.30` reproduce, the latter
with the sign of (27) restored.

## Paper outline

Backfilled on 2026-12-24, after the Lean was written. Statements are transcribed from the page images
of the published article; locations are printed page and column. Inequalities are written `\lt` and
`\gt` so that the outline check does not read them as template placeholders. `[...]` marks omitted
text, and a bracketed lead-in such as `[Formula:]` is not the paper's.

```yaml
estimand: "The difference of log means, $\\eta_T - \\eta_R$, or the ratio $\\mu_T/\\mu_R$, with the equivalence hypotheses (1) and (2)."
settings:
  abstract-testing:
    random: "the data X"
    fixed: "the parameter theta and the rejection or acceptance regions"
    law: "a distribution depending on theta"
    results: ["Section 3, IUT setup", "Section 2.1, definition of size", "Theorem 1", "Theorem 2", "Theorem 3", "Theorem 4", "Theorem 5"]
  difference-tost:
    random: "(D, SE(D))"
    fixed: "eta_T, eta_R, sigma_D^2, theta_L, theta_U"
    law: "D normal and independent of SE(D), with r SE(D)^2/sigma_D^2 chi-squared on r degrees of freedom"
    results: ["Hypotheses (1) and (2)", "Section 2.1, TOST setup", "Equation (7)", "Section 2.1, size of the TOST", "Section 4.1", "Equation (8)", "Equation (16)", "Equations (18)–(19)", "Equation (21)", "Section 4.2, notation", "Section 4.2, α* threshold", "Section 4.2, F(b)", "Section 4.2, R₂", "Equation (27)", "Table 1", "Section 6.1"]
  ratio-parallel:
    random: "two independent normal samples of sizes m and n"
    fixed: "mu_T, mu_R positive, the common variance, delta_L, delta_U"
    law: "i.i.d. normal with a common variance"
    results: ["Section 4.3, setup", "Section 4.3, T₁*/T₂* test", "Section 4.3, FDA limits", "Table 2"]
  crossover-ratio:
    random: "the bivariate responses of n* = m + n patients in a two-period crossover"
    fixed: "mu = (mu_T, mu_R), delta_L, delta_U"
    law: "no carry-over, period or sequence effects; normality is presupposed by the t and F laws"
    results: ["Equation (22)"]
  multivariate-difference:
    random: "n i.i.d. difference vectors Z_i"
    fixed: "theta and Sigma"
    law: "multivariate normal with unknown Sigma"
    results: ["Equation (24)"]
  mean-and-variance:
    random: "the statistics of the TOST and of the variance-ratio test"
    fixed: "eta_T - eta_R, sigma_T^2, sigma_R^2 and the limits"
    law: "log responses; the two sets of statistics independent (cited from Liu and Chow)"
    results: ["Section 6.2", "Equation (26)"]
results:
  - label: "Hypotheses (1) and (2)"
    kind: "definition"
    source: "own"
    # p. 284, left column
    statement: |
      (1) $H_0$: $\frac{\mu_T}{\mu_R} \le \delta_L$ or $\frac{\mu_T}{\mu_R} \ge \delta_U$ versus $H_a$: $\delta_L \lt \frac{\mu_T}{\mu_R} \lt \delta_U$.
      [...]
      (2) $H_0$: $\eta_T - \eta_R \le \theta_L$ or $\eta_T - \eta_R \ge \theta_U$ versus $H_a$: $\theta_L \lt \eta_T - \eta_R \lt \theta_U$.
      Here, $\eta_T = \log(\mu_T)$, $\eta_R = \log(\mu_R)$, $\theta_U = \log(\delta_U)$ and $\theta_L = \log(\delta_L)$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 2.1, TOST setup"
    kind: "assumption"
    source: "own"
    # p. 285, left column (foot) and right column
    statement: |
      The TOST has this general form. Let $D$ be an estimate of $\eta_T - \eta_R$ that has a normal distribution with mean $\eta_T - \eta_R$ and variance $\sigma_D^2$. Let $\mathrm{SE}(D)$ be an estimate of $\sigma_D$ that is independent of $D$ and such that $r[\mathrm{SE}(D)]^2/\sigma_D^2$ has a $\chi^2$ distribution with $r$ degrees of freedom. Then $t = \frac{D - (\eta_T - \eta_R)}{\mathrm{SE}(D)}$ has a Student's $t$-distribution with $r$ degrees of freedom. The TOST is based on the two statistics
      (4) $T_U = \frac{D - \theta_U}{\mathrm{SE}(D)}$ and $T_L = \frac{D - \theta_L}{\mathrm{SE}(D)}$.
      The TOST tests (2) using the ordinary, one-sided, size-$\alpha$ $t$-test based on $T_L$ for (5) $H_{01}$: $\eta_T - \eta_R \le \theta_L$ versus $H_{a1}$: $\eta_T - \eta_R \gt \theta_L$ and the ordinary, one-sided, size-$\alpha$ $t$-test based on $T_U$ for (6) $H_{02}$: $\eta_T - \eta_R \ge \theta_U$ versus $H_{a2}$: $\eta_T - \eta_R \lt \theta_U$.
    inherits: []
    depends_on: ["Hypotheses (1) and (2)"]
    readings: []
  - label: "Section 2.1, definition of size"
    kind: "definition"
    source: "cited: Lehmann (1959)"
    # p. 286, left column
    statement: |
      Following Lehmann (1959), we define the size of a test as $\mathrm{size} = \sup_{H_0} P(\text{reject } H_0)$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (7)"
    kind: "definition"
    source: "own"
    # p. 285, right column
    statement: |
      It rejects $H_0$ at level $\alpha$ and declares the two drugs to be bioequivalent if both tests reject, that is, if
      (7) $T_U \lt -t_{\alpha, r}$ and $T_L \gt t_{\alpha, r}$,
      where $t_{\alpha, r}$ is the upper $100\alpha$ percentile of a Student's $t$-distribution with $r$ degrees of freedom.
    inherits: ["Section 2.1, TOST setup"]
    depends_on: []
    readings:
      - choice: "strict or weak inequalities"
        reading: "strict, as (7) prints them"
        evidence: "Section 4.1 (p. 288) writes T_L \\ge t and T_U \\le -t; the two regions differ on a null set of a continuous pivot"
  - label: "Section 2.1, size of the TOST"
    kind: "result"
    source: "own"
    # p. 286, left column (foot) and right column
    statement: |
      The size of the TOST is exactly equal to $\alpha$, even though $P(\text{reject } H_0) \lt \alpha$ for every $(\eta_T, \eta_R, \sigma_D^2)$ in the null hypothesis. The supremum value of $\alpha$ is attained in the limit as $\eta_T - \eta_R = \theta_L$ (or $\theta_U$) and $\sigma_D^2 \to 0$.
    inherits: ["Section 2.1, TOST setup"]
    depends_on: ["Section 2.1, definition of size", "Equation (7)"]
    readings: []
  - label: "Section 3, IUT setup"
    kind: "definition"
    source: "own"
    # p. 288, left column
    statement: |
      Let $\theta$ denote the unknown parameter ($\theta$ can be vector valued) in the distribution of the data $\mathbf{X}$. Let $\Theta$ denote the parameter space. Let $\Theta_1, \ldots, \Theta_k$ denote subsets of $\Theta$. Suppose we wish to test
      (9) $H_0$: $\theta \in \bigcup_{i=1}^k \Theta_i$ versus $H_a$: $\theta \in \bigcap_{i=1}^k \Theta_i^c$,
      where $A^c$ denotes the complement of the set $A$. [...] For $i = 1, \ldots, k$, let $R_i$ denote a rejection region for a test of $H_{0i}$: $\theta \in \Theta_i$ versus $H_{ai}$: $\theta \in \Theta_i^c$. Then an IUT of (9) is the test that rejects $H_0$ if and only if $\mathbf{X} \in \bigcap_{i=1}^k R_i$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem 1"
    kind: "result"
    source: "cited: Berger (1982), Theorem 1"
    # p. 288, left column (foot)
    statement: |
      If $R_i$ is a level-$\alpha$ test of $H_{0i}$, for $i = 1, \ldots, k$, then the intersection-union test with rejection region $R = \bigcap_{i=1}^k R_i$ is a level-$\alpha$ test of $H_0$ versus $H_a$ in (9).
    inherits: ["Section 3, IUT setup"]
    depends_on: []
    readings:
      - choice: "meaning of level-alpha"
        reading: "size at most alpha"
        evidence: "p. 288, right column: \"Theorem 1 asserts that the IUT is level-alpha. That is, its size is at most alpha.\""
  - label: "Theorem 2"
    kind: "result"
    source: "cited: Berger (1982), Theorem 2 (generalized in this paper)"
    # p. 288, right column
    statement: |
      For some $i = 1, \ldots, k$, suppose $R_i$ is a size-$\alpha$ rejection region for testing $H_{0i}$ versus $H_{ai}$. For every $j = 1, \ldots, k$, $j \ne i$, suppose $R_j$ is a level-$\alpha$ rejection region for testing $H_{0j}$ versus $H_{aj}$. Suppose there exists a sequence of parameter points $\theta_l$, $l = 1, 2, \ldots$, in $\Theta_i$ such that
      $\lim_{l \to \infty} P_{\theta_l}(\mathbf{X} \in R_i) = \alpha$
      and, for every $j = 1, \ldots, k$, $j \ne i$,
      $\lim_{l \to \infty} P_{\theta_l}(\mathbf{X} \in R_j) = 1$.
      Then the intersection-union test with rejection region $R = \bigcap_{i=1}^k R_i$ is a size-$\alpha$ test of $H_0$ versus $H_a$.
      [Remark after the theorem:] if rejection regions $R_1, \ldots, R_k$ with sizes $\alpha_1, \ldots, \alpha_k$ are combined in an IUT and Theorem 2 is applicable, then the IUT will have size equal to $\max_i\{\alpha_i\}$.
    inherits: ["Section 3, IUT setup"]
    depends_on: ["Section 2.1, definition of size"]
    readings: []
  - label: "Section 4.1"
    kind: "result"
    source: "own"
    # p. 288, right column (foot) to p. 289, left column
    statement: |
      The test that rejects $H_{01}$: $\eta_T - \eta_R \le \theta_L$ in (5) if $T_L \ge t_{\alpha, r}$ is a size-$\alpha$ test of $H_{01}$. The test that rejects $H_{02}$: $\eta_T - \eta_R \ge \theta_U$ in (6) if $T_U \le -t_{\alpha, r}$ is a size-$\alpha$ test of $H_{02}$. So, by Theorem 1, the test that rejects $H_0$ only if both of these tests reject is a level-$\alpha$ test of (2).
      To use Theorem 2 to see that the size of the TOST is exactly $\alpha$, consider parameter points with $\eta_T - \eta_R = \theta_U$ and take the limit as $\sigma_D^2 \to 0$.
    inherits: ["Section 2.1, TOST setup"]
    depends_on: ["Theorem 1", "Theorem 2"]
    readings: []
  - label: "Equation (8)"
    kind: "result"
    source: "own"
    # p. 287, right column
    statement: |
      the TOST is operationally identical to the procedure of declaring equivalence only if the ordinary $100(1 - 2\alpha)$%, not $100(1 - \alpha)$%, two-sided confidence interval for $\eta_T - \eta_R$,
      (8) $[D - t_{\alpha, r}\mathrm{SE}(D), D + t_{\alpha, r}\mathrm{SE}(D)]$,
      is contained in the interval $(\theta_L, \theta_U)$.
    inherits: ["Section 2.1, TOST setup"]
    depends_on: ["Equation (7)"]
    readings: []
  - label: "Theorem 3"
    kind: "result"
    source: "cited: Lehmann (1986), page 90"
    # p. 294, right column
    statement: |
      Let the data $\mathbf{X}$ have a probability distribution that depends on a parameter $\boldsymbol{\theta}$. Let $\Theta$ denote the parameter space. For each $\boldsymbol{\theta}_0 \in \Theta$, let $A(\boldsymbol{\theta}_0)$ denote the acceptance region of a level-$\alpha$ test of $H_0$: $\boldsymbol{\theta} = \boldsymbol{\theta}_0$. That is, for each $\boldsymbol{\theta}_0 \in \Theta$, $P_{\theta = \theta_0}(\mathbf{X} \in A(\boldsymbol{\theta}_0)) \ge 1 - \alpha$. Then $C(\mathbf{x}) = \{\boldsymbol{\theta} \in \Theta$: $\mathbf{x} \in A(\boldsymbol{\theta})\}$ is a level $100(1 - \alpha)$% confidence set for $\boldsymbol{\theta}$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    # p. 294, right column (foot)
    statement: |
      Let the data $\mathbf{X}$ have a probability distribution that depends on a parameter $\boldsymbol{\theta}$. Suppose $C(\mathbf{X})$ is a $100(1 - \alpha)$% confidence set for $\boldsymbol{\theta}$. That is, for each $\boldsymbol{\theta} \in \Theta$, $P_\theta(\boldsymbol{\theta} \in C(\mathbf{X})) \ge 1 - \alpha$. Consider testing $H_0$: $\boldsymbol{\theta} \in \Theta_0$ versus $H_a$: $\boldsymbol{\theta} \in \Theta_1$, where $\Theta_0 \cap \Theta_1 = \emptyset$. Then the test that rejects $H_0$ if and only if $C(\mathbf{X}) \cap \Theta_0 = \emptyset$ is a level-$\alpha$ test of $H_0$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (16)"
    kind: "result"
    source: "own"
    # p. 294, right column (display and text); p. 295, left column (coverage and correspondence)
    statement: |
      We will show that the $100(1 - \alpha)$% confidence interval $[D_1^-, D_1^+]$ given by
      (16) $[(D - t_{\alpha, r}\mathrm{SE}(D))^-, (D + t_{\alpha, r}\mathrm{SE}(D))^+]$
      corresponds to the size-$\alpha$ TOST for (2). Here $x^- = \min\{0, x\}$ and $x^+ = \max\{0, x\}$. The $100(1 - \alpha)$% interval (16) is equal to the $100(1 - 2\alpha)$% interval (8) when the interval (8) contains zero. But, when the interval (8) lies to the right (left) of zero, the interval (16) extends from zero to the upper (lower) endpoint of interval (8).
      [...]
      The confidence interval (16) also has coverage probability $100(1 - \alpha)$% except at $\eta_T - \eta_R = 0$, where it has 100% coverage probability.
      [...]
      The 5% TOST is equivalent to asserting bioequivalence, $\theta_L \lt \eta_T - \eta_R \lt \theta_U$, if and only if the 95% confidence interval $[D_1^-, D_1^+] \subset (\theta_L, \theta_U)$.
    inherits: ["Section 2.1, TOST setup"]
    depends_on: ["Equation (7)", "Equation (8)"]
    readings:
      - choice: "sign of the equivalence limits"
        reading: "theta_L \\lt 0 \\lt theta_U"
        evidence: "(16) always contains 0, so the correspondence needs it; the regulatory limits (p. 284) are symmetric about zero"
  - label: "Equations (18)–(19)"
    kind: "result"
    source: "own"
    # p. 295, left column
    statement: |
      Using Theorem 4 and inverting the family of size-$\alpha$ tests defined by, for $\theta_0 \ge 0$,
      (18) $A(\theta_0) = \{(d, \mathrm{se}(D))$: $d - \theta_0 \ge -t_{\alpha, r}\mathrm{se}(D)\}$
      and, for $\theta_0 \lt 0$,
      (19) $A(\theta_0) = \{(d, \mathrm{se}(D))$: $d - \theta_0 \le t_{\alpha, r}\mathrm{se}(D)\}$
      yields the $100(1 - \alpha)$% confidence interval (16). Technically, when inverting (18) and (19), the upper confidence limit will be open when $D + t_{\alpha, r}\mathrm{SE}(D) \lt 0$. [...] In terms of operating characteristics, the confidence interval with the possibly open endpoint has coverage probability $100(1 - \alpha)$% everywhere.
    inherits: ["Section 2.1, TOST setup"]
    depends_on: ["Theorem 3", "Equation (16)"]
    readings:
      - choice: "which theorem does the inversion"
        reading: "inversion of tests into a confidence set, which is Theorem 3"
        evidence: "the text names Theorem 4, which goes from confidence sets to tests; Theorem 3 (p. 294) is the statement that gives C(x) from acceptance regions. The same swap recurs on pp. 295, 296, and 298"
  - label: "Theorem 5"
    kind: "result"
    source: "cited: Casella and Berger (1990), Exercise 9.1"
    # p. 296, right column
    statement: |
      Let the data $\mathbf{X}$ have a probability distribution that depends on a real-valued parameter $\theta$. Suppose $(-\infty, U(\mathbf{X})]$ is a $100(1 - \alpha_1)$% upper confidence bound for $\theta$. Suppose $[L(\mathbf{X}), \infty)$ is a $100(1 - \alpha_2)$% lower confidence bound for $\theta$. Then $[L(\mathbf{X}), U(\mathbf{X})]$ is a $100(1 - \alpha_1 - \alpha_2)$% confidence interval for $\theta$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (21)"
    kind: "result"
    source: "own"
    # p. 296, right column (foot) to p. 297, left column
    statement: |
      Consider an "unequal-tailed" $100(1 - 2\alpha)$% confidence interval for $\theta = \eta_T - \eta_R$, $[C_1^-, C_1^+]$, defined by
      (21) $[D - t_{\alpha_2, r}\mathrm{SE}(D), D + t_{\alpha_1, r}\mathrm{SE}(D)]$,
      where $\alpha_1 + \alpha_2 = 2\alpha$. Using $(-\infty, C_1^+]$ to define a test of $H_{02}$ yields a size-$\alpha_1$ test, and using $[C_1^-, \infty)$ to define a test of $H_{01}$ yields a size-$\alpha_2$ test. Therefore, by Theorem 1, the IUT that rejects $H_0$ if and only if $[C_1^-, C_1^+] \subset (\theta_L, \theta_U)$ has level $\max\{\alpha_1, \alpha_2\}$. That this test has size equal to $\max\{\alpha_1, \alpha_2\}$ can be verified using Theorem 2. [...] The size of this test can be made arbitrarily close to $2\alpha$ by choosing $\alpha_1$ close to zero and $\alpha_2$ close to $2\alpha$. In this problem, the only $100(1 - 2\alpha)$% confidence interval of the form (21) that defines a size-$\alpha$ test happens to be the usual, equal-tailed confidence interval, $[C^-, C^+]$.
    inherits: ["Section 2.1, TOST setup"]
    depends_on: ["Theorem 1", "Theorem 2"]
    readings: []
  - label: "Equation (24)"
    kind: "result"
    source: "own"
    # p. 299, left column (foot) and right column; (20) is on p. 296, left column
    statement: |
      Suppose $(X_i^A, X_i^C)'$, $(Y_i^A, Y_i^C)'$, $i = 1, \ldots, n$, are log-transformed i.i.d. observations on AUC and $C_{\max}$ under the test and reference drugs, respectively. Let $\mathbf{Z}_i = (X_i^A, X_i^C)' - (Y_i^A, Y_i^C)'$, $i = 1, \ldots, n$, which are assumed to be multivariate normal with mean $\boldsymbol{\theta} = (\eta_T^A - \eta_R^A, \eta_T^C - \eta_R^C)'$ and unknown variance-covariance matrix $\Sigma$. Let $\hat{\boldsymbol{\theta}} = (\overline{Z}^A, \overline{Z}^C)'$ and $\hat\Sigma$ be the sample mean vector and variance-covariance matrix of the $\mathbf{Z}_i$'s. [...] Thus, a size-$\alpha$ test for $H_0$: $\boldsymbol{\theta} = \boldsymbol{\theta}_0$ is obtained using the acceptance region
      $A(\boldsymbol{\theta}_0) = \{(\hat{\boldsymbol{\theta}}, \hat\Sigma)$: $\frac{\boldsymbol{\theta}_0'(\hat{\boldsymbol{\theta}} - \boldsymbol{\theta}_0)}{\sqrt{\boldsymbol{\theta}_0'\hat\Sigma\boldsymbol{\theta}_0/n}} \gt -t_{\alpha, n-1}\}$,
      which leads to the confidence region
      (24) $C(\hat{\boldsymbol{\theta}}, \hat\Sigma) = \{\boldsymbol{\theta}$: $\frac{\boldsymbol{\theta}'\hat{\boldsymbol{\theta}}}{\sqrt{\boldsymbol{\theta}'\hat\Sigma\boldsymbol{\theta}/n}} + t_{\alpha, n-1} \gt \frac{\boldsymbol{\theta}'\boldsymbol{\theta}}{\sqrt{\boldsymbol{\theta}'\hat\Sigma\boldsymbol{\theta}/n}}\}$.
    inherits: []
    depends_on: ["Theorem 3"]
    readings:
      - choice: "value of the ratios at theta = 0"
        reading: "0/0 is read as 0, so theta = 0 always belongs to the region"
        evidence: "the paper does not say; both displays divide by zero at theta = 0"
  - label: "Section 4.2, notation"
    kind: "definition"
    source: "own"
    # p. 289, right column (foot) to p. 290, right column
    statement: |
      To simplify the notation in describing our test, we assume, without loss of generality, that $\theta_L = -\theta_U$ and we call $\theta_U = \Delta$. Following Brown, Hwang and Munk, define $S_*^2 = r[\mathrm{SE}(D)]^2$. It is simpler to define our test in terms of the polar coordinates, centered at $(\Delta, 0)$, $v^2 = (d - \Delta)^2 + s_*^2$ and $b = \cos^{-1}((d - \Delta)/v)$. [...] To define a size-$\alpha$ test, we need the distribution of $(V, B)$ when $\theta = \Delta$. In this case, it is easy to verify that $V$ and $B$ are independent. The probability density function of $B$ is
      $f(b) = \frac{\Gamma((r+1)/2)}{\Gamma(r/2)\sqrt{\pi}}[\sin(b)]^{r-1}$, $0 \lt b \lt \pi$,
      which does not depend on $\sigma_D^2$.
    inherits: ["Section 2.1, TOST setup"]
    depends_on: []
    readings: []
  - label: "Section 4.2, α* threshold"
    kind: "result"
    source: "cited: Brown, Hwang and Munk (1995), Table 1"
    # p. 291, left column
    statement: |
      In this description, we assume $1/2 \gt \alpha \gt \alpha_* \equiv 1 - F(3\pi/4)$. Brown, Hwang and Munk (1995) in their Table 1 show that if $r \ge 4$, then $\alpha = 0.05 \gt \alpha_*$.
    inherits: ["Section 4.2, notation"]
    depends_on: []
    readings:
      - choice: "what F and r are"
        reading: "F is the distribution function of B with density f, and r is the degrees of freedom of SE(D)"
        evidence: "p. 290 gives f(b) with r and calls F the cumulative distribution function of B"
  - label: "Section 4.2, F(b)"
    kind: "result"
    source: "own"
    # p. 290, left column
    statement: |
      the cumulative distribution function of $B$ has a closed form given by
      $F(b) = \frac{b}{\pi} - \frac{1}{2\sqrt{\pi}} \cdot \sum_{k=1}^{(r-1)/2} [\sin(b)]^{2k-1}\cos(b)\frac{\Gamma(k)}{\Gamma(k + (1/2))}$,
      if $r$ is odd, and
      $F(b) = \frac{1}{2} - \frac{1}{2\sqrt{\pi}} \sum_{k=1}^{r/2} [\sin(b)]^{2k-2}\cos(b)\frac{\Gamma(k - (1/2))}{\Gamma(k)}$,
      if $r$ is even.
    inherits: ["Section 4.2, notation"]
    depends_on: []
    readings: []
  - label: "Section 4.2, R₂"
    kind: "result"
    source: "own"
    # p. 290, right column
    statement: |
      We will define a size-$\alpha$, unbiased rejection region, $R_2$, for testing (6). [...] Then we will define $R_1 = \{(d, s_*)$: $(-d, s_*) \in R_2\}$; $R_1$ is $R_2$ reflected across the line $d = 0$; $R_1$ is a size-$\alpha$, unbiased rejection region for testing (5). Then $R = R_1 \cap R_2$ is the rejection region of the new test. [...] Then the rejection probability $P(R_2) = [...] = \alpha$, for every $\sigma_D \gt 0$ if $\eta_T - \eta_R = \Delta$. This will ensure that $R_2$ is a size-$\alpha$, unbiased rejection region for testing (6).
    inherits: ["Section 4.2, notation"]
    depends_on: []
    readings:
      - choice: "meaning of unbiased"
        reading: "power at least alpha at every point of the alternative theta \\lt Delta"
        evidence: "the standard definition; the paper does not give one"
  - label: "Equation (27)"
    kind: "result"
    source: "own"
    # p. 300, right column
    statement: |
      Finally, for any point $(d, s_*)$ on $\{V = v\}$, $s_* = \sqrt{v^2 - (d - \Delta)^2}$. For any point $(d_u, s_{*u})$ on $\{V = v\}$ with $d_u \le 0$, there is a unique point $(d_l, s_{*l})$ on $\{V = v\}$ with $d_l \ge 0$ such that the line joining $(d_l, s_{*l})$ and $(0, 0)$ and the $s_*$-axis form the same angle as the line joining $(d_u, s_{*u})$ and $(0, 0)$ and the $s_*$-axis. This point satisfies
      $\frac{d_u}{\sqrt{v^2 - (d_u - \Delta)^2}} = -\frac{d_l}{\sqrt{v^2 - (d_l - \Delta)^2}}$,
      which has the solution
      (27) $d_l = \frac{d_u(v^2 - \Delta^2)}{v^2 + 2d_u\Delta - \Delta^2}$.
    inherits: ["Section 4.2, notation"]
    depends_on: []
    readings: []
  - label: "Table 1"
    kind: "result"
    source: "own"
    # p. 289, left column (table)
    statement: |
      TABLE 1. Powers of three bioequivalence tests; $r = 30$, $\alpha = 0.05$ and $\theta_U = \log(1.25) = -\theta_L$. Columns $\sigma_D$ = 0.00, 0.04, 0.08, 0.12, 0.16, 0.20, 0.30, $\infty$.
      $\eta_T - \eta_R = \theta_U$ or $\theta_L$
      TOST 0.050 0.050 0.050 0.031 0.003 0.000 0.000 0.000
      BHM 0.050 0.050 0.050 0.050 0.050 0.050 0.050 0.050
      New 0.050 0.050 0.050 0.047 0.049 0.050 0.050 0.050
      $\eta_T - \eta_R = 0$
      TOST 1.000 1.000 0.720 0.158 0.007 0.000 0.000 0.000
      BHM 1.000 1.000 0.721 0.260 0.131 0.093 0.066 0.050
      New 1.000 1.000 0.720 0.247 0.128 0.092 0.066 0.050
    inherits: ["Section 2.1, TOST setup"]
    depends_on: []
    readings: []
  - label: "Section 4.3, setup"
    kind: "assumption"
    source: "own"
    # p. 292, right column to p. 293, left column
    statement: |
      Let $X_1, \ldots, X_m$ form a random sample from a normal population with mean $\mu_T$ and variance $\sigma^2$, and let $Y_1, \ldots, Y_n$ form an independent random sample from a normal population with mean $\mu_R$ and variance $\sigma^2$. [...] The parameter $\mu_R$ is positive [...] Let $\overline{X}$, $\overline{Y}$ and $S^2$ denote the two sample means and the pooled estimate of $\sigma^2$. Sasabuchi showed that the size-$\alpha$ likelihood ratio test of (14) rejects $H_0$ if and only if $T_1 \ge t_{\alpha, r}$ and $T_2 \le -t_{\alpha, r}$, where
      $T_1 = \frac{\overline{X} - \delta_L\overline{Y}}{S\sqrt{1/m + \delta_L^2/n}}$ and $T_2 = \frac{\overline{X} - \delta_U\overline{Y}}{S\sqrt{1/m + \delta_U^2/n}}$.
    inherits: []
    depends_on: ["Hypotheses (1) and (2)"]
    readings: []
  - label: "Section 4.3, T₁*/T₂* test"
    kind: "result"
    source: "own"
    # p. 293, right column
    statement: |
      The statistics that are actually used in this analysis are
      $T_1^* = \frac{\overline{X} - \overline{Y} - (\delta_L - 1)\overline{Y}}{S\sqrt{1/m + 1/n}} = \frac{\overline{X} - \delta_L\overline{Y}}{S\sqrt{1/m + 1/n}} = T_1\sqrt{\frac{n + m\delta_L^2}{n + m}}$,
      and
      $T_2^* = \frac{\overline{X} - \overline{Y} - (\delta_U - 1)\overline{Y}}{S\sqrt{1/m + 1/n}} = \frac{\overline{X} - \delta_U\overline{Y}}{S\sqrt{1/m + 1/n}} = T_2\sqrt{\frac{n + m\delta_U^2}{n + m}}$.
      [...] The test that rejects $H_{01}$ if $T_1^* \gt t_{\alpha, r}$ has size $P_{\mu_T = \delta_L\mu_R}(T_1^* \gt t_{\alpha, r}) = P_{\mu_T = \delta_L\mu_R}(T_1 \gt \sqrt{\frac{n + m}{n + m\delta_L^2}} t_{\alpha, r}) = \alpha_1 \lt \alpha$, because $\sqrt{\frac{n + m}{n + m\delta_L^2}} \gt 1$. On the other hand, the test that rejects $H_{02}$ if $T_2^* \lt -t_{\alpha, r}$ has size $P_{\mu_T = \delta_U\mu_R}(T_2^* \lt -t_{\alpha, r}) = P_{\mu_T = \delta_U\mu_R}(T_2 \lt -\sqrt{\frac{n + m}{n + m\delta_U^2}} t_{\alpha, r}) = \alpha_2 \gt \alpha$, because $\sqrt{\frac{n + m}{n + m\delta_U^2}} \lt 1$. Theorem 2 can be used to show that, as a test of the hypothesis (13), the $T_1^*/T_2^*$ test has size $\alpha_2 \gt \alpha$. It is a liberal test.
    inherits: ["Section 4.3, setup"]
    depends_on: ["Theorem 2"]
    readings:
      - choice: "range of the ratio limits"
        reading: "0 \\lt delta_L \\lt 1 \\lt delta_U"
        evidence: "the two scale inequalities need it; the limits used are 0.80 and 1.25 or 1.20 (p. 292)"
  - label: "Section 4.3, FDA limits"
    kind: "result"
    source: "own"
    # p. 292, right column
    statement: |
      In the past, the values of $\delta_L = 0.80$ and $\delta_U = 1.20$ were commonly used (called the $\pm 20$ rule). However, the FDA Division of Bioequivalence (FDA, 1992a) now uses $\delta_L = 0.80$ and $\delta_L = 1.25$. These limits are symmetric about 1 in the ratio scale since $0.80 = 1/1.25$.
    inherits: []
    depends_on: []
    readings:
      - choice: "the repeated delta_L"
        reading: "the second is delta_U = 1.25"
        evidence: "the next sentence and p. 284 (delta_U = 1.25 and delta_L = 0.80)"
  - label: "Table 2"
    kind: "result"
    source: "own"
    # p. 294, left column (table); the formula is on p. 293, right column (foot)
    statement: |
      TABLE 2. Actual size of $T_1^*/T_2^*$ test for nominal $\alpha = 0.05$.
      $m = n$: 5, 10, 15, 20, 30, $\infty$
      Size: 0.070, 0.071, 0.072, 0.072, 0.073, 0.073
      [Formula:] $\alpha_2 = P(T \lt -\sqrt{\frac{2}{1 + \delta_U^2}} t_{\alpha, r})$, where $T$ has a Student's $t$-distribution with $r = 2n - 2$ degrees of freedom.
    inherits: ["Section 4.3, setup"]
    depends_on: ["Section 4.3, T₁*/T₂* test"]
    readings:
      - choice: "value of delta_U"
        reading: "delta_U = 1.25"
        evidence: "the printed entries are reproduced with 1.25 and not with 1.20 (this note)"
  - label: "Equation (22)"
    kind: "result"
    source: "own"
    # p. 297, left column (foot) to p. 298, left column
    statement: |
      Let $\overline{\mathbf{X}}$ denote the sample mean vector with mean $\boldsymbol{\mu} = (\mu_T, \mu_R)'$ and let $S$ denote the sum of cross-products matrix. Let $m$ patients receive the first sequence, let $n$ patients receive the second sequence and let $n^* = n + m$. Then, $C = \{\boldsymbol{\mu}$: $T_1 \le F_{\alpha, 2, n^*-2}\}$ defines a $100(1 - \alpha)$% confidence ellipse for $\boldsymbol{\mu}$, where $T_1 = n^*(n^* - 2)(\overline{\mathbf{X}} - \boldsymbol{\mu})'S^{-1}(\overline{\mathbf{X}} - \boldsymbol{\mu})/2$ [...] If we define
      $T_L = \frac{l_L'\overline{\mathbf{X}}}{\sqrt{l_L' S l_L/[n^*(n^* - 2)]}}$ and $T_U = \frac{l_U'\overline{\mathbf{X}}}{\sqrt{l_U' S l_U/[n^*(n^* - 2)]}}$,
      then Chow and Shao's test rejects $H_0$ if and only if
      (22) $T_L \gt \sqrt{2F_{\alpha, 2, n^*-2}}$ and $T_U \lt -\sqrt{2F_{\alpha, 2, n^*-2}}$.
      [...] Theorems 1 and 2 then tell us that the actual size of this test is $\alpha' = P(T \gt \sqrt{2F_{\alpha, 2, n^*-2}})$, where $T$ has a Student's $t$-distribution with $n^* - 1$ degrees of freedom. This is because $T_L$ has this $t$-distribution if $l_L'\boldsymbol{\mu} = 0$, and $T_U$ has this $t$-distribution if $l_U'\boldsymbol{\mu} = 0$. [...] We computed $\alpha'$ using a 90% confidence ellipse as suggested by Chow and Shao. We found that $\alpha' = 0.017$ for $m = n = 5$, 10 and 15, and $\alpha' = 0.016$ for $m = n = 20$, 30 and $\infty$. [...]
      A test of $H_0$ versus $H_a$ with the desired size of $\alpha$ can be obtained by replacing $\sqrt{2F_{\alpha, 2, n^*-2}}$ with the $t$-percentile, $t_{\alpha, n^*-1}$ in (22). Then each of the individual tests is size-$\alpha$ and the combined IUT also has size $\alpha$.
    inherits: []
    depends_on: ["Theorem 1", "Theorem 2"]
    readings:
      - choice: "level in F when alpha is the nominal 0.05"
        reading: "the ellipse level is 0.10, so the quantile is F_{0.10, 2, n*-2}"
        evidence: "the paper computes alpha-prime with a 90 percent ellipse (p. 298)"
      - choice: "centering of the sum of cross-products matrix"
        reading: "about the grand mean of the n* patients"
        evidence: "the printed F(2, n*-2) ellipse with the factor n*(n*-2)/2 is exact only then (Hotelling, Wishart degrees of freedom n*-1). Pooling within sequences also makes the printed claims false; see the finding on Equation (22)"
  - label: "Section 6.1"
    kind: "result"
    source: "own"
    # p. 298, right column to p. 299, left column
    statement: |
      (23) $H_a^m$: $\theta_L \lt \eta_T^A - \eta_R^A \lt \theta_U$ and $\theta_L \lt \eta_T^C - \eta_R^C \lt \theta_U$.
      [...] The alternative $H_a^m$ is the intersection of two statements, one about each variable. Computing two separate TOST's and concluding that $H_a^m$ is true only if both TOST's reject is an IUT. By Theorem 1, this test has level $\alpha/2$ if each TOST is performed at level $\alpha/2$. In fact, Theorem 2 can be used to show that this test has size equal to $\alpha/2$. [...] if the two TOST's are each size-$\alpha$, then the test of (23) is exactly size-$\alpha$.
    inherits: ["Section 2.1, TOST setup"]
    depends_on: ["Theorem 1", "Theorem 2"]
    readings: []
  - label: "Section 6.2"
    kind: "result"
    source: "own"
    # p. 299, right column to p. 300, left column
    statement: |
      To demonstrate bioequivalence, we wish to test (25) $H_0^m$: $\eta_T - \eta_R \le \theta_L$ or $\eta_T - \eta_R \ge \theta_U$ or $\sigma_T^2/\sigma_R^2 \le \kappa_L$ or $\sigma_T^2/\sigma_R^2 \ge \kappa_U$ versus $H_a^m$: $\theta_L \lt \eta_T - \eta_R \lt \theta_U$ and $\kappa_L \lt \sigma_T^2/\sigma_R^2 \lt \kappa_U$.
      [...] Liu and Chow (1992a) propose a size-$\alpha$ test of $H_0^\sigma$: $\sigma_T^2/\sigma_R^2 \le \kappa_L$ or $\sigma_T^2/\sigma_R^2 \ge \kappa_U$ versus $H_a^\sigma$: $\kappa_L \lt \sigma_T^2/\sigma_R^2 \lt \kappa_U$. Their test is an IUT composed of two size-$\alpha$ tests, one for testing each inequality. [...] The test that rejects $H_0^m$ only if the size-$\alpha$ Liu and Chow test rejects $H_0^\sigma$ and the size-$\alpha$ TOST rejects $H_0^\eta$ is a size-$\alpha$ test of $H_0^m$ versus $H_a^m$.
    inherits: []
    depends_on: ["Section 2.1, definition of size", "Theorem 1", "Theorem 2"]
    readings:
      - choice: "meaning of size-alpha"
        reading: "the supremum of the rejection probability over the null equals alpha, at fixed sample size"
        evidence: "the definition of size on p. 286"
  - label: "Equation (26)"
    kind: "definition"
    source: "cited: Liu and Chow (1992a)"
    # p. 300, left column
    statement: |
      Liu and Chow, however, propose a more conservative combination of these two tests. Let $\alpha$ denote the desired size of the test of $H_0^m$. Let $\alpha_1$ denote the size of the TOST and let $\alpha_2$ denote the size of the Liu and Chow test. They say to choose $\alpha_1$ and $\alpha_2$ so that
      (26) $\alpha = 1 - (1 - \alpha_1)(1 - \alpha_2)$.
    inherits: []
    depends_on: ["Section 6.2"]
    readings: []
symbols:
  - name: "t_{α,r}"
    meaning: "the upper 100 alpha percentile of Student t with r degrees of freedom (p. 285)"
  - name: "x^-, x^+"
    meaning: "min{0, x} and max{0, x} (p. 294); x^- is not the negative part max{0, -x}"
  - name: "θ"
    meaning: "the generic parameter in Section 3 and Theorems 3 to 5; eta_T - eta_R from Section 5.1; a mean vector in (20) and (24)"
  - name: "S"
    meaning: "the pooled standard deviation in Sections 2.1 and 4.3; the sum of cross-products matrix in (22)"
  - name: "S_*"
    meaning: "S_*^2 = r SE(D)^2 (p. 289)"
  - name: "T_1"
    meaning: "the lower ratio statistic in Section 4.3; the quadratic form of the confidence ellipse in Section 5.2"
  - name: "T_L, T_U"
    meaning: "the TOST statistics (4); the statistics of Chow and Shao test in (22)"
  - name: "α'"
    meaning: "the size of Chow and Shao test as the paper computes it (pp. 297 and 298)"
  - name: "α*"
    meaning: "1 - F(3 pi / 4) (p. 291)"
```

## Setting as formalized

- **Tests.** A model is a family `P θ` of probability measures on a sample space `Ω`; a test is its
  rejection region `R ⊆ Ω`. `IsLevel P H₀ R α` means `P θ (R) ≤ α` on `H₀`. `IsSize P H₀ R α` means
  `α` is the least upper bound of `{P θ (R) : θ ∈ H₀}`, Lehmann's `size = sup_{H₀} P(reject)`;
  `isSize_iff_sSup` gives the `sSup` form for a nonempty null. The supremum need not be attained,
  which matters for the TOST.
- **IUT.** Nulls `Θᵢ` and regions `Rᵢ` indexed by a type `ι`; the IUT tests `⋃ᵢ Θᵢ` with region
  `⋂ᵢ Rᵢ`. Theorem 2 needs `ι` finite and the `Rᵢ` measurable (for `P(Rᶜ) = 1 − P(R)`).
- **Pivotal TOST model** (`TOST.lean`). On a probability space `(Ω₀, μ)` there are pivots `Zⱼ` and
  `Wⱼ > 0` for each coordinate `j : ι`, with any joint law. The parameter is `θ = (δ, σ)` with all
  `σⱼ > 0`; the data are `Dⱼ = δⱼ + σⱼ Zⱼ` and `SEⱼ = σⱼ Wⱼ`, and `P θ` is the law of the data. In
  the paper `Zⱼ` is standard normal and `r Wⱼ²` an independent `χ²_r`, so `Zⱼ/Wⱼ` is `t_r`. The
  lower test rejects when `(Dⱼ − θLⱼ)/SEⱼ > cLⱼ` and the upper test when
  `(Dⱼ − θUⱼ)/SEⱼ < −cUⱼ`; their levels are `P(Zⱼ/Wⱼ > cLⱼ)` and `P(Zⱼ/Wⱼ < −cUⱼ)`. Requiring
  `W > 0` everywhere rather than almost surely is harmless (redefine `W` on a null set).
- **Intervals** (`Intervals.lean`). (8), (16) and the inverted set of (18)–(19) are sets of reals
  computed from `(D, SE)`; their coverage is computed in the one-coordinate pivotal model.
- **Normal samples** (`NormalSample.lean`). The data of (22) and (24) are `n` independent draws from
  a multivariate normal law with a positive definite covariance matrix. `crossProducts` is `S`, about
  the sample mean, and `sampleCov` is `S/(n − 1)`. The nulls of (22) are `l_L′μ ≤ 0` and `l_U′μ ≥ 0`
  with `μ_R > 0`.
- **Mean and variance** (`MeanVariance.lean`). The data are `(δ + σZ, σW, κV)` with `Z/W` independent
  of `V`, and `κ = σT²/σR²`. For independent variance estimates `V` has an `F` law.

## Findings

### Equation (22): `T_L` is not `t_{n*−1}`, and the recommended test is not size `α` (moderate)

Printed (pp. 297 and 298): `S` is the sum of cross-products matrix,
`T_L = l_L′X̄/√(l_L′Sl_L/[n*(n* − 2)])` has a `t` distribution with `n* − 1` degrees of freedom when
`l_L′μ = 0`, so (22) has size `α′ = P(T > √(2F_{α,2,n*−2}))`; and replacing `√(2F)` by `t_{α,n*−1}` gives
a test of size `α`.

- **What is true.** Let `S` be about the grand mean. This is the case in which the printed ellipse, with
  the factor `n*(n* − 2)/2` and an `F(2, n* − 2)` quantile, is exact. Then `l′Sl/(l′Σl)` is `χ²_{n*−1}`,
  so `T_L` is `√((n* − 2)/(n* − 1))` times a `t_{n*−1}` variable. Lean proves this (`chowShaoT_hasLaw`),
  and that for any critical value `c` the test has size exactly
  `P(t_{n*−1} > c √((n* − 1)/(n* − 2)))` (`chowShao_isSize`), which is below `P(t_{n*−1} > c)` for `c > 0`
  (`chowShao_not_isSize`).
- **Numbers** (Python, `test_chow_shao_alpha_prime`, `test_chow_shao_recommended_test`). For
  `m = n = 5, 10, 15, 20, 30, ∞`, `α′` is `0.0133, 0.0148, 0.0152, 0.0154, 0.0156, 0.0159` (printed `0.017`
  three times, then `0.016`), and the recommended test at `α = 0.05` has size `0.0419, 0.0458, 0.0472,
  0.0479, 0.0486, 0.0500`. A simulation of `T_L` at `n* = 10` agrees.
- **The other reading of `S`.** If `S` were pooled within the two sequences, with `n* − 2` degrees of
  freedom, `T_L` would be `t_{n*−2}`, the recommended test would have size `0.0521` at `n* = 10`, and the
  printed ellipse would not be exact (hand derivation and Python). The printed claim fails either way,
  so Chow and Shao's paper, which we did not read, is not needed.
- **Repair.** The critical value `t_{α,n*−1} √((n* − 2)/(n* − 1))` gives size exactly `α`
  (`chowShao_corrected_isSize`). It is the ordinary one-sample `t` test for each `l`. The paper's
  conclusion that Chow and Shao's test is very conservative stands.

### Section 6.2: the combined test is level `α`, not size `α` (moderate)

Printed (p. 300): "The test that rejects `H₀ᵐ` only if the size-α Liu and Chow test rejects `H₀^σ` and the
size-α TOST rejects `H₀^η` is a size-α test of `H₀ᵐ` versus `Hₐᵐ`." The paper describes the Liu and
Chow test as an IUT of two size-`α` one-sided tests of `σT²/σR²`, and notes (citing Liu and Chow)
that its statistics are independent of the TOST's.

**This finding is conditional.** Liu and Chow (1992a) was not read. The Lean result is for one-sided `F`
tests on two independent variance estimates, which fits the paper's description but may not be the exact
test. For a crossover, tests of the Pitman–Morgan kind also depend on the between-subject variance; there
the finding rests on a simulation only (`berger-hsu-chowshao.py` in the review logs, `n = 24`,
`κ ∈ (0.5, 2)`): at `κ = κL` the lower test rejects with probability `0.050` and both tests with
probability `0.019`, `0.003`, and `0.000` at `σ_S = 0`, `0.5`, and `1` or more.

1. **Why Theorem 2 fails.** Theorem 2 needs a parameter sequence in one null along which every other
   test's power tends to `1`. For the TOST that sequence is `σ_D → 0`. The law of a variance-ratio
   statistic depends only on `κ = σT²/σR²`, at fixed degrees of freedom. At `κ = κL` the lower test
   rejects with probability `α` and the upper one with a fixed probability below `1`. Inside `(κL, κU)`
   the power is bounded below `1`, so at the TOST boundary the combined test rejects with probability at
   most `α` times a constant below `1`.
2. **Lean.** `varianceIut_le`: the IUT of the two variance tests alone rejects with probability at most
   some `β < α` on its whole null, so it is not size `α` either. `meanVariance_isLevel_lt`: the
   combination with the TOST is level `β` for some `β < α`, for any variance-ratio pivot that charges
   every interval of `(0, ∞)`. `meanVariance_not_isSize_fisher` is the `F` case.
   `iut_size_counterexample` is a two-point illustration of the mechanism.
3. **Numbers** (Python, `test_section_6_2_size_below_alpha`). With `50` and `50` degrees of freedom,
   `κ ∈ (0.6, 1/0.6)`, and `α = 0.05`, the variance IUT has size `0.0232`, its largest power inside is
   `0.115`, and the combined size is `0.0232`.
4. **What stands.** The paper's combination step is correct: if the variance test had size `α` and were
   scale invariant, so would the combined test. The false premise is that the variance IUT has size `α`.
   Theorem 1 gives level `α`. With an unbiased size-`α` variance test, which is how the paper describes
   Wang's (1994), the combination does have size `α`: at `κ = κL`, with `δ` inside its interval and
   `σ → 0`, the TOST's power tends to `1` (hand derivation).

### Equation (27): a missing minus sign (minor)

Printed (p. 300): `d_l = d_u (v² − Δ²)/(v² + 2 d_u Δ − Δ²)`, as the solution of
`d_u/√(v² − (d_u − Δ)²) = −d_l/√(v² − (d_l − Δ)²)` with `d_u ≤ 0` and `d_l ≥ 0`. Both factors
`v² − Δ²` and `v² + 2 d_u Δ − Δ²` are positive on the semicircle, so the printed `d_l` has the sign of
`d_u`. At `Δ = 1`, `v = 2`, `d_u = −1/2` it is `−3/4`. Lean proves that for every `d_u < 0` the printed value
is negative and fails the display (`printedDl_neg_and_not_equalAngle`), and that with a minus sign it is
the unique solution (`equalAngle_neg_printedDl`). In Python, the equation of p. 301 for `d_u` has no root
at `r = 30` with (27) as printed, and with the sign restored the construction gives the "New" rows of
Table 1 (`test_new_test_table_1_and_r2`).

### Section 4.2: `R₂` is not unbiased (minor)

Printed (p. 290): `P(R₂) = α` for every `σ_D` at `η_T − η_R = Δ`, which "will ensure that `R₂` is a size-α,
unbiased rejection region for testing (6)". Constant rejection probability at the boundary does not give
unbiasedness. For `v ≥ 2Δ`, `R₂(v)` is one arc near the `s`-axis, so the point `(−3Δ, 0)`, with `v = 4Δ` and
`b = π`, is at a positive distance from `R₂`. At `θ = −3Δ`, which is in the alternative of (6), the data
tend to that point as `σ_D → 0`, and the power tends to `0`. This is a hand derivation. Numerically, at `r = 30` and
`α = 0.05` the power there is below `10⁻¹⁰` at `σ_D = 0.08` and about `0.006` at `σ_D = 0.30`
(`test_new_test_table_1_and_r2`). The same holds for `R₁` and (5) by reflection. The new test `R₁ ∩ R₂`
uses only the size of the two regions. That `P(R₂) ≤ α` for `θ > Δ` is not argued in the paper; we did
not prove it.

### Section 4.2: `α* < 0.05` needs `r ≥ 5`, not `r ≥ 4` (minor)

The new test is built for `1/2 > α > α* ≡ 1 − F(3π/4)`, where `F` is the distribution function of
the angle `B`, with density `∝ sin(b)^(r−1)` on `(0, π)`. The paper says, citing Brown, Hwang and
Munk (1995, Table 1), that `α = 0.05 > α*` when `r ≥ 4`. With `r − 1 = 3`,
`α*(4) = ∫_{3π/4}^π sin³ / ∫_0^π sin³ = (2/3 − 5√2/12)/(4/3) = 1/2 − 5√2/16 ≈ 0.0581 > 0.05`.
Lean proves the value and the inequality from Mathlib's `∫ sin³` (`alphaStar_four`,
`alphaStar_four_gt`), and `α*(5) = 1/4 − 2/(3π) ≈ 0.0378 < 0.05` (`alphaStar_five`,
`alphaStar_five_lt`). Python checks that `α*(r)` decreases in `r` up to `r = 60`, so the condition
holds exactly for `r ≥ 5`. I did not read Brown, Hwang and Munk's table; their `r` may count
differently. The consequence is small: for `r = 4` and `α = 0.05` the paper's Appendix A.2
construction (for `α ≤ α*`) applies instead.

### Theorem 2: a redundant hypothesis (remark)

Theorem 2 assumes that `Rᵢ` is size `α` and that `P_{θₗ}(Rᵢ) → α` along `θₗ ∈ Θᵢ`. Level `α` plus the
limit already gives size `α` (`IsLevel.isSize_of_tendsto` in
`ExperimentLib/Statistics/Testing/IntersectionUnion.lean`). Lean proves the theorem with every test level
`αⱼ` and `i` a maximizing index (`iut_isSize_max`), which is the "size equal to `maxᵢ αᵢ`" remark after the
theorem, and as printed (`isSize_iut_of_tendsto`). The proof uses
`P(⋂ⱼ Rⱼ) ≥ P(Rᵢ) − Σ_{j≠i}(1 − P(Rⱼ))` (`real_iInter_ge`) for finitely many tests, as in the paper.

### Theorem 1: correct in more generality (no finding)

Lean proves Theorem 1 for any index type, without measurability, and with levels `αᵢ ≤ a`
(`iut_isLevel_max`, `isLevel_iut`). The proof is one line: a null point lies in some `Θᵢ`, and
`⋂ⱼ Rⱼ ⊆ Rᵢ`.

### Theorem 4: the disjointness hypothesis is unused (remark)

Theorem 4 assumes `Θ₀ ∩ Θ₁ = ∅`. The proof never uses it (`isLevel_of_coverage`). It needs the coverage events
`{x : θ ∈ C(x)}` to be measurable, which the paper takes for granted.

### Equation (16): `θL < 0 < θU` is implicit (remark)

"The 5% TOST is equivalent to asserting bioequivalence ... if and only if the 95% confidence
interval `[D₁⁻, D₁⁺] ⊂ (θL, θU)`." Since (16) always contains `0`, this needs `θL < 0 < θU`, which
holds for the regulatory limits (`θU = log 1.25 = −θL`) but is not stated. Lean, `tost_iff_ciWithZero_subset`.
The coverage claims hold exactly for any pivot (`coverage_ciWithZero_pos`, `coverage_ciWithZero_neg`,
`coverage_ciWithZero_zero`), and the inverted set of (18)–(19) has coverage `1 − α` at `0` as well
(`invSet_coverage_zero`) and that of (16) elsewhere (`invSet_coverage_eq`), as the paper says.

### Equations (20) and (24): the regions at `θ = 0` (remark)

The displays (20) and (24) are `0/0` at `θ = 0`, the point of interest for equivalence. Lean's convention
`0/0 = 0` puts `0` in (24) when `t > 0`, and then (24) has coverage at least `1 − α` at every `θ` and
exactly `1 − α` at `θ ≠ 0` (`coverage_region24`). The paper calls (24) the generalization of (20) to
unknown `Σ`. The two directions differ: (20) uses `θ′Σ⁻¹θ̂` and (24) uses `θ′θ̂`, so (24) does not reduce
to (20) for large `n` unless `Σ` is proportional to the identity (hand derivation).

### Equation (7) and Section 4.1: strict versus weak inequalities (nit)

Equation (7) rejects when `TU < −t` and `TL > t`; Section 4.1 uses `TL ≥ t` and `TU ≤ −t`. For a
continuous pivot the two rules differ on a null set. Lean uses the strict form of (7).

### Section 4.3: "δL = 1.25" (nit)

"the FDA Division of Bioequivalence now uses `δL = 0.80` and `δL = 1.25`": the second is `δU`.
Table 2 is reproduced with `δU = 1.25` (it is not with `1.20`).

### Other slips (nit)

Read on the page images; none affects a result.

- "Theorem 4" is printed where Theorem 3, the inversion of tests, is meant, on pp. 295, 296, and 298
  ("Using Theorem 4 and inverting the family of size-α tests"; "constructed through Theorem 4"; "Theorem
  4 might be used to construct the corresponding 100(1 − α)% confidence set").
- p. 291: "For `v₀ < v`, the semicircle `V = v` intersects `l_L` at two points" holds only for `v < 2Δ`.
- p. 291: "`v′ = (−d − Δ)² + s*²`" should be `v′²`.
- p. 292: "the power improvement is about 60% when `σ_D = 0.12` and about 85% when `σ_D = 0.16`". Table 1
  gives `0.158` to `0.247`, an increase of 56%, and `0.007` to `0.128`, an 18-fold increase.
- p. 295: "the equivariant confidence interval (8)": (8) has level `1 − 2α`. The equivariant `1 − α`
  interval is the one from (17), with `t_{α/2,r}`.
- p. 301: "The solid piece of arc `A₃`": Figure 5 has only `A₀`, `A₁`, and `A₂`.
- p. 287 says the paper shows size-`α` tests uniformly more powerful than the ratio likelihood ratio
  test. Page 294 cites them for known `σ²` and only conjectures them for unknown `σ²`.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 2 | the `Rⱼ` are measurable | `P(Rᶜ) = 1 − P(R)` | regularity |
| Theorem 3, duality form | the acceptance regions are measurable | TauCeti's coverage includes measurable coverage events; `coverage_ge_of_acceptance` does without | regularity |
| Theorem 4 | the coverage events are measurable | `P(Rᶜ) = 1 − P(R)` | regularity |
| Theorem 5 | `{L ≤ g(θ)}` is measurable | same | regularity |
| TOST results, (16), (18)–(19) coverage | `Z` and `W` measurable, `W > 0` everywhere | `SE(D) > 0`; the paper has it almost surely | implied by the setting (redefine `W` on a null set) |
| TOST results | `θL < θU` | the alternative must be nonempty | implied by the setting |
| Equation (8), interval form | `t ≥ 0` | for `t < 0` the interval is empty | implied by the setting (`α ≤ 1/2`) |
| Equation (21), interval form | `t₁ + t₂ ≥ 0` | same | implied by the setting (`α₁ + α₂ = 2α ≤ 1`) |
| Equation (16), correspondence | `θL < 0 < θU` | (16) always contains `0` | implied by the paper's symmetric limits; recorded as a remark |
| Equation (16), right and left cases | `t SE ≥ 0` | orders the endpoints | implied by the setting (`α ≤ 1/2`) |
| Equation (24) | `Σ` positive definite, `n ≥ 2` | the studentized ratio needs a positive variance | regularity |
| Equation (24), every `θ` | `t > 0`, and `0/0 = 0` at `θ = 0` | the display is undefined there | remark |
| Equation (22) | `Σ` positive definite, `n* ≥ 3`, `δL < δU`, `μ_R > 0` | `n* − 2 > 0`; the alternative must be nonempty | implied by the setting |
| Equation (22) | `S` is about the grand mean | the text does not say | the reading under which the printed ellipse is exact; the claim fails under the other reading too |
| Equation (27) | `Δ > 0`, `d_u ≤ 0`, and a positive height at `d_u` | the display divides by the height | implied by the setting |
| Section 6.2 | `F` tests on independent variance estimates (or a pivot with full support on `(0, ∞)`), independent of `Z/W` | the paper cites the test without defining it | the test is assumed (Liu and Chow, 1992a, not read); the independence is stated in the paper |
| Section 6.2 | `0 < κL < κU`, positive critical values | the variance ratio is positive | implied by the setting |
| Equation (26) | the two tests are independent, and `α₁, α₂ ≤ 1` | the product bound | stated in the paper |
| Section 4.3 | `0 ≤ δL < 1 < δU` | the two scale inequalities | implied by the limits used |

## What is formalized

| Result | Verdict | Lean |
|---|---|---|
| Theorem 1 (Berger 1982, Theorem 1) | as stated, more general | `isLevel_iut`, `iut_isLevel_max` |
| Theorem 2 | as stated (remark) | `isSize_iut_of_tendsto`, `iut_isSize_max`, `IsLevel.isSize_of_tendsto` (the last two in `Statistics/Testing`) |
| Equation (7) | as stated (nit) | `tostTests` |
| Section 2.1, TOST size | as stated | `tost_size_and_real_lt_gaussian` |
| Section 4.1 | as stated, any pivot | `tost_size`, `tost_isSize` |
| Equation (8) | as stated | `tost_iff_Icc_subset`, `tost_iff_lt_lt` |
| Theorem 3 | as stated | `coverage_ge_of_acceptance`, `hasConfidenceCoverage_of_isLevel` |
| Theorem 4 | as stated (remark) | `isLevel_of_coverage` |
| Equation (16) | as stated (remark) | `tost_iff_ciWithZero_subset`, `coverage_ciWithZero_pos`, `coverage_ciWithZero_neg`, `coverage_ciWithZero_zero`, `ciWithZero_eq_Icc`, `ciWithZero_eq_of_pos`, `ciWithZero_eq_of_neg` |
| Equations (18)–(19) | as stated | `mem_invSet_iff`, `zero_mem_invSet_iff`, `invSet_coverage_zero`, `invSet_coverage_eq` |
| Theorem 5 | as stated | `coverage_interval_ge` |
| Equation (21) | as stated | `unequal_tails_size`, `two_critical_iff_Icc_subset`, `unequal_tails_isSize_iff`, `unequal_tails_size_two_mul_sub` |
| Equation (24) | as stated (remark) | `coverage_region24`, `mem_accept24_iff` |
| Section 4.2, `α*` | false at `r = 4` (minor) | `alphaStar_four_gt`, `alphaStar_four`, `alphaStar_five_lt` |
| Equation (27) | corrected (minor) | `printedDl_neg_and_not_equalAngle`, `equalAngle_neg_printedDl` |
| Section 4.3, `T₁*/T₂*` | partial: the algebra; the sizes are not proved | `t1star_eq`, `t1star_gt_iff`, `t1star_scale_gt_one`, `t1star_scale_lt_one` |
| Equation (22) | corrected (moderate) | `chowShaoT_hasLaw`, `chowShao_isSize`, `chowShao_not_isSize`, `chowShao_corrected_isSize` |
| Section 6.1 | as stated, any pivot law | `simultaneous_tost_size` |
| Section 6.2 | corrected (moderate), conditional on the unread Liu and Chow | `meanVariance_not_isSize_fisher`, `meanVariance_isLevel_lt`, `varianceIut_le`, `iut_size_counterexample`, `isLevel_iut` |
| Equation (26) | as stated | `liuChow_union_le`, `liuChow_alpha_ge_max` |

Theorem 2 has two witnesses, which apply `isSize_iut_of_tendsto` itself: a single test on a fair coin
(`theorem_2_model`), and the TOST with a two-point pivot (`theorem_2_two_tests`), in which the hypotheses
on the other tests are not empty.

## Verified by hand or numerically

- The crossover estimator `D` is unbiased for `FT − FR` with variance
  `(σR² + σT²)(1/m + 1/n)/4` (by hand; Python checks the arithmetic).
- The size `α₂ = P(T < −√(2/(1 + δU²)) t_{α,r})` when `m = n`, and all six entries of Table 2 (Python).
- The density of `B` is `Γ((r+1)/2)/(Γ(r/2)√π) sin(b)^(r−1)`: polar coordinates of `(Z, χ_r)`
  factor the joint density (by hand). The closed forms of `F(b)` for odd and even `r` match numerical
  integration (Python).
- Table 1, TOST rows: the twelve entries at `σ_D = 0.04` to `0.30` reproduce to three decimals by
  integrating the normal probability over the `χ²_30` law of `SE` (Python). The columns `0.00` and `∞`
  were not checked.
- Table 1, "New" rows: the ten entries at `σ_D = 0.08` to `0.30` reproduce within `0.0008` with (27)
  corrected (Python). The Brown–Hwang–Munk rows were not checked.

## What is not formalized, and why

- The construction of the new test (Section 4.2 and Appendix A), apart from (27): numerical, defined
  arc by arc. The closed form of `F(b)`, Table 1, and the finding on `R₂` rest on Python and hand
  derivations. Appendix A.2 (`α ≤ α*`) was read but not implemented.
- The sizes of the `T₁/T₂` and `T₁*/T₂*` tests, and Table 2. The `t` law is available upstream (see
  below), so these are not done rather than blocked: they need the joint law of `X̄ − δȲ` and the pooled
  variance of two samples.
- The printed decimals of `α′`: `F` and `t` quantiles, computed in Python.
- "Section 4.3, FDA limits": a typo.
- Pratt's (1961) expected-length optimality of (16), and the region (20) of Brown, Casella, and Hwang:
  cited results. Only (24) is formalized.
- The discussion and rejoinder. Berger (1982), Chow and Shao (1990), Liu and Chow (1992a), and Brown,
  Hwang, and Munk (1995) were not read.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-24-berger-hsu-rederivation.txt` and
`2026-12-24-berger-hsu-fixes.txt`.

| Ingredient | Verdict | Where |
|---|---|---|
| Theorem 3 | present, used | `TauCeti.hasConfidenceCoverage_confidenceSetOfTests` (`TauCeti/Statistics/Experiments/ConfidenceSets.lean`), for measurable regions. `coverage_ge_of_acceptance` is kept because it needs no measurability |
| Theorem 4 | partial | `TauCeti.HasConfidenceCoverage.hasTestLevel`, same file: tests of a point null `{θ}`, not the test that rejects when `C(X)` misses `Θ₀` |
| Theorem 1 | partial | `iut_max_pval_typeI_error_le` (`PaperLib/Statistics/Multivariate/MahalanobisCalibration.lean`): p-value form, level only, finite index |
| Theorem 2 and the size of the TOST | absent | terms `intersection.?union` and `two one.?sided\|TOST\|equivalence test(ing)?` find no size result |
| `t` law of a normal sample | present, used | `ProbabilityTheory.HasLaw.studentizedMean_gaussianSample` (`TauCeti/Statistics/GaussianSample/Basic.lean`), `strictMono_cdf_studentTMeasure`, `studentTMeasure_map_neg` |
| Linear forms of a multivariate normal | present, used | `measurePreserving_inner_multivariateGaussian` (Mathlib) |
| `F` law | present, used | `TauCeti.Probability.fisherSnedecorMeasure`, `support_fisherSnedecorMeasure` |
| Hotelling's `T²` (the ellipse of (22)) | present, not used | `measureReal_hotellingT2_le_eq` (`PaperLib/Statistics/Multivariate/HotellingT2.lean`); (22) needs only the two linear forms |
| Two-sided equivalence test of a variance ratio, Pitman–Morgan test | absent | terms `variance ratio` (only the `F` test of a linear model, `TauCeti/Statistics/LinearModel/VarianceRatio.lean`) and `Pitman.?Morgan` |
| Chow and Shao's, Fieller's, and Sasabuchi's procedures | absent upstream | term `Chow.?Shao\|Fieller\|Sasabuchi`; Fieller only in this library's `DengKnoblichLu` |

## Connection to Schultzberg, Ankargren & Frånberg

Schultzberg, Ankargren & Frånberg (2024; `ExperimentLib/Papers/SchultzbergAnkargrenFranberg/`)
use the IUT for guardrail metrics: their Lemma 3.2, type I part (`measure_allRej_le`) is Theorem 1 here
in the one-null form, and their Decision Rule 1 is an IUT of a union–intersection test and the
guardrail tests. They bound only levels and powers, so they need Theorem 1 and Bonferroni, not
Theorem 2. This folder does not import theirs; the overlap is a few lines of measure-theoretic
bookkeeping (`real_iInter_ge` in `Statistics/Testing` versus their `real_allRej_ge`).

## Statement grades

The aliases that existed before 2026-12-24 were graded by a fresh-context reviewer. The author of the
fixes graded the statements added or changed after that review: `sec_2_1_tost_size`,
`eq_8_interval`, `theorem_3_duality`, `theorem_5`, `eq_16_neg`, `eq_18_19_coverage_ne`,
`eq_21_interval`, `eq_21_unique`, `eq_21_near_2alpha`, `eq_26_union`, `sec_6_2_not_size`,
`sec_6_2_level_lt`, `sec_6_2_variance`, and every alias of Equations (22), (24), and (27). A separate
reader (2026-12-24) then checked these and changed the two grades of Equation (26).

```yaml
- alias: "theorem_1"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    Setting: a parameter set Theta, a sample space, and a probability measure P_theta for each
    theta. A test is its rejection region R. 'R is level a for H' means P_theta(R) <= a for every
    theta in H. 'R has size a for H' means a is the least upper bound of {P_theta(R) : theta in H}
    (need not be attained).
    Let I be any index set (possibly empty or infinite), H_i subsets of Theta, R_i any subsets of
    the sample space, and a any real. If every R_i is level a for H_i, then the intersection of
    all R_i is level a for the union of all H_i.
- alias: "theorem_1_max"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    Setting: a parameter set Theta, a sample space, and a probability measure P_theta for each
    theta. A test is its rejection region R. 'R is level a for H' means P_theta(R) <= a for every
    theta in H. 'R has size a for H' means a is the least upper bound of {P_theta(R) : theta in H}
    (need not be attained).
    Let I be any index set, a_i reals and a a real with a_i <= a for all i. If each R_i is level
    a_i for H_i, then the intersection of the R_i is level a for the union of the H_i.
- alias: "theorem_2"
  label: "Theorem 2"
  grade: "regularity"
  back_translation: |
    Setting: a parameter set Theta, a sample space, and a probability measure P_theta for each
    theta. A test is its rejection region R. 'R is level a for H' means P_theta(R) <= a for every
    theta in H. 'R has size a for H' means a is the least upper bound of {P_theta(R) : theta in H}
    (need not be attained).
    Let I be finite, every R_j measurable, a a real, and i a fixed index. Suppose R_i has size a
    for H_i; every R_j with j != i is level a for H_j; and there is a sequence th_l in H_i with
    P_{th_l}(R_i) -> a and, for every j != i, P_{th_l}(R_j) -> 1. Then the intersection of all R_j
    has size exactly a for the union of all H_j.
- alias: "theorem_2_max"
  label: "Theorem 2"
  grade: "regularity"
  back_translation: |
    Setting: a parameter set Theta, a sample space, and a probability measure P_theta for each
    theta. A test is its rejection region R. 'R is level a for H' means P_theta(R) <= a for every
    theta in H. 'R has size a for H' means a is the least upper bound of {P_theta(R) : theta in H}
    (need not be attained).
    Let I be finite, every R_j measurable, each R_j level a_j for H_j, and i an index with a_j <=
    a_i for all j. Suppose a sequence th_l in H_i has P_{th_l}(R_i) -> a_i and P_{th_l}(R_j) -> 1
    for every j != i. Then the intersection of the R_j has size a_i for the union of the H_j.
- alias: "theorem_2_redundant"
  label: "Theorem 2"
  grade: "side result"
  back_translation: |
    Setting: a parameter set Theta, a sample space, and a probability measure P_theta for each
    theta. A test is its rejection region R. 'R is level a for H' means P_theta(R) <= a for every
    theta in H. 'R has size a for H' means a is the least upper bound of {P_theta(R) : theta in H}
    (need not be attained).
    Let R be level a for H, and suppose some sequence th_l in H has P_{th_l}(R) -> a. Then R has
    size a for H.
- alias: "eq_7"
  label: "Equation (7)"
  grade: "matched"
  back_translation: |
    Model: a probability space (Om, mu) carries, for each coordinate j, measurable real Z_j and
    W_j with W_j > 0 everywhere; their joint law is arbitrary. The parameter is (delta, sigma),
    two real vectors. P_(delta,sigma) is the law of the data x_j = (d_j, s_j) = (delta_j + sigma_j
    Z_j, sigma_j W_j). Lower test j rejects when (d_j - thL_j)/s_j > cL_j; upper test j rejects
    when (d_j - thU_j)/s_j < -cU_j. Lower null j is {all
    sigma_k > 0 and delta_j <= thL_j}; upper null j is {all
    sigma_k > 0 and delta_j >= thU_j}. Level and size are as usual (size = supremum of rejection
    probability over the null).
    This alias is a definition, not a theorem. It is the family of rejection regions indexed by
    (j, lower/upper): (j, lower) = {x : cL_j < (d_j - thL_j)/s_j} and (j, upper) = {x : (d_j -
    thU_j)/s_j < -cU_j}. The two-one-sided-tests region is the intersection over all of them.
- alias: "sec_2_1_tost_size"
  label: "Section 2.1, size of the TOST"
  grade: "regularity"
  back_translation: |
    One coordinate: a probability space (Om, mu) carries measurable real Z and W with W > 0
    everywhere. The parameter is (delta, sigma) and the data are (d, s) = (delta + sigma Z, sigma
    W). The null is {sigma > 0 and (delta <= thL or
    delta >= thU)}, with thL < thU. Size is the supremum of the rejection probability over the
    null.
    Suppose Z is standard normal and independent of W, and mu(Z/W > t) = mu(Z/W < -t) = a. Then
    the region {t < (d - thL)/s and (d - thU)/s < -t} has size exactly a for the null, and its
    probability is strictly below a at every point of the null.
- alias: "sec_4_1"
  label: "Section 4.1"
  grade: "matched"
  back_translation: |
    Model: a probability space (Om, mu) carries, for each coordinate j, measurable real Z_j and
    W_j with W_j > 0 everywhere; their joint law is arbitrary. The parameter is (delta, sigma),
    two real vectors. P_(delta,sigma) is the law of the data x_j = (d_j, s_j) = (delta_j + sigma_j
    Z_j, sigma_j W_j). Lower test j rejects when (d_j - thL_j)/s_j > cL_j; upper test j rejects
    when (d_j - thU_j)/s_j < -cU_j. Lower null j is {all
    sigma_k > 0 and delta_j <= thL_j}; upper null j is {all
    sigma_k > 0 and delta_j >= thU_j}. Level and size are as usual (size = supremum of rejection
    probability over the null).
    One coordinate. For any pivot (Z, W) with W > 0, any thL < thU, and any t and a with
    mu(Z/W > t) = mu(Z/W < -t) = a, the intersection of the two one-sided tests has size exactly a
    for {sigma > 0, delta <= thL or
    delta >= thU}.
- alias: "sec_4_1_general"
  label: "Section 4.1"
  grade: "matched"
  back_translation: |
    Model: a probability space (Om, mu) carries, for each coordinate j, measurable real Z_j and
    W_j with W_j > 0 everywhere; their joint law is arbitrary. The parameter is (delta, sigma),
    two real vectors. P_(delta,sigma) is the law of the data x_j = (d_j, s_j) = (delta_j + sigma_j
    Z_j, sigma_j W_j). Lower test j rejects when (d_j - thL_j)/s_j > cL_j; upper test j rejects
    when (d_j - thU_j)/s_j < -cU_j. Lower null j is {all
    sigma_k > 0 and delta_j <= thL_j}; upper null j is {all
    sigma_k > 0 and delta_j >= thU_j}. Level and size are as usual (size = supremum of rejection
    probability over the null).
    Finitely many coordinates, thL_j < thU_j for all j, any critical values cL, cU. Let the level
    of (j, lower) be mu(Z_j/W_j > cL_j) and of (j, upper) be mu(Z_j/W_j < -cU_j), and let i0 be a
    test of maximal level. Then the intersection of all 2|J| one-sided regions has size exactly
    the level of i0 for the union of all the one-sided nulls.
- alias: "eq_8_interval"
  label: "Equation (8)"
  grade: "regularity"
  back_translation: |
    For reals thL, thU, d, s > 0 and t >= 0: (t < (d - thL)/s and (d - thU)/s < -t) if and only if
    the closed interval [d - t s, d + t s] is contained in the open interval (thL, thU).
- alias: "eq_8"
  label: "Equation (8)"
  grade: "matched"
  back_translation: |
    For all reals thL, thU, t, d and s > 0: (t < (d - thL)/s and (d - thU)/s < -t) if and only if
    (thL < d - t s and d + t s < thU).
- alias: "theorem_3"
  label: "Theorem 3"
  grade: "matched"
  back_translation: |
    Setting: a parameter set Theta, a sample space, and a probability measure P_theta for each
    theta. A test is its rejection region R. 'R is level a for H' means P_theta(R) <= a for every
    theta in H. 'R has size a for H' means a is the least upper bound of {P_theta(R) : theta in H}
    (need not be attained).
    For each theta let A(theta) be a subset of the sample space with P_theta(A(theta)) >= 1 - a.
    Then for every theta, P_theta{x : theta belongs to the set {theta' : x in A(theta')}} >= 1 -
    a.
- alias: "theorem_3_duality"
  label: "Theorem 3"
  grade: "regularity"
  back_translation: |
    P_theta are probability measures on a sample space, indexed by theta. For each theta let
    A(theta) be a measurable set whose complement has P_theta-probability at most a. Then C(x) =
    {theta : x is not in the complement of A(theta)} has, for every theta, a measurable coverage
    event {x : theta in C(x)} of P_theta-probability at least 1 - a.
- alias: "theorem_4"
  label: "Theorem 4"
  grade: "regularity"
  back_translation: |
    Setting: a parameter set Theta, a sample space, and a probability measure P_theta for each
    theta. A test is its rejection region R. 'R is level a for H' means P_theta(R) <= a for every
    theta in H. 'R has size a for H' means a is the least upper bound of {P_theta(R) : theta in H}
    (need not be attained).
    Let C map each sample point to a subset of Theta, with {x : theta in C(x)} measurable for
    every theta and P_theta(theta in C(X)) >= 1 - a for every theta. Then for every Theta0 subset
    of Theta, the region {x : C(x) and Theta0 are disjoint} is level a for Theta0.
- alias: "eq_16"
  label: "Equation (16)"
  grade: "regularity"
  back_translation: |
    C(d,s) = [min(0, d - t s), max(0, d + t s)], a closed interval of reals.
    For all reals thL < 0 < thU, t, d and
    s > 0: (t < (d - thL)/s and (d - thU)/s < -t) if and only if C(d,s) is contained in the open
    interval (thL, thU).
- alias: "eq_16_coverage_pos"
  label: "Equation (16)"
  grade: "matched"
  back_translation: |
    C(d,s) = [min(0, d - t s), max(0, d + t s)], a closed interval of reals.
    On a probability space (Om, mu) with measurable Z, W and W > 0: for every sigma > 0, delta > 0
    and real t, mu{delta in C(delta + sigma Z, sigma W)} = 1 - mu(Z/W < -t).
- alias: "eq_16_coverage_neg"
  label: "Equation (16)"
  grade: "matched"
  back_translation: |
    C(d,s) = [min(0, d - t s), max(0, d + t s)], a closed interval of reals.
    In the same setting, for every sigma > 0, delta < 0 and real t, mu{delta in C(delta + sigma Z,
    sigma W)} = 1 - mu(Z/W > t).
- alias: "eq_16_coverage_zero"
  label: "Equation (16)"
  grade: "matched"
  back_translation: |
    C(d,s) = [min(0, d - t s), max(0, d + t s)], a closed interval of reals.
    On any probability space, for any functions Z, W and any reals sigma, t: mu{0 in C(0 + sigma
    Z, sigma W)} = 1.
- alias: "eq_16_eq_8"
  label: "Equation (16)"
  grade: "matched"
  back_translation: |
    C(d,s) = [min(0, d - t s), max(0, d + t s)], a closed interval of reals.
    If d - t s <= 0 <= d + t s then C(d,s) = [d - t s, d + t s].
- alias: "eq_16_pos"
  label: "Equation (16)"
  grade: "regularity"
  back_translation: |
    C(d,s) = [min(0, d - t s), max(0, d + t s)], a closed interval of reals.
    If 0 < d - t s and 0 <= t s then C(d,s) = [0, d + t s].
- alias: "eq_16_neg"
  label: "Equation (16)"
  grade: "regularity"
  back_translation: |
    C(d,s) = [min(0, d - t s), max(0, d + t s)]. If d + t s < 0 and 0 <= t s then C(d,s) = [d - t
    s, 0].
- alias: "eq_18_19"
  label: "Equations (18)–(19)"
  grade: "matched"
  back_translation: |
    C(d,s) = [min(0, d - t s), max(0, d + t s)], a closed interval of reals. I(d,s) = {th0 : (th0
    >= 0 and (d - th0)/s >= -t) or (th0 < 0 and (d - th0)/s <= t)}.
    For all reals t, d, s > 0 and th0 != 0: th0 is in I(d,s) if and only if th0 is in C(d,s).
- alias: "eq_18_19_zero"
  label: "Equations (18)–(19)"
  grade: "matched"
  back_translation: |
    I(d,s) = {th0 : (th0 >= 0 and (d - th0)/s >= -t) or (th0 < 0 and (d - th0)/s <= t)}.
    For all reals t, d, s > 0: 0 is in I(d,s) if and only if 0 <= d + t s.
- alias: "eq_18_19_coverage"
  label: "Equations (18)–(19)"
  grade: "matched"
  back_translation: |
    I(d,s) = {th0 : (th0 >= 0 and (d - th0)/s >= -t) or (th0 < 0 and (d - th0)/s <= t)}.
    With (Om, mu) a probability space, Z, W measurable, W > 0, sigma > 0 and t real: mu{0 in
    I(sigma Z, sigma W)} = 1 - mu(Z/W < -t). (True parameter delta = 0.)
- alias: "eq_18_19_coverage_ne"
  label: "Equations (18)–(19)"
  grade: "matched"
  back_translation: |
    I(d,s) = {th0 : (th0 >= 0 and (d - th0)/s >= -t) or (th0 < 0 and (d - th0)/s <= t)} and C(d,s)
    = [min(0, d - t s), max(0, d + t s)].
    With W > 0, sigma > 0, any real t and delta != 0: mu{delta in I(delta + sigma Z, sigma W)} =
    mu{delta in C(delta + sigma Z, sigma W)}.
- alias: "theorem_5"
  label: "Theorem 5"
  grade: "regularity"
  back_translation: |
    P_theta are probability measures indexed by theta. Let g be a real function of theta and L, U
    real functions of the data with {L <= g(theta)} measurable. If P_theta(g(theta) <=
    U) >= 1 - a1 and P_theta(L <=
    g(theta)) >= 1 - a2 for all theta, then for all theta, P_theta(L <= g(theta) <=
    U) >= 1 - (a1 + a2).
- alias: "eq_21"
  label: "Equation (21)"
  grade: "matched"
  back_translation: |
    Model: a probability space (Om, mu) carries, for each coordinate j, measurable real Z_j and
    W_j with W_j > 0 everywhere; their joint law is arbitrary. The parameter is (delta, sigma),
    two real vectors. P_(delta,sigma) is the law of the data x_j = (d_j, s_j) = (delta_j + sigma_j
    Z_j, sigma_j W_j). Lower test j rejects when (d_j - thL_j)/s_j > cL_j; upper test j rejects
    when (d_j - thU_j)/s_j < -cU_j. Lower null j is {all
    sigma_k > 0 and delta_j <= thL_j}; upper null j is {all
    sigma_k > 0 and delta_j >= thU_j}. Level and size are as usual (size = supremum of rejection
    probability over the null).
    One coordinate, thL < thU. Let
    mu(Z/W > t2) = a2 and mu(Z/W < -t1) = a1. Then the region {t2 < (d - thL)/s and (d - thU)/s <
    -t1} has size max(a1, a2) for {sigma > 0, delta <= thL or
    delta >= thU}.
- alias: "eq_21_interval"
  label: "Equation (21)"
  grade: "regularity"
  back_translation: |
    For reals thL, thU, d, s > 0 and t1 + t2 >= 0: (t2 < (d - thL)/s and (d - thU)/s < -t1) if and
    only if the closed interval [d - t2 s, d + t1 s] is contained in the open interval (thL, thU).
- alias: "eq_21_unique"
  label: "Equation (21)"
  grade: "matched"
  back_translation: |
    One coordinate: a probability space (Om, mu) carries measurable real Z and W with W > 0
    everywhere. The parameter is (delta, sigma) and the data are (d, s) = (delta + sigma Z, sigma
    W). The null is {sigma > 0 and (delta <= thL or
    delta >= thU)}, with thL < thU. Size is the supremum of the rejection probability over the
    null.
    Let mu(Z/W > t2) = a2, mu(Z/W < -t1) = a1 and a1 + a2 = 2a. The region {t2 < (d - thL)/s and
    (d - thU)/s < -t1} has size a for the null if and only if a1 = a and a2 = a.
- alias: "eq_21_near_2alpha"
  label: "Equation (21)"
  grade: "matched"
  back_translation: |
    One coordinate: a probability space (Om, mu) carries measurable real Z and W with W > 0
    everywhere. The parameter is (delta, sigma) and the data are (d, s) = (delta + sigma Z, sigma
    W). The null is {sigma > 0 and (delta <= thL or
    delta >= thU)}, with thL < thU. Size is the supremum of the rejection probability over the
    null.
    Let mu(Z/W > t2) = a2, mu(Z/W < -t1) = a1, a1 + a2 = 2a and a1 <= a. The region {t2 < (d -
    thL)/s and (d - thU)/s < -t1} has size 2a - a1 for the null.
- alias: "eq_24"
  label: "Equation (24)"
  grade: "regularity"
  back_translation: |
    The data are n i.i.d. vectors x_1, ..., x_n in R^k from the normal law with mean m and
    covariance Sigma, positive definite. xbar is the sample mean and S = sum_i (x_i - xbar)(x_i -
    xbar)'.
    Let n >= 2, Sighat = S/(n - 1), and let t satisfy P(T > t) = a for T Student t with n - 1
    degrees of freedom. Let C(xbar, Sighat) = {th : th'th/sqrt(th'Sighat th/n) <
    th'xbar/sqrt(th'Sighat th/n) + t}, with x/0 = 0. If m != 0 then P(m in C(xbar, Sighat)) = 1 -
    a. If t > 0 then P(m in C(xbar, Sighat)) >= 1 - a for every m, including 0.
- alias: "eq_24_inversion"
  label: "Equation (24)"
  grade: "matched"
  back_translation: |
    For real n and t, vectors p1 and th, and a matrix p2 (with x/0 = 0): -t < th'(p1 -
    th)/sqrt(th'p2 th/n) if and only if th'th/sqrt(th'p2 th/n) < th'p1/sqrt(th'p2 th/n) + t.
- alias: "sec_4_2_alpha_star"
  label: "Section 4.2, α* threshold"
  grade: "counterexample"
  back_translation: |
    alpha*(r) is defined as (integral of sin(x)^(r-1) over [3 pi/4, pi]) / (integral of
    sin(x)^(r-1) over [0, pi]), with r a natural number.
    alpha*(4) > 1/20.
- alias: "sec_4_2_alpha_star_value"
  label: "Section 4.2, α* threshold"
  grade: "side result"
  back_translation: |
    alpha*(r) is defined as (integral of sin(x)^(r-1) over [3 pi/4, pi]) / (integral of
    sin(x)^(r-1) over [0, pi]), with r a natural number.
    alpha*(4) = 1/2 - 5 sqrt(2)/16.
- alias: "sec_4_2_alpha_star_five"
  label: "Section 4.2, α* threshold"
  grade: "side result"
  back_translation: |
    alpha*(r) is defined as (integral of sin(x)^(r-1) over [3 pi/4, pi]) / (integral of
    sin(x)^(r-1) over [0, pi]), with r a natural number.
    alpha*(5) < 1/20.
- alias: "eq_27_counterexample"
  label: "Equation (27)"
  grade: "counterexample"
  back_translation: |
    Let Delta > 0, du < 0 and v^2 - (du -
    Delta)^2 > 0. Put q = du (v^2 - Delta^2)/(v^2 + 2 du Delta - Delta^2). Then q < 0, and
    du/sqrt(v^2 - (du - Delta)^2) = -q/sqrt(v^2 - (q - Delta)^2) is false.
- alias: "eq_27_corrected"
  label: "Equation (27)"
  grade: "repair"
  back_translation: |
    Let Delta > 0, du <= 0 and v^2 - (du -
    Delta)^2 > 0. Put q = du (v^2 - Delta^2)/(v^2 + 2 du Delta - Delta^2) and e = -q. Then e >= 0,
    v^2 - (e - Delta)^2 > 0, and du/sqrt(v^2 - (du - Delta)^2) = -e/sqrt(v^2 - (e - Delta)^2).
    Every dl with v^2 - (dl - Delta)^2 > 0 that satisfies this equation in place of e equals e.
- alias: "sec_4_3_t1star"
  label: "Section 4.3, T₁*/T₂* test"
  grade: "weaker"
  back_translation: |
    m, n, S are positive reals, x and delta any reals. Put A = 1/m + delta^2/n, B = 1/m + 1/n.
    x/(S sqrt(B)) = [x/(S sqrt(A))] * sqrt((n + m delta^2)/(n + m)).
- alias: "sec_4_3_t1star_gt"
  label: "Section 4.3, T₁*/T₂* test"
  grade: "weaker"
  back_translation: |
    m, n, S are positive reals, x and delta any reals. Put A = 1/m + delta^2/n, B = 1/m + 1/n.
    For any real t: t < x/(S sqrt(B)) iff t sqrt((n+m)/(n + m delta^2)) < x/(S sqrt(A)).
    Since x is any real, replacing x by -x gives the mirror form for a statistic below -t.
- alias: "sec_4_3_scale_gt"
  label: "Section 4.3, T₁*/T₂* test"
  grade: "side result"
  back_translation: |
    For positive reals m, n and 0 <= delta < 1: sqrt((n + m)/(n + m
    delta^2)) > 1.
- alias: "sec_4_3_scale_lt"
  label: "Section 4.3, T₁*/T₂* test"
  grade: "side result"
  back_translation: |
    For positive reals m, n and delta > 1: sqrt((n + m)/(n + m delta^2)) < 1.
- alias: "eq_22_law"
  label: "Equation (22)"
  grade: "side result"
  back_translation: |
    The data are n i.i.d. vectors x_1, ..., x_n in R^k from the normal law with mean m and
    covariance Sigma, positive definite. xbar is the sample mean and S = sum_i (x_i - xbar)(x_i -
    xbar)'.
    Let n >= 3, l != 0 and l'm = 0. With T_l = l'xbar/sqrt(l'S l/(n(n - 2))), the variable T_l
    sqrt((n - 1)/(n - 2)) has the Student t law with n - 1 degrees of freedom.
- alias: "eq_22_size"
  label: "Equation (22)"
  grade: "repair"
  back_translation: |
    The data are n i.i.d. vectors x_1, ..., x_n in R^k from the normal law with mean m and
    covariance Sigma, positive definite. xbar is the sample mean and S = sum_i (x_i - xbar)(x_i -
    xbar)'.
    Here k = 2, m = (mT, mR), and T_l = l'xbar/sqrt(l'S l/(n(n - 2))). Let n >= 3, dL < dU, lL =
    (1, -dL), lU = (1, -dU). The null is the set of (m, Sigma) with Sigma positive definite, mR >
    0, and lL'm <= 0 or
    lU'm >= 0. T is Student t with n - 1 degrees of freedom.
    For every real c, the test that rejects when T_{lL} > c and T_{lU} < -c has size exactly
    P(T > c sqrt((n - 1)/(n - 2))).
- alias: "eq_22_counterexample"
  label: "Equation (22)"
  grade: "counterexample"
  back_translation: |
    The data are n i.i.d. vectors x_1, ..., x_n in R^k from the normal law with mean m and
    covariance Sigma, positive definite. xbar is the sample mean and S = sum_i (x_i - xbar)(x_i -
    xbar)'.
    Here k = 2, m = (mT, mR), and T_l = l'xbar/sqrt(l'S l/(n(n - 2))). Let n >= 3, dL < dU, lL =
    (1, -dL), lU = (1, -dU). The null is the set of (m, Sigma) with Sigma positive definite, mR >
    0, and lL'm <= 0 or
    lU'm >= 0. T is Student t with n - 1 degrees of freedom.
    Let c > 0 and P(T > c) = a. The test that rejects when T_{lL} > c and T_{lU} < -c has size b
    for some b < a, and it does not have size a.
- alias: "eq_22_corrected"
  label: "Equation (22)"
  grade: "repair"
  back_translation: |
    The data are n i.i.d. vectors x_1, ..., x_n in R^k from the normal law with mean m and
    covariance Sigma, positive definite. xbar is the sample mean and S = sum_i (x_i - xbar)(x_i -
    xbar)'.
    Here k = 2, m = (mT, mR), and T_l = l'xbar/sqrt(l'S l/(n(n - 2))). Let n >= 3, dL < dU, lL =
    (1, -dL), lU = (1, -dU). The null is the set of (m, Sigma) with Sigma positive definite, mR >
    0, and lL'm <= 0 or
    lU'm >= 0. T is Student t with n - 1 degrees of freedom.
    Let P(T > c) = a and c' = c / sqrt((n - 1)/(n - 2)). The test that rejects when T_{lL} > c'
    and T_{lU} < -c' has size exactly a.
- alias: "sec_6_1"
  label: "Section 6.1"
  grade: "matched"
  back_translation: |
    Model: a probability space (Om, mu) carries, for each coordinate j, measurable real Z_j and
    W_j with W_j > 0 everywhere; their joint law is arbitrary. The parameter is (delta, sigma),
    two real vectors. P_(delta,sigma) is the law of the data x_j = (d_j, s_j) = (delta_j + sigma_j
    Z_j, sigma_j W_j). Lower test j rejects when (d_j - thL_j)/s_j > cL_j; upper test j rejects
    when (d_j - thU_j)/s_j < -cU_j. Lower null j is {all
    sigma_k > 0 and delta_j <= thL_j}; upper null j is {all
    sigma_k > 0 and delta_j >= thU_j}. Level and size are as usual (size = supremum of rejection
    probability over the null).
    Exactly two coordinates, thL_j < thU_j. Let t_1, t_2 and a be reals with
    mu(Z_j/W_j > t_j) = a and mu(Z_j/W_j < -t_j) = a for both j. Then the intersection of the four
    one-sided regions (critical value t_j on both sides of coordinate j) has size exactly a for
    the union of the four one-sided nulls.
- alias: "sec_6_2_not_size"
  label: "Section 6.2"
  grade: "counterexample"
  back_translation: |
    A probability space carries measurable Z, W > 0 and V, with Z/W independent of V. The
    parameter is (delta, sigma, kappa) and the data are (d, s, f) = (delta + sigma Z, sigma W,
    kappa V). The null is {sigma > 0, kappa > 0, and (delta <= thL or
    delta >= thU or kappa <= kL or
    kappa >= kU)}, with 0 < kL < kU. The test rejects when t < (d - thL)/s, (d - thU)/s < -t, fU <
    f/kL and f/kU < fL, with fL,
    fU > 0. Suppose P(Z/W > t) = P(Z/W < -t) =
    P(V > fU) = P(V < fL) = a.
    If V has the F law with d1, d2 > 0 degrees of freedom, the test does not have size a for the
    null.
- alias: "sec_6_2_level_lt"
  label: "Section 6.2"
  grade: "counterexample"
  back_translation: |
    A probability space carries measurable Z, W > 0 and V, with Z/W independent of V. The
    parameter is (delta, sigma, kappa) and the data are (d, s, f) = (delta + sigma Z, sigma W,
    kappa V). The null is {sigma > 0, kappa > 0, and (delta <= thL or
    delta >= thU or kappa <= kL or
    kappa >= kU)}, with 0 < kL < kU. The test rejects when t < (d - thL)/s, (d - thU)/s < -t, fU <
    f/kL and f/kU < fL, with fL,
    fU > 0. Suppose P(Z/W > t) = P(Z/W < -t) =
    P(V > fU) = P(V < fL) = a.
    If P(x < V <
    y) > 0 whenever 0 < x < y, there is b < a such that the test rejects with probability at most
    b at every point of the null.
- alias: "sec_6_2_variance"
  label: "Section 6.2"
  grade: "side result"
  back_translation: |
    V is a measurable real variable with P(x < V <
    y) > 0 whenever 0 < x < y, 0 < kL < kU, fL,
    fU > 0, and P(V > fU) = P(V < fL) = a. Then there is b < a such that P(fU < kappa V/kL and
    kappa V/kU < fL) <= b for every
    kappa > 0 with kappa <= kL or
    kappa >= kU.
- alias: "sec_6_2_counterexample"
  label: "Section 6.2"
  grade: "side result"
  back_translation: |
    Parameter set {true, false}; under both parameters the datum is one fair coin flip. For each
    b, the test rejecting when the flip equals b has size 1/2 for the null {b}. The intersection
    of the two tests (empty) has size 0 for the union of the two nulls (both parameters).
- alias: "sec_6_2_level"
  label: "Section 6.2"
  grade: "repair"
  back_translation: |
    Setting: a parameter set Theta, a sample space, and a probability measure P_theta for each
    theta. A test is its rejection region R. 'R is level a for H' means P_theta(R) <= a for every
    theta in H. 'R has size a for H' means a is the least upper bound of {P_theta(R) : theta in H}
    (need not be attained).
    Same declaration as theorem_1: if every R_i is level a for H_i, then the intersection of the
    R_i is level a for the union of the H_i.
- alias: "eq_26"
  label: "Equation (26)"
  grade: "regularity"
  back_translation: |
    For a1, a2 in [0, 1]: max(a1, a2) <= 1 - (1 - a1)(1 - a2).
- alias: "eq_26_union"
  label: "Equation (26)"
  grade: "side result"
  back_translation: |
    A and B are independent events, B measurable, with P(A) <= a1 <= 1 and P(B) <= a2 <= 1. Then
    P(A or B) <= 1 - (1 - a1)(1 - a2).
```

## Proof sketches

```yaml
- label: "Theorem 1"
  sketch: |
    A point of the union null lies in some Θᵢ, and the intersection of the rejection regions is
    contained in Rᵢ, so monotonicity of measure bounds its probability by the level of test i
    (`iut_isLevel_max`, used by `isLevel_iut`). No measurability, finiteness, or joint law is used.
- label: "Theorem 2"
  sketch: |
    The upper bound is Theorem 1. For the lower bound, `real_iInter_ge` (a Bonferroni inequality
    that keeps Rᵢ whole) gives P(⋂ Rⱼ) ≥ P(Rᵢ) − Σ_{j≠i} (1 − P(Rⱼ)), whose limit along θₗ is the
    level of test i, so no smaller number bounds the rejection probability (`iut_isSize_max`;
    `isSize_iut_of_tendsto` is the equal-level case). The one-test version
    `IsLevel.isSize_of_tendsto` shows that the printed hypothesis "Rᵢ is size α" follows from level
    α and the limit.
- label: "Equation (7)"
  sketch: |
    This is a definition: `tostTests` is the family of one-sided rejection regions TL > cL and
    TU < −cU, one pair for each coordinate, and the TOST is their intersection. Nothing is proved
    about it under this label.
- label: "Section 2.1, size of the TOST"
  sketch: |
    Size: each one-sided test has rejection probability at most the pivot tail probability on its null and
    exactly that at its boundary (`lower_le`, `lower_eq`, and the upper versions), and Theorem 2 applies
    along σ = 1/(l + 1) with δ on one boundary (`tost_size`). Strict inequality: at a null point with
    δ ≤ θL the rejection event lies in {Z/W > t}. It misses the event {Z > M, W < m}, which also lies in
    {Z/W > t} when M is large, because there the upper test accepts. By independence and the normal tails
    that event has positive probability (`real_lt_of_indep`, `tost_real_lt`). The case δ ≥ θU is the mirror
    image, and `tost_size_and_real_lt_gaussian` combines the two.
- label: "Section 4.1"
  sketch: |
    `tost_isSize` shows that the intersection of all one-sided tests has size equal to the largest
    of their levels: Theorem 1 gives the bound, and Theorem 2 gives sharpness along σ → 0 at the
    boundary of the test with the largest level, with every other coordinate at the midpoint of its
    equivalence interval. `tost_size` is the case of one coordinate and two tests of level α. The
    pivot law is arbitrary with W > 0, not only Student's t.
- label: "Equation (8)"
  sketch: |
    Clearing the denominator SE > 0 in TL > t and TU < −t gives θL < D − t SE and D + t SE < θU
    (`tost_iff_lt_lt`). For t ≥ 0 the interval is nonempty, so this is containment of
    [D − t SE, D + t SE] in (θL, θU) (`tost_iff_Icc_subset`, from `two_critical_iff_Icc_subset`).
- label: "Theorem 3"
  sketch: |
    The event that θ belongs to {θ' : x ∈ A(θ')} is by definition the event x ∈ A(θ), so the
    coverage bound is the hypothesis on A(θ) (`coverage_ge_of_acceptance`). For measurable regions the same
    statement is TauCeti's duality of tests and confidence sets (`hasConfidenceCoverage_of_isLevel`).
- label: "Theorem 4"
  sketch: |
    For θ in Θ₀, the event C(X) ∩ Θ₀ = ∅ is contained in the complement of the event θ ∈ C(X),
    whose probability is at most α (`isLevel_of_coverage`). Disjointness of Θ₀ and Θ₁ is not used;
    measurability of the coverage events is assumed.
- label: "Equation (16)"
  sketch: |
    Containment of [min(0, D − t SE), max(0, D + t SE)] in (θL, θU), with θL < 0 < θU, splits into
    the two inequalities of (8) (`tost_iff_ciWithZero_subset`). For δ > 0 the lower end never
    excludes δ, so non-coverage is exactly Z/W < −t; δ < 0 is the mirror case, and 0 always belongs
    (`coverage_ciWithZero_pos`, `coverage_ciWithZero_neg`, `coverage_ciWithZero_zero`). The
    comparisons with (8) evaluate the min and the max (`ciWithZero_eq_Icc`,
    `ciWithZero_eq_of_pos`, `ciWithZero_eq_of_neg`).
- label: "Equations (18)–(19)"
  sketch: |
    `invSet` collects the θ₀ accepted by (18) when θ₀ ≥ 0 and by (19) when θ₀ < 0. A case split on
    the sign of θ₀ ≠ 0 turns membership into membership of (16) (`mem_invSet_iff`). At θ₀ = 0 only
    (18) applies, so 0 is accepted exactly when D + t SE ≥ 0 (`zero_mem_invSet_iff`), which gives
    coverage 1 − P(Z/W < −t) at δ = 0 (`invSet_coverage_zero`). At δ ≠ 0 its coverage is that of (16)
    (`invSet_coverage_eq`).
- label: "Theorem 5"
  sketch: |
    The inequality P(A ∩ B) ≥ P(A) + P(B) − 1 (`real_inter_ge`) is applied to the events
    g(θ) ≤ U and L ≤ g(θ) (`coverage_interval_ge`). The order L ≤ U is not needed.
- label: "Equation (21)"
  sketch: |
    The lower test uses the critical value of level α₂ and the upper test that of level α₁, so
    `tost_isSize`, applied at whichever test has the larger level, gives size max(α₁, α₂)
    (`unequal_tails_size`). Rejection is containment of (21) in (θL, θU) (`two_critical_iff_Icc_subset`).
    Sizes are unique, so with α₁ + α₂ = 2α the size is α only if the maximum is α, which forces
    α₁ = α₂ = α (`unequal_tails_isSize_iff`); for α₁ ≤ α the maximum is 2α − α₁
    (`unequal_tails_size_two_mul_sub`).
- label: "Equation (24)"
  sketch: |
    Splitting θ′(θ̂ − θ) in the numerator turns the acceptance region at θ into membership of θ in (24)
    (`mem_accept24_iff`). The scalars θ′Zᵢ are i.i.d. normal with mean θ′θ (`hasLaw_project`), and
    θ′Σ̂θ is their sample variance (`quadForm_crossProducts`), so the ratio is Student's statistic with
    the t law on n − 1 degrees of freedom (`HasLaw.studentizedMean_gaussianSample`). Symmetry of the t law
    gives coverage 1 − α (`coverage_region24`). At θ = 0 the ratios are read as 0 and the point is always
    covered.
- label: "Section 4.2, α* threshold"
  sketch: |
    `alphaStar r` is the ratio of the integral of sin^(r−1) over (3π/4, π) to that over (0, π). For
    r = 4 the integral of sin³ gives α*(4) = 1/2 − 5√2/16, which exceeds 0.05 because √2 < 1.415
    (`alphaStar_four`, `alphaStar_four_gt`), contradicting the printed claim for r ≥ 4. For r = 5
    the reduction formula gives 1/4 − 2/(3π) < 0.05 (`alphaStar_five`, `alphaStar_five_lt`); that
    the claim holds for every r ≥ 5 is not proved in Lean.
- label: "Equation (27)"
  sketch: |
    On the semicircle v² − Δ² and v² + 2 d_u Δ − Δ² are positive (`arc_num_pos`, `arc_den_pos`), so for
    d_u < 0 the printed quotient is negative, while the display needs d_u and d_l of opposite signs
    (`printedDl_neg_and_not_equalAngle`). For the repair, reflecting the point (d_u, s_u) in the s-axis and
    scaling it by λ = (v² − Δ²)/(v² + 2 d_u Δ − Δ²) lands on the semicircle, which gives d_l = −λ d_u. Any
    solution is such a multiple μ, and the circle equation factors as (μ + 1)(Dμ − K) = 0, with K and D the
    numerator and denominator of λ, so μ = λ (`equalAngle_neg_printedDl`).
- label: "Section 4.3, T₁*/T₂* test"
  sketch: |
    Writing (n + mδ²)/(n + m) as (1/m + δ²/n)/(1/m + 1/n) gives T₁* = T₁ √((n + mδ²)/(n + m))
    (`t1star_eq`), and hence the shifted critical value (`t1star_gt_iff`). The shift factor is above
    1 for 0 ≤ δ < 1 and below 1 for δ > 1 (`t1star_scale_gt_one`, `t1star_scale_lt_one`). The test
    sizes, which need the t law, are not proved.
- label: "Equation (22)"
  sketch: |
    For fixed l, l′X̄ and l′Sl are the mean and residual sum of squares of the normal sample l′xᵢ, so
    T_l √((n − 1)/(n − 2)) is Student's statistic when l′μ = 0 (`chowShaoT_hasLaw`). The printed argument
    gives T_l itself the t law, although it divides by n − 2 a sum of squares with n − 1 degrees of freedom.
    On its null each one-sided test has rejection probability at most P(t > c √((n − 1)/(n − 2))), with
    equality for the lower test at l_L′μ = 0. Along μ = (j + 1)(δL, 1) the upper test's power tends to 1
    (`tendsto_stat_lt`), so Theorem 2 gives the size (`chowShao_isSize`). The t tail is strictly decreasing
    (`studentT_Ioi_lt`), so the size is below P(t > c) (`chowShao_not_isSize`), and rescaling the critical
    value repairs it (`chowShao_corrected_isSize`).
- label: "Section 6.1"
  sketch: |
    This is `tost_isSize` for two coordinates with all four one-sided tests at the same level a
    (`simultaneous_tost_size`): along σ → 0 with one difference on its boundary and the other at the
    midpoint of its interval, three tests have power tending to 1 and the fourth has probability a.
    Taking a = α gives size α, and Westlake's a = α/2 gives size α/2.
- label: "Section 6.2"
  sketch: |
    The variance IUT rejects when κL f_U < κV < κU f_L. For κ in (κL/2, κL] this is an interval of V inside
    {V > f_U} that misses all large values, and for κ ≤ κL/2 it lies in {V > 2 f_U}. Both have probability
    below α, uniformly in κ, because V charges every interval; κ ≥ κU is similar (`varianceIut_le`). At a
    TOST null point with κ > κL, independence bounds the rejection probability by α P(V < κU f_L/κL), which
    is below α (`meanVariance_isLevel_lt`). So the size is below α, where the printed argument needs power
    tending to 1; the F law has full support (`fisher_real_pos`), which gives
    `meanVariance_not_isSize_fisher`. The repair, level α, is Theorem 1 (`isLevel_iut`), and
    `iut_size_counterexample` is a fair-coin illustration.
- label: "Equation (26)"
  sketch: |
    By inclusion and exclusion and independence, P(A ∪ B) = 1 − (1 − P(A))(1 − P(B)), which increases in
    P(A) and P(B) (`liuChow_union_le`). The bound is at least each of α₁ and α₂, so it is at least the level
    max(α₁, α₂) that Theorem 1 gives the combined test (`liuChow_alpha_ge_max`).
```
