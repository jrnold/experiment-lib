# Proof check: Lindon, Sanden & Shirikian, "Rapid Regression Detection in Software Deployments through Sequential Testing" (arXiv:2205.14762)

Lean: `ExperimentLib/Papers/LindonSandenShirikian/` (namespace
`ExperimentLib.LindonSandenShirikian`; the index is
`ExperimentLib.LindonSandenShirikian.Paper`). It has no `sorry`. The axiom check on all 137
`Paper.lean` aliases (100 results and 37 witnesses) shows only `propext`, `Classical.choice` and `Quot.sound`. The glob
`ExperimentLib.Papers.LindonSandenShirikian.+` is in `lakefile.toml`. Python mirror:
`tests/test_exact_lindon_sanden_shirikian.py` (40 tests: exact `Fraction` checks of the band
algebra, Corollary 3.3, the §3.2.6 equivalences including the quantile-band bullet, the order
statistics after eq. (7), and eq. (23); floating-point checks of the closed forms (6), (12), (13),
(15), (18), and §3.3.1 against bisection for the root, the root for unequal sample sizes, the union
bound behind (17), the Howard–Ramdas level range, the comparison of (19) with (18), and the stopping
sample size of §3.3.3; and the exact size of the printed eq. (12) rule from the Gnedenko–Korolyuk
law). Linear: JRN-686, JRN-714.

Source. arXiv:2205.14762v2 (22 June 2022), published at KDD '22, DOI 10.1145/3534678.3539099
(Zotero `P77CJNPZ`). The LaTeX, PDF and a text extraction are in
`~/data/experiment-lib/papers/2205.14762/`. The licence is the arXiv non-exclusive
distribution licence 1.0, so the paper is ineligible for formal-papers. Equation numbers follow the
PDF: (1)–(22) in Section 3, (23) in Appendix A, (24)–(25) in Appendix B (the proof of Theorem 3.4)
and (26)–(28) in Appendix D. For finding 4 I read the statement of Howard & Ramdas's (2022)
Theorem 2 in arXiv:1906.09712v5 (PDF in `~/data/experiment-lib/papers/1906.09712/`), not its proof. I did not read Massart (1990), Darling & Robbins
(1968), Szörényi et al. (2015) or Hadar & Russell (1969).

Read from: LaTeX source (`src/main.tex`, arXiv v2). This backfill read it on 2026-12-24 to write the
paper outline. How the original check read the paper is unrecorded.

## Summary

The paper builds every test from confidence bands on the two distribution functions: the DKW band
for fixed `n`, and a time-uniform band (Szörényi et al. 2015; Howard & Ramdas 2022) for continuous
monitoring. There are no martingales, mixtures or Bayes factors. Each guarantee is one event of
probability at least `1 − α` (both bands hold, at one `n` or at every `n`), followed by
deterministic band algebra, and the formalization has the same shape: `Bands.lean` is the algebra,
`Probability.lean` and `Sequential.lean` add the DKW and time-uniform hypotheses, `IID.lean` proves
the DKW hypothesis for i.i.d. data from PaperLib's proof of Massart's inequality, and the running
minimum (21) is shown anytime valid in the sense of Johari et al. (2022) by reusing
`ExperimentLib/Statistics/Sequential/AlwaysValid.lean`.

The tests are right. Proposition 3.1, Corollary 3.2, Theorem 3.4, Corollary 3.5, the two-sided test
of §3.2.6 (which needs no Bonferroni correction), the sandwich (13), the sample size (15), Darling
and Robbins's radius (17), Szörényi et al.'s radius (18), the sequential p-values (20) and (21), the
one-sided rows of Table 1, the band (23) on `|d|`, and the confidence sequences (26)–(27) all hold.
With Howard and Ramdas's radius (19), which the paper adopts, the sequential results are proved for
levels below about `0.51` (finding 4) and rest on Howard and Ramdas's theorem, which is cited and not
proved here.

The lower confidence bound for `‖F_b − F_a‖∞` is wrong (moderate). Corollary 3.3 prints
`l = max(|inf d^u|, |sup d^l|)`; the correct bound is `max(0, sup d^l, −inf d^u)`. For fixed
sample sizes the printed `l` is positive for every sample at all but finitely many `α`, so the
interval never covers `‖d‖∞ = 0`, and Table 1's rule "reject `A =ᵈ B` if `l > 0`" rejects every
A/A test. The text describes the correct rule twice, so this looks like a slip in the formula, but
it propagates to §3.2.6, Table 1, and eq. (28). Three slips are minor: the closed-form p-value (12)
is half the root of (11); the sequential closed form in §3.3.1 has `3624` where the root has
`3224 = 2 · 1612`; and Howard and Ramdas's radius (19) is used at levels above the
`α ≤ 1612e^{−35/4} ≈ 0.2554` their theorem allows. The rest are nits and remarks: Appendix B claims
a nonempty set that can be empty (the p-value is `min(1, root)`), (19) is called tighter than (18)
but is wider for `n ≤ 186` at `α = 0.05`, eq. (22) has an index typo, and the root of (11) has a
closed form for unequal sample sizes, where the paper says it must be found numerically.

## Paper outline

<!-- Backfilled on 2026-12-24, after the Lean was written. Statements are copied by line range from
src/main.tex (arXiv v2); comment lines are dropped. -->

```yaml
estimand: "The distribution functions F_a and F_b of the two arms: the difference d_{a,b} = F_b - F_a, its supremum, infimum, and sup-norm, and tests of stochastic order and equality in distribution"
settings:
  population:
    random: "one observation A or B from each arm"
    fixed: "the laws F_a and F_b and the loss L"
    law: "A has law F_a and B has law F_b"
    results: ["Section 3.1, stochastic order", "Equation (1)", "Equation (2)", "Equation (3)"]
  fixed-n:
    random: "the two samples, hence the empirical distribution functions and the bands"
    fixed: "F_a, F_b, n_a, n_b, and alpha"
    law: "i.i.d. samples from F_a and from F_b"
    results: ["Equation (4)", "Equation (6)", "Equation (5)", "Equation (7)", "Section 3.2.2, order statistics", "Section 3.2.3, two-sample setting", "Equation (8)", "Proposition 3.1", "Equation (9)", "Corollary 3.2", "Corollary 3.3", "Equation (10)", "Theorem 3.4", "Equation (11)", "Equation (12)", "Equation (13)", "Corollary 3.5", "Equation (14)", "Section 3.2.6, test of A = B", "Section 3.2.6, equivalent statements", "Equation (15)", "Section 3.2.7, tolerance", "Equation (23)", "Equation (24)", "Equation (25)"]
  sequential:
    random: "the two sample streams, the order of arrival, and any stopping time"
    fixed: "F_a, F_b, alpha, and tau"
    law: "i.i.d. observations in each arm, observed at every (n_a, n_b)"
    results: ["Equation (16)", "Equation (17)", "Equation (18)", "Equation (19)", "Equation (20)", "Section 3.3.1, closed form", "Equation (21)", "Section 3.3.2, approximate null", "Table 1", "Section 3.3.3, maximum sample size", "Equation (26)", "Equation (27)", "Equation (28)"]
  renewal:
    random: "the arrival timestamps in each arm"
    fixed: "the renewal distributions G_a, G_b and the current time"
    law: "waiting times i.i.d. from the renewal distribution"
    results: ["Equation (22)"]
  empirical:
    random: "assignment in the canary tests and simulated draws"
    fixed: "the applications and simulation designs"
    law: "randomized canary tests (Section 4) and i.i.d. Gamma streams (Appendix E)"
    results: ["Section 4", "Appendix E"]
results:
  - label: "Section 3.1, stochastic order"
    kind: "definition"
    source: "own"
    statement: |2
      Let $A$ and $B$ be random variables with distributions $F_a$ and $F_b$, respectively. $B$ is said to be stochastically less than or equal to $A$, written $B\preccurlyeq A$, if $F_b(x) \geq F_a(x)$ $\forall x \in \mathcal{X}$. If, in addition, $F_b(x) > F_a(x)$ for some $x \in \mathcal{X}$, then $B$ is said to be \textit{strictly} stochastically less than $A$. This condition is also known as first-order stochastic dominance. The practical significance behind stochastic ordering is that $B \preccurlyeq A$ if and only if $\mathbb{E}[L(B)] \leq \mathbb{E}[L(A)]$ for all non-decreasing loss functions $L$ \cite{stochasticdominance}.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (1)"
    kind: "definition"
    source: "own"
    statement: |2
      We have found the concept of \textit{stochastic ordering} helpful in elevating directional comparisons beyond comparisons of the mean. Let $A$ and $B$ denote single observations from arms A and B, respectively. Let $L$ denote a loss function that defines the loss associated with the value of an observation. A developer will then prefer arm B over arm A if
      \begin{equation}
          r_b - r_a = \mathbb{E}[L(B)]-\mathbb{E}[L(A)] \leq 0,
      \end{equation}
      i.e.\ if the expected loss (risk) is lower for arm B than it is for A. If the loss is linear, $L(x) = kx$, the arm with the smaller risk is simply the arm with the smaller mean. As illustrated with \textit{PlayDelay}, however, many practical loss functions are not linear. Increases of $\Delta$ in \textit{PlayDelay} are worse for users with already large values i.e. $L(b+\Delta) - L(b) > L(a+\Delta)-L(a)$ for $b>a$. This implies that the loss function is not linear but convex, and clearly illustrates why defining regressions in terms of the mean alone is insufficient. Fortunately, $r_b \leq r_a $ can be guaranteed for all nondecreasing loss functions $L$ if $B$ is \textit{stochastically less than or equal to} $A$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (2)"
    kind: "definition"
    source: "own"
    statement: |2
      To give a concrete example, let us return to studying the distribution of \textit{PlayDelay} in a canary test. Developers would like to catch ``increases'' in \textit{PlayDelay} in the release candidate, while no action is necessary for ``decreases''. Therefore, our null hypothesis is that observations from arm B are stochastically less than or equal to observations from arm A, $B\preccurlyeq A$, while the alternative is the complement of this, which we can summarize as
      \begin{equation}
          \begin{split}
              H_0: F_b(x)&\geq F_a(x)  \hspace{1cm}\forall x \in \mathcal{X},\\
              H_1: F_b(x) &< F_a(x) \hspace{1cm} \text{for some } x \in \mathcal{X}.\\
          \end{split}
          \label{eq:onesided}
      \end{equation}
      Note that the complement of the null hypothesis is not $A\preccurlyeq B$ as stochastic ordering is only a partial ordering. If the null is indeed rejected, it is the responsibility of the developer to use their judgement.
    inherits: []
    depends_on: ["Section 3.1, stochastic order"]
    readings: []
  - label: "Equation (3)"
    kind: "definition"
    source: "own"
    statement: |2
      In many cases, the release candidate is not expected to have an effect on metrics at all. If the developer does not specify a direction, or one is not available from the application domain, then we test for \textit{any difference in the distribution}

              \begin{equation}
          \begin{split}
              H_0: F_a(x) &= F_b(x) \hspace{1cm}\forall x \in \mathcal{X},\\
              H_1: F_a(x) &\neq F_b(x) \hspace{1cm} \text{for some } x \in \mathcal{X},\\
          \end{split}
          \label{eq:twosided}
      \end{equation}
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (4)"
    kind: "result"
    source: "cited: dvoretzky, massart"
    statement: |2
      Consider first the Dvoretzky–Kiefer–Wolfowitz (DKWM) inequality \cite{dvoretzky, massart}
      \begin{equation}
          \mathbb{P}[\|F_n-F\|_{\infty} > \varepsilon] \leq 2e^{-2n\varepsilon^2},
      \label{eq:dkwinequality}
      \end{equation}
      where $F_n(x)=\frac{1}{n} \sum_{i=1}^{n}1[x_i\leq x]$ is the empirical distribution function and $\|\cdot\|_{\infty}$ is the sup-norm. It follows directly that a confidence band on the distribution function with coverage probability at least $1-\alpha$ can be constructed with
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (6)"
    kind: "definition"
    source: "own"
    statement: |2
      where
      \begin{equation}
      \begin{split}
      F_n^u(\alpha,x) &= \min(1,F_n(x)+\epsilon_n(\alpha)),\\
      F_n^l(\alpha,x) &= \max(0,F_n(x)-\epsilon_n(\alpha)),\\
      \epsilon_n(\alpha) &= \sqrt{\frac{\log \frac{2}{\alpha}}{2n}}
      \end{split}
      \label{eq:dkwepsilon}
      \end{equation}
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (5)"
    kind: "result"
    source: "cited: bickel, example 2.2.4"
    statement: |2
      where $F_n(x)=\frac{1}{n} \sum_{i=1}^{n}1[x_i\leq x]$ is the empirical distribution function and $\|\cdot\|_{\infty}$ is the sup-norm. It follows directly that a confidence band on the distribution function with coverage probability at least $1-\alpha$ can be constructed with
      \begin{equation}
          \mathbb{P}[F_n^l(\alpha , x) \leq F(x) \leq F_n^u(\alpha, x) \,\forall x \in \mathcal{X}] \geq 1-\alpha,
          \label{eq:cdfband}
      \end{equation}
      where
      \begin{equation}
      \begin{split}
      F_n^u(\alpha,x) &= \min(1,F_n(x)+\epsilon_n(\alpha)),\\
      F_n^l(\alpha,x) &= \max(0,F_n(x)-\epsilon_n(\alpha)),\\
      \epsilon_n(\alpha) &= \sqrt{\frac{\log \frac{2}{\alpha}}{2n}}
      \end{split}
      \label{eq:dkwepsilon}
      \end{equation}
      (for details see example 2.2.4.\ from \cite{bickel}).
    inherits: []
    depends_on: ["Equation (4)", "Equation (6)"]
    readings: []
  - label: "Equation (7)"
    kind: "result"
    source: "own"
    statement: |2
       Alternatively, one can construct a confidence band on the quantile function instead, via
      \begin{equation}
          \mathbb{P}[Q_n^{l}(\alpha, p) \leq Q(p) \leq Q_n^u(\alpha, p) \,\forall p \in [0,1]] \geq 1-\alpha,
          \label{eq:quantileband}
      \end{equation}
      where
      \begin{equation*}
      \begin{split}
      Q_n^u(\alpha, p) &= Q_n(p+\epsilon_n(\alpha)),\\
      Q_n^l(\alpha, p) &= Q_n^\rightarrow (p-\epsilon_n(\alpha)),\\
      Q_n(p) &= \sup\lbrace x \in \mathcal{X} : F_n(x) \leq p \rbrace,\\
      Q_n^\rightarrow(p) &=
      \begin{cases}
          \sup\lbrace x \in \mathcal{X} : F_n(x) < p \rbrace&
          \text{if } p > 0\\
          \inf \lbrace x \in \mathcal{X} \rbrace              & \text{otherwise}.
      \end{cases}
      \end{split}
      \end{equation*}
      $Q_n(p)$ is the upper empirical quantile function (the right continuous inverse of the empirical distribution function and equal to the $\lfloor np \rfloor + 1$ order statistic of the data). $Q_n^\rightarrow (p)$ is the lower quantile function (the left continuous inverse of the empirical distribution function and equal to the $\lceil np \rceil$ order statistic of the data), with the definition extended to be  $\inf \lbrace x \in \mathcal{X} \rbrace   $ when $p\leq 0$.
    inherits: []
    depends_on: ["Equation (4)", "Equation (6)"]
    readings:
      - choice: "The true quantile function Q is used but not defined"
        reading: "Q(p) is either inf {x : p <= F(x)} or sup {x : F(x) <= p}; the band is claimed for both"
        evidence: "Q_n and Q_n^\\rightarrow are called the two inverses of F_n (line 303), one of each continuity, and the text does not say which inverse Q is"
      - choice: "The value inf X of Q_n^\\rightarrow at p <= 0"
        reading: "minus infinity when X is the real line"
        evidence: "the metrics are real valued and the text prints the infimum of the whole domain"
  - label: "Section 3.2.2, order statistics"
    kind: "result"
    source: "own"
    statement: |2
      $Q_n(p)$ is the upper empirical quantile function (the right continuous inverse of the empirical distribution function and equal to the $\lfloor np \rfloor + 1$ order statistic of the data). $Q_n^\rightarrow (p)$ is the lower quantile function (the left continuous inverse of the empirical distribution function and equal to the $\lceil np \rceil$ order statistic of the data), with the definition extended to be  $\inf \lbrace x \in \mathcal{X} \rbrace   $ when $p\leq 0$.
    inherits: []
    depends_on: ["Equation (7)"]
    readings:
      - choice: "Which p and which data the order-statistic identities cover"
        reading: "any sample, ties allowed, p in [0, 1) for Q_n and p in (0, 1] for Q_n^\\rightarrow, with X the real line"
        evidence: "outside these ranges the floor or ceiling index is not an order statistic; with repeated values kept in the ordering the identities hold for ties"
  - label: "Section 3.2.3, two-sample setting"
    kind: "assumption"
    source: "own"
    statement: |2
      Suppose one has two sets of i.i.d.\ samples resulting from an A/B test. Let the distribution function, empirical distribution function, sample size and sample from arm A be denoted $F_a$, $F_{n_a}$, $n_a$ and $x_1, x_2, \dots, x_{n_a}$ respectively. Similarly let the distribution function, empirical distribution function, sample size and sample from arm B be denoted $F_b$, $F_{n_b}$ $n_b$ and $y_1, y_2, \dots, y_{n_b}$ respectively. To obtain confidence bands on the distribution functions of arm A \textit{and} arm B that hold simultaneously with probability at least $1-\alpha$, then one can apply a union bound, yielding
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (8)"
    kind: "result"
    source: "own"
    statement: |2
      Suppose one has two sets of i.i.d.\ samples resulting from an A/B test. Let the distribution function, empirical distribution function, sample size and sample from arm A be denoted $F_a$, $F_{n_a}$, $n_a$ and $x_1, x_2, \dots, x_{n_a}$ respectively. Similarly let the distribution function, empirical distribution function, sample size and sample from arm B be denoted $F_b$, $F_{n_b}$ $n_b$ and $y_1, y_2, \dots, y_{n_b}$ respectively. To obtain confidence bands on the distribution functions of arm A \textit{and} arm B that hold simultaneously with probability at least $1-\alpha$, then one can apply a union bound, yielding

      \begin{equation}
      \begin{split}
            \mathbb{P}[
            &F_{n_a}^l(\alpha/2 , x) \leq F_a(x) \leq F_{n_a}^u(\alpha/2, x) \\
            &F_{n_b}^l(\alpha/2 , x) \leq F_b(x) \leq F_{n_b}^u(\alpha/2, x) \\
            &\forall x \in \mathcal{X}] \geq 1-\alpha,
      \end{split}
          \label{eq:twocdfband}
      \end{equation}
      The confidence bands for the quantile functions are handled similarly, and both are illustrated in \ref{fig:dkwdistquants}.
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Equation (5)", "Equation (6)"]
    readings: []
  - label: "Proposition 3.1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{proposition}
      Let the difference between distribution and empirical distribution functions be denoted  $d_{a,b} := F_b - F_a$ and $d_{n_a,n_b} := F_{n_b} - F_{n_a}$, respectively, with $F_{n_a}^{l}$, $F_{n_a}^{u}$, $F_{n_b}^{l}$, $F_{n_b}^{u}$ defined as in equation \eqref{eq:twocdfband}, then
      \begin{equation}
           \mathbb{P} [d_{n_a,n_b}^l(\alpha,x)  \leq d_{a,b}(x) \leq d_{n_a,n_b}^u(\alpha,x) \forall x \in \mathcal{X}] \geq 1-\alpha,
      \label{eq:diffconfband}
      \end{equation}
      where
      \begin{equation*}
      \begin{split}
      d_{n_a,n_b}^u(\alpha,x) &= F_{n_b}^{u}(\alpha/2,x) -F_{n_a}^{l}(\alpha/2,x)\\
       d_{n_a,n_b}^l(\alpha,x)&= F_{n_b}^{l}(\alpha/2,x) -F_{n_a}^{u}(\alpha/2,x).\\
      \end{split}
      \end{equation*}
      \end{proposition}
      The confidence band on $d_{a,b}$ is an immediate consequence of the confidence bands on $F_a$ and $F_b$.
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Equation (8)"]
    readings: []
  - label: "Equation (9)"
    kind: "result"
    source: "own"
    statement: |2
      Let the difference between distribution and empirical distribution functions be denoted  $d_{a,b} := F_b - F_a$ and $d_{n_a,n_b} := F_{n_b} - F_{n_a}$, respectively, with $F_{n_a}^{l}$, $F_{n_a}^{u}$, $F_{n_b}^{l}$, $F_{n_b}^{u}$ defined as in equation \eqref{eq:twocdfband}, then
      \begin{equation}
           \mathbb{P} [d_{n_a,n_b}^l(\alpha,x)  \leq d_{a,b}(x) \leq d_{n_a,n_b}^u(\alpha,x) \forall x \in \mathcal{X}] \geq 1-\alpha,
      \label{eq:diffconfband}
      \end{equation}
      where
      \begin{equation*}
      \begin{split}
      d_{n_a,n_b}^u(\alpha,x) &= F_{n_b}^{u}(\alpha/2,x) -F_{n_a}^{l}(\alpha/2,x)\\
       d_{n_a,n_b}^l(\alpha,x)&= F_{n_b}^{l}(\alpha/2,x) -F_{n_a}^{u}(\alpha/2,x).\\
      \end{split}
      \end{equation*}
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Equation (8)"]
    readings: []
  - label: "Corollary 3.2"
    kind: "result"
    source: "own"
    statement: |2
      \begin{corollary}
      \label{cor:infsupci}
      \begin{equation*}
          \mathbb{P}\left[\underset{x\in\mathcal{X}}{\sup} d_{a,b}(x) \in \left[
          \underset{x\in\mathcal{X}}{\sup}d_{n_a,n_b}^{l}(\alpha, x), \underset{x\in\mathcal{X}}{\sup}d_{n_a,n_b}^{u}(\alpha,x)\right]\right] \geq 1-\alpha
      \end{equation*}
      \begin{equation*}
          \mathbb{P}\left[\underset{x\in\mathcal{X}}{\inf} d_{a,b}(x) \in \left[
          \underset{x\in\mathcal{X}}{\inf}d_{n_a,n_b}^{l}(\alpha, x), \underset{x\in\mathcal{X}}{\inf}d_{n_a,n_b}^{u}(\alpha,x)\right]\right] \geq 1-\alpha
      \end{equation*}
      \end{corollary}
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Proposition 3.1"]
    readings: []
  - label: "Corollary 3.3"
    kind: "result"
    source: "own"
    statement: |2
      \begin{corollary}
          \begin{equation}
           \mathbb{P}\left[
           \|d_{a,b}\|_\infty \in \left[ l_{n_a, n_b}(\alpha),
           u_{n_a, n_b}(\alpha) \right]\right] \geq 1-\alpha,
      \label{eq:supnormci}
      \end{equation}
      where
      \begin{equation*}
      \begin{split}
          l_{n_a, n_b}(\alpha) &= \max \left(
          \left| \underset{x\in\mathcal{X}}{\inf}d_{n_a,n_b}^{u}(\alpha, x)\right|,\left|\underset{x\in\mathcal{X}}{\sup}d_{n_a,n_b}^{l}(\alpha,x)\right|  \right)\\
          u_{n_a, n_b}(\alpha) &= \max \left(
          \left| \underset{x\in\mathcal{X}}{\inf}d_{n_a,n_b}^{l}(\alpha, x)\right|,\left|\underset{x\in\mathcal{X}}{\sup}d_{n_a,n_b}^{u}(\alpha,x)\right|  \right)
      \end{split}
      \end{equation*}
      \end{corollary}
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Proposition 3.1"]
    readings: []
  - label: "Equation (10)"
    kind: "result"
    source: "own"
    statement: |2
          \begin{equation}
           \mathbb{P}\left[
           \|d_{a,b}\|_\infty \in \left[ l_{n_a, n_b}(\alpha),
           u_{n_a, n_b}(\alpha) \right]\right] \geq 1-\alpha,
      \label{eq:supnormci}
      \end{equation}
      where
      \begin{equation*}
      \begin{split}
          l_{n_a, n_b}(\alpha) &= \max \left(
          \left| \underset{x\in\mathcal{X}}{\inf}d_{n_a,n_b}^{u}(\alpha, x)\right|,\left|\underset{x\in\mathcal{X}}{\sup}d_{n_a,n_b}^{l}(\alpha,x)\right|  \right)\\
          u_{n_a, n_b}(\alpha) &= \max \left(
          \left| \underset{x\in\mathcal{X}}{\inf}d_{n_a,n_b}^{l}(\alpha, x)\right|,\left|\underset{x\in\mathcal{X}}{\sup}d_{n_a,n_b}^{u}(\alpha,x)\right|  \right)
      \end{split}
      \end{equation*}
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Proposition 3.1"]
    readings: []
  - label: "Theorem 3.4"
    kind: "result"
    source: "own"
    statement: |2
      \begin{theorem}
      \label{thm:a<=b}
      The null hypothesis $F_a(x) \geq F_b(x) \, \forall x \in \mathcal{X}$ can be rejected at the $\alpha$-level if
      \begin{equation*}
          \underset{x \in \mathcal{X}}{\sup d_{n_a,n_b}^{l}}(\alpha, x) > 0
      \end{equation*}
      The $p$-value for this test, $p_{n_a, n_b}^{\preccurlyeq}$, is the root of
      \begin{equation}
          f(\alpha) =  \|d_{n_a,n_b}^{+}\|_\infty - \epsilon_{n_a,n_b}(\alpha),
          \label{eq:dkwalbroot}
      \end{equation}
      where $d_{n_a,n_b}^{+}(x) = \max (d_{n_a,n_b}(x), 0)$ and  $\epsilon_{n_a,n_b}(\alpha) = \epsilon_{n_a}(\alpha/2)+ \epsilon_{n_b}(\alpha/2)$.
      \end{theorem}
      The proof is provided in Appendix \ref{app:a<=b}.
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Proposition 3.1", "Equation (6)", "Section 3.1, stochastic order"]
    readings:
      - choice: "The p-value when the root of (11) exceeds 1 or no level rejects"
        reading: "the infimum (24) over levels in [0, 1] with inf of the empty set equal to 1, that is min(1, root)"
        evidence: "Appendix B defines the p-value as that infimum over [0, 1]"
  - label: "Equation (11)"
    kind: "result"
    source: "own"
    statement: |2
      The $p$-value for this test, $p_{n_a, n_b}^{\preccurlyeq}$, is the root of
      \begin{equation}
          f(\alpha) =  \|d_{n_a,n_b}^{+}\|_\infty - \epsilon_{n_a,n_b}(\alpha),
          \label{eq:dkwalbroot}
      \end{equation}
      where $d_{n_a,n_b}^{+}(x) = \max (d_{n_a,n_b}(x), 0)$ and  $\epsilon_{n_a,n_b}(\alpha) = \epsilon_{n_a}(\alpha/2)+ \epsilon_{n_b}(\alpha/2)$.
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Theorem 3.4", "Equation (6)"]
    readings: []
  - label: "Equation (12)"
    kind: "result"
    source: "own"
    statement: |2
       When $n_a = n_b = n$, the root of equation \ref{eq:root} can be computed analytically as
      \begin{equation}
       p_{n_a, n_b}^{\preccurlyeq} = 2e^{-\frac{n \|d_{n_a,n_b}^{+}\|_\infty^2}{2}}.
          \label{eq:dkwalbpvalue}
      \end{equation}
      When $\|d_{n_a,n_b}^{+}\|_\infty$ is large the $p$-value is small.
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Equation (11)", "Equation (6)"]
    readings: []
  - label: "Equation (13)"
    kind: "result"
    source: "own"
    statement: |2
       When $n_a \neq n_b$ the root of equation \eqref{eq:dkwalbroot} must be found numerically. Some ``bracketing'' root-finding algorithms require the specification of an interval in which to seek the root, such as the bisection method \cite{bisection}. To construct lower and upper bounds on the $p$-value, define
      \begin{equation}
          \label{eq:dkwanalyticroot}
          p_n(d) := 4e^{-\frac{n d^2}{2}}.
      \end{equation}
       The $p$-value is lower-bounded by $p_{\max(n_a, n_b)}(\|d_{n_a,n_b}^{+}\|_\infty)$, and upper-bounded by $p_{\min(n_a, n_b)}(\|d_{n_a,n_b}^{+}\|_\infty)$.
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Equation (11)"]
    readings: []
  - label: "Corollary 3.5"
    kind: "result"
    source: "own"
    statement: |2
       \begin{corollary}
           The null hypothesis $F_a(x) \leq F_b(x) \, \forall x \in \mathcal{X}$ $(A \succcurlyeq B)$ can be rejected at the $\alpha$-level if
      \begin{equation*}
          \underset{x \in \mathcal{X}}{\inf} d_{n_a,n_b}^{u}(\alpha, x) < 0
      \end{equation*}
      The $p$-value for this test, $p_{n_a, n_b}^{\succcurlyeq}$, is the root of
      \begin{equation}
          f(\alpha) =  \|d_{n_a,n_b}^{-}\|_\infty - \epsilon_{n_a,n_b}(\alpha),
      \end{equation}
      where $d_{n_a,n_b}^{-}(x) = \max (-d_{n_a,n_b}(x), 0)$.
       \end{corollary}
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Proposition 3.1", "Equation (6)"]
    readings: []
  - label: "Equation (14)"
    kind: "result"
    source: "own"
    statement: |2
      The $p$-value for this test, $p_{n_a, n_b}^{\succcurlyeq}$, is the root of
      \begin{equation}
          f(\alpha) =  \|d_{n_a,n_b}^{-}\|_\infty - \epsilon_{n_a,n_b}(\alpha),
      \end{equation}
      where $d_{n_a,n_b}^{-}(x) = \max (-d_{n_a,n_b}(x), 0)$.
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Corollary 3.5"]
    readings: []
  - label: "Section 3.2.6, test of A = B"
    kind: "result"
    source: "own"
    statement: |2
      The null hypothesis $A \overset{d}{=} B$ is the intersection of the hypotheses $A \preccurlyeq B$ and $A \succcurlyeq B$ i.e.\ $F_b(x) \leq F_a(x)$ and $F_a(x) \leq F_b(x)$ for all $x\in \mathcal{X}$. This means that the results of the previous section can be re-purposed.
      The null hypothesis can be rejected at the $\alpha$-level if $\sup d_{n_a,n_b}^l(\alpha,x) > 0$ or $\inf d_{n_a,n_b}^u(\alpha,x) < 0$.
      Similarly, the $p$-value can be defined as $p_{n_a,n_b} = \min (p_{n_a,n_b}^\preccurlyeq, p_{n_a,n_b}^\succcurlyeq)$.
      When $n_a = n_b = n$, $p_{n_a,n_b} = 4 \exp(-n/2 \|d_{n_a,n_b}\|_\infty^2)$, otherwise it is sandwiched between $p_{\max(n_a, n_b)}(\|d_{n_a,n_b}\|_\infty)$ and $p_{\min(n_a, n_b)}(\|d_{n_a,n_b}\|_\infty)$.
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Theorem 3.4", "Corollary 3.5"]
    readings: []
  - label: "Section 3.2.6, equivalent statements"
    kind: "result"
    source: "own"
    statement: |2
      To gain some intuition for the mathematics, it is useful to recognize that the following are equivalent

      \begin{itemize}
          \item The $1-\alpha$ lower confidence bound for $\|d_{a,b}\|_\infty$, $l_{n_a,n_b}(\alpha)$, is greater than zero
          \item Either $\sup d_{n_a,n_b}^l(\alpha,x) > 0$ or $\inf d_{n_a,n_b}^u(\alpha,x) < 0$
          \item The $1-\alpha$ confidence band for the difference function $d_{a,b}$ in equation \eqref{eq:diffconfband} excludes 0 for some $x \in \mathcal{X}$
          \item The $1-\alpha/2$ confidence bands for the distribution functions in equation \eqref{eq:twocdfband} fail to intersect for some $x\in\mathcal{X}$
          \item The $1-\alpha/2$ confidence bands on the quantile functions fail to intersect for some $p\in [0,1]$
      \end{itemize}
      These statements are visualized with the help of figures \ref{fig:dkwdistquants} and \ref{fig:dkwdiff}.
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Corollary 3.3", "Proposition 3.1", "Equation (7)", "Equation (8)", "Equation (9)"]
    readings: []
  - label: "Equation (15)"
    kind: "result"
    source: "own"
    statement: |2
      A sample size calculation can be performed to obtain a $1-\alpha$ confidence band for $d_{a,b}$ of a desired radius.
       When $n_a = n_b = n$ a radius of at most $r$ can be achieved with
      \begin{equation}
          n = 2 \frac{\log\left(\frac{4}{\alpha}\right)}{r^2}.
      \end{equation}
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Equation (6)", "Equation (9)"]
    readings:
      - choice: "What the radius r of the band on d is"
        reading: "r = epsilon_{n_a}(alpha/2) + epsilon_{n_b}(alpha/2), half the width of the band before clipping"
        evidence: "line 519 says radius r satisfies 2 epsilon_n(alpha/2) = r"
  - label: "Section 3.2.7, tolerance"
    kind: "result"
    source: "own"
    statement: |2
      A choice of $r$ can help reason if the difference is practically meaningful. Suppose one considers differences between distribution functions less than $\tau$ to be practically irrelevant. By choosing $r \leq \tau/2$ the diameter of the confidence band is less than $\tau$. If the confidence band contains 0 for all $x \in \mathcal{X}$, then $\sup d_{n_a, n_b}^{u}(\alpha,x) \leq \tau$ and $\inf d_{n_a,n_b}^{l}\geq -\tau$, which implies $u_{n_a, n_b}(\alpha)\leq \tau$. One can conclude with confidence $1-\alpha$ that $\|d_{a,b}\|_\infty \leq \tau$.
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Equation (15)", "Equation (10)", "Corollary 3.3"]
    readings: []
  - label: "Equation (16)"
    kind: "definition"
    source: "own"
    statement: |2
      The aforementioned coverage and type I error probabilities of the statistical procedure constructed from the DKWM inequality hold when the analysis is performed only once. This is an example of a fixed-$n$ test which is appropriate when the analysis is to be performed only once. This test is, however, not appropriate when data arrives sequentially and the analysis is intended to be performed continuously, as is the case with canary testing. To allow continuous monitoring we seek a \textit{confidence sequence}
      \begin{equation}
          \mathbb{P}[F_n^l(\alpha , x) \leq F(x) \leq F_n^u(\alpha, x) \,\forall x \in \mathcal{X}\, \forall n \in \mathbb{N}] \geq 1-\alpha.
          \label{eq:timeuniformcdfband}
      \end{equation}
      This extends the confidence band in \eqref{eq:cdfband} to hold for all $n \in \mathbb{N}$. This, in turn, allows the previous results for two samples in section \ref{sec:fixed-n} to be extended for all $n_a, n_b \in \mathbb{N}\times \mathbb{N}$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (17)"
    kind: "result"
    source: "cited: darling804"
    statement: |2
      This can be achieved by using elegant ``drop-in'' replacements for $\epsilon_n(\alpha)$ in equation \ref{eq:dkwepsilon}. \citet{darling804} propose using
      \begin{equation}
      \label{eq:dr_epsilon}
          \epsilon_n(\alpha) = \sqrt{\frac{(n+1)(2\log n - \log(\alpha(n^\star - 1)))}{n^2}}.
      \end{equation}
      This provides an $\alpha$-level confidence sequences that holds for all $n\geq n^{\star}$. \citet{szorenyi15} provide a result that holds $\forall n \in \mathbb{N}$ by using
    inherits: []
    depends_on: ["Equation (16)"]
    readings: []
  - label: "Equation (18)"
    kind: "result"
    source: "cited: szorenyi15"
    statement: |2
      This provides an $\alpha$-level confidence sequences that holds for all $n\geq n^{\star}$. \citet{szorenyi15} provide a result that holds $\forall n \in \mathbb{N}$ by using
      \begin{equation}
          \epsilon_n(\alpha) = \sqrt{\frac{1}{2n}\log \frac{\pi^2 n^2}{3\alpha}}.
      \end{equation}
      Their results follows directly from a union bound of the DKWM inequality in \eqref{eq:dkwinequality} over $n$ and using $\sum_{n=1}^{\infty}1/n^2 = \pi^2/6$.
    inherits: []
    depends_on: ["Equation (4)", "Equation (16)"]
    readings: []
  - label: "Equation (19)"
    kind: "result"
    source: "cited: Howard21"
    statement: |2
       \citet{Howard21} obtain a tighter confidence sequence with the same guarantee by using
      \begin{equation}
          \begin{split}
              \label{eq:hr_epsilon}
              \epsilon_{n}(\alpha) &= 0.85  \sqrt{\frac{\log \log(e  n) + 0.8  \log(1612 / \alpha)}{n}}.\\
          \end{split}
      \end{equation}
      The authors use these results to derive sequential tests of $F_a(x) \leq F_b(x)$ and $F_a(x) = F_b(x)$ \cite{darling804, Howard21}. We choose to work with equation \eqref{eq:hr_epsilon} moving forward. We complement these results by contributing sequential $p$-values, stopping logic for accepting an approximately true null hypothesis, and an upper bound on the number of observations required for the test to stop.
    inherits: []
    depends_on: ["Equation (16)"]
    readings:
      - choice: "The range of alpha for which (19) holds"
        reading: "the paper states none and uses every level; the cited theorem needs alpha <= 1612 exp(-35/4)"
        evidence: "the range is in Howard and Ramdas Theorem 2, not in this paper (finding 4)"
  - label: "Equation (20)"
    kind: "result"
    source: "own"
    statement: |2
      A sequential $p$-value satisfies the following
      \begin{equation}
          \mathbb{P}_{H_0}[p_{n_a,n_b} \leq \alpha \, \text{for some}(n_a, n_b) \in \mathbb{N}\times \mathbb{N}] \leq \alpha.
          \label{eq:seqpvalue}
      \end{equation}
      $p$-values are often requested by developers as a measure of strength against the null hypothesis and are also necessary inputs for procedures controlling false discovery rate \cite{Johari15}. The sequential $p$-value for testing $A \preccurlyeq B$ is equal to the root of \eqref{eq:dkwalbroot}, except that $\epsilon_{n_a, n_b}(\alpha)$ is replaced by its new definition in equation \eqref{eq:hr_epsilon}.
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Equation (11)", "Equation (19)"]
    readings:
      - choice: "Which level the event is over"
        reading: "one level alpha for all pairs (n_a, n_b) at once"
        evidence: "the display says \"for some (n_a, n_b)\""
  - label: "Section 3.3.1, closed form"
    kind: "result"
    source: "own"
    statement: |2
      When $n_a = n_b = n$, the sequential $p$-value is given by
      \begin{equation*}
          p_{n_a,n_b}^{\preccurlyeq}= \frac{3624}{e^{\frac{n \left(\frac{\|d_{n_a,n_b}^{+}\|_\infty/2}{0.85}\right)^2 - \log \log (en)}{ 0.8}}},
      \end{equation*}
      otherwise it is sandwiched between $p_{\max(n_a, n_b)}(\|d_{n_a,n_b}^{+}\|_\infty)$ and $p_{\min(n_a, n_b)}(\|d_{n_a,n_b}^{+}\|_\infty)$ where
      \begin{equation*}
          p_{n}(d)= \frac{3624}{e^{\frac{n \left(\frac{d/2}{0.85}\right)^2 - \log \log (en)}{ 0.8}}},
      \end{equation*}
      and can be computed numerically via bracketed root finding algorithms.
      Sequential $p$-values for testing $A \succcurlyeq B$ and $A \overset{d}{=} B$ are obtained by replacing $\|d_{n_a, n_b}^{+}\|_\infty$ with $\|d_{n_a, n_b}^{-}\|_\infty$ and $\|d_{n_a, n_b}\|_\infty$, respectively. Practically, this permits the analysis to be performed as frequently as desired while maintaining coverage and type I error guarantees.
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Equation (11)", "Equation (19)", "Equation (20)"]
    readings: []
  - label: "Equation (21)"
    kind: "result"
    source: "own"
    statement: |2
      Observations are received in the experiment in no specific order from arms A and B, they may even arrive at different rates. Let $t=1,2,\dots$ be an enumeration of $\mathbb{N}\times\mathbb{N}$ in the order in which they occur. One can define a new sequential $p$-value by computing the running minimum $q_t = \min (q_{t-1}, p_{t})$ with $q_0=1$, which satisfies
      \begin{equation}
          \mathbb{P}_{H_0}[q_t \leq \alpha \, \text{for some }\, t \in \mathbb{N}] \leq \alpha.
          \label{eq:seqqvalue}
      \end{equation}
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Equation (20)"]
    readings:
      - choice: "What enumeration of N x N means"
        reading: "the observed path of (n_a, n_b), in the order the observations arrive, possibly data dependent"
        evidence: "the sentence says \"in the order in which they occur\""
  - label: "Section 3.3.2, approximate null"
    kind: "result"
    source: "own"
    statement: |2
      In practice, developers want to stop the test in a finite time, such as when they are satisfied that the distributions are ``similar enough''. Let $\tau$ denote a subjective tolerance specified by the developer, such that any departure from the null hypothesis by less than $\tau$ is practically irrelevant. We provide the developer a complementary stopping rule such that if the null is not already rejected, one can at least conclude with confidence that the difference is less than the desired tolerance.

      For testing $F_a(x) \geq F_b(x)$ $\forall x \in \mathcal{X}$, we propose to stop when the time-uniform version of the upper confidence bound on $\sup d_{a,b}(x)$, $\sup d_{n_a, n_b}^{u}(\alpha, x)$, in corollary \ref{cor:infsupci} is less than $\tau$.
      This ensures with confidence at least $1-\alpha$ that the null is approximately true i.e.\ $F_a(x) \geq F_b(x) - \tau$ for all $x \in \mathcal{X}$.
      When testing $F_a(x) \leq F_b(x)$ $\forall x \in \mathcal{X}$, stopping when $\inf d_{n_a, n_b}^{l}(\alpha, x) > -\tau$ ensures with confidence at least $1-\alpha$ that $F_a(x) \leq F_b(x) + \tau$ for all $x \in \mathcal{X}$.
      Lastly, when testing $F_a = F_b$, stopping when $u_{n_a, n_b}(\alpha) < \tau$ ensures with confidence at least $1-\alpha$ that $|F_b(x) - F_a(x)| \leq \tau$ for all $x \in \mathcal{X}$.
    inherits: ["Section 3.2.3, two-sample setting", "Equation (19)"]
    depends_on: ["Corollary 3.2", "Corollary 3.3"]
    readings: []
  - label: "Table 1"
    kind: "result"
    source: "own"
    statement: |2
      \begin{table}
        \caption{Stopping Rules}
        \label{tab:stopping_rules}
        \begin{tabular}{ccl}
          \toprule
          Hypothesis & Reject & Approximate Accept\\
          \midrule
          $A \preccurlyeq B$ & $\sup d_{n_a, n_b}^{l}(\alpha, x) > 0$ & $\sup d_{n_a, n_b}^u(\alpha, x) < \tau$ \\
          $A \succcurlyeq B$ & $\inf d_{n_a, n_b}^{u}(\alpha, x) < 0$ &
          $\inf d_{n_a, n_b}^l(\alpha, x) > -\tau$ \\
          $A \overset{d}{=} B$ & $ l_{n_a, n_b}(\alpha)  >0$ & $u_{n_a, n_b}(\alpha) < \tau$\\
        \bottomrule
      \end{tabular}
      \end{table}

      \subsubsection{Stopping Rules}
      We provide a summary of the stopping rules for each null hypothesis in table \ref{tab:stopping_rules} (note that these definitions use the time-uniform version of $\epsilon_n(\alpha)$ in equation \eqref{eq:hr_epsilon}). The probability that the incorrect conclusion is drawn is at most $\alpha$. Similar "open-ended" versions of these can be found in \citet[Appendix B.2.]{Howard21}. The stopping logic for testing $A \preccurlyeq B$ is quite simple when stated in plain English. With a slight abuse of mathematical verbiage, $A \preccurlyeq B$ is rejected as soon as the confidence band on $d_{a,b}$ is strictly positive for some $x$, and approximately accepted when it is less than $\tau$ for all $x$. $A \overset{d}{=} B$ is rejected as soon as the confidence band on $d_{a,b}$ excludes zero for some $x$, and approximately accepted when it is within $-\tau$ and $\tau$ for all $x$. Note that $l_{n_a,n_b}>0$ is simply the logical \textit{OR} of the rejection criteria of tests $A \preccurlyeq B$ and $A \succcurlyeq B$, while $u_{n_a, n_b} < \tau$ is the logical \textit{AND} of the acceptance criteria.
    inherits: ["Section 3.2.3, two-sample setting", "Equation (19)"]
    depends_on: ["Corollary 3.2", "Corollary 3.3"]
    readings: []
  - label: "Section 3.3.3, maximum sample size"
    kind: "result"
    source: "own"
    statement: |2
      Alternatively, one needn't reject immediately. A developer can continue observing datapoints until the confidence bands on the quantile or distribution functions are precise enough to satisfy their curiosity. In this case, the sequential $p$-value can be used as a final measure of evidence against the null hypothesis. One can also obtain a maximum number of observations required by the canary test by considering the number required to give a confidence band on $d_{a,b}$ of desired radius, which allows the developer to reason about meaningful differences, as discussed in section \ref{sec:samplesize}. When $n_a=n_b=n$, The number of observations required for a confidence band of radius $r$ satisfies $2\epsilon_{n}(\alpha/2) = r$, which can be solved numerically for $n$.
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Equation (15)", "Equation (19)", "Table 1"]
    readings: []
  - label: "Equation (22)"
    kind: "result"
    source: "own"
    statement: |2
      A renewal process is a stochastic process in time with waiting times between successive timestamps (epochs) drawn i.i.d.\ from a \textit{renewal distribution}. In contrast to the Poisson point process assumption, no further assumptions are made about the renewal distribution. Suppose the canary test begins at time $t=0$ and the current time is $\mathcal{T}$. During this time, a sequence of datapoints has arrived in arm A at times $t_{a1}, t_{a2}, \dots t_{an_a}$. Let $G_a$ be the renewal distribution of arm A. The likelihood for $G_a$ given the observed times is then
      \begin{equation}
      \begin{split}
              p((t_{a1}, t_{a2}, \dots, t_{an_a})|G_a) = &\prod_{i=1}^{n-1} g_a(t_{ai+1} - t_{ai})\\
              &g_a(t_{a1})(1-G_a(\mathcal{T}-t_{an_a}),
      \end{split}
      \end{equation}
      where $g_a$ is the Radon–Nikodym derivative of $G_a$ with respect to Lebesgue measure. Associated with each event $t_{ai}$ can be an additional measurement $x_{ai}$ modelled as a random variable from the distribution $F_a$. Our proposal is to sequentially test for differences in both the measurement distributions $F_a$ and $F_b$ as well as the renewal distributions $G_a$ and $G_b$. Testing for differences in the renewal distribution is as simple as feeding the time differences $(t_{a2} - t_{a1}), (t_{a3} - t_{a2}), \dots $ for arms A and similarly for B into the procedure described in section \ref{sec:sequential}.
    inherits: []
    depends_on: []
    readings:
      - choice: "The upper limit n - 1 of the product"
        reading: "n_a - 1"
        evidence: "arm A has n_a arrival times (line 529)"
  - label: "Section 4"
    kind: "result"
    source: "own"
    statement: |2
      In this section, we describe two case studies which demonstrate the approach described above in the context of canary testing client applications at Netflix. These tests are based on a controlled experiment where a randomized group of users are assigned to receive the release candidate while a control group receive the existing version of the client application. These tests are configured to run until the null is rejected or approximately accepted. Towards this end, our approach was deployed as a quality gate in the existing software delivery pipeline for the client applications under evaluation. These quality gates were configured to alert developers when a regression was detected with the release candidate.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (23)"
    kind: "result"
    source: "own"
    statement: |2
      The confidence band on $d_{a,b}$ can be used to derive a confidence band on $|d_{a,b}|$, this is illustrated in figure \ref{fig:dkwdiff}. Note that the image of $[l,u]$ under $x \rightarrow |x|$ is $[0, \max(|l|,|u|)]$ if $0 \in [l,u]$ or $[\min (|l|, |u|), \max(|l|,|u|)]$ otherwise. Define
      \[
          g(x,y)=
      \begin{cases}
          \min(|x|,|y|),& \text{if } \text{sign}(x) = \text{sign}(y)\\
          0,              & \text{otherwise},
      \end{cases}
      \]
      then
      \begin{equation}
      \begin{split}
           \mathbb{P}[
           & g(d_{n_a,n_b}^u(\alpha,x),\,d_{n_a,n_b}^l(\alpha,x)) \leq\\
           & |d_{a,b}(x)| \leq \\
          & \max(|d_{n_a,n_b}^u(\alpha,x)|,\, |d_{n_a,n_b}^l(\alpha,x)|)\\
           &\forall x \in \mathcal{X}] \geq 1-\alpha,
      \end{split}
      \label{eq:absdiffconfband}
      \end{equation}
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Equation (9)"]
    readings: []
  - label: "Equation (24)"
    kind: "result"
    source: "own"
    statement: |2
      The null hypothesis $F_a(x) \geq F_b(x) \, \forall x \in \mathcal{X}$ is equivalent to $d_{a,b}(x) \leq 0 \, \forall x \in \mathcal{X}$. It can be rejected at the $\alpha$-level if there exists an $x \in \mathcal{X}$ such that $d_{n_a,n_b}^{l}(\alpha,x) > 0$ i.e.\ when the lower bound on the confidence interval of $F_b(x)$ is greater than the upper bound on the confidence interval of $F_a(x)$. This is true if and only if $\sup \lbrace d_{n_a,n_b}^{l}(\alpha, x): x \in \mathcal{X} \rbrace > 0$.

      To obtain a $p$-value we seek the smallest such $\alpha$-level test that rejects the null i.e.
      \begin{equation}
          p_{n_a,n_b}^{\preccurlyeq} = \inf \left\{ \alpha \in [0,1]: \underset{x\in\mathcal{X}}{\sup}d_{n_a,n_b}^{l}(\alpha, x) > 0 \right\}
      \end{equation}
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Theorem 3.4"]
    readings:
      - choice: "The infimum of an empty set of levels"
        reading: "1"
        evidence: "levels are taken in [0, 1] and a p-value is at most 1"
  - label: "Equation (25)"
    kind: "result"
    source: "own"
    statement: |2
      Let $d_{n_a,n_b}^{+}(x) = \max (d_{n_a,n_b}(x), 0)$ denote the positive part of the empirical difference function.
      If there exists an $x \in \mathcal{X}$ such that $d_{n_a,n_b}(x) > 0$, this set is not empty, and $p_{n_a,n_b}^{\preccurlyeq}$ is the root of the following equation
      \begin{equation}
          f(\alpha) =  \|d_{n_a,n_b}^{+}\|_\infty - \epsilon_{n_a,n_b}(\alpha)
          \label{eq:root}
      \end{equation}
      where $\epsilon_{n_a,n_b}(\alpha) = \epsilon_{n_a}(\alpha/2)+ \epsilon_{n_b}(\alpha/2)$. The intuition here comes from finding the largest confidence band radius such that the test still rejects. This critical value occurs when the confidence band radius is equal to the largest positive value of $d_{n_a, n_b}$ over the domain $\mathcal{X}$.
      For any $\alpha < p_{n_a,n_b}$, $\sup d_{n_a,n_b}^{l}(\alpha, x) \leq 0$, which implies that $d_{n_a,n_b}^{l}(\alpha,x) \leq 0$ $\forall x \in \mathcal{X}$ and the null hypothesis is not be rejected.
    inherits: ["Section 3.2.3, two-sample setting"]
    depends_on: ["Equation (24)", "Equation (6)"]
    readings: []
  - label: "Equation (26)"
    kind: "result"
    source: "own"
    statement: |2
      One can define confidence sequences for $\sup d_{a,b}(x)$, $\inf d_{a,b}(x)$ and $\|d_{a,b}\|_\infty$ by taking running intersections, e.g.
      \begin{equation}
          \mathbb{P}\left[\underset{x\in\mathcal{X}}{\sup} d_{a,b}(x) \in  \bigcap_{t=1}^{\infty} \left[
          \underset{x\in\mathcal{X}}{\sup}d_{t}^{l}(\alpha, x), \underset{x\in\mathcal{X}}{\sup}d_{t}^{u}(\alpha,x)\right]\right] \geq 1-\alpha
      \end{equation}
    inherits: ["Section 3.2.3, two-sample setting", "Equation (19)"]
    depends_on: ["Corollary 3.2"]
    readings:
      - choice: "What the index t of d_t^l and d_t^u runs over"
        reading: "the observed pairs (n_a, n_b) of the sequential setting, with time-uniform radii"
        evidence: "Section 3.3.1 defines t as that enumeration"
  - label: "Equation (27)"
    kind: "result"
    source: "own"
    statement: |2
      \begin{equation}
          \mathbb{P}\left[\underset{x\in\mathcal{X}}{\inf} d_{a,b}(x) \in \bigcap_{t=1}^{\infty} \left[
          \underset{x\in\mathcal{X}}{\inf}d_{t}^{l}(\alpha, x), \underset{x\in\mathcal{X}}{\inf}d_{t}^{u}(\alpha,x)\right]\right] \geq 1-\alpha
      \end{equation}
    inherits: ["Section 3.2.3, two-sample setting", "Equation (19)"]
    depends_on: ["Corollary 3.2"]
    readings: []
  - label: "Equation (28)"
    kind: "result"
    source: "own"
    statement: |2
      \begin{equation}
          \mathbb{P}\left[ \|d_{a,b}\|_\infty \in \bigcap_{t=1}^{\infty} [l_t(\alpha), u_t(\alpha)]\,\right] \geq 1-\alpha.
          \label{eq:sup_norm_confidence_sequence}
      \end{equation}
    inherits: ["Section 3.2.3, two-sample setting", "Equation (19)"]
    depends_on: ["Corollary 3.3"]
    readings: []
  - label: "Appendix E"
    kind: "result"
    source: "own"
    statement: |2
      In this section, we present a simulation which demonstrates the advantages of the sequential test compared to fixed-$n$ methods. To illustrate the advantage of sequential over fixed-$n$ methods, we examine the empirical type I error probabilities under continuous monitoring, that is, performing a significance test after every datapoint. We generate 100 simulations where each simulation generates independent streams of i.i.d.\ $\text{Gamma}(10,10)$ random variables for each arm. After every new pair of observations a significance test configured at the $\alpha = 0.05$ level is performed. If the $p$-value is less than 0.05, the null hypothesis is rejected and the stopping time is recorded, otherwise a new pair of observations is sampled from arms A and B. The tests compared the fixed-$n$ Kolmogorov-Smirnoff and Mann-Whitney tests to the sequential test in section \ref{sec:sequential}. The random number generator is seeded consistently, so that each stream of random variables is identical for each test. To ease the computation, the simulations are terminated when 5000 observations are sampled from each arm.
    inherits: []
    depends_on: []
    readings: []
symbols:
  - name: "B \\preccurlyeq A, A \\preccurlyeq B"
    meaning: "B is stochastically less than or equal to A when F_b >= F_a (line 233); so the null A \\preccurlyeq B of Theorem 3.4 is F_a >= F_b"
  - name: "d_{a,b}, d_{n_a,n_b}, d^l, d^u"
    meaning: "F_b - F_a, its empirical version, and the lower and upper bands of Proposition 3.1; arm B minus arm A"
  - name: "\\epsilon_n(\\alpha)"
    meaning: "the DKW radius (6); replaced by (17), (18), or (19) in Section 3.3, where Table 1 uses (19)"
  - name: "\\epsilon_{n_a,n_b}(\\alpha)"
    meaning: "epsilon_{n_a}(alpha/2) + epsilon_{n_b}(alpha/2)"
  - name: "p_n(d)"
    meaning: "4 exp(-n d^2/2) in Section 3.2 (13); redefined with constant 3624 in Section 3.3.1"
  - name: "t"
    meaning: "the index of the pairs (n_a, n_b) in Section 3.3.1 and Appendix D; a timestamp in Section 3.4"
```

## Setting as formalized

- **Bands** (`Bands.lean`). Functions `X → ℝ` on any type `X`. `bandU G ε = min(1, G + ε)` and
  `bandL G ε = max(0, G − ε)`; `Within G F ε` is `|G x − F x| ≤ ε` for all `x`, which for a
  `[0, 1]`-valued `F` is the band of (5) (`mem_band`). With `d = F_b − F_a`,
  `d^u = bandU G_b ε_b − bandL G_a ε_a` and `d^l = bandL G_b ε_b − bandU G_a ε_a` (Proposition 3.1).
  `normLow` is the corrected `l`, `normLowPrinted` the printed one, `normUp` is `u`, and
  `supNorm f = ⨆ x, |f x|`.
- **Randomness** (`Probability.lean`). The empirical distribution functions are any random
  functions `Fn n ω : X → ℝ`. The DKW inequality (4) is the hypothesis `DKW μ Fn F`: for `n ≥ 1`
  and `ε > 0`, `μ{‖Fn n − F‖∞ > ε} ≤ 2 exp(−2nε²)`. Two arms use radius `ε_{n}(α/2)` each, as in
  (8).
- **i.i.d. data** (`IID.lean`). For real observations `X : ℕ → Ω → ℝ` that are measurable,
  mutually independent (`iIndepFun X μ`) and each of law `ν` (`μ.map (X i) = ν`, `ν` a Borel
  probability measure), `Fn n ω` is `ecdf (X · ω) n`, the empirical distribution function of the
  first `n` observations, and `F = cdf ν`. Then `DKW μ Fn F` holds (`dkw_iid`).
- **Time-uniform bands** (`Sequential.lean`). `TimeUniform μ Fn F eps αmax` says that for every
  `α < αmax`, the band of radius `eps n α` holds at every `n ≥ 1` at once, except with probability
  `α`: eq. (16) with a level cap. Szörényi et al.'s radius is derived from `DKW` with `αmax = 1`
  (`szorenyi_timeUniform`). Howard & Ramdas's radius (19) is not derived from DKW: their Theorem 2
  with `m = 1` is the hypothesis `HowardRamdasBound` (`HowardRamdas.lean`), and `timeUniform_howard`
  derives from it `TimeUniform` with `αmax = 1612e^{−35/4}` (`howardLevelMax`). The radius (17) holds
  only from `n*` on, so `darlingRobbins_band_fail_le` states its guarantee directly.
- **p-values** (`PValue.lean`). `pValueOf rej = inf ({1} ∪ {α ∈ (0, 1) : rej α})`, which is (24)
  with `inf ∅ := 1`. `pValueOf_valid` proves `μ{p ≤ s} ≤ s` for `s` below a level cap from
  "each level-`α` test has size at most `α`" and monotonicity in `α`; it needs no probability
  measure. `pLE`, `pGE`, and `pEQ` (`TestPValues.lean`) are `pValueOf` of the three fixed-`n` tests
  as functions of the two empirical distribution functions, so (11)–(14) and the closed forms of
  §3.2.6 are stated for the tests themselves.
- **Quantiles** (`Quantile.lean`). Extended-real `Q_n(p) = sup {x : F_n(x) ≤ p}` and
  `Q_n^→(p) = sup {x : F_n(x) < p}` (`−∞` for `p ≤ 0`), as printed after (7). The true quantile is
  either `inf {x : p ≤ F(x)}` (which needs `F` nondecreasing) or `sup {x : F(x) ≤ p}` (which does
  not). Order statistics are TauCeti's `orderStatistic`, with positions counted from `0`.
- **Sequential p-values.** `pSeq` is `pValueOf` of the rejection rule at `(n_a, n_b)`; `runMin`
  is the running minimum along a path `t ↦ (n_a(t), n_b(t))` through `ℕ × ℕ` that may depend on
  `ω`.

## Findings

### 1. Corollary 3.3: the printed lower bound `l` is wrong (moderate)

Printed: `l = max(|inf_x d^u(α, x)|, |sup_x d^l(α, x)|)`. On the event that both bands hold,
`d^l ≤ d ≤ d^u`, so `sup d ≥ sup d^l` and `−inf d ≥ −inf d^u`, and the valid bound is
`max(0, sup d^l, −inf d^u)` (`normLow_le_supNorm`). The absolute values break this: when
`sup d^l < 0` the printed bound uses `−sup d^l > 0`, which says nothing about `‖d‖∞`. The upper
bound `u` is right (`supNorm_le_normUp`).

1. **Lean counterexample.** If the two empirical distribution functions coincide,
   `d^l(x) ≤ −min(1, ε_a, ε_b)` everywhere, so the printed `l` is at least `min(1, ε_a, ε_b) > 0`
   while `‖d‖∞ = 0` (`diffL_le_neg_min_of_eq`, `min_le_normLowPrinted`, `supNorm_lt_normLowPrinted`).
   In the point-mass model (both arms constant at `c`, `F_a = F_b = 1{c ≤ x}`, which satisfies
   the DKW hypothesis) the printed interval misses `‖d‖∞ = 0` with probability more than `α`, for
   every `n_a, n_b ≥ 1` and `α ∈ (0, 1)` (`normLowPrinted_never_covers`; the proof shows that it
   misses on every outcome).
2. **By hand, for any data.** The printed `l` is `0` only if `sup d^l = 0` and `inf d^u = 0`.
   Clipping cannot produce either (where a band is clipped, `d^l ≤ −min(1, ε_a, ε_b)` and
   `d^u ≥ min(1, ε_a, ε_b)`), so they need `G_b(x) − G_a(x) = ε_a + ε_b` at some `x` and
   `G_a(x′) − G_b(x′) = ε_a + ε_b` at another. For fixed `n_a, n_b` the differences
   `G_b − G_a` take finitely many values and `ε_{n_a}(α/2) + ε_{n_b}(α/2)` is strictly monotone in
   `α`, so at all but finitely many `α` neither equation holds for any sample. Then the printed
   interval never contains `0`: its coverage under `F_a = F_b` is zero, not `1 − α`.
   Python: with 300 pairs of uniform samples of size 30 at `α = 0.05`, the printed `l` is positive
   in all 300 and the corrected `l` is `0` in all 300
   (`test_cor33_printed_misses_null_for_continuous_data`).
3. **Where it propagates.** Table 1 rejects `A =ᵈ B` when `l > 0`; with the printed `l` this
   rejects a true null at every `(n_a, n_b)` (`normLowPrinted_const_rejects`, point-mass model, for any
   positive radius). The first bullet of §3.2.6 ("`l > 0`") is then not equivalent to the second
   (`normLowPrinted_pos_not_reject`). Eq. (28) intersects the printed intervals over time and
   inherits the error: the same theorem shows that in the point-mass model the printed `l` is
   positive at every `(n_a, n_b)`. Figure 7 plots (28) for the SPS case study. The text says the
   sequential p-value falls below `0.01` "at the same time the confidence sequence excludes zero, when
   `l_t(0.01) > 0`". With the printed `l` the sequence would exclude zero from the start (item 2), so
   the figure was evidently drawn with the corrected `l`. This is an inference from the text; I have
   not seen the code.
4. **Repair.** With `l = max(0, sup d^l, −inf d^u)`: Corollary 3.3 (`measure_supNorm_band_fail_le`, `supNorm_mem`),
   the equivalence of the first two bullets (`normLow_pos_iff`), Table 1 (`measure_seqError_EQ_le`), and
   eq. (28) (`runningIntersection_cs`). This `l` is positive exactly when `sup d^l > 0` or
   `inf d^u < 0`, which is how §3.2.6 and §3.3.3 describe the rule in words ("`l > 0` is simply
   the logical OR of the rejection criteria of tests `A ≼ B` and `A ≽ B`").

Moderate rather than major because the interval for `‖d‖∞` is a secondary output, the one-sided
tests and all p-values avoid `l`, and the text states the correct rejection rule. A reader who
implements Table 1's third row from Corollary 3.3's formula, however, gets a test that always
rejects.

### 2. Equation (12): the closed-form p-value is half the root of (11) (minor)

With `n_a = n_b = n`, the root of (11) solves `2ε_n(α/2) = D` with `D = ‖d^+‖∞`, that is
`√(2 log(4/α)/n) = D`, so `α = 4 exp(−nD²/2)`, and the p-value of the test is
`min(1, 4 exp(−nD²/2))` (`pLE_equal_eq`). The paper prints `2 exp(−nD²/2)`, half the root
(`printedPValue_mul_two`), which is what `ε_n(α)` per arm gives, that is, without the union bound of
(8). The paper's own (13) and §3.2.6 use `4 exp`; at `n_a = n_b` the sandwich (13) pins the p-value to
`4 exp(−nD²/2)`.

*Lean.* The printed value is strictly below the p-value whenever it is below `1`
(`printedPValue_lt_pLE`), and this changes decisions. With eight observations equal to `1` in arm A
and eight equal to `0` in arm B, `D = 1`, the printed value is `2e^{−4} ≈ 0.037 < 0.05`, but the
level-`0.05` test does not reject, since `2ε_8(0.025) ≈ 1.047 > 1`, and the p-value
`4e^{−4} ≈ 0.073` is above `0.05` (`printedPValue_false_rejection`; numbers in `test_eq12_example_n8`).
An earlier version of this note cited `not_reject_at_printedPValue` as the refutation. That theorem
says only that the test does not reject at the level equal to the printed value. Rejection is strict,
so the same is true at the correct root, and the theorem alone does not show an error.

*By hand and exact computation.* Rejecting when the printed value is at most `α` is the level-`2α`
test, so the proved guarantee doubles. The actual error rate can be far below `α`, because the DKW
union-bound test is conservative: for continuous data with `n_a = n_b = n ≤ 1000`, the exact null
size of the printed rule, from the Gnedenko–Korolyuk law of the one-sided two-sample
Kolmogorov–Smirnov statistic, is below `(α/2)²` for `α ∈ {0.01, 0.05, 0.1}`, and at most
`6.2 × 10⁻⁴` at `α = 0.05` (`test_eq12_printed_rule_size`, with the law checked by enumeration for
`n ≤ 6`). The bound `(α/2)²` is not general: at `α = 0.5` and `n = 9` the size is
`0.0629 > 0.0625`, still far below `α`. I have no example in which the printed rule has size above
`α`, and claim none. Hence minor.

### 3. Section 3.3.1: the sequential closed form has `3624` where the root has `3224` (minor)

With (19) and `n_a = n_b = n`, `2ε_n(α/2) = D` gives
`0.8 log(3224/α) = n((D/2)/0.85)² − log log(en)`, so the sequential p-value is
`min(1, 3224 exp(−X))` with `X = (n((D/2)/0.85)² − log log(en))/0.8` (`pValueOf_howard_eq`). The
constant is `2 · 1612 = 3224`; the paper prints `3624` in both closed forms of §3.3.1. The printed
value is `3624/3224 ≈ 1.124` times the root (`printedSeq_eq`, `howardRoot_lt_printedSeq`), so it is
conservative and still valid, but it is not the root. The printed bracket
`[p_{max(n_a,n_b)}, p_{min(n_a,n_b)}]` for `n_a ≠ n_b` need not contain the root: with
`(n_a, n_b) = (1000, 1010)` and `D = 0.2` its lower end is `0.00124` and the root is `0.00120`, so a
bracketing root finder seeded with it can fail. With `3224` the bracket holds
(`pValueOf_sandwich_howard`, which uses that (19) is nonincreasing in `n`, `howardEps_anti`). The
single changed digit suggests a typo. Basis: the constant and the corrected bracket are proved in Lean;
the failure of the printed bracket is a floating-point computation
(`test_sec331_printed_bracket_fails`; also `test_sec331_root_3224`, `test_sec331_sandwich`).

### 4. Equation (19) is used at levels Howard & Ramdas's theorem does not cover (minor)

Howard & Ramdas (2022, Theorem 2) bound
`P(∃ t ≥ m : ‖F̂_t − F‖∞ > 0.85 √((log log(et/m) + C)/t)) ≤ 1612 e^{−1.25C}` for `C ≥ 7`. Setting
the bound to `α` gives `C = 0.8 log(1612/α)`, which is (19) with `m = 1`, and `C ≥ 7` holds iff
`α ≤ 1612e^{−35/4} ≈ 0.2554` (`howard_range_iff`). Lean derives the band (19) for `α` below this value
from their bound, taken as a hypothesis (`timeUniform_howard`). Their introduction states the closed form for
`α ∈ (0, 0.25)`.

The paper uses (19) at level `α/2` per arm for every `α`, including inside the root equation that
defines the sequential p-value. The guarantee (20), `P(p ≤ s for some (n_a, n_b)) ≤ s`, is then
proved for `s < 2 · 0.2554 ≈ 0.51`, not for every `s ≤ 1`. Lean proves (20) and (21) for any radius
that is time-uniform below a level cap `αmax`, for `s < min(1, 2αmax)` (`measure_pSeq_le`,
`measure_runMin_le`). With Szörényi et al.'s radius (18) the cap is `1`, the p-values are valid at every
level, and the running minimum is anytime valid in Johari et al.'s sense (`runMin_anytimeValid`,
`runMin_at_randomTime`). With (19) the cap is about `0.51`. No test at a conventional level is
affected; only p-values above `0.51` lack a guarantee.

Table 1, §3.3.2, and the confidence sequences (26)–(28) carry the same restriction when they use
(19): Lean proves them for `α < 2αmax`, about `0.51`. This is why (20), (21), §3.3.2, (26), and (27)
are `conditional`.

Minor: a missing hypothesis. Basis: the level range and the derivations are Lean; Howard & Ramdas's
theorem was read, not proved. I do not claim that (19) fails above `0.2554`, only that the cited
theorem does not cover it.

### 5. Theorem 3.4 and Appendix B: the set of rejecting levels can be empty (nit)

Appendix B defines `p = inf {α ∈ [0, 1] : sup_x d^l(α, x) > 0}` (24) and says "If there exists an
`x ∈ 𝒳` such that `d_{n_a,n_b}(x) > 0`, this set is not empty", where `d_{n_a,n_b}` is the empirical
difference. That is false. With one observation per arm, `1` in arm A and `0` in arm B, the empirical
difference is `1` on `[0, 1)`, yet no level in `(0, 1]` rejects (`appendixB_nonempty_false`), since
`2ε_1(1/2) = √(2 log 4) ≈ 1.665 > 1`. (At `α = 0` the radius is infinite, so that level rejects
nothing.) In general, with `n_a = n_b = n`, some level below `1` rejects iff `4 exp(−nD²/2) < 1`
(`exists_reject_dkw_iff`, `never_rejects_one`).

With `inf ∅ := 1` the p-value is `min(1, root)` (`pLE_eq_root`, `pGE_eq_root`), and the same cap applies
to (11), (12), (13), (14), the `4 exp` of §3.2.6, and §3.3.1. Reporting the uncapped root is harmless,
since a root of at least `1` rejects at no level, and Theorem 3.4 holds with the root as its p-value
(`measure_pValue_le`). So the labels that only omit the cap are `asStated` with severity nit, and
eq. (25), whose sentence contains the false claim, is `corrected` with severity nit. Basis: Lean.

### 6. Section 3.2.7: `r ≤ τ/2` gives diameter at most `τ` (remark)

The band on `d` has diameter at most `2(ε_a + ε_b) = 2r` (`diffU_sub_diffL_le`), so `r ≤ τ/2` gives
diameter at most `τ`, where the text says "less than `τ`". This is the boundary of a strict inequality.
§3.2.7's conclusion needs only diameter at most `τ` and holds: except with probability `α`, a band that
contains `0` everywhere comes with `‖d‖∞ ≤ τ` (`measure_tolerance_le`, `normUp_le_of_width`).

§3.3.3 prints no condition on `r`; it says only that the sample size for a band of radius `r` solves
`2ε_n(α/2) = r`. If `r < τ/2`, each of the three tests of Table 1 has stopped by that `n`, whatever the
data (`stops_of_sampleSize`), and such an `n` exists (`exists_sampleSize_stops`). At `r = τ/2` a band can
be `[0, τ]` at some `x`, so `u = τ`, and the test of `A =ᵈ B`, whose rule is `u < τ`, neither rejects
nor accepts (`test_sec327_boundary`, an exact example, not in Lean). An earlier version of this note
graded this a nit and marked §3.3.3 `corrected`; since §3.3.3 states nothing false, both labels are now
`asStated` with severity remark.

### 7. Smaller points

- **(19) is not tighter than (18) at small `n` (nit).** §3.3 says Howard et al. "obtain a tighter
  confidence sequence" than Szörényi et al. The radius (19) is wider than (18) for `n ≤ 186` at
  `α = 0.05`, and for `n ≤ 198`, `214`, and `228` at `α = 0.025`, `0.01`, and `0.005`. The ratio is
  about `1.25` at `n = 10` and `1.04` at `n = 100` (`α = 0.05`). The ordering was checked numerically for
  `n < 20000` (`test_eq19_not_tighter_for_small_n`). Early in a test, when fast detection matters most,
  (18) gives the narrower band. No guarantee is affected.
- **Eq. (22) (nit).** The product runs to `n − 1` where `n_a − 1` is meant, and the factor
  `(1 − G_a(𝒯 − t_{an_a})` lacks its closing parenthesis. Read from the LaTeX.
- **§3.3.1 (nit).** "Let `t = 1, 2, …` be an enumeration of `ℕ × ℕ` in the order in which they occur."
  The observed `(n_a, n_b)` form a path through `ℕ × ℕ` that increases one coordinate at a time, not an
  enumeration of `ℕ × ℕ`. Lean allows any path, which may depend on the data (`measure_runMin_le`).
- **The root of (11) has a closed form for unequal sample sizes (remark).** §3.2.5 says that for
  `n_a ≠ n_b` the root must be found numerically. Both radii are `√(log(4/α)/2)` times `n^{−1/2}`, so
  the root is `4 exp(−2D²/(n_a^{−1/2} + n_b^{−1/2})²)` (`dkwEps_add_closedRoot`,
  `pLE_eq_closedRoot`, proved in Lean). It replaces the sandwich (13).
- **The sample space `𝒳` (remark).** The paper never defines `𝒳`. The quantile band (7) needs the
  supremum in `Q_n(p) = sup {x ∈ 𝒳 : F_n(x) ≤ p}` to run over the reals. If `𝒳` is the integers
  and all 200 observations equal `5`, the upper band at `p = 1/2` and `α = 0.05` is `4`, below the
  true median `5` (exact example, `test_quantile_band_integer_sample_space`). Lean takes `𝒳 = ℝ`.

### Verified as stated

- **Proposition 3.1, Corollary 3.2** (`diffL_le_diff_le_diffU`, `measure_diff_band_fail_le`, `ciSup_diff_mem`,
  `ciInf_diff_mem`, `measure_sup_inf_band_fail_le`).
- **Theorem 3.4, Corollary 3.5.** The rejection rules have level `α` under `F_a ≥ F_b` and
  `F_a ≤ F_b` (`measure_diffL_pos_le`, `measure_diffU_neg_le`), the rules are
  `D > ε_{n_a}(α/2) + ε_{n_b}(α/2)` (`exists_diffL_pos_iff`, `exists_diffU_neg_iff`), the p-value of
  Theorem 3.4 is valid (`measure_pValue_le`), and both p-values are `min(1, root)` (`pLE_eq_root`,
  `pGE_eq_root`).
- **§3.2.6, test of `A = B`.** Both one-sided tests reject only off the same two-band event, so
  rejecting when either does has level `α` with no Bonferroni correction (`twoSided_typeI`), its
  p-value is `min(p^≼, p^≽)` (`pEQ_eq_min`), with `n_a = n_b` it is `min(1, 4 exp(−n‖d‖∞²/2))`
  (`pEQ_equal_eq`), and otherwise it lies between the two bounds the paper gives (`pEQ_sandwich`).
- **§3.2.6, equivalent statements.** Bullets 2, 3, and 4 are equivalent (`sup_inf_iff_exists`,
  `reject_iff_bands_disjoint`), and so is bullet 5, that the quantile bands are disjoint at some
  `p ∈ [0, 1]`, for any two samples, ties allowed (`quantile_bands_disjoint_ecdf_iff`). Bullet 1 needs
  the corrected `l` (finding 1).
- **(13), (15), (17), (18).** The sandwich (`pLE_sandwich`); `n = 2 log(4/α)/r²` gives radius
  exactly `r` (`dkw_radius_eq`, `dkw_radius_le`). For (17) with `n* ≥ 2`, DKW gives
  `2 exp(−2nε_n²) ≤ 2(α(n* − 1)/n²)² ≤ α(n* − 1)(1/(n − 1) − 1/n)`, which telescopes to `α`
  (`darlingRobbins_band_fail_le`); the argument is mine, since I did not read Darling and Robbins.
  Szörényi et al.'s radius is `ε_n(6α/(π²n²))`, and the union bound over `n` with `Σ 1/n² = π²/6`
  makes it time-uniform (`szEps_eq`, `szorenyi_timeUniform`).
- **(7) and the order statistics after it.** On the DKW event `Q_n^→(p − ε) ≤ Q(p) ≤ Q_n(p + ε)` for
  every `p`, for both versions of the true quantile (`measure_quantile_band_fail_le`,
  `measure_quantileR_band_fail_le`). `Q_n(p)` is the `(⌊np⌋ + 1)`-th order statistic for `p ∈ [0, 1)` and
  `Q_n^→(p)` the `⌈np⌉`-th for `p ∈ (0, 1]` (`empirical_quantiles_eq_orderStatistic`).
- **§3.1 and (1).** `B ≼ A` iff `E L(B) ≤ E L(A)` for every nondecreasing `L` with both expectations
  finite (`stochasticLE_iff_integral_le`, from TauCeti), and so `r_b − r_a ≤ 0`
  (`risk_difference_nonpos`).
- **§3.2.7, §3.3.2, Table 1 one-sided rows, §3.3.3, (23), (26), (27)** (`measure_tolerance_le`,
  `measure_seqError_LE_le`, `measure_seqError_GE_le`, `stops_of_sampleSize`,
  `measure_abs_band_fail_le`, `runningIntersection_cs`), the sequential ones below the level cap of
  finding 4, and the recursion `q_t = min(q_{t−1}, p_t)` of (21) (`runMin_succ`).

## Results

| Result | Verdict | Lean |
|---|---|---|
| Section 3.1, stochastic order; Equation (1) | specialization (TauCeti) | `stochasticLE_iff_integral_le`, `risk_difference_nonpos` |
| Equations (2), (3) | as stated | `measure_diffU_neg_le`, `twoSided_typeI` |
| Equation (4) | as stated (i.i.d. real data) | `dkw_iid` |
| Equations (5), (6), (8) | as stated | `band_fail_le`, `band_fail_le_iid`, `two_mul_exp_dkwEps`, `two_band_fail_le` |
| Equation (7) | as stated, both quantile versions | `measure_quantile_band_fail_le`, `measure_quantileR_band_fail_le`, `quantile_band`, `quantileR_band` |
| Section 3.2.2, order statistics | as stated | `empirical_quantiles_eq_orderStatistic` |
| Proposition 3.1, Equation (9) | as stated | `measure_diff_band_fail_le`, `diffL_le_diff_le_diffU` |
| Corollary 3.2 | as stated | `measure_sup_inf_band_fail_le`, `ciSup_diff_mem`, `ciInf_diff_mem` |
| Corollary 3.3, Equation (10) | corrected (moderate) | `measure_supNorm_band_fail_le`, `normLowPrinted_never_covers`, `supNorm_lt_normLowPrinted` |
| Theorem 3.4 | as stated (nit) | `measure_diffL_pos_le`, `measure_diffL_pos_le_of_iid`, `exists_diffL_pos_iff`, `measure_pValue_le`, `pLE_eq_root`, `exists_reject_dkw_iff`, `never_rejects_one` |
| Equation (11) | as stated (nit) | `pLE_eq_root`, `dkwEps_add_closedRoot` |
| Equation (12) | corrected (minor) | `pLE_equal_eq`, `printedPValue_mul_two`, `printedPValue_lt_pLE`, `printedPValue_false_rejection` |
| Equation (13) | as stated (nit) | `pLE_sandwich`, `pLE_eq_closedRoot` |
| Corollary 3.5, Equation (14) | as stated (nit) | `measure_diffU_neg_le`, `exists_diffU_neg_iff`, `pGE_eq_root` |
| Section 3.2.6, test of A = B | as stated (nit) | `twoSided_typeI`, `pEQ_eq_min`, `pEQ_equal_eq`, `pEQ_sandwich` |
| Section 3.2.6, equivalent statements | corrected (moderate) | `normLow_pos_iff`, `sup_inf_iff_exists`, `reject_iff_bands_disjoint`, `quantile_bands_disjoint_ecdf_iff`, `normLowPrinted_pos_not_reject` |
| Equation (15) | as stated | `dkw_radius_eq`, `dkw_radius_le` |
| Section 3.2.7, tolerance | as stated (remark) | `measure_tolerance_le`, `normUp_le_of_width`, `diffU_sub_diffL_le` |
| Equation (16) | as stated (definition) | `TimeUniform`, `allWithin_fail_le` |
| Equation (17) | as stated, `n* ≥ 2` | `darlingRobbins_band_fail_le`, `darlingRobbins_band_fail_le_iid` |
| Equation (18) | as stated | `szEps_eq`, `szorenyi_timeUniform`, `szorenyi_timeUniform_iid` |
| Equation (19) | conditional (minor): `α < αmax`, cited theorem | `timeUniform_howard`, `howard_range_iff`, `howardEps_anti` |
| Section 3.3.1, closed form | corrected (minor) | `pValueOf_howard_eq`, `printedSeq_eq`, `howardRoot_lt_printedSeq`, `pValueOf_sandwich_howard` |
| Equations (20), (21) | conditional (minor): `s < min(1, 2αmax)` | `measure_pSeq_le`, `runMin_succ`, `measure_runMin_le`, `runMin_anytimeValid`, `runMin_at_randomTime` |
| Section 3.3.2, approximate null | conditional (minor): `α < 2αmax` | `measure_seqError_LE_le`, `measure_seqError_GE_le`, `measure_seqError_EQ_le`, `lt_of_accept`, `neg_lt_of_accept`, `abs_lt_of_accept` |
| Table 1 | corrected (moderate) | `measure_seqError_LE_le`, `measure_seqError_GE_le`, `measure_seqError_EQ_le`, `normLowPrinted_const_rejects` |
| Section 3.3.3, maximum sample size | as stated (remark) | `stops_of_sampleSize`, `exists_sampleSize_stops`, `stops_of_band_lt` |
| Equation (23) | as stated | `measure_abs_band_fail_le`, `absLow_le_abs_le` |
| Equation (24) | as stated with `inf ∅ := 1` (nit) | `pValueOf_le_one`, `never_rejects_one` |
| Equation (25) | corrected (nit) | `pLE_eq_root`, `appendixB_nonempty_false` |
| Equations (26), (27) | conditional (minor): `α < 2αmax` | `runningIntersection_cs` |
| Equation (28) | corrected (moderate) | `runningIntersection_cs`, `normLowPrinted_const_rejects` |
| Equation (22); Section 4; Appendix E | not formalized | |

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| All fixed-`n` results | `DKW μ Fn F` for each arm | The only property of the samples the paper uses | Discharged for i.i.d. real data (`dkw_iid`) |
| (4) and the i.i.d. versions | Observations measurable, independent, with a common law on `ℝ` | Setting of (4) | Stated by the paper, apart from measurability |
| (7), §3.2.2, §3.2.6 bullet 5 | `𝒳 = ℝ` | The band can fail on the integers (finding 7) | Not stated by the paper |
| (7), left-continuous quantile | `F` nondecreasing | Needed to invert `F` | Implied: `F` is a distribution function |
| Prop. 3.1 to Cor. 3.5, (23), sequential results | `F_a`, `F_b` take values in `[0, 1]` | The bands are clipped to `[0, 1]` | Implied |
| p-value identities (11)–(14), (25), §3.2.6 | Empirical functions in `[0, 1]`; sample sizes positive | The equivalence between rejection and `D > ε_a + ε_b` | Implied |
| Sup-norm results | `𝒳` nonempty | Suprema over an empty set are `0` in Lean | Implied |
| All fixed-`n` results | `n_a, n_b ≥ 1`, `0 < α < 4` (`α < 2` for one band) | DKW at `n ≥ 1`; positive radius | Implied, and wider than `α ∈ (0, 1)` |
| (11), (24), (25) | `inf ∅ := 1` | No level may reject | Convention added (finding 5) |
| §3.1, (1) | `L(A)` and `L(B)` integrable | Expected losses must exist | Regularity |
| (17) | `n* ≥ 2`, `0 < α ≤ 1` | At `n* = 1` the formula contains `log 0` | Implied by the formula |
| (19) | `HowardRamdasBound`: Howard & Ramdas's Theorem 2 with `m = 1`, `C ≥ 7` | The band is their theorem | Cited, not proved; satisfiable (`howardRamdasBound_const`) |
| (19) | `α < 1612e^{−35/4}` | `C ≥ 7` in the cited theorem | Omitted by the paper (finding 4) |
| (20), (21), Table 1, §3.3.2, (26)–(28) | `TimeUniform` for both arms, `α < 2αmax` | Simultaneous coverage at every `(n_a, n_b)` | Holds with cap `1` for (18) from DKW, and with cap `0.2554` for (19) under the cited theorem |
| (20), (21) | The radius is nonincreasing in the level | The tests must be nested for the p-value | Implied by the formulas (18) and (19) |
| (21), anytime validity at every level | `2αmax ≥ 1` | Covers every `s ≤ 1` | Holds for (18), not known for (19) |
| §3.3.3 (`stops_of_sampleSize`) | `r < τ/2` | At `r = τ/2` a test need not have stopped | Boundary case (finding 6) |

## Non-vacuity

The hypotheses are satisfiable. In the point-mass model every arm's data are constant at `c`, so
the empirical distribution function is `1{c ≤ x}` for every `n` (`ecdf_const`) and every band
holds: `DKW` and `TimeUniform` hold for any radius (`dkw_const`, `timeUniform_const`). There the
corrected interval covers `‖d‖∞ = 0` (`normLow_const_covers`) and the corrected rule never rejects
(`const_not_rejected`), while the printed `l` rejects (`normLowPrinted_const_rejects`). With
Szörényi et al.'s radius the time-uniform hypothesis follows from the DKW hypothesis
(`szorenyi_timeUniform`), so it adds no assumption. Since JRN-689 the DKW hypothesis also holds for
every i.i.d. real sample (`dkw_iid`), so the fixed-`n` results, the Darling–Robbins band, and the
Szörényi sequential band are not vacuous for any law. Howard & Ramdas's bound holds in the point-mass
model (`howardRamdasBound_const`), so the hypothesis of (19) is satisfiable.

## Not formalized, and why

- **Howard & Ramdas's Theorem 2** behind (19): cited; it enters as the hypothesis `HowardRamdasBound`.
  They say their proof is based on inequality 13.2.1 of Shorack and Wellner (1986). I did not read the
  proof or search upstream for that inequality.
- **Eq. (22) and §3.4**: the renewal likelihood is a model; the proposed test feeds waiting times
  into §3.3, whose guarantees then need the waiting times to be i.i.d., which is the renewal
  assumption.
- **§3.3.2's power-one claim** (citing Howard & Ramdas), **§4** (case studies), and **Appendix E**
  (simulations): data and cited asymptotics. The numbers in §4 and Appendix E were not checked.
- **In Python only**: the comparison of (19) with (18), the exact size of the printed rule (12), the
  failure of the printed bracket of §3.3.1, the boundary `r = τ/2`, and the integer sample space.

## Upstream search

Searched on 2026-12-24 with `scripts/find-upstream.py`; logs
`2026-12-24-lindon-sanden-shirikian-rederiv.txt`,
`2026-12-24-lindon-sanden-shirikian-rederiv-timeuniform.txt` (the reviewer's), and
`2026-12-24-lindon-sanden-shirikian-fixes.txt` in `~/data/experiment-lib/logs/upstream-search/`.

- **DKW inequality with Massart's constant: present and used.** Next section.
- **Stochastic order and nondecreasing losses: present and used.**
  `MeasureTheory.Measure.cdf_le_iff_integral_le_of_monotone`
  (`TauCeti/Probability/StochasticOrder/Integral.lean`). PaperLib has the same equivalence through
  upper sets: `isStochasticallyDominated_iff_forall_integral_le_of_isFiniteMeasure` and
  `isStochasticallyDominated_iff_cdf_le` (`PaperLib/Probability/Coupling/MonotoneCoupling.lean`).
- **Order statistics: present and used.** `TauCeti.orderStatistic` and `orderStatistic_le_iff`
  (`TauCeti/Data/Fin/Tuple/OrderStatistic.lean`); PaperLib has its own version
  (`PaperLib/Data/Fintype/OrderStatistic.lean`). The link to the paper's extended-real quantiles is
  proved here.
- **Time-uniform DKW band (Howard & Ramdas): absent.** Terms `Howard.?.?.?Ramdas`, `time.?uniform`,
  `iterated logarithm`, `empirical process`, `Darling`, and `Kolmogorov.?Smirnov distance`. The nearest
  results are time-uniform bounds for means and self-normalized sums (LMLExplore
  `IteratedLogarithm.lean`, PaperLib `MixtureSelfNormalized.lean`), which are not uniform over the
  distribution function.
- **Darling & Robbins's radius (17): absent** as a theorem (`Darling.?.?.?Robbins` finds citations
  only). Proved here from the DKW inequality.

## Upstream: the DKW inequality (JRN-689)

Before JRN-689, eq. (4) was recorded with `paper_not_formalized` and entered every probability
result as the hypothesis `DKW`. PaperLib now proves Massart's inequality:
`ProbabilityTheory.dvoretzkyKieferWolfowitz_massart`
(`PaperLib/Statistics/Nonparametric/DvoretzkyKieferWolfowitz.lean`). For a Borel probability
measure `ν` on `ℝ`, a nonempty finite index type `κ` and `X : κ → Ω → ℝ` measurable, independent
and each of law `ν`, it bounds `P{ε ≤ D_KS(P̂_X, ν)}` by `2 exp(−2|κ|ε²)` for every `ε ≥ 0`, where
`D_KS` is the Kolmogorov–Smirnov distance between the empirical and true distribution functions.

How the hypotheses are met (`IID.lean`, `dkw_iid`):

- *i.i.d.* The paper samples each arm i.i.d. from its law; `dkw_iid` assumes `iIndepFun X μ` and
  `μ.map (X i) = ν` for the sequence `X : ℕ → Ω → ℝ`, and restricts to `κ = Fin n` with
  `iIndepFun.precomp Fin.val_injective`. `IsProbabilityMeasure` is assumed for `μ` and `ν`.
- *Measurability.* Each `X i` is assumed measurable. The event `{¬ Within …}` needs no
  measurability: it is contained in the KS event and `μ` is monotone.
- *Continuity.* None. Massart's bound holds for every `ν`, atoms included (PaperLib transfers to
  the uniform case by the quantile coupling), so `F = cdf ν` may jump.
- *Real line.* The upstream theorem is for real-valued data; the paper's metrics are real, and
  `Bands.lean` works on any `X`, so this specializes `X := ℝ`.
- *Event.* `DKW` bounds `μ{∃ t, |F_n(t) − F(t)| > ε}`; that event lies inside the upstream
  `{ε ≤ D_KS}` since each `|F_n(t) − F(t)| ≤ D_KS` (`abs_cdf_sub_le_kolmogorovSmirnovDist`). The
  local `ecdf xs n t = #{i < n : xs i ≤ t}/n` equals PaperLib's `empiricalCdfOfFintype` of
  `(xs 0, …, xs (n − 1))` (`ecdf_eq_empiricalCdfOfFintype`).
- *Sample size and level.* `DKW` asks `n ≥ 1` and `ε > 0`; upstream allows `ε ≥ 0` and needs
  `κ` nonempty, which `n ≥ 1` gives.

New declarations in `IID.lean`: `ecdf_eq_empiricalCdfOfFintype`, `cdf_unitValued`, `dkw_iid`,
`band_fail_le_iid` (eq. (5)), `measure_diffL_pos_le_of_iid` (Theorem 3.4, two i.i.d. arms that need not be
independent of each other), `szorenyi_timeUniform_iid` (eq. (18)). Tag changes in `Paper.lean`:
"Equation (4)" moves from `paper_not_formalized` to `paper_result` with verdict `asStated`
(`eq_4 := dkw_iid`); new aliases `eq_5_iid`, `thm_3_4_iid` and `eq_18_valid_iid` keep their
labels' existing verdicts (`asStated`; Theorem 3.4 keeps severity `nit`). No alias was removed or
renamed. The other results keep the `DKW` hypothesis, which is weaker than i.i.d. sampling, so the
existing statements still apply to any data that satisfy it.

## Connection to Johari, Koomen, Pekelis & Walsh

Johari et al. (2022; `ExperimentLib/Papers/JohariKoomenPekelisWalsh/`) build always-valid
p-values from mixture likelihood ratios. Lindon, Sanden & Shirikian use no likelihood ratio, so the
overlap is the definition of anytime validity: `Sequential.lean` imports
`ExperimentLib/Statistics/Sequential/AlwaysValid.lean`, proves
that the running minimum (21) is `IsAnytimeValid` when the radius is time-uniform at every level,
and gets validity at data-dependent stopping times from `IsAnytimeValid.at_randomTime`. Johari et
al.'s `seqPValue` construction assumes a level-`α` test at every `α ∈ (0, 1)`; with (19) only
levels below about `0.51` are available, so (20) and (21) are proved from `pValueOf_valid`, which
allows a level cap.

## Statement grades

The first back-translation (2026-12-24, a reviewer who read only the Lean) covered the 80 aliases of the
earlier version. The entries below for new and changed statements were written and graded by the
agent who wrote the Lean. An independent reader then checked them and corrected two grades
(`sec_3_3_3` and `sec_3_3_3_exists`):
`sec_3_1`, `eq_1`, `eq_7_right_prob`, `sec_3_2_2`, `eq_10`, `thm_3_4_root`, `eq_11`,
`eq_11_exists`, `eq_12`, `eq_12_printed_lt`, `eq_12_counterexample`, `eq_13`, `eq_13_closed`,
`cor_3_5_root`, `eq_14`, `sec_3_2_6_min`, `sec_3_2_6_closed`, `sec_3_2_6_sandwich`,
`sec_3_2_6_bullet_5`, `sec_3_2_7`, `eq_17`, `eq_17_iid`, `eq_19`, `sec_3_3_2_le_prob`,
`sec_3_3_2_ge_prob`, `sec_3_3_2_eq_prob`, `sec_3_3_3`, `sec_3_3_3_exists`, `eq_25`,
`eq_25_counterexample`, and `eq_28_counterexample`.
Six entries keep the reviewer's translation of an unchanged statement under a new alias name or with a
grade of `side result`, because another alias now carries the label:
`sec_3_2_7_up`, `sec_3_3_2_le`, `sec_3_3_2_ge`, `sec_3_3_2_eq`, `sec_3_3_3_band`,
and `eq_19_range`.

```yaml
- alias: sec_3_1
  label: "Section 3.1, stochastic order"
  grade: "regularity"
  back_translation: |
    nu_a, nu_b probability measures on R, with cdfs Fa, Fb. Then Fa(x) ≤ Fb(x) for all x if and
    only if,
    for every nondecreasing L : R → R integrable under both laws,
    integral of L d(nu_b) ≤ integral of L d(nu_a).
    The paper says 'all non-decreasing L'; integrability is the added condition.
- alias: eq_1
  label: "Equation (1)"
  grade: "regularity"
  back_translation: |
    A, B measurable real random variables on two probability spaces, with laws whose cdfs satisfy
    F_A ≤ F_B everywhere. For every nondecreasing L with L(A), L(B) integrable: E L(B) - E L(A) ≤
    0.
- alias: eq_2
  label: "Equation (2)"
  grade: "matched"
  back_translation: |
    Data: DKW(Fan,Fa) and DKW(Fbn,Fb); Fa, Fb in [0,1]; integers na, nb ≥ 1; radii e_a =
    eps_na(a/2), e_b = eps_nb(a/2) in the bands, built from G_a = Fan_na(omega), G_b =
    Fbn_nb(omega).
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x)
    - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.
    If Fa(x) ≤ Fb(x) for all x and 0 < a < 4, then
    mu{ exists x with dU(x) < 0 } ≤ a.
    The null F_a ≤ F_b (that is F_b ≥ F_a) of eq. (2) appears as this hypothesis; the alternative
    is not stated.
- alias: eq_3
  label: "Equation (3)"
  grade: "matched"
  back_translation: |
    Data: DKW(Fan,Fa) and DKW(Fbn,Fb); Fa, Fb in [0,1]; integers na, nb ≥ 1; radii e_a =
    eps_na(a/2), e_b = eps_nb(a/2) in the bands, built from G_a = Fan_na(omega), G_b =
    Fbn_nb(omega).
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x)
    - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.
    If Fa(x) = Fb(x) for all x and 0 < a < 4, then
    mu{ exists x with dL(x) > 0 or dU(x) < 0 } ≤ a.
    The null F_a = F_b of eq. (3) appears as this hypothesis; the alternative is not stated.
- alias: eq_4
  label: "Equation (4)"
  grade: "matched"
  back_translation: |
    mu a probability measure, nu a Borel probability measure on R (atoms allowed). X_i (i =
    0,1,...)
    measurable, mutually independent real random variables, each of law nu. Let
    F_n(t) = #{i lt n : X_i ≤ t}/n. Then for every integer n ≥ 1 and e > 0,
    mu{ sup_t |F_n(t) - cdf_nu(t)| ≤ e fails } ≤ 2 exp(-2 n e^2).
- alias: eq_5
  label: "Equation (5)"
  grade: "matched"
  back_translation: |
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).
    If DKW(Fn,F) holds, n ≥ 1 an integer and 0 < a < 2, then
    mu{ sup_x |Fn_n(x) - F(x)| ≤ eps_n(a) fails } ≤ a.
- alias: eq_5_iid
  label: "Equation (5)"
  grade: "matched"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    For X_i iid real with law nu (measurable, independent; mu a probability), F_n the
    empirical cdf of the first n, any integer n ≥ 1 and 0 < a < 2:
    mu{ sup_t |F_n(t) - cdf_nu(t)| ≤ eps_n(a) fails } ≤ a.
- alias: eq_6
  label: "Equation (6)"
  grade: "matched"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    For real n > 0 and 0 < a ≤ 2: 2 exp(-2 n eps_n(a)^2) = a.
- alias: eq_7
  label: "Equation (7)"
  grade: "side result"
  back_translation: |
    G, F : R → R arbitrary, F nondecreasing, and |G(x) - F(x)| ≤ e for all x. Quantiles are in
    [-inf, +inf]: Q(p) = inf{x : F(x) ≥ p}; Qup_G(p) = sup{x : G(x) ≤ p}; Qlo_G(p) =
    sup{x : G(x) lt p} if p > 0, and -inf otherwise (inf of the empty set is +inf, sup is -inf).
    Then for every real p: Qlo_G(p - e) ≤ Q(p) ≤ Qup_G(p + e). Deterministic.
- alias: eq_7_right
  label: "Equation (7)"
  grade: "side result"
  back_translation: |
    G, F : R → R arbitrary with |G - F| ≤ e everywhere; Q+(p) = sup{x : F(x) ≤ p}, with Qup, Qlo
    as for quantile_band (extended reals). For every p: Qlo_G(p - e) ≤ Q+(p) ≤ Qup_G(p + e).
    No monotonicity. Deterministic.
- alias: eq_7_prob
  label: "Equation (7)"
  grade: "matched"
  back_translation: |
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  X = R. If DKW(Fn,F), F nondecreasing, n ≥ 1, 0 < a < 2, then
    mu{ not [ for all p: Qlo_Fn_n(p - eps_n(a)) ≤ Q(p) ≤ Qup_Fn_n(p + eps_n(a)) ] } ≤ a,
    with Q(p) = inf{x : F(x) ≥ p}, Qup_G(p) = sup{x : G(x) ≤ p}, Qlo_G(p) = sup{x : G(x) < p} for
    p > 0 and -inf otherwise, all extended-real.
- alias: eq_7_right_prob
  label: "Equation (7)"
  grade: "matched"
  back_translation: |
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  X = R.
    Extended reals: Qup_G(p) = sup{x real : G(x) ≤ p}; Qlo_G(p) = sup{x real : G(x) lt p}
    if p > 0, and -inf otherwise. Q+(p) = sup{x : F(x) ≤ p}. If DKW(Fn,F), n ≥ 1, 0 lt a lt 2,
    then
    mu{ not [ for all p: Qlo_Fn_n(p - eps_n(a)) ≤ Q+(p) ≤ Qup_Fn_n(p + eps_n(a)) ] } ≤ a.
    F need not be monotone.
- alias: sec_3_2_2
  label: "Section 3.2.2, order statistics"
  grade: "matched"
  back_translation: |
    Extended reals: Qup_G(p) = sup{x real : G(x) ≤ p}; Qlo_G(p) = sup{x real : G(x) lt p} if p >
    0, and -inf otherwise.
    xs any real sequence, n ≥ 1, F_n the empirical cdf of the first n values, x_(k) the k-th
    smallest of
    them (k = 1..n, repeated values kept). Then Qup_F_n(p) = x_(floor(np)+1) for every p in
    [0,1), and
    Qlo_F_n(p) = x_(ceil(np)) for every p in (0,1]. Positions in Lean start at 0.
- alias: eq_8
  label: "Equation (8)"
  grade: "matched"
  back_translation: |
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  If DKW(Fan,Fa), DKW(Fbn,Fb), integers na, nb ≥ 1, 0 < a < 4, then
    mu{ not [ sup|Fan_na - Fa| ≤ eps_na(a/2) and sup|Fbn_nb - Fb| ≤ eps_nb(a/2) ] } ≤ a.
    No independence between arms.
- alias: prop_3_1
  label: "Proposition 3.1"
  grade: "matched"
  back_translation: |
    Data: DKW(Fan,Fa) and DKW(Fbn,Fb); Fa, Fb in [0,1]; integers na, nb ≥ 1; radii e_a =
    eps_na(a/2), e_b = eps_nb(a/2) in the bands, built from G_a = Fan_na(omega), G_b =
    Fbn_nb(omega).
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x)
    - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Fa, Fb
    take values in [0,1] (no monotonicity or cdf property assumed).
    For 0 < a < 4:
    mu{ not [ for all x: dL(x) ≤ Fb(x) - Fa(x) ≤ dU(x) ] } ≤ a.
- alias: prop_3_1_event
  label: "Proposition 3.1"
  grade: "side result"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Fa, Fb take values in [0,1]
    (no monotonicity or cdf property assumed).  Ga, Gb arbitrary with |Ga - Fa| ≤ e_a and |Gb -
    Fb| ≤ e_b everywhere. Then for
    every x: dL(x) ≤ Fb(x) - Fa(x) ≤ dU(x). Deterministic.
- alias: eq_9
  label: "Equation (9)"
  grade: "matched"
  back_translation: |
    Data: DKW(Fan,Fa) and DKW(Fbn,Fb); Fa, Fb in [0,1]; integers na, nb ≥ 1; radii e_a =
    eps_na(a/2), e_b = eps_nb(a/2) in the bands, built from G_a = Fan_na(omega), G_b =
    Fbn_nb(omega).
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x)
    - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Fa, Fb
    take values in [0,1] (no monotonicity or cdf property assumed).
    For 0 < a < 4:
    mu{ not [ for all x: dL(x) ≤ Fb(x) - Fa(x) ≤ dU(x) ] } ≤ a.
- alias: cor_3_2
  label: "Corollary 3.2"
  grade: "matched"
  back_translation: |
    Data: DKW(Fan,Fa) and DKW(Fbn,Fb); Fa, Fb in [0,1]; integers na, nb ≥ 1; radii e_a =
    eps_na(a/2), e_b = eps_nb(a/2) in the bands, built from G_a = Fan_na(omega), G_b =
    Fbn_nb(omega).
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x)
    - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Fa, Fb
    take values in [0,1] (no monotonicity or cdf property assumed).
    For 0 < a < 4: except on a set of mu-measure at most a, BOTH
    sup dL ≤ sup (Fb - Fa) ≤ sup dU and inf dL ≤ inf (Fb - Fa) ≤ inf dU.
- alias: cor_3_2_sup
  label: "Corollary 3.2"
  grade: "side result"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Fa, Fb take values in [0,1]
    (no monotonicity or cdf property assumed).  If |Ga - Fa| ≤ e_a and |Gb - Fb| ≤ e_b everywhere
    then
    sup_x dL(x) ≤ sup_x (Fb - Fa)(x) ≤ sup_x dU(x). Real conditional supremum (0 on empty X).
- alias: cor_3_2_inf
  label: "Corollary 3.2"
  grade: "side result"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Fa, Fb take values in [0,1]
    (no monotonicity or cdf property assumed).  If |Ga - Fa| ≤ e_a and |Gb - Fb| ≤ e_b everywhere
    then
    inf_x dL(x) ≤ inf_x (Fb - Fa)(x) ≤ inf_x dU(x). (0 on empty X.)
- alias: cor_3_3
  label: "Corollary 3.3"
  grade: "repair"
  back_translation: |
    Data: DKW(Fan,Fa) and DKW(Fbn,Fb); Fa, Fb in [0,1]; integers na, nb ≥ 1; radii e_a =
    eps_na(a/2), e_b = eps_nb(a/2) in the bands, built from G_a = Fan_na(omega), G_b =
    Fbn_nb(omega).
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x)
    - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Fa, Fb
    take values in [0,1] (no monotonicity or cdf property assumed).  supnorm(f) = sup_x |f(x)|. l
    = max(0, sup_x dL, -inf_x dU). u = max(|inf_x dL|, |sup_x dU|). l_printed = max(|inf_x dU|,
    |sup_x dL|).
    X nonempty, 0 < a < 4: mu{ not [ l ≤ supnorm(Fb - Fa) ≤ u ] } ≤ a.
- alias: cor_3_3_counterexample
  label: "Corollary 3.3"
  grade: "counterexample"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  supnorm(f) = sup_x |f(x)|. l
    = max(0, sup_x dL, -inf_x dU). u = max(|inf_x dL|, |sup_x dU|). l_printed = max(|inf_x dU|,
    |sup_x dL|).
    mu a probability measure, c real, integers na, nb ≥ 1, 0 < a < 1. Both arms' 'empirical cdfs'
    are those of the constant data c (equal to 1[c ≤ t]), radii eps_na(a/2), eps_nb(a/2). Then
    a < mu{ not [ l_printed ≤ supnorm(Fc - Fc) ≤ u ] }, where Fc(t) = 1[c ≤ t], so the middle term
    is identically 0. (The event does not depend on omega; the measure is in fact 1, only '> a'
    is stated.)
- alias: cor_3_3_printed_excludes
  label: "Corollary 3.3"
  grade: "side result"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  supnorm(f) = sup_x |f(x)|. l
    = max(0, sup_x dL, -inf_x dU). u = max(|inf_x dL|, |sup_x dU|). l_printed = max(|inf_x dU|,
    |sup_x dL|).  X nonempty, F : X → R arbitrary, G : X → [0,1], e_a, e_b > 0, both arms'
    empirical
    function equal to G. Then supnorm(F - F) (= 0) lt l_printed(G, G, e_a, e_b). I.e. l_printed >
    0.
- alias: eq_10
  label: "Equation (10)"
  grade: "repair"
  back_translation: |
    Data: DKW(Fan,Fa) and DKW(Fbn,Fb); Fa, Fb in [0,1]; integers na, nb ≥ 1; radii e_a =
    eps_na(a/2), e_b = eps_nb(a/2) in the bands, built from G_a = Fan_na(omega), G_b =
    Fbn_nb(omega).
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x)
    - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Fa, Fb
    take values in [0,1] (no monotonicity or cdf property assumed).  supnorm(f) = sup_x |f(x)|. l
    = max(0, sup_x dL, -inf_x dU). u = max(|inf_x dL|, |sup_x dU|). l_printed = max(|inf_x dU|,
    |sup_x dL|).
    X nonempty, 0 < a < 4: mu{ not [ l ≤ supnorm(Fb - Fa) ≤ u ] } ≤ a.

    The printed lower bound l_printed is replaced by l.
- alias: eq_10_counterexample
  label: "Equation (10)"
  grade: "counterexample"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  supnorm(f) = sup_x |f(x)|. l
    = max(0, sup_x dL, -inf_x dU). u = max(|inf_x dL|, |sup_x dU|). l_printed = max(|inf_x dU|,
    |sup_x dL|).
    mu a probability measure, c real, integers na, nb ≥ 1, 0 < a < 1. Both arms' 'empirical cdfs'
    are those of the constant data c (equal to 1[c ≤ t]), radii eps_na(a/2), eps_nb(a/2). Then
    a < mu{ not [ l_printed ≤ supnorm(Fc - Fc) ≤ u ] }, where Fc(t) = 1[c ≤ t], so the middle term
    is identically 0. (The event does not depend on omega; the measure is in fact 1, only '> a'
    is stated.)
- alias: thm_3_4
  label: "Theorem 3.4"
  grade: "matched"
  back_translation: |
    Data: DKW(Fan,Fa) and DKW(Fbn,Fb); Fa, Fb in [0,1]; integers na, nb ≥ 1; radii e_a =
    eps_na(a/2), e_b = eps_nb(a/2) in the bands, built from G_a = Fan_na(omega), G_b =
    Fbn_nb(omega).
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x)
    - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.
    If Fb(x) ≤ Fa(x) for all x and 0 lt a lt 4: mu{ exists x with dL(x) > 0 } ≤ a.
- alias: thm_3_4_iid
  label: "Theorem 3.4"
  grade: "matched"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  mu a probability; arm a data
    Xa_i iid with law nu_a, arm b data Xb_i iid with law
    nu_b (measurable, independent within arm; arms may be dependent on each other). Fa, Fb their
    cdfs
    with Fb ≤ Fa everywhere; integers na, nb ≥ 1; 0 < a < 4. With G_a, G_b the empirical cdfs and
    radii eps_na(a/2), eps_nb(a/2): mu{ exists t with dL(t) > 0 } ≤ a.
- alias: thm_3_4_reject_iff
  label: "Theorem 3.4"
  grade: "side result"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  X nonempty; Ga, Gb : X →
    [0,1]; e_a, e_b > 0 arbitrary. Then
    (exists x, dL(x) > 0)  iff  e_a + e_b < sup_x (Gb(x) - Ga(x)).
- alias: thm_3_4_pvalue
  label: "Theorem 3.4"
  grade: "side result"
  back_translation: |
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x)
    - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  pval(R) =
    inf( {1} union {a in (0,1) : R(a)} ), for a predicate R of the level a.  Fa, Fb take values
    in [0,1] (no monotonicity or cdf property assumed).
    DKW for both arms, Fb ≤ Fa everywhere, integers na, nb ≥ 1, 0 ≤ s < 1. With
    p(omega) = pval(a → exists x, dL(x) > 0 with radii eps_na(a/2), eps_nb(a/2)):
    mu{ p ≤ s } ≤ s.
- alias: thm_3_4_root
  label: "Theorem 3.4"
  grade: "regularity"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b. pval(R) = inf( {1} union {a
    in (0,1) : R(a)} ), for a predicate R of the level a.
    X nonempty; Ga, Gb : X → [0,1]; real na, nb > 0; radii at level a are eps_na(a/2),
    eps_nb(a/2).
    pLE = pval(a → exists x with dL(x) > 0). Dp = sup_x max(Gb(x) - Ga(x), 0).
    If alpha* > 0 solves eps_na(alpha*/2) + eps_nb(alpha*/2) = Dp, then pLE = min(1, alpha*).
- alias: thm_3_4_nonempty
  label: "Theorem 3.4"
  grade: "side result"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    For real n > 0 and D ≥ 0: (exists a in (0,1) with 2 eps_n(a/2) < D) iff 4 exp(-n D^2/2) < 1.
- alias: thm_3_4_empty
  label: "Theorem 3.4"
  grade: "side result"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    For 0 ≤ D ≤ 1 there is no a in (0,1) with 2 eps_1(a/2) < D (one observation per arm).
- alias: eq_11
  label: "Equation (11)"
  grade: "regularity"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b. pval(R) = inf( {1} union {a
    in (0,1) : R(a)} ), for a predicate R of the level a.
    X nonempty; Ga, Gb : X → [0,1]; real na, nb > 0; radii at level a are eps_na(a/2),
    eps_nb(a/2).
    pLE = pval(a → exists x with dL(x) > 0). Dp = sup_x max(Gb(x) - Ga(x), 0).
    If alpha* > 0 solves eps_na(alpha*/2) + eps_nb(alpha*/2) = Dp, then pLE = min(1, alpha*).
    The paper has alpha* without the cap at 1.
- alias: eq_11_exists
  label: "Equation (11)"
  grade: "side result"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Real na, nb > 0, D ≥ 0, r = 4 exp(-2 D^2/(1/sqrt(na) + 1/sqrt(nb))^2):
    eps_na(r/2) + eps_nb(r/2) = D.
- alias: eq_12
  label: "Equation (12)"
  grade: "repair"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b. pval(R) = inf( {1} union {a
    in (0,1) : R(a)} ), for a predicate R of the level a.
    X nonempty; Ga, Gb : X → [0,1]; real na, nb > 0; radii at level a are eps_na(a/2),
    eps_nb(a/2).
    pLE = pval(a → exists x with dL(x) > 0). Dp = sup_x max(Gb(x) - Ga(x), 0).
    With na = nb = n: pLE = min(1, 4 exp(-n Dp^2/2)). The paper prints 2 exp(-n Dp^2/2).
- alias: eq_12_half
  label: "Equation (12)"
  grade: "side result"
  back_translation: |
    For all real n, D (no hypotheses): (2 exp(-n D^2/2)) * 2 = 4 exp(-n D^2/2).
    printedPValue(n,D) is
    by definition 2 exp(-n D^2/2).
- alias: eq_12_printed_lt
  label: "Equation (12)"
  grade: "side result"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b. pval(R) = inf( {1} union {a
    in (0,1) : R(a)} ), for a predicate R of the level a.
    X nonempty; Ga, Gb : X → [0,1]; real na, nb > 0; radii at level a are eps_na(a/2),
    eps_nb(a/2).
    pLE = pval(a → exists x with dL(x) > 0). Dp = sup_x max(Gb(x) - Ga(x), 0).
    With na = nb = n and q = 2 exp(-n Dp^2/2) (the printed value): if q lt 1 then q lt pLE.
- alias: eq_12_counterexample
  label: "Equation (12)"
  grade: "counterexample"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b. pval(R) = inf( {1} union {a
    in (0,1) : R(a)} ), for a predicate R of the level a.
    Arm A: eight observations equal to 1. Arm B: eight equal to 0. Ga, Gb their empirical cdfs,
    Dp = sup max(Gb - Ga, 0). Then (i) 2 exp(-8 Dp^2/2) lt 1/20;
    (ii) at level 1/20 (radii eps_8(1/40)) there is no x with dL(x) > 0; and
    (iii) pval(a → exists x with dL(x) > 0) > 1/20.
- alias: eq_13
  label: "Equation (13)"
  grade: "regularity"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b. pval(R) = inf( {1} union {a
    in (0,1) : R(a)} ), for a predicate R of the level a.
    X nonempty; Ga, Gb : X → [0,1]; real na, nb > 0; radii at level a are eps_na(a/2),
    eps_nb(a/2).
    pLE = pval(a → exists x with dL(x) > 0). Dp = sup_x max(Gb(x) - Ga(x), 0).
    min(1, 4 exp(-max(na,nb) Dp^2/2)) ≤ pLE ≤ min(1, 4 exp(-min(na,nb) Dp^2/2)).
    The paper has the two bounds without the cap at 1.
- alias: eq_13_closed
  label: "Equation (13)"
  grade: "side result"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b. pval(R) = inf( {1} union {a
    in (0,1) : R(a)} ), for a predicate R of the level a.
    X nonempty; Ga, Gb : X → [0,1]; real na, nb > 0; radii at level a are eps_na(a/2),
    eps_nb(a/2).
    pLE = pval(a → exists x with dL(x) > 0). Dp = sup_x max(Gb(x) - Ga(x), 0).
    pLE = min(1, 4 exp(-2 Dp^2/(1/sqrt(na) + 1/sqrt(nb))^2)).
- alias: cor_3_5
  label: "Corollary 3.5"
  grade: "matched"
  back_translation: |
    Data: DKW(Fan,Fa) and DKW(Fbn,Fb); Fa, Fb in [0,1]; integers na, nb ≥ 1; radii e_a =
    eps_na(a/2), e_b = eps_nb(a/2) in the bands, built from G_a = Fan_na(omega), G_b =
    Fbn_nb(omega).
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x)
    - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.
    If Fa(x) ≤ Fb(x) for all x and 0 < a < 4, then
    mu{ exists x with dU(x) < 0 } ≤ a.
- alias: cor_3_5_reject_iff
  label: "Corollary 3.5"
  grade: "side result"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  X nonempty; Ga, Gb : X →
    [0,1]; e_a, e_b > 0. Then
    (exists x, dU(x) < 0) iff e_a + e_b < sup_x (Ga(x) - Gb(x)).
- alias: cor_3_5_root
  label: "Corollary 3.5"
  grade: "regularity"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b. pval(R) = inf( {1} union {a
    in (0,1) : R(a)} ), for a predicate R of the level a.
    X nonempty; Ga, Gb : X → [0,1]; real na, nb > 0; radii at level a are eps_na(a/2),
    eps_nb(a/2).
    pGE = pval(a → exists x with dU(x) lt 0). Dm = sup_x max(-(Gb(x) - Ga(x)), 0).
    If alpha* > 0 solves eps_na(alpha*/2) + eps_nb(alpha*/2) = Dm, then pGE = min(1, alpha*).
- alias: eq_14
  label: "Equation (14)"
  grade: "regularity"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b. pval(R) = inf( {1} union {a
    in (0,1) : R(a)} ), for a predicate R of the level a.
    X nonempty; Ga, Gb : X → [0,1]; real na, nb > 0; radii at level a are eps_na(a/2),
    eps_nb(a/2).
    pGE = pval(a → exists x with dU(x) lt 0). Dm = sup_x max(-(Gb(x) - Ga(x)), 0).
    If alpha* > 0 solves eps_na(alpha*/2) + eps_nb(alpha*/2) = Dm, then pGE = min(1, alpha*).
    The paper has alpha* without the cap at 1.
- alias: sec_3_2_6_typeI
  label: "Section 3.2.6, test of A = B"
  grade: "matched"
  back_translation: |
    Data: DKW(Fan,Fa) and DKW(Fbn,Fb); Fa, Fb in [0,1]; integers na, nb ≥ 1; radii e_a =
    eps_na(a/2), e_b = eps_nb(a/2) in the bands, built from G_a = Fan_na(omega), G_b =
    Fbn_nb(omega).
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x)
    - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.
    If Fa(x) = Fb(x) for all x and 0 < a < 4, then
    mu{ exists x with dL(x) > 0 or dU(x) < 0 } ≤ a.
- alias: sec_3_2_6_min
  label: "Section 3.2.6, test of A = B"
  grade: "matched"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b. pval(R) = inf( {1} union {a
    in (0,1) : R(a)} ), for a predicate R of the level a.
    For any functions Ga, Gb and real na, nb, with radii eps_na(a/2), eps_nb(a/2) at level a:
    pval(exists x, dL > 0 or dU lt 0) = min( pval(exists x, dL > 0), pval(exists x, dU lt 0) ).
- alias: sec_3_2_6_closed
  label: "Section 3.2.6, test of A = B"
  grade: "regularity"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b. pval(R) = inf( {1} union {a
    in (0,1) : R(a)} ), for a predicate R of the level a.
    X nonempty; Ga, Gb : X → [0,1]; real na, nb > 0; radii at level a are eps_na(a/2),
    eps_nb(a/2).
    pEQ = pval(a → exists x with dL(x) > 0 or dU(x) lt 0). D = sup_x |Gb(x) - Ga(x)|.
    With na = nb = n: pEQ = min(1, 4 exp(-n D^2/2)). The paper has no cap at 1.
- alias: sec_3_2_6_sandwich
  label: "Section 3.2.6, test of A = B"
  grade: "regularity"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b. pval(R) = inf( {1} union {a
    in (0,1) : R(a)} ), for a predicate R of the level a.
    X nonempty; Ga, Gb : X → [0,1]; real na, nb > 0; radii at level a are eps_na(a/2),
    eps_nb(a/2).
    pEQ = pval(a → exists x with dL(x) > 0 or dU(x) lt 0). D = sup_x |Gb(x) - Ga(x)|.
    min(1, 4 exp(-max(na,nb) D^2/2)) ≤ pEQ ≤ min(1, 4 exp(-min(na,nb) D^2/2)).
    The paper has no cap at 1.
- alias: sec_3_2_6_bullets_12
  label: "Section 3.2.6, equivalent statements"
  grade: "repair"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  supnorm(f) = sup_x |f(x)|. l
    = max(0, sup_x dL, -inf_x dU). u = max(|inf_x dL|, |sup_x dU|). l_printed = max(|inf_x dU|,
    |sup_x dL|).  For any Ga, Gb, e_a, e_b (no hypotheses):
    l > 0 iff (sup_x dL > 0 or inf_x dU < 0).
- alias: sec_3_2_6_bullets_23
  label: "Section 3.2.6, equivalent statements"
  grade: "matched"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  X nonempty, Ga, Gb in [0,1],
    e_a, e_b ≥ 0:
    (sup_x dL > 0 or inf_x dU lt 0) iff (exists x with dL(x) > 0 or dU(x) lt 0).
- alias: sec_3_2_6_bullets_34
  label: "Section 3.2.6, equivalent statements"
  grade: "matched"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  For any Ga, Gb, e_a, e_b and
    x:
    (dL(x) > 0 or dU(x) < 0) iff (U_Ga(x) < L_Gb(x) or U_Gb(x) < L_Ga(x)).
- alias: sec_3_2_6_bullet_5
  label: "Section 3.2.6, equivalent statements"
  grade: "matched"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b. Extended reals: Qup_G(p) =
    sup{x real : G(x) ≤ p}; Qlo_G(p) = sup{x real : G(x) lt p} if p > 0, and -inf otherwise.
    Ga, Gb the empirical cdfs of any two real samples of sizes na, nb ≥ 1 (ties allowed); e_a,
    e_b > 0.
    There is p in [0,1] with Qup_Ga(p + e_a) lt Qlo_Gb(p - e_b) or Qup_Gb(p + e_b) lt Qlo_Ga(p -
    e_a)
    if and only if there is x with dL(x) > 0 or dU(x) lt 0.
- alias: sec_3_2_6_counterexample
  label: "Section 3.2.6, equivalent statements"
  grade: "counterexample"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  supnorm(f) = sup_x |f(x)|. l
    = max(0, sup_x dL, -inf_x dU). u = max(|inf_x dL|, |sup_x dU|). l_printed = max(|inf_x dU|,
    |sup_x dL|).  X nonempty, G : X → [0,1], e_a, e_b > 0, both arms equal to G. Then
    l_printed > 0 AND there is no x with dL(x) > 0 or dU(x) < 0.
- alias: eq_15
  label: "Equation (15)"
  grade: "matched"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    For 0 lt a lt 4 and r > 0, with the real number n = 2 log(4/a)/r^2: 2 eps_n(a/2) = r.
- alias: eq_15_le
  label: "Equation (15)"
  grade: "matched"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    For 0 lt a lt 4, r > 0, real n ≥ 2 log(4/a)/r^2: 2 eps_n(a/2) ≤ r.
- alias: sec_3_2_7
  label: "Section 3.2.7, tolerance"
  grade: "matched"
  back_translation: |
    Data: DKW(Fan,Fa) and DKW(Fbn,Fb); Fa, Fb in [0,1]; integers na, nb ≥ 1; radii e_a =
    eps_na(a/2), e_b = eps_nb(a/2) in the bands, built from G_a = Fan_na(omega), G_b =
    Fbn_nb(omega).
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  Band:
    U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) = L_Gb(x)
    - U_Ga(x), with radius e_a for arm a and e_b for arm b.
    X nonempty, 0 lt a lt 4, tau real with e_a + e_b ≤ tau/2. Then
    mu{ dL(x) ≤ 0 ≤ dU(x) for all x, and sup_x |Fb(x) - Fa(x)| > tau } ≤ a.
- alias: sec_3_2_7_up
  label: "Section 3.2.7, tolerance"
  grade: "side result"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  supnorm(f) = sup_x |f(x)|. l
    = max(0, sup_x dL, -inf_x dU). u = max(|inf_x dL|, |sup_x dU|). l_printed = max(|inf_x dU|,
    |sup_x dL|).  X nonempty; if for all x dL(x) ≤ 0 ≤ dU(x) and dU(x) - dL(x) ≤ tau, then u ≤
    tau.
- alias: sec_3_2_7_width
  label: "Section 3.2.7, tolerance"
  grade: "side result"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  For any Ga, Gb, e_a, e_b and
    every x: dU(x) - dL(x) ≤ 2 (e_a + e_b). No hypotheses.
- alias: eq_16
  label: "Equation (16)"
  grade: "matched"
  back_translation: |
    This alias points to a DEFINITION (a proposition-valued function), not a theorem.
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.
    (mu, Fn, F, eps, amax are all arguments.) Nothing is proved.
- alias: eq_16_two
  label: "Equation (16)"
  grade: "side result"
  back_translation: |
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.  If TimeUniform(Ga,Fa,eps,amax) and
    TimeUniform(Gb,Fb,eps,amax) (same radius and cap), and
    0 < a < 2 amax, then mu{ not [ for all integers n ≥ 1: sup|Ga_n - Fa| ≤ eps(n,a/2) and
    sup|Gb_n - Fb| ≤ eps(n,a/2) ] } ≤ a.
- alias: eq_17
  label: "Equation (17)"
  grade: "regularity"
  back_translation: |
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  X = R.
    r(m,n,a) = sqrt((n+1)(2 log n - log(a(m-1)))/n^2). If DKW(Fn,F), m ≥ 2 an integer and 0 lt a
    ≤ 1, then
    mu{ exists integer n ≥ m with sup_x |Fn_n(x) - F(x)| > r(m,n,a) } ≤ a.
    m is the paper's n*; m = 1 is excluded (the formula would contain log 0).
- alias: eq_17_iid
  label: "Equation (17)"
  grade: "regularity"
  back_translation: |
    r(m,n,a) = sqrt((n+1)(2 log n - log(a(m-1)))/n^2). X_i iid real with law nu, F_n the
    empirical cdf,
    m ≥ 2 an integer, 0 lt a ≤ 1:
    mu{ exists integer n ≥ m with sup_t |F_n(t) - cdf_nu(t)| > r(m,n,a) } ≤ a.
- alias: eq_18
  label: "Equation (18)"
  grade: "side result"
  back_translation: |
    szEps(n,a) is defined as eps_n(6a/(pi^2 n^2)). eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square
    root of a negative is 0; division by 0 is 0).  For real n > 0, a > 0:
    szEps(n,a) = sqrt(log(pi^2 n^2/(3a))/(2n)).
- alias: eq_18_valid
  label: "Equation (18)"
  grade: "matched"
  back_translation: |
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists
    integer n ≥ 1 with sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.  If DKW(Fn,F) then
    TimeUniform(Fn, F, (n,a) → szEps(n,a), 1), where
    szEps(n,a) = sqrt(log(pi^2 n^2/(3a))/(2n)) (stated as eps_n(6a/(pi^2 n^2))).
- alias: eq_18_valid_iid
  label: "Equation (18)"
  grade: "matched"
  back_translation: |
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.  For iid real X_i with law nu (measurable,
    independent, mu a probability), F_n the empirical
    cdf: TimeUniform(F_n, cdf_nu, szEps, 1).
- alias: eq_19
  label: "Equation (19)"
  grade: "cited hypothesis"
  back_translation: |
    howard(n,a) = (17/20) sqrt((log(log(e n)) + (4/5) log(1612/a))/n).
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.
    Hypothesis (Howard and Ramdas 2022, Theorem 2, m = 1): for every C ≥ 7,
    mu{ exists n ≥ 1 with sup_x |Fn_n(x) - F(x)| > (17/20) sqrt((log log(e n) + C)/n) } ≤ 1612
    exp(-(5/4) C).
    Then TimeUniform(Fn, F, howard, 1612 exp(-35/4)).
    The level range a lt 1612 exp(-35/4) is not in the paper.
- alias: eq_19_range
  label: "Equation (19)"
  grade: "side result"
  back_translation: |
    For real a > 0: 7 ≤ (4/5) log(1612/a)  iff  a ≤ 1612 exp(-35/4).
- alias: eq_19_anti
  label: "Equation (19)"
  grade: "side result"
  back_translation: |
    howard(n,a) = (17/20) sqrt((log(log(e n)) + (4/5) log(1612/a))/n). hroot(n,D) = 3224 exp(-((n
    (D/(2*17/20))^2 - log log(e n))/(4/5))).  For real 1 ≤ n ≤ m and 0 < a ≤ 1: howard(m,a) ≤
    howard(n,a).
- alias: sec_3_3_1
  label: "Section 3.3.1, closed form"
  grade: "repair"
  back_translation: |
    howard(n,a) = (17/20) sqrt((log(log(e n)) + (4/5) log(1612/a))/n). hroot(n,D) = 3224 exp(-((n
    (D/(2*17/20))^2 - log log(e n))/(4/5))).  pval(R) = inf( {1} union {a in (0,1) : R(a)} ), for
    a predicate R of the level a.  For real n ≥ 1, D ≥ 0: pval(a → 2 howard(n,a/2) < D) = min(1,
    hroot(n,D)).
- alias: sec_3_3_1_printed
  label: "Section 3.3.1, closed form"
  grade: "side result"
  back_translation: |
    howard(n,a) = (17/20) sqrt((log(log(e n)) + (4/5) log(1612/a))/n). hroot(n,D) = 3224 exp(-((n
    (D/(2*17/20))^2 - log log(e n))/(4/5))).  For all real n, D: printedSeq(n,D) = (3624/3224)
    hroot(n,D), where printedSeq is defined as
    3624 times the same exponential.
- alias: sec_3_3_1_counterexample
  label: "Section 3.3.1, closed form"
  grade: "counterexample"
  back_translation: |
    howard(n,a) = (17/20) sqrt((log(log(e n)) + (4/5) log(1612/a))/n). hroot(n,D) = 3224 exp(-((n
    (D/(2*17/20))^2 - log log(e n))/(4/5))).  For all real n, D: hroot(n,D) < 3624 exp(-((n
    (D/1.7)^2 - log log(e n))/(4/5))).
- alias: sec_3_3_1_sandwich
  label: "Section 3.3.1, closed form"
  grade: "repair"
  back_translation: |
    howard(n,a) = (17/20) sqrt((log(log(e n)) + (4/5) log(1612/a))/n). hroot(n,D) = 3224 exp(-((n
    (D/(2*17/20))^2 - log log(e n))/(4/5))).  pval(R) = inf( {1} union {a in (0,1) : R(a)} ), for
    a predicate R of the level a.  Real na, nb ≥ 1, D ≥ 0, p = pval(a → howard(na,a/2) +
    howard(nb,a/2) < D):
    min(1, hroot(max(na,nb),D)) ≤ p ≤ min(1, hroot(min(na,nb),D)).
- alias: eq_20
  label: "Equation (20)"
  grade: "cited hypothesis"
  back_translation: |
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.
    TimeUniform for both arms with a common radius eps and cap amax; Fa, Fb in [0,1]; Fb ≤ Fa
    everywhere; eps(n, .) is nonincreasing on (0, inf) for every n.
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  rej(a,na,nb): exists x with
    dL(x) > 0, bands built from Ga_na(omega), Gb_nb(omega) with radii eps(na,a/2), eps(nb,a/2).
    pSeq(na,nb) = pval(a → rej(a,na,nb)).  pval(R) = inf( {1} union {a in (0,1) : R(a)} ), for a
    predicate R of the level a.
    Then for 0 ≤ s < min(1, 2 amax): mu{ exists na, nb ≥ 1 with pSeq(na,nb) ≤ s } ≤ s.
- alias: eq_21
  label: "Equation (21)"
  grade: "side result"
  back_translation: |
    rej(a,na,nb): exists x with dL(x) > 0, bands built from Ga_na(omega), Gb_nb(omega) with radii
    eps(na,a/2), eps(nb,a/2). pSeq(na,nb) = pval(a → rej(a,na,nb)).  pval(R) = inf( {1} union {a
    in (0,1) : R(a)} ), for a predicate R of the level a.  For any Ga, Gb, eps, any path t →
    (na_t(omega), nb_t(omega)), t a natural number and
    omega, with q_t = pval(a → exists t' ≤ t with rej(a, na_t', nb_t')):
    q_(t+1) = min(q_t, pSeq(na_(t+1), nb_(t+1))). No hypotheses.
- alias: eq_21_valid
  label: "Equation (21)"
  grade: "cited hypothesis"
  back_translation: |
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.
    TimeUniform for both arms with a common radius eps and cap amax; Fa, Fb in [0,1]; Fb ≤ Fa
    everywhere; eps(n, .) is nonincreasing on (0, inf) for every n.
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  rej(a,na,nb): exists x with
    dL(x) > 0, bands built from Ga_na(omega), Gb_nb(omega) with radii eps(na,a/2), eps(nb,a/2).
    pSeq(na,nb) = pval(a → rej(a,na,nb)).  pval(R) = inf( {1} union {a in (0,1) : R(a)} ), for a
    predicate R of the level a.
    Let path t → (na_t(omega), nb_t(omega)) be any map (no adaptedness or measurability) with both
    coordinates ≥ 1, and q_t = pval(a → exists t' ≤ t, rej(a, na_t', nb_t')). Then for
    0 ≤ s < min(1, 2 amax): mu{ exists t with q_t ≤ s } ≤ s.
- alias: eq_21_anytime
  label: "Equation (21)"
  grade: "extra hypothesis"
  back_translation: |
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.
    TimeUniform for both arms with a common radius eps and cap amax; Fa, Fb in [0,1]; Fb ≤ Fa
    everywhere; eps(n, .) is nonincreasing on (0, inf) for every n.
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  rej(a,na,nb): exists x with
    dL(x) > 0, bands built from Ga_na(omega), Gb_nb(omega) with radii eps(na,a/2), eps(nb,a/2).
    pSeq(na,nb) = pval(a → rej(a,na,nb)).  pval(R) = inf( {1} union {a in (0,1) : R(a)} ), for a
    predicate R of the level a.
    Assume in addition mu is a probability and 1 ≤ 2 amax; path as in measure_runMin_le (both
    sizes
    ≥ 1). Then q is 'anytime valid': for all s in [0,1], mu{ exists t with q_t ≤ s } ≤ s.
- alias: eq_21_stopping
  label: "Equation (21)"
  grade: "side result"
  back_translation: |
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.
    TimeUniform for both arms with a common radius eps and cap amax; Fa, Fb in [0,1]; Fb ≤ Fa
    everywhere; eps(n, .) is nonincreasing on (0, inf) for every n.
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  rej(a,na,nb): exists x with
    dL(x) > 0, bands built from Ga_na(omega), Gb_nb(omega) with radii eps(na,a/2), eps(nb,a/2).
    pSeq(na,nb) = pval(a → rej(a,na,nb)).  pval(R) = inf( {1} union {a in (0,1) : R(a)} ), for a
    predicate R of the level a.
    Assume mu a probability, 1 ≤ 2 amax, path sizes ≥ 1. For ANY function T : Omega → N union
    {infinity} and s in [0,1]: mu{ exists natural t with T = t and q_t ≤ s } ≤ s.
- alias: sec_3_3_2_le_prob
  label: "Section 3.3.2, approximate null"
  grade: "cited hypothesis"
  back_translation: |
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.
    TimeUniform for both arms (common eps, amax); Fa, Fb in [0,1]; 0 < a < 2 amax; tau any real.
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Radii at (na,nb):
    eps(na,a/2), eps(nb,a/2).
    mu{ exists na, nb ≥ 1 with [ (Fb ≤ Fa everywhere) and (exists x, dL(x) > 0) ]
    or [ sup_x dU < tau and exists x with Fb(x) - Fa(x) ≥ tau ] } ≤ a.

    The second alternative in the event is the claim of Section 3.3.2.
- alias: sec_3_3_2_ge_prob
  label: "Section 3.3.2, approximate null"
  grade: "cited hypothesis"
  back_translation: |
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.
    TimeUniform for both arms (common eps, amax); Fa, Fb in [0,1]; 0 < a < 2 amax; tau any real.
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Radii at (na,nb):
    eps(na,a/2), eps(nb,a/2).
    mu{ exists na, nb ≥ 1 with [ (Fa ≤ Fb everywhere) and (exists x, dU(x) < 0) ]
    or [ -tau < inf_x dL and exists x with Fb(x) - Fa(x) ≤ -tau ] } ≤ a.

    The second alternative in the event is the claim of Section 3.3.2.
- alias: sec_3_3_2_eq_prob
  label: "Section 3.3.2, approximate null"
  grade: "cited hypothesis"
  back_translation: |
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.
    TimeUniform for both arms (common eps, amax); Fa, Fb in [0,1]; 0 < a < 2 amax; tau any real.
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Radii at (na,nb):
    eps(na,a/2), eps(nb,a/2).
    supnorm(f) = sup_x |f(x)|. l = max(0, sup_x dL, -inf_x dU). u = max(|inf_x dL|, |sup_x dU|).
    l_printed = max(|inf_x dU|, |sup_x dL|).  X nonempty.
    mu{ exists na, nb ≥ 1 with [ Fa = Fb and l > 0 ] or [ u < tau and exists x with
    |Fb(x) - Fa(x)| ≥ tau ] } ≤ a.

    The second alternative in the event is the claim of Section 3.3.2. That part uses u, which is
    as printed; the corrected l enters only the rejection part.
- alias: sec_3_3_2_le
  label: "Section 3.3.2, approximate null"
  grade: "side result"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Fa, Fb take values in [0,1]
    (no monotonicity or cdf property assumed).  |Ga - Fa| ≤ e_a, |Gb - Fb| ≤ e_b everywhere, and
    sup_x dU < tau. Then for every
    x: Fb(x) - Fa(x) < tau. Deterministic.
- alias: sec_3_3_2_ge
  label: "Section 3.3.2, approximate null"
  grade: "side result"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Fa, Fb take values in [0,1]
    (no monotonicity or cdf property assumed).  Same band event, and -tau < inf_x dL. Then for
    every x: -tau < Fb(x) - Fa(x).
- alias: sec_3_3_2_eq
  label: "Section 3.3.2, approximate null"
  grade: "side result"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Fa, Fb take values in [0,1]
    (no monotonicity or cdf property assumed).  supnorm(f) = sup_x |f(x)|. l = max(0, sup_x dL,
    -inf_x dU). u = max(|inf_x dL|, |sup_x dU|). l_printed = max(|inf_x dU|, |sup_x dL|).  X
    nonempty, same band event, u < tau. Then for every x: |Fb(x) - Fa(x)| < tau.
- alias: table_1_le
  label: "Table 1"
  grade: "cited hypothesis"
  back_translation: |
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.
    TimeUniform for both arms (common eps, amax); Fa, Fb in [0,1]; 0 < a < 2 amax; tau any real.
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Radii at (na,nb):
    eps(na,a/2), eps(nb,a/2).
    mu{ exists na, nb ≥ 1 with [ (Fb ≤ Fa everywhere) and (exists x, dL(x) > 0) ]
    or [ sup_x dU < tau and exists x with Fb(x) - Fa(x) ≥ tau ] } ≤ a.
- alias: table_1_ge
  label: "Table 1"
  grade: "cited hypothesis"
  back_translation: |
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.
    TimeUniform for both arms (common eps, amax); Fa, Fb in [0,1]; 0 < a < 2 amax; tau any real.
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Radii at (na,nb):
    eps(na,a/2), eps(nb,a/2).
    mu{ exists na, nb ≥ 1 with [ (Fa ≤ Fb everywhere) and (exists x, dU(x) < 0) ]
    or [ -tau < inf_x dL and exists x with Fb(x) - Fa(x) ≤ -tau ] } ≤ a.
- alias: table_1_eq
  label: "Table 1"
  grade: "repair"
  back_translation: |
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.
    TimeUniform for both arms (common eps, amax); Fa, Fb in [0,1]; 0 < a < 2 amax; tau any real.
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Radii at (na,nb):
    eps(na,a/2), eps(nb,a/2).
    supnorm(f) = sup_x |f(x)|. l = max(0, sup_x dL, -inf_x dU). u = max(|inf_x dL|, |sup_x dU|).
    l_printed = max(|inf_x dU|, |sup_x dL|).  X nonempty.
    mu{ exists na, nb ≥ 1 with [ Fa = Fb and l > 0 ] or [ u < tau and exists x with
    |Fb(x) - Fa(x)| ≥ tau ] } ≤ a.
- alias: table_1_counterexample
  label: "Table 1"
  grade: "counterexample"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  supnorm(f) = sup_x |f(x)|. l
    = max(0, sup_x dL, -inf_x dU). u = max(|inf_x dL|, |sup_x dU|). l_printed = max(|inf_x dU|,
    |sup_x dL|).  mu a probability, c real, eps any radius function and a lt 1 with eps(n,a/2) >
    0 for
    all n ≥ 1. Both arms have the constant data c (empirical cdfs 1[c ≤ t] for n ≥ 1). Then
    a lt mu{ for all na, nb ≥ 1: l_printed(na,nb) > 0 }.
- alias: sec_3_3_3
  label: "Section 3.3.3, maximum sample size"
  grade: "side result"
  back_translation: |
    howard(n,a) = (17/20) sqrt((log(log(e n)) + (4/5) log(1612/a))/n). Band: U_G(x) = min(1,
    G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with
    radius e_a for arm a and e_b for arm b. supnorm(f) = sup_x |f(x)|. l = max(0, sup_x dL,
    -inf_x dU). u = max(|inf_x dL|, |sup_x dU|).
    X nonempty; integers 1 ≤ n ≤ na, nb; 0 lt a ≤ 1; 2 howard(n,a/2) ≤ r and r lt tau/2. Then for
    all functions Ga, Gb, with radii howard(na,a/2), howard(nb,a/2), all three hold:
    (i) dL(x) > 0 for some x, or sup_x dU lt tau;
    (ii) dU(x) lt 0 for some x, or inf_x dL > -tau; and
    (iii) dL(x) > 0 or dU(x) lt 0 for some x, or u lt tau.
    The link from r to tau (r lt tau/2) is not printed in Section 3.3.3.
- alias: sec_3_3_3_exists
  label: "Section 3.3.3, maximum sample size"
  grade: "matched"
  back_translation: |
    howard(n,a) = (17/20) sqrt((log(log(e n)) + (4/5) log(1612/a))/n). Band: U_G(x) = min(1,
    G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with
    radius e_a for arm a and e_b for arm b. supnorm(f) = sup_x |f(x)|. l = max(0, sup_x dL,
    -inf_x dU). u = max(|inf_x dL|, |sup_x dU|).
    X nonempty; 0 lt a ≤ 1; tau > 0. There is an integer n ≥ 1 such that for all na, nb ≥ n and
    all functions Ga, Gb, with radii howard(na,a/2), howard(nb,a/2), all three hold:
    (i) dL(x) > 0 for some x, or sup_x dU lt tau;
    (ii) dU(x) lt 0 for some x, or inf_x dL > -tau; and
    (iii) dL(x) > 0 or dU(x) lt 0 for some x, or u lt tau.
- alias: sec_3_3_3_band
  label: "Section 3.3.3, maximum sample size"
  grade: "side result"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  supnorm(f) = sup_x |f(x)|. l
    = max(0, sup_x dL, -inf_x dU). u = max(|inf_x dL|, |sup_x dU|). l_printed = max(|inf_x dU|,
    |sup_x dL|).  X nonempty, arbitrary Ga, Gb, e_a, e_b, tau with 2 (e_a + e_b) < tau. Then
    either
    (exists x, dL(x) > 0 or dU(x) < 0) or u < tau.
- alias: eq_23
  label: "Equation (23)"
  grade: "matched"
  back_translation: |
    Data: DKW(Fan,Fa) and DKW(Fbn,Fb); Fa, Fb in [0,1]; integers na, nb ≥ 1; radii e_a =
    eps_na(a/2), e_b = eps_nb(a/2) in the bands, built from G_a = Fan_na(omega), G_b =
    Fbn_nb(omega).
    DKW(Fn,F): for every integer n ≥ 1 and real e > 0, mu{ sup_x |Fn_n(omega)(x) - F(x)| ≤ e
    fails } ≤ 2 exp(-2 n e^2). Fn_n(omega) is an arbitrary function X → R (not required to be an
    empirical cdf).  eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0;
    division by 0 is 0).  Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x)
    - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  Fa, Fb
    take values in [0,1] (no monotonicity or cdf property assumed).
    g(u,l) = min(|u|,|l|) if sign u = sign l (sign in -1, 0, 1), else 0. For 0 < a < 4:
    mu{ not [ for all x: g(dU(x), dL(x)) ≤ |Fb(x) - Fa(x)| ≤ max(|dU(x)|, |dL(x)|) ] } ≤ a.
- alias: eq_23_event
  label: "Equation (23)"
  grade: "side result"
  back_translation: |
    For reals l ≤ d ≤ u: g(u,l) ≤ |d| ≤ max(|u|,|l|), where g(u,l) = min(|u|,|l|) if sign u =
    sign l, and 0 otherwise.
- alias: eq_24
  label: "Equation (24)"
  grade: "matched"
  back_translation: |
    pval(R) = inf( {1} union {a in (0,1) : R(a)} ), for a predicate R of the level a.  For any
    predicate R: pval(R) ≤ 1.
    pval is the object of eq. (24) with the infimum of the empty set set to 1.
- alias: eq_24_empty
  label: "Equation (24)"
  grade: "side result"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    For 0 ≤ D ≤ 1 there is no a in (0,1) with 2 eps_1(a/2) < D (one observation per arm).
- alias: eq_25
  label: "Equation (25)"
  grade: "repair"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b. pval(R) = inf( {1} union {a
    in (0,1) : R(a)} ), for a predicate R of the level a.
    X nonempty; Ga, Gb : X → [0,1]; real na, nb > 0; radii at level a are eps_na(a/2),
    eps_nb(a/2).
    pLE = pval(a → exists x with dL(x) > 0). Dp = sup_x max(Gb(x) - Ga(x), 0).
    If alpha* > 0 solves eps_na(alpha*/2) + eps_nb(alpha*/2) = Dp, then pLE = min(1, alpha*).
    It holds whether or not some level rejects, which replaces the paper's claim that the set is
    nonempty.
- alias: eq_25_counterexample
  label: "Equation (25)"
  grade: "counterexample"
  back_translation: |
    eps_n(a) = sqrt(log(2/a)/(2n)) (real n; square root of a negative is 0; division by 0 is 0).
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.
    Arm A: one observation equal to 1. Arm B: one equal to 0. Ga, Gb their empirical cdfs. Then
    Gb(x) - Ga(x) > 0 for some x, and there is no a in (0,1] such that dL(x) > 0 for some x with
    radii eps_1(a/2).
- alias: eq_26
  label: "Equation (26)"
  grade: "cited hypothesis"
  back_translation: |
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.  Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0,
    G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with radius e_a for arm a and
    e_b for arm b.  supnorm(f) = sup_x |f(x)|. l = max(0, sup_x dL, -inf_x dU). u = max(|inf_x
    dL|, |sup_x dU|). l_printed = max(|inf_x dU|, |sup_x dL|).  X nonempty; TimeUniform for both
    arms; Fa, Fb in [0,1]; 0 lt a lt 2 amax;
    radii eps(na,a/2), eps(nb,a/2). Except on a set of mu-measure ≤ a, FOR ALL na, nb ≥ 1 at once:
    sup dL ≤ sup(Fb-Fa) ≤ sup dU;  inf dL ≤ inf(Fb-Fa) ≤ inf dU;  l ≤ supnorm(Fb-Fa) ≤ u.
- alias: eq_27
  label: "Equation (27)"
  grade: "cited hypothesis"
  back_translation: |
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.  Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0,
    G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with radius e_a for arm a and
    e_b for arm b.  supnorm(f) = sup_x |f(x)|. l = max(0, sup_x dL, -inf_x dU). u = max(|inf_x
    dL|, |sup_x dU|). l_printed = max(|inf_x dU|, |sup_x dL|).  X nonempty; TimeUniform for both
    arms; Fa, Fb in [0,1]; 0 lt a lt 2 amax;
    radii eps(na,a/2), eps(nb,a/2). Except on a set of mu-measure ≤ a, FOR ALL na, nb ≥ 1 at once:
    sup dL ≤ sup(Fb-Fa) ≤ sup dU;  inf dL ≤ inf(Fb-Fa) ≤ inf dU;  l ≤ supnorm(Fb-Fa) ≤ u.
- alias: eq_28
  label: "Equation (28)"
  grade: "repair"
  back_translation: |
    TimeUniform(Fn,F,eps,amax): for every a with 0 lt a lt amax, mu{ exists integer n ≥ 1 with
    sup_x |Fn_n(x) - F(x)| > eps(n,a) } ≤ a.  Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0,
    G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) = L_Gb(x) - U_Ga(x), with radius e_a for arm a and
    e_b for arm b.  supnorm(f) = sup_x |f(x)|. l = max(0, sup_x dL, -inf_x dU). u = max(|inf_x
    dL|, |sup_x dU|). l_printed = max(|inf_x dU|, |sup_x dL|).  X nonempty; TimeUniform for both
    arms; Fa, Fb in [0,1]; 0 lt a lt 2 amax;
    radii eps(na,a/2), eps(nb,a/2). Except on a set of mu-measure ≤ a, FOR ALL na, nb ≥ 1 at once:
    sup dL ≤ sup(Fb-Fa) ≤ sup dU;  inf dL ≤ inf(Fb-Fa) ≤ inf dU;  l ≤ supnorm(Fb-Fa) ≤ u.
- alias: eq_28_counterexample
  label: "Equation (28)"
  grade: "counterexample"
  back_translation: |
    Band: U_G(x) = min(1, G(x)+e), L_G(x) = max(0, G(x)-e); dU(x) = U_Gb(x) - L_Ga(x), dL(x) =
    L_Gb(x) - U_Ga(x), with radius e_a for arm a and e_b for arm b.  supnorm(f) = sup_x |f(x)|. l
    = max(0, sup_x dL, -inf_x dU). u = max(|inf_x dL|, |sup_x dU|). l_printed = max(|inf_x dU|,
    |sup_x dL|).  mu a probability, c real, eps any radius function and a lt 1 with eps(n,a/2) >
    0 for
    all n ≥ 1. Both arms have the constant data c (empirical cdfs 1[c ≤ t] for n ≥ 1). Then
    a lt mu{ for all na, nb ≥ 1: l_printed(na,nb) > 0 }.

    Since supnorm(Fb - Fa) = 0 here, every printed interval of (28) misses it.
```

## Proof sketches

```yaml
- label: "Section 3.1, stochastic order"
  sketch: |
    `stochasticLE_iff_integral_le` is TauCeti's `cdf_le_iff_integral_le_of_monotone` in the
    paper's notation. One direction compares integrals of a nondecreasing function under two
    ordered laws; the other takes `L` to be the indicator of a half-line.
- label: "Equation (1)"
  sketch: |
    `risk_difference_nonpos` rewrites `E L(A)` and `E L(B)` as integrals against the laws of `A`
    and `B` and applies `stochasticLE_iff_integral_le`.
- label: "Equation (2)"
  sketch: |
    `measure_diffU_neg_le` is the size bound of the test that rejects when some `d^u(x)` is
    negative, under `F_a ≤ F_b`. If both distribution functions are within their radii then `d^u ≥
    F_b − F_a ≥ 0` (`diffU_nonneg_of_null`), so rejection forces one of the two bands to fail.
    `two_band_fail_le` bounds that by `α` with a union bound over the DKW hypothesis at level
    `α/2` per arm.
- label: "Equation (3)"
  sketch: |
    `twoSided_typeI`: under `F_a = F_b`, on the event that both bands hold neither `d^l > 0` nor
    `d^u < 0` can occur at any `x` (`not_reject_two_of_null`). Both rejection rules therefore lie
    in the complement of one event, which `two_band_fail_le` bounds by `α`, with no Bonferroni
    correction between the two directions.
- label: "Equation (4)"
  sketch: |
    `dkw_iid` specializes PaperLib's `dvoretzkyKieferWolfowitz_massart` to the first `n`
    observations. `ecdf_eq_empiricalCdfOfFintype` identifies the local empirical distribution
    function with PaperLib's, and the event that some point deviates by more than `ε` lies inside
    the event that the Kolmogorov-Smirnov distance is at least `ε`. No continuity of `F` is used.
- label: "Equation (5)"
  sketch: |
    `two_mul_exp_dkwEps` shows that `2 exp(−2nε²) = α` at `ε = ε_n(α)`, so `band_fail_le` is the
    DKW hypothesis at that radius. The statement is about the sup-distance event; `mem_band` turns
    it into coverage by the band clipped to `[0, 1]`. `band_fail_le_iid` discharges the hypothesis
    with `dkw_iid`.
- label: "Equation (6)"
  sketch: |
    `two_mul_exp_dkwEps` squares the square root, cancels `2n`, and uses `exp(log(2/α)) = 2/α`.
- label: "Equation (7)"
  sketch: |
    Work on the event that `F_n` is within `ε` of `F`, with extended-real quantiles. For the upper
    bound, a real `y` strictly between `Q_n(p + ε)` and `Q(p)` would have `F(y) < p`, hence
    `F_n(y) ≤ p + ε`, a contradiction. The lower bound compares the sets defining the suprema and
    infima pointwise; only the left-continuous `Q` needs `F` nondecreasing (`quantile_band`,
    `quantileR_band`). `measure_quantile_band_fail_le` adds `band_fail_le`.
    `measure_quantileR_band_fail_le` does the same for the right-continuous quantile.
- label: "Section 3.2.2, order statistics"
  sketch: |
    For real `x`, `F_n(x) ≤ p` means that at most `⌊np⌋` observations are at most `x`, which by
    the counting characterization of order statistics (`orderStatistic_le_iff`) means `x <
    x_(⌊np⌋+1)`. The supremum of the reals below that value is the value itself (`sSup_coe_Iio`).
    The lower quantile is the same with `F_n(x) < p` and `⌈np⌉`
    (`empirical_quantiles_eq_orderStatistic`).
- label: "Equation (8)"
  sketch: |
    `two_band_fail_le` applies `band_fail_le` to each arm at level `α/2` and adds the two failure
    probabilities (`measure_not_and_le`). The arms need not be independent.
- label: "Proposition 3.1"
  sketch: |
    On the two-band event each `F` lies in its clipped band (`mem_band`), so subtracting the two
    bands gives `d^l ≤ F_b − F_a ≤ d^u` (`diffL_le_diff_le_diffU`). `measure_diff_band_fail_le`
    transfers this to probability with `of_bands` and `two_band_fail_le`.
- label: "Equation (9)"
  sketch: |
    The same theorem as Proposition 3.1, `measure_diff_band_fail_le`: the two-band union bound
    followed by the pointwise band algebra.
- label: "Corollary 3.2"
  sketch: |
    Take suprema and infima of `d^l ≤ F_b − F_a ≤ d^u`. All three functions are bounded in the
    needed direction, so `ciSup_mono` and `ciInf_mono` apply (`ciSup_diff_mem`, `ciInf_diff_mem`),
    and `of_bands` gives the probability statement.
- label: "Corollary 3.3"
  sketch: |
    With `l = max(0, sup d^l, −inf d^u)`, each term is at most `‖F_b − F_a‖∞` on the band event
    (`normLow_le_supNorm`), and `|F_b − F_a| ≤ max(|inf d^l|, |sup d^u|)` pointwise
    (`supNorm_le_normUp`). The printed `l = max(|inf d^u|, |sup d^l|)` fails because, when the two
    empirical distribution functions coincide, `d^l ≤ −min(1, ε_a, ε_b)` everywhere, so `|sup
    d^l|` is positive while the norm is zero (`supNorm_lt_normLowPrinted`). With all data equal to
    one point the printed interval then misses zero on every outcome
    (`normLowPrinted_never_covers`).
- label: "Equation (10)"
  sketch: |
    `measure_supNorm_band_fail_le` pairs the corrected lower bound with the printed upper bound on
    the two-band event and bounds the complement by `α`. The counterexample to the printed lower
    bound is that of Corollary 3.3, with point-mass data (`normLowPrinted_never_covers`).
- label: "Theorem 3.4"
  sketch: |
    Under `F_a ≥ F_b`, the two-band event gives `d^l ≤ F_b − F_a ≤ 0`, so the size is at most `α`
    (`measure_diffL_pos_le`). Splitting on whether each band is clipped shows `d^l(x) > 0` iff
    `F_{n_b}(x) − F_{n_a}(x) > ε_a + ε_b` (`diffL_pos_iff`). The p-value is valid because the
    tests are nested in the level and each has size at most its level (`pValueOf_valid`,
    `measure_pValue_le`), and it equals `min(1, root)` (`pLE_eq_root`). With one observation per
    arm no level below one rejects (`never_rejects_one`).
- label: "Equation (11)"
  sketch: |
    The test rejects at level `α` iff `ε_{n_a}(α/2) + ε_{n_b}(α/2) < ‖d^+‖∞` (`pLE_eq_threshold`).
    The radius is strictly decreasing in the level where it is positive, so a level in `(0, 1)`
    rejects iff it exceeds the root, and the infimum is `min(1, root)` (`pLE_eq_root`). The root
    exists in closed form, because both radii are the same multiple of `n^{−1/2}`
    (`dkwEps_add_closedRoot`).
- label: "Equation (12)"
  sketch: |
    With equal sample sizes, `2ε_n(α/2) < D` iff `4 exp(−nD²/2) < α`, by squaring and taking
    logarithms (`two_dkwEps_half_lt_iff`), so the p-value is `min(1, 4 exp(−nD²/2))`
    (`pLE_equal_eq`). The printed `2 exp(−nD²/2)` is half of that root (`printedPValue_mul_two`),
    hence below the p-value when it is below one (`printedPValue_lt_pLE`). For eight observations
    equal to 1 against eight equal to 0, `D = 1`, and numerical bounds on `exp` give a printed
    value below 0.05 and a p-value above it (`printedPValue_false_rejection`).
- label: "Equation (13)"
  sketch: |
    The radius is nonincreasing in the sample size, so replacing both sizes by their maximum adds
    rejecting levels and replacing both by their minimum removes them. `pValueOf_anti` turns this
    into the two inequalities, the equal-size formula evaluates the ends, and `pLE_eq_threshold`
    links them to the test (`pLE_sandwich`). `pLE_eq_closedRoot` inserts the closed-form root into
    `pLE_eq_root`.
- label: "Corollary 3.5"
  sketch: |
    Under `F_a ≤ F_b`, the two-band event gives `d^u ≥ 0`, so the size is at most `α`
    (`measure_diffU_neg_le`). A case split on clipping shows that some `d^u(x) < 0` iff `sup
    (F_{n_a} − F_{n_b}) > ε_a + ε_b` (`exists_diffU_neg_iff`). The p-value is the infimum for that
    threshold family, `min(1, root)` (`pGE_eq_root`).
- label: "Equation (14)"
  sketch: |
    The test rejects iff `ε_{n_a}(α/2) + ε_{n_b}(α/2) < ‖d^-‖∞` (`pGE_eq_threshold`), the same
    threshold family as for eq. (11), so the p-value is `min(1, root)` (`pGE_eq_root`).
- label: "Section 3.2.6, test of A = B"
  sketch: |
    The size bound is `twoSided_typeI`. The p-value of a union of two families of tests is the
    minimum of their p-values, since the infimum over a union is the minimum of the infima
    (`pEQ_eq_min`). Some point rejects iff `‖d_{n_a,n_b}‖∞` exceeds the summed radii
    (`pEQ_eq_threshold`), so the closed form for equal sample sizes and the sandwich for unequal
    ones follow as for eqs. (12) and (13) (`pEQ_equal_eq`, `pEQ_sandwich`).
- label: "Section 3.2.6, equivalent statements"
  sketch: |
    `l > 0` unfolds to `sup d^l > 0` or `inf d^u < 0` for the corrected `l` (`normLow_pos_iff`).
    Boundedness turns the supremum and infimum conditions into the existence of a point
    (`sup_inf_iff_exists`), and rearranging differences shows that this is disjointness of the two
    distribution-function bands there (`reject_iff_bands_disjoint`). For the printed `l`, equal
    empirical distribution functions give `l > 0` with no rejection
    (`normLowPrinted_pos_not_reject`). For the quantile bands, if `H(x) − G(x) > ε_G + ε_H` then
    any `p` strictly between `G(x) + ε_G` and `H(x) − ε_H` puts the upper quantile band of `H` at
    or below `x` and the lower band of `G` above it, by right continuity; conversely a real number
    between two disjoint quantile bands gives such an `x` (`exists_qUpper_lt_qLower_iff`,
    `quantile_bands_disjoint_ecdf_iff`).
- label: "Equation (15)"
  sketch: |
    Substituting `n = 2 log(4/α)/r²` into `2ε_n(α/2)` leaves the square root of `(r/2)²`
    (`dkw_radius_eq`). Monotonicity in `n` gives radius at most `r` for any larger `n`
    (`dkw_radius_le`).
- label: "Section 3.2.7, tolerance"
  sketch: |
    Each clipped band has width at most twice its radius, so the band on `d` has width at most
    `2(ε_a + ε_b)` (`diffU_sub_diffL_le`). If that band contains zero everywhere and has width at
    most `τ`, then `sup d^u` lies in `[0, τ]` and `inf d^l` in `[−τ, 0]`, so `u ≤ τ`
    (`normUp_le_of_width`). On the two-band event `‖F_b − F_a‖∞ ≤ u`, so the band can contain zero
    while the norm exceeds `τ` only if a band fails, which has probability at most `α`
    (`measure_tolerance_le`).
- label: "Equation (16)"
  sketch: |
    `TimeUniform` is the definition: for every level below a cap, the band of the given radius
    holds at all `n ≥ 1` except with probability at most that level. `allWithin_fail_le` applies
    it to each arm at `α/2` and takes a union bound, which covers levels below twice the cap.
- label: "Equation (17)"
  sketch: |
    Let `c = α(n* − 1)`, so `c ≤ n − 1`. The radius satisfies `2nε_n² ≥ 2 log(n²/c)`, so the DKW
    bound at `n` is at most `2(c/n²)²`, which is at most `c(1/(n − 1) − 1/n)`
    (`darlingRobbins_term`). The union bound over `n ≥ n*` telescopes to `c/(n* − 1) = α`
    (`darlingRobbins_band_fail_le`). `darlingRobbins_band_fail_le_iid` discharges DKW with
    `dkw_iid`.
- label: "Equation (18)"
  sketch: |
    The radius is the fixed-sample radius at level `6α/(π²n²)` (`szEps_eq`). `band_fail_le` bounds
    each `n` by that level, and a countable union bound with Mathlib's `hasSum_zeta_two` sums the
    levels to `α` (`szorenyi_timeUniform`). `szorenyi_timeUniform_iid` discharges DKW with
    `dkw_iid`.
- label: "Equation (19)"
  sketch: |
    The coverage is Howard and Ramdas's Theorem 2, taken as the hypothesis `HowardRamdasBound`.
    Setting `C = 0.8 log(1612/α)` makes its bound equal to `α`, and `C ≥ 7` holds iff `α ≤ 1612
    e^{−35/4}` (`howard_range_iff`), which gives the time-uniform band below that level
    (`timeUniform_howard`). The radius is nonincreasing in `n ≥ 1` for levels up to one
    (`howardEps_anti`), using `log log(em) − log log(en) ≤ (m − n)/n` and `0.8 log(1612/α) ≥ 1`.
- label: "Section 3.3.1, closed form"
  sketch: |
    With equal sample sizes, solving `2ε_n(α/2) < D` for the level gives `howardRoot n D`, with
    constant `3224 = 2 · 1612` (`two_howardEps_half_lt_iff`, `pValueOf_howard_eq`). The printed
    expression with `3624` is `3624/3224` times the root, hence strictly larger (`printedSeq_eq`,
    `howardRoot_lt_printedSeq`). The bracket for unequal sizes follows from `howardEps_anti` and
    `pValueOf_anti` (`pValueOf_sandwich_howard`).
- label: "Equation (20)"
  sketch: |
    On the event that both time-uniform bands hold, no `(n_a, n_b)` rejects a true null
    (`seq_typeI_LE`). The tests are nested in the level when the radius is nonincreasing in the
    level, so `pValueOf_valid` gives `μ{∃ (n_a, n_b), p ≤ s} ≤ s` for `s` below `min(1, 2αmax)`
    (`measure_pSeq_le`).
- label: "Equation (21)"
  sketch: |
    The running minimum is defined as the p-value of "some test up to time `t` rejected", so the
    recursion is `pValueOf_or` (`runMin_succ`). Validity is `pValueOf_valid` over `t`, with
    `seq_typeI_LE` for the size along any path, including a data-dependent one
    (`measure_runMin_le`). When `2αmax ≥ 1` this is `IsAnytimeValid`, and
    `IsAnytimeValid.at_randomTime` gives validity at any random time (`runMin_anytimeValid`,
    `runMin_at_randomTime`).
- label: "Section 3.3.2, approximate null"
  sketch: |
    On the band event, `F_b − F_a ≤ d^u ≤ sup d^u < τ` (`lt_of_accept`), and symmetrically with
    `inf d^l > −τ` (`neg_lt_of_accept`). For the two-sided rule, `‖F_b − F_a‖∞ ≤ u < τ`
    (`abs_lt_of_accept`). The event that both time-uniform bands hold covers every `(n_a, n_b)` at
    once and fails with probability at most `α` for `α` below `2αmax` (`allWithin_fail_le`), which
    gives the statements at any stopping rule (`measure_seqError_LE_le`, `measure_seqError_GE_le`,
    `measure_seqError_EQ_le`).
- label: "Table 1"
  sketch: |
    For each row, a wrong rejection or a wrong acceptance at any `(n_a, n_b)` contradicts the
    event that both time-uniform bands hold, so `allWithin_fail_le` bounds the total error by `α`,
    for `α` below `2αmax` (`measure_seqError_LE_le`, `measure_seqError_GE_le`,
    `measure_seqError_EQ_le`). The two-sided row uses the corrected `l`; with the printed `l` and
    point-mass data the true null is rejected at every sample size
    (`normLowPrinted_const_rejects`).
- label: "Section 3.3.3, maximum sample size"
  sketch: |
    The radius (19) is nonincreasing in the sample size, so once both sizes are at least `n` the
    band on `d` has width at most `2r < τ`. If a test has not rejected, the band meets the null
    value at every point, and the width bound puts `sup d^u`, `−inf d^l`, or `u` strictly below
    `τ` (`stops_of_sampleSize`). Such an `n` exists because the radius tends to zero
    (`tendsto_howardEps`, `exists_sampleSize_stops`). The boundary case `r = τ/2` is not covered.
- label: "Equation (23)"
  sketch: |
    If `l ≤ d ≤ u` then `|d| ≤ max(|u|, |l|)`, and when `u` and `l` have the same nonzero sign
    `|d|` is at least `min(|u|, |l|)`; a case split on the signs covers the rest
    (`absLow_le_abs_le`). `measure_abs_band_fail_le` adds the two-band event.
- label: "Equation (24)"
  sketch: |
    `pValueOf` is the infimum over the rejecting levels in `(0, 1)` together with `1`, so it is at
    most `1` by construction (`pValueOf_le_one`). `never_rejects_one` shows that without the added
    point the set can be empty: with one observation per arm no level rejects.
- label: "Equation (25)"
  sketch: |
    The p-value is `min(1, root)` as for eq. (11), whether or not the set of rejecting levels is
    empty (`pLE_eq_root`). With one observation per arm the summed radius at any level up to one
    is at least `√(2 log 4) > 1`, while the empirical difference is at most one, so no level
    rejects even when the two observations differ (`appendixB_nonempty_false`).
- label: "Equation (26)"
  sketch: |
    `runningIntersection_cs` shows that on the event that both time-uniform bands hold, the
    intervals of Corollaries 3.2 and 3.3 contain their targets at every `(n_a, n_b)` at once, so
    any intersection of them does too. `allWithin_fail_le` bounds the complement by `α`.
- label: "Equation (27)"
  sketch: |
    The infimum component of `runningIntersection_cs`: simultaneous coverage on the event that
    both time-uniform bands hold.
- label: "Equation (28)"
  sketch: |
    With the corrected `l`, the sup-norm component of `runningIntersection_cs` covers at every
    `(n_a, n_b)` at once. The printed `l` fails: with point-mass data it is positive at every
    `(n_a, n_b)` for any positive radius, while the norm is zero (`normLowPrinted_const_rejects`).
```

## Verification

- Lean: `scripts/lake-locked.sh build ExperimentLib.Papers.LindonSandenShirikian.Paper` succeeds, and
  `scripts/axcheck.sh LindonSandenShirikian` passes for all 137 aliases (standard axioms only, none
  flagged vacuous, no missing witness).
- Mirror test: `tests/test_exact_lindon_sanden_shirikian.py`, 40 tests pass.
- Review: an independent re-derivation from the LaTeX source and a back-translation of the Lean, both
  on 2026-12-24. Their findings are applied above: eq. (12) has a real counterexample, eqs. (26) and
  (27) and §3.3.2 are conditional, §3.3.3 is no longer corrected, eq. (25) is, and finding 7 has three
  new points. The Lean statements added in response were not reviewed again.
