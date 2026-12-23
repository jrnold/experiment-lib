# Proof check: Johari, Koomen, Pekelis & Walsh, "Always Valid Inference: Continuous Monitoring of A/B Tests" (arXiv:1512.04922)

Lean: `ExperimentLib/Papers/JohariKoomenPekelisWalsh/` (namespace
`ExperimentLib.JohariKoomenPekelisWalsh`). Sorry-free; `#print axioms` on all 161 aliases in
`Paper.lean` shows only `propext`, `Classical.choice`, and `Quot.sound`. Built by the
`ExperimentLib.Papers.JohariKoomenPekelisWalsh.+` glob in `lakefile.toml`. `Paper.lean`
indexes the numbered results by the paper's numbering. Python mirror:
`tests/test_exact_johari_koomen_pekelis_walsh.py` (exact `Fraction` enumeration of Bernoulli mSPRT
path spaces, the step-up procedures, Example 1, small FCR examples, and the counterexamples to
Theorems 5 and 6; floats and numerical integration for the normal mixture, the binary plug-in rule,
and the asymptotic lemmas; 80 tests pass).

Source: arXiv v3 (16 July 2019, the latest), LaTeX source in
`~/data/experiment-lib/papers/1512.04922/src/`. `journal-or.tex` inputs the sections,
and Appendices A, B, and C are `journal_supp_optimality.tex`, `journal_supp_abtests.tex`, and
`journal_supp_multiple.tex`; line numbers below refer to these files. Licence: arXiv
non-exclusive distribution licence 1.0 (so `formalPapers := .ineligible`). The v3 source and the
arXiv listing name three authors (Johari, Pekelis, and Walsh), and the listing keeps the v1 title,
"Always Valid Inference: Bringing Sequential Analysis to A/B Testing". Koomen is an author of the
published version (Operations Research 70(3), 2022). Theorems, propositions, lemmas, and
definitions are each numbered through the whole paper: Theorems 1–6, Propositions 1–8, Lemmas
1–4, Definitions 1–5, and Example 1. Equations run (1)–(22); (20) reprints Lai & Siegmund (1979,
eq. 67), and (22) is the two-stream statistic of Appendix B.

Read from: LaTeX source. This backfill read the LaTeX on 2026-12-22, comparing it with `v3.txt` and
selected PDF pages. The original check also read the LaTeX, as the source line above records.
`journal-or.tex` inputs `intro`, `journal_related`, `journal_preliminaries`, `journal_always_valid`,
`journal_optimality_revised`, `journal_abtests`, `journal_multiple`, `journal_conclusion`, and the three
`journal_supp_*` files (after `commands-or`). `journal_optimality.tex`, `journal_multiple_old.tex`, and
the two `Operations-Research-template*.tex` files are not input and are not quoted.

## Summary

The always valid layer of the paper is correct, apart from the last sentence of Theorem 1(2) and
the correspondence drawn from it. Ville's inequality makes any nonnegative supermartingale with
mean at most one into a test of size `α` at threshold `1/α`. The mixture likelihood ratio of eq.
(7) is a nonnegative martingale with mean one for any exponential family and any mixing
distribution, so the mSPRT of eqs. (8)–(9) has size at most `α`, its p-value
`1/max(1, max_{k ≤ n} Λ_k)` is always valid, and inverting it gives always valid confidence
sequences (Proposition 1). For the normal mixture all of this holds in closed form, with power one.
Theorem 1(1), Proposition 3, and Propositions 7 and 8 (Bonferroni and BH-G at any stopping time)
are proved as stated. Theorem 4 is proved with an independence hypothesis that its statement leaves
out, and Theorems 5 and 6 are false as printed and proved after a repair.

The other errors are in the efficiency results of Section 5 and Appendices A and B. I found one
major error, seven moderate ones, several minor ones, and some nits. Each finding says what it
rests on.

1. **Theorem 2 is false with Definition 3's infimum over `θ` (major).** For Bernoulli data the
   rule that also stops once rejection by `M` is impossible has the same power everywhere and
   about 0.43 times the run-length near the null. For normal data a rule with an extra early
   boundary is about twice as fast at an effect size that grows as `α → 0`; nothing is claimed for
   normal data at a fixed effect size. The proof bounds the ratio at one `θ₁`, which gives only "no
   uniform improvement".
2. **Proposition 5 is false in the same way (moderate).** The normal-data rule applies to the
   differences of the two streams.
3. **Proposition 4 is false when `M = c log(1/α)` (moderate).** The ratio of average run-lengths
   stays above a positive constant; the proof's `o(1)` steps need `M/log(1/α) → ∞`.
4. **Lemma 3 is false in its stated regime (moderate),** and also mislabels type II error as
   power, prints `Φ` for `1 − Φ`, and drops `φ(0)`.
5. **Lemma 2's error is of order one, not `o(1)` (moderate).** This is an asymptotic derivation
   with a numerical check. Theorem 3 uses the lemma to `o(1)`. Theorem 3's conjugate display also
   has the wrong sign (minor).
6. **The proofs of Theorems 4 and 6 claim that a maximum over `ρ` is attained at `ρ = 0` or
   `ρ = 1`. It is not, even for independent p-values (moderate).** A pointwise bound repairs the
   step.
7. **Theorem 6 is false with the printed `r` in conditions (16) and (17) (moderate).** With `m = 2`
   the FCR can be `5α/4 − α²/4`. The proof uses `r − 1`, and with that count the theorem is proved.
8. **The binary-data rule of Section 6.1 is not approximately valid for small `α` (moderate).**
   Its plug-in variance is near zero on paths that are not rare enough.
9. **Minor:** Theorem 5 is false for always valid p-values that are not monotone in `n`; Theorem
   1(2)'s round trip fails at jumps, so the correspondence in the remark after it is not onto;
   Example 1's FDR formula is wrong (the printed value exceeds one); in Proposition 6, `b` needs
   `4σ²`; Lemma 1's `λ` cannot be uniform in `ε`.
10. **Nits** in eq. (7), eq. (22), §7.1, Definition 4, the example after Theorem 5, and several
    proof displays.

Remarks: Definition 1 leaves `p_∞` undefined; Theorem 1(1) needs the nesting of Section 3 off one
null set; Lemma 4's proof makes a false but unneeded boundedness claim; v3 does not print the
normal-mixture closed form.

## Paper outline

Statements are copied by line range from the input files, comments removed. A line is sometimes
broken before a `>` so that the outline check does not read TeX inequalities as a placeholder.

```yaml
estimand: "No point estimand. The targets are tests of H0: theta = theta0 with type I error at most alpha at any stopping time, confidence intervals for theta with coverage at least 1 - alpha at any stopping time, the power and relative run-length profiles of truncated tests, and the FWER, FDR, and FCR of parallel experiments."
settings:
  single-stream:
    random: "The observation sequence X_1, X_2, ..."
    fixed: "The parameter theta, the level alpha, the horizon M, the mixing distribution H"
    law: "iid F_theta; from Section 5.2 a one-parameter exponential family"
    results: ["Section 3, data model", "Equation (1)", "Equation (2)", "Section 3, sequential test", "Definition 1", "Theorem 1(1)", "Theorem 1(2)", "Remark after Theorem 1", "Definition 2", "Proposition 1", "Section 5.2, exponential family and mixing distribution", "Equation (7)", "Equation (8)", "Equation (9)", "Section 5.2, martingale inequality", "Section 5.2, power one", "Equation (10)", "Section 5.1, user model", "Section 5.3, power and run-length profiles", "Proposition 2", "Proposition 3", "Definition 3", "Theorem 2", "Lemma 1", "Equation (20)"]
  prior-over-effects:
    random: "The effect theta, then the observations given theta"
    fixed: "The prior G, the mixing family H_gamma, alpha, M"
    law: "theta drawn from G under H1; data iid F_theta given theta"
    results: ["Theorem 3", "Equation (11)", "Section 5.4, normal mixture mSPRT", "Equation (12)", "Proposition 4", "Lemma 2", "Lemma 3"]
  two-stream:
    random: "Pairs (X_n, Y_n)"
    fixed: "mu_0, mu_1 (or p_0, p_1), sigma^2 for normal data"
    law: "iid pairs, X ~ N(mu_0, sigma^2) and Y ~ N(mu_1, sigma^2), or Bernoulli(p_0) and Bernoulli(p_1)"
    results: ["Section 6.1, paired two-stream model", "Section 6.1, two-stream normal p-values", "Section 6.1, binary data", "Equation (22)", "Appendix B, two-stream relative efficiency", "Proposition 5", "Proposition 6"]
  multiple-testing:
    random: "The m experiments' data streams, and so the p-values and intervals"
    fixed: "The parameters theta^i, m, alpha, the set J"
    law: "Each experiment observed once per step; independence across experiments where BH-I or Definitions 4 and 5 are used"
    results: ["Section 7, parallel experiments", "Section 7.1, FDR", "Section 7.2, BH procedures", "Theorem 4", "Definition 4", "Theorem 5", "Definition 5", "Theorem 6", "Proposition 7", "Lemma 4", "Proposition 8", "Example 1", "Appendix C.2, q-values"]
results:
  - label: "Section 3, data model"
    kind: "assumption"
    source: "own"
    statement: |
      To begin, we suppose that our data can be modeled as independent observations from an exponential family $\v{X} = (X_n)_{n =1}^\infty \stackrel{iid}{\sim} F_\theta$, where the parameter $\theta$ takes values in $\Theta \subset \reals^p$. Throughout the paper, $(\mc{F}_n)_{n = 1}^\infty$ will denote the filtration generated by $(X_n)_{n =1}^\infty$ and $\P_\theta$ will denote the measure (on any space) induced under the parameter $\theta$. Our focus is on testing a simple null hypothesis $H_0: \theta = \theta_0$ against the composite alternative $H_1: \theta \neq \theta_0$.  (In Section \ref{sec:abtests} we adapt our analysis to two-sample hypothesis testing, as is needed to test differences between control and treatment in an A/B test.)
      {\bf Decision rules}.  In general, a decision rule is a pair $(T, \delta)$, where $T$ is a (possibly infinite) stopping time for $(\mc{F}_n)_{n = 1}^\infty$ that denotes the sample size at which the test is ended, and $\delta$ is a binary-valued, $(\mc{F}_T)$-measurable random variable, where $\delta = 1$ indicates that $H_0$ is rejected; note that $\delta = 0$ must hold a.s.~if $T = \infty$.  Note that we allow the possibility that the decision rule can be data-dependent; when $T$ is not data-dependent, we refer to the rule as a {\em fixed horizon} decision rule.
      {\bf Type I error}.  Type I error is the probability of erroneous rejection under the null, i.e., $\P_{\theta_0}(\delta = 1)$.  We assume that the user wants to bound Type I error at level $\alpha \in (0,1)$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (1)"
    kind: "definition"
    source: "own"
    statement: |
      In fact, to control Type I error, we require only that the p-value is {\em super-uniform}:
      \begin{equation}
      \label{eq:fh_pvalues}
      \forall s \in [0,1], \,\, \P_0(p_n \leq s) \leq s.
      \end{equation}
      More generally, we refer to any $[0,1]$-valued, $(\mc{F}_n)$-measurable random variable $p_n$ that satisfies \eqref{eq:fh_pvalues} as a {\em fixed horizon p-value} process for the choice of sample size $n$.
    inherits: ["Section 3, data model"]
    depends_on: []
    readings: []
  - label: "Equation (2)"
    kind: "definition"
    source: "own"
    statement: |
      Confidence intervals can be constructed from the tests $\delta_n(\alpha)$ associated with fixed horizon p-values for $H_0 : \theta = \tilde{\theta}$ at each $\tilde{\theta} \in \Theta$ by considering the set of $\theta$ that are not rejected.  What matters is the following coverage bound: a {\em $(1 - \alpha)$-level fixed horizon confidence interval} is any $(\mc{F}_n)$-measurable random set $\CI_n \subset \Theta$ where
      \begin{equation}
      \forall \theta \in \Theta, \,\, \P_\theta (\theta \in \CI_n) \geq 1 - \alpha.
      \end{equation}
    inherits: ["Section 3, data model"]
    depends_on: ["Equation (1)"]
    readings: []
  - label: "Section 3, sequential test"
    kind: "definition"
    source: "own"
    statement: |
      {\bf Sequential tests}.  Given $\alpha$, we typically consider a family of decision rules parameterized by $\alpha$.  Formally, a {\em sequential test} is a family of decision rules $(T(\alpha), \delta(\alpha))$ indexed by $\alpha \in (0,1)$ such that:
      \begin{enumerate}
      \item The decision rules are {\em nested}: $T(\alpha)$ is a.s.~nonincreasing in $\alpha$, and $\delta(\alpha)$ is a.s.~nondecreasing in $\alpha$.
      \item For each $\alpha$, the Type I error is bounded by $\alpha$: $\P_{\theta_0}(\delta = 1) \leq \alpha$.
      \end{enumerate}
      Note that sequential tests allow the possibility that the decision rules are data-dependent, though strictly speaking fixed horizon decision rules are allowed in this definition as well.
    inherits: ["Section 3, data model"]
    depends_on: []
    readings:
      - choice: "Whether nesting is pointwise or almost sure, and with which null set."
        reading: "Nesting of the whole family off one null set; the definition is stated pointwise in Lean and Theorem 1(1) is also proved under one common null set."
        evidence: "The text says a.s. without saying whether the null set depends on the pair of levels; with a set for each pair Theorem 1(1) is false (note, Remarks)."
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}
      \label{def:av}
      A sequence of fixed horizon p-values $(p_n)$ is an {\em always valid p-value} process if given any (possibly infinite) stopping time $T$ with respect to $(\mc{F}_n)$, there holds:
      \begin{equation}
      \label{eq:avpval}
      \forall s \in [0,1], \,\, \P_{\theta_0} (p_T \leq s) \leq s.
      \end{equation}
      \end{definition}
    inherits: ["Section 3, data model"]
    depends_on: ["Equation (1)"]
    readings:
      - choice: "The stopping time may be infinite but p at infinity is not defined."
        reading: "The bound is required on the event that T is finite."
        evidence: "The text defines p_n for finite n only; the bound also holds for the infimum of p_n over n, so no result depends on the choice."
  - label: "Theorem 1(1)"
    kind: "result"
    source: "own"
    statement: |
      \item Let $(T(\alpha), \delta(\alpha))$ be a sequential test.  Then
      $$ p_n = \inf \{ \alpha : T(\alpha) \leq n, \delta(\alpha) = 1 \} $$
      defines an always valid p-value process.
    inherits: ["Section 3, data model"]
    depends_on: ["Section 3, sequential test", "Definition 1"]
    readings: []
  - label: "Theorem 1(2)"
    kind: "result"
    source: "own"
    statement: |
      \item For any always valid p-value process $(p_n)_{n=1}^\infty$, a sequential test $(\tilde{T}(\alpha), \tilde{\delta}(\alpha))$ is obtained from $(p_n)_{n=1}^{\infty}$ as follows:
      \begin{align}
      \tilde{T}(\alpha) &= \inf \{ n : p_n \leq \alpha \}; \label{eq:T_alpha} \\
      \tilde{\delta}(\alpha) &= \1 \{ \tilde{T}(\alpha) < \infty\}. \label{eq:delta_alpha}
      \end{align}
      If $(p_n)_{n=1}^\infty$ was derived as in part (1) and $T = \infty$ whenever $\delta = 0$, then $(\tilde{T}(\alpha), \tilde{\delta}(\alpha)) = (T(\alpha), \delta(\alpha))$.
    inherits: ["Section 3, data model"]
    depends_on: ["Theorem 1(1)", "Definition 1", "Section 3, sequential test"]
    readings: []
  - label: "Remark after Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      The p-value defined in part (1) of the theorem is not the unique always valid p-value associated with that family of sequential tests (i.e., for which part (2) holds). However, among such always valid p-values it is a.s.~{\em minimal} at every $n$, resulting from the fact that it is a.s.~{\em monotonically non-increasing} in $n$.  Thus we have a one-to-one correspondence between monotone always valid p-value processes and families of sequential tests that do not give up for failure; i.e., where $\delta = 0$ implies $T = \infty$. These processes can be seen as the natural representation of those sequential tests in a streaming p-value format.
    inherits: ["Section 3, data model"]
    depends_on: ["Theorem 1(1)", "Theorem 1(2)"]
    readings: []
  - label: "Definition 2"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}
      A sequence of fixed-horizon $(1-\alpha)$-level confidence intervals $(\CI_n)$ is an {\em always valid \djw{$(1-\alpha)$-level} confidence interval process} if, given any stopping time $T$ with respect to $(\mc{F}_n)$, there holds:
      \begin{equation}
      \label{eq:avCI}
      \forall \theta \in \Theta, \,\, \P_\theta(\theta \in \CI_T) \geq 1 - \alpha.
      \end{equation}
      \end{definition}
    inherits: ["Section 3, data model"]
    depends_on: ["Equation (2)"]
    readings: []
  - label: "Proposition 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      \label{prop:pval_CI_duality}
      Suppose that, for each $\tilde{\theta} \in \Theta$, $(p_n^{\tilde{\theta}})$ is an always valid p-value process for the test of $\theta = \tilde{\theta}$.  Then
      \[ \CI_n = \left \{ \theta : p_n^{\theta} > \alpha \right \}  \]
      is an always valid $(1-\alpha)$-level CI process.
      \end{proposition}
    inherits: ["Section 3, data model"]
    depends_on: ["Definition 1", "Definition 2"]
    readings: []
  - label: "Section 5.2, exponential family and mixing distribution"
    kind: "assumption"
    source: "own"
    statement: |
      we assume that the data is real valued and drawn from a single parameter exponential family, $f_\theta(x) = F'_\theta(x) = f_0(x) \exp(\theta x - \psi(\theta))$, where tests are of the natural parameter $\theta$, $\Theta$ is an open interval, $\psi^{''}(\theta) > 0$ for all $\theta$, and $\E|X_1|^4 < \infty$.  \rj{The function $\psi(\theta)$ is referred to as the {\em log partition function} for the family.}
      The mSPRT is parameterized by a {\em mixing distribution} $H$ over $\Theta$, which we restrict to have everywhere continuous and positive derivative.
    inherits: ["Section 3, data model"]
    depends_on: []
    readings: []
  - label: "Equation (7)"
    kind: "definition"
    source: "own"
    statement: |
      Given an observed sample average $s_n$ up to time $n$, the likelihood ratio of $\theta$ against $\theta_0$ is $(f_\theta(s_n)/f_{\theta_0}(s_n))^n$.  Thus we define the {\em mixture likelihood ratio} with respect to $H$ as
      \begin{equation} \label{eq:msprt_definition} \Lambda_n^H(s_n) = \int_{\Theta} \left( \frac{f_\theta(s_n)}{f_{\theta_0}(s_n)}\right)^n dH(\theta).
      \end{equation}
    inherits: ["Section 5.2, exponential family and mixing distribution"]
    depends_on: []
    readings:
      - choice: "The ratio (f_theta(s_n)/f_theta0(s_n))^n is 0/0 when the sample mean is outside the support."
        reading: "The exponential form exp(n((theta - theta0) s_n - (psi(theta) - psi(theta0))))."
        evidence: "It equals the likelihood ratio of the n observations in the exponential family the paper assumes."
  - label: "Equation (8)"
    kind: "definition"
    source: "own"
    statement: |
      The mSPRT is then defined by:
      \begin{align}
      T^H(\alpha) & = \inf\{n : \Lambda_n^H(S_n) \geq \alpha^{-1} \}; \ \ \text{and} \label{eq:mSPRT1}\\
      \delta^H(\alpha) &= \1 \left\{T^H(\alpha) < \infty\right\}, \label{eq:mSPRT2}
      \end{align}
       \rj{where $S_n = \sum_{i=1}^n X_i/n$}.  The choice of threshold $\alpha^{-1}$ on the likelihood ratio ensures Type I error is controlled at level $\alpha$
    inherits: ["Section 5.2, exponential family and mixing distribution"]
    depends_on: ["Equation (7)", "Section 3, sequential test"]
    readings: []
  - label: "Equation (9)"
    kind: "definition"
    source: "own"
    statement: |
      \delta^H(\alpha) &= \1 \left\{T^H(\alpha) < \infty\right\}, \label{eq:mSPRT2}
    inherits: ["Section 5.2, exponential family and mixing distribution"]
    depends_on: ["Equation (8)"]
    readings: []
  - label: "Section 5.2, martingale inequality"
    kind: "result"
    source: "cited: siegmund1985sequential (no theorem number given)"
    statement: |
      The choice of threshold $\alpha^{-1}$ on the likelihood ratio ensures Type I error is controlled at level $\alpha$, via standard martingale techniques \citep{siegmund1985sequential}.
    inherits: ["Section 5.2, exponential family and mixing distribution"]
    depends_on: ["Equation (7)", "Equation (8)"]
    readings: []
  - label: "Section 5.2, power one"
    kind: "result"
    source: "cited: RS74 (no theorem number given)"
    statement: |
      Our first motivation for considering mSPRTs is that they are {\em tests of power one} \citep{RS74}: for all $\alpha$ and $\theta \neq \theta_0$, there holds:,
      \[  \P_\theta( T(\alpha) < \infty, \delta(\alpha) = 1) = 1. \]
    inherits: ["Section 5.2, exponential family and mixing distribution"]
    depends_on: ["Equation (8)", "Equation (9)"]
    readings: []
  - label: "Equation (10)"
    kind: "result"
    source: "cited: PS1975 (no theorem number given)"
    statement: |
      For later reference, we note the following result due to \cite{PS1975}: for any mixing distribution $H$, as $\alpha \to 0$,
      \begin{equation}
      \label{eq:limit_prob}
      T^H(\alpha) / \log(1/\alpha) \to I(\theta, \theta_0)^{-1} := \left \{ (\theta - \theta_0) \psi'(\theta) - (\psi(\theta) - \psi(\theta_0)) \right \}^{-1}
      \end{equation}
      holds in probability and in $\mathcal{L}^2$, where $\psi(\theta)$ is the log-partition function for the family $F_\theta$.  This result characterizes the run-length of the mSPRT in the small $\alpha$ limit, and plays a key role in our subsequent study of efficiency.
    inherits: ["Section 5.2, exponential family and mixing distribution"]
    depends_on: ["Equation (8)"]
    readings: []
  - label: "Section 5.1, user model"
    kind: "assumption"
    source: "own"
    statement: |
      Of course, any specific user's preferences will be highly nuanced.  In our analysis, for technical simplicity we consider the following user model: we assume user preferences can be characterized by a parameter $M$ representing the maximum number of observations that the user is willing to wait, together with their Type I error tolerance $\alpha$.  Given an always valid p-value process, we consider a simple model of user behavior: users stop at either the first time the p-value drops below $\alpha$ (in which case they reject the null), or at time $M$ (in which case they do not reject the null unless the p-value at time $M$ is also below $\alpha$), whichever occurs first.
      We refer to such a user as a {\em $(M,\alpha)$ user}.  In the remainder of the section, our goal will be to make near-optimal tradeoffs between power and run-length for users in the limit where $\alpha \to 0$, without prior knowledge of their preferences, $(M,\alpha)$.  \lp{ Given the equivalence to a sequential test  $(T(\alpha), \delta(\alpha))$, we define the $(M,\alpha)$ user's decision rule by $T(M, \alpha) \triangleq \min\{ T(\alpha), M \}$, and remark that $\delta(M, \alpha) = 1$ if and only if $T(\alpha) \leq M$. }
    inherits: ["Section 3, data model"]
    depends_on: ["Definition 1", "Section 3, sequential test"]
    readings: []
  - label: "Section 5.3, power and run-length profiles"
    kind: "definition"
    source: "own"
    statement: |
      \lp{In this section, the set of $(T(M, \alpha), \delta(M, \alpha))$ decision rules is referred to as the set of {\em feasible} decision rules for an $(M, \alpha)$ user.}
      We first map the two objectives of the user to formal quantities of interest.  First, an $(M, \alpha)$ user will want to choose her decision rule to maximize the {\em power profile} $\nu(\theta) = \P_\theta(\delta = 1)$ over $\theta \neq \theta_0$. Second, she will want to minimize the {\em relative run-length profile}, i.e., the run-length measured against the maximum available to her, $\rho(\theta) = \E_\theta(T) / M$, viewed as a function of $\theta$.
    inherits: ["Section 5.1, user model"]
    depends_on: []
    readings: []
  - label: "Proposition 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      	Given any mixture $H$, let $\rho(\theta)$ and $\nu(\theta)$ be the relative run-length and power profiles, respectively, associated with $(T^H(M, \alpha), \delta^H(M, \alpha))$. If $\alpha \to 0$ and $M \to \infty$ such that $M/\log(1/\alpha) \to \infty$, we have $\rho(\theta) \to 0$ and $\nu(\theta) \to 1$ at each $\theta \neq \theta_0$.
      \end{proposition}
    inherits: ["Section 5.2, exponential family and mixing distribution", "Section 5.1, user model", "Section 5.3, power and run-length profiles"]
    depends_on: ["Equation (8)", "Equation (10)"]
    readings: []
  - label: "Proposition 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      \label{prop:conservative}
      	For each $(M, \alpha)$, and any feasible decision rule, let $\nu$ be the associated power profile. Then if $\alpha \to 0, M \to \infty$ such that $M/\log(1/\alpha) \to 0$, we have $\nu(\theta) \to 0$ for each $\theta$.
      \end{proposition}
    inherits: ["Section 5.2, exponential family and mixing distribution", "Section 5.1, user model", "Section 5.3, power and run-length profiles"]
    depends_on: []
    readings: []
  - label: "Definition 3"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}
      	Given a sequential test $(T(\alpha), \delta(\alpha))$, let $\rho(\theta; \alpha, M)$ and $\nu(\theta; \alpha, M)$ be the relative run-length and power profiles associated with $(T(M, \alpha), \delta(M, \alpha))$. The {\em relative efficiency} of this test at $(M, \alpha)$ is
      \[ \phi(M, \alpha) = \inf_{(T, \delta)} \inf_{\theta \neq \theta_0} \frac{\rho(\theta)}{\rho(\theta; \alpha,M)} \]
      where the infimum is taken over all weakly more powerful, feasible decision rules: i.e., over tests such that $T \leq M$ a.s.~, $\P_{\theta_0}(\delta = 1) \leq \alpha$), and for all $\theta \neq \theta_0$ there holds $\nu(\theta) \geq \nu(\theta; \alpha, M)$.
      \end{definition}
    inherits: ["Section 5.1, user model", "Section 5.3, power and run-length profiles"]
    depends_on: ["Section 3, sequential test"]
    readings:
      - choice: "Whether efficiency takes the infimum over theta of the run-length ratio or asks only that no rule be better at every theta."
        reading: "The infimum over theta, as displayed."
        evidence: "The display has the infimum and the introduction to Section 5 reads it the same way; Section 5.4 states the weaker uniform-improvement form, and the difference decides Theorem 2 (note, finding 1)."
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
      \label{thm:efficiency}
      	Suppose $\psi''$ is absolutely continuous and there is an open interval around $\theta_0$ where $\psi''(\theta) < \infty$. Given any $H$, let $\phi(M, \alpha)$ be the efficiency of the mSPRT $(T^H(\alpha), \delta^H(\alpha))$. If $\alpha \to 0, M \to \infty$ such that $M = O(\log(\alpha^{-1}))$, we have $\phi(M, \alpha) \to 1$.
      \end{theorem}
    inherits: ["Section 5.2, exponential family and mixing distribution", "Section 5.1, user model", "Section 5.3, power and run-length profiles"]
    depends_on: ["Definition 3", "Equation (8)", "Equation (10)"]
    readings: []
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem} \label{thm:optimal_mixture}
      Suppose $G$ is absolutely continuous with respect to Lebesgue measure, and let $H_\gamma$ be a parametric family, $\gamma \in \Gamma$, with density $h_\gamma$ positive and continuous on $\Theta$. Let $\rho_\gamma(\theta)$ be the profile of relative run-lengths associated with $(T^{H_\gamma}(M, \alpha), \delta^{H_\gamma}(M, \alpha))$. Then up to $o(1)$ terms as $\alpha \rightarrow 0$ and with $M = O(\log(1/\alpha))$, the average relative run-length $\E_{\theta \sim G} \{\rho_\gamma(\theta)\}$ is minimized by any $\gamma^*$ such that:
      \begin{equation} \label{eq:prior_matching} \gamma^* \in \argmin_{\gamma \in \Gamma} - \E_{\theta \sim G} \v{1}_{A(M, \alpha)} I(\theta, \theta_0)^{-1} \log h_\gamma(\theta), \end{equation}
      where $A(M, \alpha) = \left \{ \theta : I(\theta, \theta_0) \geq\log (1/\alpha) / M \right \}$.
      If $h_\gamma(\theta) = q(\gamma_1,\gamma_2) e^{\gamma_1 \theta - \gamma_2 \psi(\theta)}$ \djw{is} a conjugate prior for $f_\theta$, the data distribution, then $\gamma^*$ solves:
      \[ \frac{ \partial q(\gamma_1,\gamma_2) / \partial \gamma_1}{\partial q(\gamma_1, \gamma_2) / \partial \gamma_2} = \frac{ \E_{\theta \sim G} \v{1}_A \theta I(\theta, \theta_0)^{-1}}{\E_{\theta \sim G} \v{1}_A \psi(\theta) I(\theta, \theta_0)^{-1}}. \]
      \end{theorem}
    inherits: ["Section 5.2, exponential family and mixing distribution", "Section 5.1, user model", "Section 5.3, power and run-length profiles"]
    depends_on: ["Equation (8)", "Equation (11)", "Lemma 2", "Equation (20)"]
    readings:
      - choice: "What the o(1) terms are relative to."
        reading: "The expansion of M times the average relative run-length is exact to o(1)."
        evidence: "The proof works with M rho; read as a statement about rho itself it is empty, since gamma moves rho only by O(1/M) (note, finding 5)."
  - label: "Equation (11)"
    kind: "definition"
    source: "own"
    statement: |
      \begin{equation} \label{eq:prior_matching} \gamma^* \in \argmin_{\gamma \in \Gamma} - \E_{\theta \sim G} \v{1}_{A(M, \alpha)} I(\theta, \theta_0)^{-1} \log h_\gamma(\theta), \end{equation}
      where $A(M, \alpha) = \left \{ \theta : I(\theta, \theta_0) \geq\log (1/\alpha) / M \right \}$.
    inherits: ["Section 5.2, exponential family and mixing distribution", "Section 5.1, user model"]
    depends_on: ["Equation (10)"]
    readings: []
  - label: "Section 5.4, normal mixture mSPRT"
    kind: "definition"
    source: "own"
    statement: |
      If we specialize to normal data, $f_\theta(x) = \phi(x-\theta)$, a centered normal prior, $G(\theta) = \Phi(\frac{\theta}{\tau})$, and consider normal mixtures, $h_\gamma(\theta) = \frac{1}{\gamma} \phi(\frac{\theta}{\gamma})$
    inherits: ["Section 5.2, exponential family and mixing distribution"]
    depends_on: ["Equation (7)", "Equation (8)", "Equation (9)"]
    readings:
      - choice: "The paper specifies the normal data and mixture but prints no closed form for the statistic."
        reading: "The closed form, boundary and confidence sequence are consequences of this setup and of Equation (7), for general variance and a mixture centred at theta0."
        evidence: "v3 displays only the data density and the mixing density; the closed form is computed from Equation (7)."
  - label: "Equation (12)"
    kind: "result"
    source: "own"
    statement: |
      In that case, the optimal choice of mixing variance becomes:
      \begin{equation}  \label{eq:prior_matching_normal} \gamma^{2*} = \tau^2 \frac{ \Phi(-b) }{ \frac{1}{b} \phi(b) - \Phi(-b)}
      \end{equation}
      for $b = \left( \frac{2 \log \alpha^{-1} }{M \tau^2} \right)^{1/2}$, equal to the prior variance multiplied by a factor correcting for anticipated truncation. Sampling efficiency is improved by weighting towards larger effects when few samples are available and smaller effects where there is ample data.
    inherits: ["Section 5.2, exponential family and mixing distribution", "Section 5.1, user model"]
    depends_on: ["Theorem 3", "Section 5.4, normal mixture mSPRT"]
    readings: []
  - label: "Proposition 4"
    kind: "result"
    source: "own"
    statement: |
      For convenience, we focus on the normal case $G = N(0,\tau^2)$, and fix $H = N(0,(\gamma^*)^2)$.  We consider two rival tests for an arbitrary ``Goldilocks'' user: the mSPRT truncated at $M$, and the fixed-horizon test chosen to have the same average power over this prior.  For $\alpha$ small, the former has lower average relative run-length over $G$, as formalized in the following proposition.
      \begin{proposition} \label{prop:improvement}
      \rj{Suppose $G = N(0, \tau^2)$ and $H = N(0, (\gamma^*)^2)$ (cf.~Theorem \ref{thm:optimal_mixture}), and let $\nu^*(\theta; \alpha, M)$ and $\rho^*(\theta; \alpha, M)$ be the power profile and relative run-length profile of the resulting mSPRT truncated at $M$.  Let $n^*$ be the sample size such that the UMP fixed-horizon test at sample size $n^*$ has expected power matching the truncated mSPRT, i.e., equal to $\E_{\theta \sim G}[ \nu^*(\theta; \alpha, M)]$.  Let $\rho_f(\theta; \alpha, M)$ be the relative run-length profile of this fixed horizon test.
      If $\alpha \to 0, M \to \infty$, such that $M = O(\log(1/\alpha))$, then $\E_{\theta\sim G}[\rho^*(\theta; M,\alpha)]/\E_{\theta \sim G}[\rho_f(\theta; \alpha, M)] \to 0$.}
      \end{proposition}
    inherits: ["Section 5.2, exponential family and mixing distribution", "Section 5.1, user model", "Section 5.3, power and run-length profiles"]
    depends_on: ["Theorem 3", "Equation (12)", "Lemma 2", "Lemma 3", "Equation (20)"]
    readings: []
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
      \label{lem:exp_cgs}
      Given $H, \theta \neq \theta_0$, there exists a $\lambda > 0$ such that for any $0 < \epsilon < 1$
      \begin{equation} \P_\theta \left \{ | T^H(\alpha) - \frac{\log (1/\alpha)}{I(\theta, \theta_0)} | > \epsilon \, \left ( \frac{\log (1/\alpha)}{I(\theta, \theta_0)} \right ) \right \} = O(\alpha^{\lambda}). \end{equation}
      \end{lemma}
    inherits: ["Section 5.2, exponential family and mixing distribution"]
    depends_on: ["Equation (8)"]
    readings:
      - choice: "Whether lambda may depend on epsilon."
        reading: "One lambda for every epsilon, as the quantifiers are printed."
        evidence: "The text puts the existence of lambda before the choice of epsilon (note, finding 12)."
  - label: "Lemma 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
      \label{lemma:ess_truncated}
      Let
      $$ A = \left \{ \theta : I(\theta, \theta_0) \geq \frac{\log (1/\alpha)}{M} \right \}.$$
      Then there holds:
      \begin{equation} \label{eq:thm1a}
      M \rho(M,\alpha) =  \E_{\theta \sim G} \left\{ \v{1}_A \E_\theta ( T^H(\alpha) ) \right\}  + M \, Pr_{G(\theta)} \left( \bar{A} \right) + o(1).
      \end{equation}
      \end{lemma}
    inherits: ["Section 5.2, exponential family and mixing distribution", "Section 5.1, user model", "Section 5.3, power and run-length profiles"]
    depends_on: ["Equation (10)", "Lemma 1"]
    readings: []
  - label: "Lemma 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma} \label{lemma:fast_detection_asymptotic_power}
      	Let
      	\begin{equation} \nonumber \begin{split}
      	C(\alpha) &= \int_0^1 \Phi \left( \sqrt{ \frac{1}{2} \log (1/\alpha) } ( x^2 - 1) \right) dx, \\
      	C_{f}(\alpha) &= \int_0^1 \Phi \left( \sqrt{ \log (1/\alpha) } (x - 1 ) \right) dx.
      	\end{split}
      	\end{equation}
      	For the prior $G = N(0,\tau^2)$, let $\nu(M,\alpha)$ be the average power of the mSPRT. If $M = O(\log(1/\alpha))$,
      	\[ \nu(M,\alpha) \sim C(\alpha) \frac{2 \sqrt{2}}{\tau} \left( \frac{ \log(1/\alpha)}{M} \right)^{1/2} \]
      	Let $\nu_f(n,\alpha)$ be the average power of the fixed-horizon test with sample size $n$.  If $n = \Omega(\log(1/\alpha))$,
      	\[ \nu_f(n,\alpha) \sim C_f(\alpha) \frac{2 \sqrt{2}}{\tau} \left( \frac{ \log (1/\alpha)}{n} \right)^{1/2} \]
      \end{lemma}
    inherits: ["Section 5.2, exponential family and mixing distribution", "Section 5.1, user model"]
    depends_on: ["Equation (8)"]
    readings: []
  - label: "Equation (20)"
    kind: "result"
    source: "cited: LS1979, eq. (67)"
    statement: |
      The next two results rely on equation (67) of \cite{LS1979}, which gives an approximation to $\E_\theta ( T(\alpha) )$ as $\alpha \rightarrow 0$. We re-print the equation here in our notation for easy reference:
      \begin{equation}
      \label{eq:ls1979_67}
      I(\theta, \theta_0) \E_\theta ( T(\alpha) ) = \log \alpha^{-1} + \frac{1}{2}\left[ \log\left(\frac{\log \alpha^{-1}}{I(\theta, \theta_0)}\right) - \log\left( \frac{2\pi (H'(\theta))^2}{\psi''(\theta)}\right) - \frac{\sigma^2}{\psi''(\theta)}\right] + \frac{\E[R^2]}{2 \E[R]} + o(1)
      \end{equation}
      where prime and double prime denote first and second derivative, $H'$ is assumed to exist in a neighborhood of $\theta$, $\sigma^2 = \E X_1^2 - (\E X_1 )^2$, and $R = \inf \{ n : S_n > 0 \}$, the renewal time of $S_n$ at 0.
    inherits: ["Section 5.2, exponential family and mixing distribution"]
    depends_on: ["Equation (8)"]
    readings: []
  - label: "Section 6.1, paired two-stream model"
    kind: "assumption"
    source: "own"
    statement: |
      We represent observations in the two streams by IID sequences $\v{X} = (X_n)_{n =1}^\infty$ and $\v{Y} = (Y_n)_{n =1}^\infty$.  For normal data, we have $X_n \sim N(\mu_0, \sigma^2), Y_n \sim N(\mu_1, \sigma^2)$ where $\mu_0$ and $\mu_1$ are unknown, while the variance $\sigma^2$ is assumed known and common to both streams. For binary data, $X_n \sim Bernoulli(p_0), Y_n \sim Bernoulli(p_1)$, where $p_0, p_1 \in (0,1)$ are unknown. The conversion rate difference is $\theta = \mu_1 - \mu_0$ or $\theta = p_1 - p_0$ respectively.  In either case, we want to test the composite null hypothesis $H_0 : \theta = 0$ against $H_1: \theta \neq 0$.
      We make the simplification that visitors arrive in pairs with one visitor assigned to each treatment, so that observations are obtained as a sequence of pairs $(W_n)_{n=1}^\infty = (X_1,Y_1),(X_2,Y_2),...$.  An always valid p-value is understood as a process adapted to the filtration generated by this sequence, which controls Type I error uniformly over both the composite null hypothesis and the choice of stopping time.  This model closely approximates the treatment allocation typically adopted in practice, where visitors arrive individually and each visitor is allocated to each treatment with 50\% probability independently of all other visitors.  A similar approach can be used even if the allocation to each group is not even, as long as it is fixed in advance.  Extensions to other allocation policies, such as data-dependent bandit schemes, will be the subject of future work.
    inherits: ["Section 3, data model"]
    depends_on: []
    readings: []
  - label: "Section 6.1, two-stream normal p-values"
    kind: "result"
    source: "own"
    statement: |
      For normal data, we view $(W_n)_{n=1}^\infty$ as a single stream of IID data from a bivariate distribution parameterized by the pair $(\theta, \mu)$, where $\mu = (\mu_0 + \mu_1)/2$.  It is straight forward to show that, after fixing $\mu = \mu^*$ arbitrarily, this distribution corresponds to the one-parameter exponential family $f_\theta(w) \propto \phi \left ( \frac{y - x - \theta}{\sigma \sqrt{2}} \right)$, where $w = (x,y)$.  Hence we may implement the mSPRT based on $f_\theta$, i.e. we threshold the mixture likelihood ratio given in (\ref{eq:msprt_definition}) with $s_n = \frac{1}{n} \sum_{i = 1}^n w_i$.  For any $\mu^*$, this mSPRT controls Type I error for testing the simple null $H_0 : \theta = 0, \mu = \mu^*$ against $H_1: \theta \neq 0, \mu = \mu^*$, and so the p-value derived from this mSPRT is always valid for testing the composite null hypothesis.  In Appendix \ref{sec:supp_abtests}, we show that it satisfies natural analogues of the single-stream optimality results described in Section \ref{sec:optimality}.
    inherits: ["Section 6.1, paired two-stream model"]
    depends_on: ["Equation (7)", "Equation (8)", "Theorem 1(1)"]
    readings: []
  - label: "Section 6.1, binary data"
    kind: "result"
    source: "own"
    statement: |
      Unfortunately for binary data, the distribution of $W_n$ does not reduce to a one-parameter exponential family.  Nonetheless we set $p = (p_0 + p_1)/2$ and denote the density of $W_n$ by $f_{\theta,p}$.  Then, for any $\theta$ and $p^*$, in the limit as $n \to \infty$, the likelihood ratio against the pair $(\theta_0,p^*)$ in favor of $(\theta,p^*)$ approaches $(\tilde{f}_\theta(s_n)/\tilde{f}_{\theta_0}(s_n))^n$, where (with $w = (x,y)$):
      $$ \tilde{f}_\theta(w) = \phi \left ( \frac{ y - x - \theta}{ \sqrt{p_0^*(1 - p_0^*) + p_1^*(1 - p_1^*)} } \right), \,\,\,\, p_0^* = p^* - \theta/2, \,\,\,\, p_1^* = p^* + \theta/2. $$
      We compute the mSPRT p-values based on this density using the sample means in each stream as plug-in estimates for $p_0^*$ and $p_1^*$.  If $\alpha$ is moderate, the mSPRT terminates with high probability before this asymptotic distribution becomes accurate, so Type I error is not controlled.  However, for $\alpha$ small, simulation shows that these p-values are approximately always valid.
    inherits: ["Section 6.1, paired two-stream model"]
    depends_on: ["Equation (7)", "Equation (8)"]
    readings: []
  - label: "Equation (22)"
    kind: "definition"
    source: "own"
    statement: |
      Given a choice of mixing distribution $H$, the two-stream p-values are derived from the mSPRT which rejects the null if
      \begin{equation} \Lambda_n^H(S_n) = \int_{\Theta} \left( \frac{\tilde{f}_\theta(S_n)}{\tilde{f}_{\theta_0}(S_n)}\right)^n dH(\theta)
      \end{equation}
      ever exceeds $\alpha$, where $S_n = \frac{1}{n} \sum_{i=1}^n W_i$.  First we notice that $\Lambda_n^H$ depends on the data only through $(-1,1)^T S_n \sim N(\theta, 2\sigma^2/n)$, so the power and the run-time of this test do not depend on $\mu$.
    inherits: ["Section 6.1, paired two-stream model"]
    depends_on: ["Equation (7)"]
    readings:
      - choice: "The text says the test rejects when the statistic exceeds alpha."
        reading: "The threshold is 1/alpha."
        evidence: "Equation (8) thresholds the mixture likelihood ratio at 1/alpha."
  - label: "Appendix B, two-stream relative efficiency"
    kind: "definition"
    source: "own"
    statement: |
      Let $\nu^H(\theta; M, \alpha)$, $\rho^H(\theta; M, \alpha)$ be the power and average relative run-length of the truncated test.  We say that the {\em relative efficiency} of this test at $(M, \alpha)$ is
      \[ \phi^H(M, \alpha) = \inf_{(T^*, \delta^*)} \inf_{\theta \neq \theta_0, \mu} \frac{\rho^*(\theta, \mu)}{\rho^H(\theta; M, \alpha)} \]
      where the infimum is taken over all tests with $T^* \leq M$ a.s., $\sup_\mu \nu(\theta_0, \mu) \leq \alpha$, and for all $\theta \neq \theta_0$, $\inf_\mu \nu^*(\theta,\mu) \geq \nu^H(\theta; M, \alpha)$.
    inherits: ["Section 6.1, paired two-stream model", "Section 5.1, user model"]
    depends_on: ["Definition 3", "Equation (22)"]
    readings: []
  - label: "Proposition 5"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      \label{prop:efficiency2}
      	For any $H$, if $\alpha \to 0, M \to \infty$ such that $M = O(\log(\alpha^{-1}))$, we have $\phi^H(M, \alpha) \to 1$.
      \end{proposition}
    inherits: ["Section 6.1, paired two-stream model", "Section 5.1, user model"]
    depends_on: ["Appendix B, two-stream relative efficiency", "Theorem 2", "Equation (22)"]
    readings: []
  - label: "Proposition 6"
    kind: "result"
    source: "own"
    statement: |
      Now we consider any prior for the pair $(\theta,\mu)$ under $H_1$, such that $\theta \sim N(0,\tau^2)$ marginally.  For normal mixtures $H = N(0,\gamma^2)$, let $\rho_\gamma(M,\alpha)$ be the average power and relative run-time over this prior.
      \begin{proposition}
      \label{prop:optimal_mixture2}
      	To leading order as $\alpha \to 0, M \to \infty, M = O(\log(\alpha^{-1}))$, $\rho_\gamma$ is minimized by
      	$$ \gamma^{2*} = \tau^2 \frac{ \Phi(-b) }{ \frac{1}{b} \phi(b) - \Phi(-b)} $$
      	where $b = \left( \frac{2 \sigma^2 \log \alpha^{-1} }{M \tau^2} \right)^{1/2}$.
      \end{proposition}
    inherits: ["Section 6.1, paired two-stream model", "Section 5.1, user model"]
    depends_on: ["Theorem 3", "Equation (12)", "Equation (22)"]
    readings: []
  - label: "Section 7, parallel experiments"
    kind: "assumption"
    source: "own"
    statement: |
      We suppose that $m$ experiments are initiated at once, and at each successive step one observation is made simultaneously on every experiment.
    inherits: ["Section 3, data model"]
    depends_on: []
    readings: []
  - label: "Section 7.1, FDR"
    kind: "definition"
    source: "own"
    statement: |
      We focus on the two error functions most extensively studied. The first is the {\em family-wise error rate} (FWER):
      \begin{equation*}
      \FWER  = \max_{\v{\theta}} \P_{\v{\theta}} (\delta_i = 1 \text{ for at least one } i \text{ s.t. } \theta^i = \theta_0^i ).
      \end{equation*}
      This is the worst-case probability of incurring any false positive.
      The second is the {\em false discovery rate} (FDR):
      \begin{equation*}
      \FDR = \max_{\v{\theta}} \E_{\v{\theta}} \left \{ \frac{ \# \{ 1 \leq i \leq m : \theta^i = \theta_0^i, \delta_i = 1 \} }{ \# \{ 1 \leq i \leq m : \delta_i = 1 \} \wedge 1 } \right \}.
      \end{equation*}
      This is the worst-case average proportion of false positives among those experiments where the null hypothesis is rejected.
    inherits: ["Section 7, parallel experiments"]
    depends_on: []
    readings:
      - choice: "The denominator is printed with a minimum with 1."
        reading: "The maximum of the number of rejections and 1."
        evidence: "The false discovery rate has this denominator; the printed one is 0 with no rejections and caps it at 1 otherwise."
  - label: "Section 7.2, BH procedures"
    kind: "definition"
    source: "own"
    statement: |
      The standard procedure to control the FWER is the Bonferroni correction \citep{dunn1961multiple}: this takes fixed-horizon p-values as input and rejects hypotheses $(1),\ldots(j)$ where $j$ is maximal such that $p^{(j)} \leq \alpha/m$,  and $p^{(1)},\ldots,p^{(m)}$ are the p-values arranged in increasing order.  For FDR, the standard procedure is Benjamini-Hochberg \citep{benjamini1995controlling}, abbreviated as BH. Given fixed-horizon p-values, two versions of BH are used depending on whether the data are known to be independent across experiments.  If independence holds (BH-I), the procedure rejects hypotheses $(1),\ldots,(j)$ where $j$ is maximal such that $p^{(j)} \leq \alpha j / m$; in general (BH-G), the procedure chooses the maximal $j$ such that:
      \begin{equation*}
      p^{(j)} \leq \frac{\alpha j}{m \sum_{r = 1}^m 1/r}.
      \end{equation*}
    inherits: ["Section 7, parallel experiments"]
    depends_on: ["Equation (1)", "Section 7.1, FDR"]
    readings: []
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      We restrict to selection rules that are the union of the discoveries and some fixed set $J$ of experiments, with $j = |J| \ll m$
      \begin{theorem}
      \label{thm:fixed_horizon_FCR}
      Given fixed-horizon p-values $\v{p}$, let $S^{BH}$ be the rejection set under BH-I, $R^{BH} = |S^{BH}|$, and $(CI^i(1-s))_{i =1}^m$ be the corresponding fixed-horizon CIs at each level $s \in (0,1)$.  Define the corrected confidence intervals:
      \begin{equation}
      \tilde{CI}^i =
      \begin{cases}
      CI^i(1-R^{BH}\alpha / m) & i \in S^{BH};\\
      CI^i(1-(R^{BH}+1)\alpha / m) & i \notin S^{BH}.
      \end{cases}
      \end{equation}
      Then for any $J$, if the selection rule is the experiments $J \cup S_{BH}$, the FCR is at most $\alpha(1 + j/m)$.
      \end{theorem}
    inherits: ["Section 7, parallel experiments"]
    depends_on: ["Section 7.2, BH procedures", "Equation (2)"]
    readings:
      - choice: "The statement does not say the experiments are independent."
        reading: "Non-coverage of experiment i is independent of the other p-values."
        evidence: "Section 7.2 introduces BH-I for independent data and the proof uses independence of the data streams."
  - label: "Definition 4"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}
      Given independent always valid p-values $\v{p}_n$, let $S^{BH}_n$ be the rejections when BH-I is applied to these at level $\alpha$ and let $R^{BH}_n = |S^{BH}_n|$. Define:
      \begin{equation} \nonumber
      \begin{split}
      &T_r = \inf \{ t \ : \ R_t^{BH} = r \}; \\
      &T_r^{+} = \inf \{ t \ : \ R_t^{BH} > r \}; \\
      &T_r^i = \inf \{ t \ : \ p_t^i \leq \frac{\alpha r }{m} \}. \\
      \end{split}
      \end{equation}
      Now, if $p_{(1),n}^{-i}, p_{(2),n}^{-i},\ldots$ are the p-values for the experiments other than $i$ placed in ascending order, consider a modified BH procedure that rejects hypotheses $(1),\ldots,(k)$ where $k$ is maximal such that $p_{(k),n}^{-i} \leq \alpha (k+1)/m$, in parallel to the fixed horizon approach in \cite{benjamini1995controlling}.
      Define the rejection set $(S^{BH}_n)^{-i}_0$ as those obtained under the original BH-I procedure if $p_n^i = 0$.  Let $(R^{BH}_n)^{-i}_0 = |(S^{BH}_n)^{-i}_0|$ and define:
      \begin{equation} \nonumber
      \begin{split}
      &(T_r)^{-i}_0 = \inf \{ t \ : \ (R^{BH}_n)^{-i}_0 = r \} \\
      &(T_r^+)^{-i}_0 = \inf \{ t \ : \ (R^{BH}_n)^{-i}_0 > r \} .
      \end{split}
      \end{equation}
      \end{definition}
    inherits: ["Section 7, parallel experiments"]
    depends_on: ["Section 7.2, BH procedures", "Definition 1"]
    readings:
      - choice: "Whether the rejections with p^i = 0 include experiment i."
        reading: "The count used in condition (14) is over the experiments other than i."
        evidence: "The modified procedure, the proof of Theorem 5 and the example after it use the others-only count."
  - label: "Theorem 5"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
      \label{thm:sequential_fdr}
      Given a stopping time $T$, let $m_0$ be the number of truly null hypotheses and let $I$ be the set of null hypotheses $i$ such that:
      \begin{equation}
      \label{eq:seq_fdr_requirement}
      \sum_{r=1}^m \P \left( (T_{r-1})^{-i}_0 \ \leq \ T < (T_{r-1}^+)^{-i}_0 \ \Big| \  T_r^i \leq T \ , \ T < \infty \right)
      > 1
      \end{equation}
      Then the rejection set $S^{BH}_T$ has FDR at most
      $$\alpha \left(\frac{m_0}{m} +  \frac{|I| \sum_{k=2}^m \frac{1}{k}}{m} \right).$$
      In particular, if we permit only stopping times where $I$ is empty, BH-I controls FDR and so commutes with always validity over all independent processes.
      \end{theorem}
    inherits: ["Section 7, parallel experiments"]
    depends_on: ["Definition 4", "Proposition 8"]
    readings:
      - choice: "The events are written with first hitting times of the BH count, which need not be monotone."
        reading: "The count at time T itself; the same event when the p-values are nonincreasing in n."
        evidence: "The proof needs the sets between T_r and T_r^+ to be disjoint and to cover every value of T. Read literally the theorem is false for p-values that are not monotone (note, finding 13)."
      - choice: "I is defined by a strict inequality over null hypotheses."
        reading: "Every true null outside I has the conditional sum at most 1."
        evidence: "It is the complement of the printed condition (14)."
  - label: "Definition 5"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}
      If $p_n^{i, \theta_0}$ is the p-value for testing $H_0: \theta^i = \theta_0$, let
      \begin{align*}
      &T_r^{i,\theta_0} = \inf \{ t \ : \ p_t^{i, \theta_0} \leq \frac{\alpha r }{m} \}\\
      &(T_r)^{-i, J}_0 = \inf \{ t \ : \ |(S^{BH}_n)^{-i}_0 \cup J \backslash i| = r \} \\
      &(T_r^+)^{-i, J}_0 = \inf \{ t \ : \ |(S^{BH}_n)^{-i}_0 \cup J \backslash i| > r \} .
      \end{align*}
      The last two stopping times denote the first times at least $r$ and more than $r$ experiments other than $i$, respectively, are selected.
      If $p_{(1),n}^{-i}, p_{(2),n}^{-i},\ldots$ are the p-values for the experiments other than $i$ placed in ascending order, consider another modified BH procedure that rejects hypotheses $(1),\ldots,(k)$ where $k$ is maximal such that
      $$ p_{(k),n}^{-i} \leq \alpha \frac{k}{m}, $$
      These are the rejections obtained under the original BH-I procedure if $p_n^i = 1$.  We define stopping times associated with this procedure $(T_r)^{-i,J}_1$ and $(T_r^+)^{-i,J}_1$ analogous to the two stopping times above.
      \end{definition}
    inherits: ["Section 7, parallel experiments"]
    depends_on: ["Definition 4", "Proposition 1"]
    readings:
      - choice: "The formula has equality with r while the sentence after it says at least r."
        reading: "The formula, with the count over experiments other than i."
        evidence: "Conditions (16) and (17) intersect the events with those of the next count, as for exact counts."
  - label: "Theorem 6"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
      \label{thm:sequential_FCR}
      Given independent always valid p-values $\v{p}_n$ and corresponding CIs $(CI_n^i(1-s))_{i =1}^m$ at each level $s \in (0,1)$, define new confidence intervals:
      \begin{equation}
      \tilde{CI}_n^i =
      \begin{cases}
      CI_n^i(1-R_n^{BH}\alpha / m) & i \in S^{BH}_n;\\
      CI_n^i(1-(R_n^{BH}+1)\alpha / m) & i \notin S^{BH}_n.
      \end{cases}
      \end{equation}
      Let $J$ be a set of experiments and let $T$ be a stopping time such that the following conditions hold for every $i$, where $\theta^i$ is the true parameter value for that hypothesis:
      \begin{align}
      \sum_{r = 1}^m \P((T_r)^{-i, J}_0 \leq T < (T_r^+)^{-i, J}_0 | T_r^{i,\theta^i} \leq T < \infty) \leq 1;\\
      \sum_{r = 1}^m \P((T_r)^{-i, J}_1 \leq T < (T_r^+)^{-i, J}_1 | T_r^{i,\theta^i} \leq T < \infty) \leq 1.
      \end{align}
      Then under the selection rule $J \cup S^{BH}_T$, the intervals $(\tilde{CI}_T^i)$ have FCR at most $\alpha(1 + j/m)$.
      \end{theorem}
    inherits: ["Section 7, parallel experiments"]
    depends_on: ["Definition 5", "Theorem 4", "Proposition 1"]
    readings:
      - choice: "Conditions (16) and (17) are printed with r, the proof uses r - 1."
        reading: "The count of the other selected experiments is r - 1."
        evidence: "The proof of Theorem 6 and condition (14) of Theorem 5 use r - 1. With r as printed the theorem is false (note, finding 8)."
  - label: "Proposition 7"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      \label{prop:Bonferroni}
      Let $(p_n^i)_{i = 1}^m$ be always valid p-values, and let $T$ be an arbitrary stopping time.
      Then the set of decisions obtained by applying Bonferroni to $\v{p}_T$ controls FWER at level $\alpha$.
      \end{proposition}
    inherits: ["Section 7, parallel experiments"]
    depends_on: ["Definition 1", "Section 7.2, BH procedures"]
    readings: []
  - label: "Lemma 4"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
      \label{lemma:bhq_log_bound}
      \[ \sup_{f \in \cF} \sum_{k=1}^m \frac{1}{k} \int_{(k-1) \alpha / m}^{k\alpha / m} f(x) dx = \frac{\alpha}{m} \sum_{k=1}^m \frac{1}{k} \]
      where $ \cF = \{ f:[0,1] \rightarrow \reals_{+} \ : \ F(x) = \int_0^x f(x) dx \leq x \ , \ F(1) = 1 \} $, $m \geq 1$, and $0 \leq \alpha \leq 1$.
      \end{lemma}
    inherits: []
    depends_on: []
    readings: []
  - label: "Proposition 8"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
      \label{prop:bh_general}
      Let $(p_n^i)_{i = 1}^m$ be always valid p-values, and let $T$ be an arbitrary stopping time.
      The set of decisions obtained by applying the BH-G procedure to $\v{p}_T$ controls FDR at level $\alpha$.
      \end{proposition}
    inherits: ["Section 7, parallel experiments"]
    depends_on: ["Definition 1", "Section 7.2, BH procedures", "Lemma 4"]
    readings:
      - choice: "The stopping time is arbitrary and may be infinite."
        reading: "The false discovery proportion is averaged over the event that T is finite."
        evidence: "The p-values are defined at finite times only; the proof writes T at most infinity."
  - label: "Example 1"
    kind: "result"
    source: "own"
    statement: |
      BH-I does not commute with always validity:
      \begin{example}
      Let $m=4$, with $p_{i,n}$, $i \leq 3$, be a.s. constant across $n$ with $p_{1,1} \sim U(0,1)$, and let $p_{4,1} = 1, p_{2,n} = 0$ for $n \geq 2$. These are feasible always valid p-value processes when the 1st  3 hypotheses are null and the 4th is non-null.  Consider the following stopping time: $T = 1$ if any null hypothesis is less than $\alpha/4$, any two nulls are less than $\alpha /2$, or all three nulls are less than $3 \alpha / 4$, and otherwise $T=2$. Straightforward calculation shows the standard BH procedure applied to $\v{p}_T$ gives an FDR of $\alpha + \frac{\alpha}{16} ( 2 - 9 \alpha + 45 \alpha^2 ) > \alpha$ for all $0 < \alpha < 1$.
      \end{example}
    inherits: ["Section 7, parallel experiments"]
    depends_on: ["Section 7.2, BH procedures", "Definition 1"]
    readings:
      - choice: "The text sets p_{2,n} = 0 for n at least 2 although experiment 2 is constant across n."
        reading: "p_{4,n} = 0 for n at least 2, with p_{i,1} independent uniform for i at most 3."
        evidence: "Experiments 1 to 3 are constant across n and experiment 4 is the non-null one."
  - label: "Appendix C.2, q-values"
    kind: "definition"
    source: "own"
    statement: |
      For Bonferroni, the q-values are given by
      $$ q^i = (p^i m) \wedge 1. $$
      For BH with independence or general dependence respectively,
      $$ q^{(j)} = \min_{k \geq j} \left ( \frac{p^{(k)} m} {k} \right ) \wedge 1 \,\, \text{or} \,\, \min_{k \geq j} \left ( \frac{p^{(k)} m \sum_{r = 1}^m 1/r}{k} \right ) \wedge 1. $$
    inherits: ["Section 7, parallel experiments"]
    depends_on: ["Section 7.2, BH procedures"]
    readings: []
symbols:
  - name: "\\djw, \\lp, \\rj"
    meaning: "Author colour wrappers that print their argument in black (commands-or.tex); they carry no meaning."
  - name: "\\1, \\P, \\E, \\v, \\CI"
    meaning: "Indicator, probability, expectation, bold, and the sans-serif CI (commands-or.tex)."
  - name: "S_n, s_n"
    meaning: "The sample average, sum of X_i over i up to n divided by n, not the sum; in Appendix B the average of the pairs W_i."
  - name: "rho(theta)"
    meaning: "Expected run-length divided by M."
  - name: "nu(theta)"
    meaning: "Power, the probability of rejection; Lemma 3 uses the same letter for average type II error (note, finding 4)."
  - name: "delta"
    meaning: "The rejection indicator of a decision rule; in the proof of Proposition 4 also (2 log(1/alpha)/M)^(1/2)."
  - name: "T_r, T_r^i, T_r^{i,theta}"
    meaning: "First times of the BH count, of p^i crossing alpha r/m, and of the p-value for theta crossing it (Definitions 4 and 5)."
  - name: "j"
    meaning: "In Section 7.2 both a rank and |J|."
```

## Setting as formalized

- Always valid p-values are adapted `[0,1]`-valued processes on a filtered probability space, and
  Definition 1's bound is required on `{T < ∞}` at every stopping time (`IsAlwaysValidPValue`).
  It is equivalent to `P(∃ n, p_n ≤ s) ≤ s` (`isAlwaysValidPValue_iff`). A sequential test is a
  family `(T(α), δ(α))`, `α ∈ (0,1)`, of stopping times and decisions measurable with respect to
  the past at `T(α)`, with `δ(α) = 0` a.s. where `T(α) = ∞`, nested at every sample point, and with
  size at most `α` (`IsSequentialTest`). `seqPValue_anytime_ae` takes the nesting off one null set.
- Ville's inequality is derived from Mathlib's optional stopping theorem (now
  `Probability/Martingale/Ville.lean`, which uses PaperLib's
  `Supermartingale.mul_measure_exists_ge_le`). Mixtures of nonnegative mean-one martingales are martingales by Fubini, for any probability measure `H`
  on the parameters (`mixture_martingale`).
- Exponential families have densities `f₀(x) exp(θx − ψ(θ))` with respect to a reference measure,
  on any parameter set where they normalize; the data are iid under `θ₀` (`IsIIDExpFam`). Normal
  data are `IsIIDNormal`, and two streams are `IsTwoStreamNormal`.
- Multiple testing works with the vector of p-values at a stopping time. The step-up procedure
  takes thresholds `c_k` (`stepUpR`, `stepUpRej`), with `c_k = αk/m` for BH-I and
  `c_k = αk/(m H_m)` for BH-G, and the FDR is `E[FDP; T < ∞]`. Definitions 4 and 5 are stated with
  the paper's first hitting times (`HittingTimes.lean`). Theorem 5's condition (14) and Theorem
  6's conditions (16)–(17) are hypotheses. The main theorems read their events at `T`, which is the
  repair, and `bhi_fdr_hitting` and `fcr_hitting` give the hitting-time form for p-values
  nonincreasing in `n`. In Theorem 4 non-coverage is a set of pairs
  `(i, r)`, "the level-`(1 − αr/m)` interval of `i` misses", nested in `r`, with probability at
  most `αr/m`, and independent of the other experiments' p-values.
- Section 5 and Appendices A and B are formalized only in Proposition 3 (`Conservative.lean`) and
  in exact steps of the other results: the information number, `ρ ≥ 1 − ν` for truncated tests, the
  minimization behind eq. (12), the conjugate first-order conditions of Theorem 3, and
  Proposition 2 from eq. (10) taken as hypotheses (`Efficiency.lean`).

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §3 | sequential test | definition | `IsSequentialTest` |
| Definition 1 | always valid p-value | correct (remark: `p_∞`) | `IsAlwaysValidPValue`, `isAlwaysValidPValue_iff`, `IsAnytimeValid.at_randomTime`, `IsAnytimeValid.iInf_le` |
| Theorem 1(1) | `inf {α : T(α) ≤ n, δ(α) = 1}` is always valid | correct (remark: nesting) | `seqPValue_isAlwaysValid`, `seqPValue_anytime`, `seqPValue_anytime_ae`; `Counterexamples.not_isAnytimeValid_of_ae_nesting` |
| Theorem 1(2) | `(T̃, δ̃)` is a sequential test; round trip | corrected (finding 9) | `pTest_isSequentialTest`, `Counterexamples.seqPValue_roundtrip_ne`, `pTest_seqPValue_eq`, `pTest_seqPValue_le`, `le_pTest_seqPValue`, `pTest_mPValue` |
| Remark after Theorem 1 | monotone, minimal, one-to-one | corrected: not onto (finding 9) | `seqPValue_anti`, `seqPValue_pTest_le`, `seqPValue_pTest`, `Counterexamples.rt_not_represented`, `pTest_seqPValue_correspondence` |
| Definition 2, Proposition 1 | always valid CIs by inversion | correct | `IsAlwaysValidCI`, `confSeq_isAlwaysValidCI`, `confSeq_coverage_stopping`, `confSeq_coverage_uniform`, `supermartingale_confSeq` |
| §5.2 | "standard martingale techniques" | correct (Ville) | `ville`, `ville_finite`, `ville_prob` |
| Eq. (7) | mixture likelihood ratio, a martingale | correct (nit) | `expFam_lr_prod`, `expFam_lr_prod_support`, `expFam_ratio_pow`, `expLR_martingale`, `expFam_mixture_martingale`, `mixture_martingale`, `prodProc_martingale` |
| Eqs. (8)–(9) | mSPRT has size `α`; its p-value | correct | `thresholdT`, `thresholdδ`, `threshold_isSequentialTest`, `expFam_msprt_typeI`, `mixture_typeI`, `seqPValue_threshold`, `expFam_pValue_isAlwaysValid`, `mPValue_isAlwaysValid` |
| §5.2 | power one | partial: normal mixture | `normalMixLR_power_one`, `normalMixLR_power_one_measure`, `exists_nat_normalMixLR_ge` |
| Eq. (10) | `T^H(α)/log(1/α) → I⁻¹` (cited) | not formalized; `I` only | `expFamInfo`, `expFamInfo_normal_mean`, `normal_kl` |
| §5.4 | normal mixture in closed form | correct (not printed in v3) | `normal_mixture_closed_form`, `normalMixLR_martingale`, `normalMixLR_typeI`, `normalPValue_isAlwaysValid`, `one_div_le_normalMixLR_iff`, `normal_confSeq_closedForm`, `normal_confSeq_alwaysValid` |
| §6.1 | two-stream normal p-values | correct | `twoSample_lr`, `IsTwoStreamNormal.diff`, `twoStream_typeI`, `twoStream_confSeq` |
| Eq. (22) | two-stream statistic | correct (nit) | `twoSample_lr_prod` |
| Proposition 2 | aggressive users | conditional on eq. (10) | `tendsto_runLength_power` |
| Proposition 3 | conservative users | correct | `tendsto_power_zero_of_rules`, `tendsto_power_zero`, `IsIIDExpFam.measure_eq_withDensity`, `withDensity_le_mul_add` |
| §6.1, binary data | plug-in mSPRT approximately valid for small `α` | false (finding 14) | not formalized; Python |
| Definition 3, Theorem 2 | relative efficiency `→ 1` | false (finding 1) | not formalized; Python enumeration (Bernoulli) and bounds (normal) |
| Eq. (11), Theorem 3 | optimal mixing distribution | gap, sign (findings 5, 6) | not formalized; algebra only: `conjugate_firstOrder`, `conjugate_printed_sign` |
| Eq. (12) | `γ*²` for normal data | correct | `neg_inv_info_mul_log_pdf`, `mixObjective_min`, `mixture_ratio_eq` |
| Proposition 4 | `E ρ*/E ρ_f → 0` | false (finding 3) | `relRunLength_ge_typeII`, `withDensity_le_mul_add`; Python bounds |
| Proposition 5 | two-stream efficiency | false (finding 2) | not formalized; Python bounds |
| Proposition 6 | two-stream `γ*²` | `b` needs `4σ²` (finding 11) | `twoStream_info` |
| Lemma 1 | exponential convergence | quantifiers (finding 12) | not formalized; Python |
| Lemma 2 | `Mρ` to `o(1)` | error of order one (finding 5, asymptotic derivation) | not formalized; Python |
| Lemma 3 | average power asymptotics | false (finding 4) | not formalized; Python |
| Eq. (20) | Lai & Siegmund (1979, eq. 67) | cited | not formalized |
| §7.1 | FDR | correct (nit) | `fdp`, `stepUpFDR` |
| §7.2 | BH-I, BH-G | definitions | `stepUpR`, `stepUpRej`, `stepUp_card` |
| Theorem 4 | fixed-horizon FCR `≤ α(1 + j/m)` | conditional: proved with independence of the p-values, which the printed statement leaves out; false proof step (finding 7) | `fcr_fixed_horizon`, `fcp_le`, `stepUpRej_update_zero`, `stepUpRej_update_one`, `fcp` |
| Definition 4 | leave-one-out stopping times | corrected to the others-only count (nit) | `looWindow`, `firstEq`, `firstGt`, `hitBy`, `looWindow_eq_hitCountZero` |
| Theorem 5 | BH-I FDR at stopping times | corrected: false with hitting times when the p-values are not monotone, proved with the events read at `T` (finding 13) | `bhi_fdr_sequential'`, `Counterexamples.thm5_hitting_fails`, `bhi_fdr_hitting`, `bhi_fdr_sequential`, `bhi_fdr_of_cond`, `bhi_fdr_fixed_count`, `stepUpR_update_zero_iff` |
| Definition 5 | counts with `p^i ∈ {0, 1}` | definition | `othersWindow`, `othersCount`, `othersWindow_eq_selCountEvent` |
| Theorem 6 | sequential FCR | corrected: false with the printed `r`, proved with `r − 1` (findings 7, 8) | `fcr_sequential`, `Counterexamples.thm6_printed_fails`, `fcr_hitting`, `fcr_le_of_cond` |
| Proposition 7 | Bonferroni at any stopping time | correct | `bonferroni_fwer_le`, `bonferroni_fwer` |
| Proposition 8 | BH-G at any stopping time | correct (nits in proof) | `bhg_fdr`, `stepUp_fdr`, `stepUp_bucket_bound`, `hitBucket_sum_le` |
| Lemma 4 | the `H_m` bound | correct (remark) | `sum_sub_div_le_harmonic`, `sum_sub_div_eq_abel`, `sum_linear_sub_div_eq_harmonic` |
| Example 1 | BH-I does not commute | printed FDR false (finding 10) | `printed_example_ne_fdr`, `printed_example_fdr_gt_one`, `lt_example_fdr_iff`, `example_fdr_cell_sum` |

Non-vacuity: `Counterexamples.rt_isSequentialTest` (the Theorem 1(2) coin test is a sequential
test that never gives up), `Counterexamples.ae_nested`, `exists_isIIDNormal`,
`exists_isTwoStreamNormal`, `exists_isIIDExpFam`, and `expFam_normal_norm` (the normal family is
normalized at every `θ`). `WitnessApplied.lean` applies the theorems to concrete instances,
including Proposition 3 to likelihood-ratio tests (`tendsto_power_zero_model`), and Theorems 5 and 6
and Definitions 4 and 5 to monotone p-values.

## Findings

### 1. Theorem 2 is false with Definition 3's infimum over `θ` (major)

Definition 3 (`journal_optimality_revised.tex` l.87–91) sets
`φ(M, α) = inf_{(T, δ)} inf_{θ ≠ θ₀} ρ(θ)/ρ(θ; α, M)` over feasible rules (`T ≤ M`, size `α`) with
at least the mSPRT's power at every `θ`. Theorem 2 (l.95–98) says `φ(M, α) → 1` for any mixing
distribution as `α → 0`, `M → ∞`, `M = O(log(1/α))`. So no such rule could be much faster at any
single `θ`. The introduction to Section 5 (l.10) states this reading ("lower on some non-null
effects"); Section 5.4 (l.171) states a weaker one ("no other test can offer a uniform
improvement at every `θ`").

Counterexample (hand proof, exact enumeration in the mirror). Take Bernoulli data with null `1/2`
and the uniform mixing distribution on the success probability, so
`Λ_n = 2^n s!(n − s)!/(n + 1)!` after `s` successes in `n` trials. Take threshold `1/α = 2^k` and
horizon `M = 4k`, that is `M = (4/log 2) log(1/α)`. The family meets Theorem 2's hypotheses. The
competitor runs the truncated mSPRT but also stops, without rejecting, once no continuation can
reach the threshold by `M` (curtailment). It makes the same decision on every path, so it is
feasible, has the same size, and has the same power at every `θ`. Rejection at `M` needs about
`p*M` successes (or failures), where `H(p*) = (3/4) log 2` for the binary entropy `H` in nats, so
`p* ≈ 0.7855`. Under success probability `p ∈ [1/2, p*)` a typical path loses the chance to reject
near `n = (1 − p*)M/(1 − p)`, while the truncated mSPRT runs to `M` with probability tending to
one. So the run-length ratio at `p` tends to `(1 − p*)/(1 − p)`, and `φ(M, α)` is at most about
`2(1 − p*) ≈ 0.43` in the limit. The mirror computes the ratio exactly: below `11/20` at
`p = 1/2, 11/20, 3/5` for `M = 16, 32, 64`, with identical power; in floats it is between 0.4
and 0.5 at `p = 0.55` for `M = 128, 256, 512`, and 0.446, 0.442, and 0.438 at the null for
`M = 256, 1024, 2048`.

The proof (`journal_supp_optimality.tex` l.5) says it suffices to find one `θ₁` at which no
feasible rule with at least the mSPRT's power is faster to first order. That shows the supremum
over `θ` of the ratio is at least `1 − o(1)`, the "no uniform improvement" reading, and the
counterexample is consistent with it.

For normal data curtailment never triggers, since rejection by `M` stays possible on every path, but
another competitor works. Take `N(θ, 1)` data, null `0`, `H = N(0, τ²)`, `L = log(1/α)`, `M = cL`,
and `0 < η < 1/(2τ²)`. The mSPRT rejects at `n` when `|x̄_n| ≥ r_n`, with
`r_n² = 2(1 + nτ²)(L + log(1 + nτ²)/2)/(n²τ²)`. The competitor rejects at the first `n ≤ M` with
`|x̄_n| ≥ r_n` or `|x̄_n| ≥ √(2(1 + η)L/n)`, and otherwise stops at `M` without rejecting.

- Power: it rejects on every path on which the truncated mSPRT does, so its power is at least as
  high at every `θ`.
- Size: the truncated mSPRT has size at most `α P_mix(T^H ≤ M)`, where `P_mix` draws `θ` from `H`.
  By eq. (10) that probability tends to `P(θ² > 2/c) < 1`, which leaves slack of order `α`. The
  extra boundary adds at most `M α^{1+η} = o(α)`. So the size is at most `α` for small `α`.
- Speed: at `θ² = 2L(1 + 1/(2τ²))` the competitor stops at `n = 1` with probability tending to one,
  since `θ² > 2(1 + η)L`, and the mSPRT continues past `n = 1` with probability tending to one, since
  `θ² < r_1² ∼ 2L(1 + 1/τ²)`. So the run-length ratio at that `θ` is at most `1/2 + o(1)`.

So `limsup φ(M, α) ≤ 1/2` for normal data. **The effect size in this witness grows as `α → 0`, with
`θ²` of order `log(1/α)`.** Definition 3 allows that, because its infimum over `θ` sits inside the
limit. Nothing is claimed for normal data at a fixed effect size, where the ratio may well tend to
one.

Basis: the Bernoulli counterexample is a hand proof with exact enumeration at finite `M`. The
normal one is a hand derivation that uses the cited eq. (10) for the size, with the bounds evaluated
in floats in the mirror (`τ = c = 1`, `η = 0.2`, `L = 500, 1000, 4000`). Neither is in Lean.

### 2. Proposition 5 is false in the same way (moderate)

Appendix B (`journal_supp_abtests.tex` l.7–17) defines two-stream efficiency with the infimum over
`θ ≠ θ₀` and `μ`, and proves Proposition 5 by "The result follows by Theorem 2". Fixing `μ` is a
sound reduction to one-sample normal data with variance `2σ²`, and it carries finding 1 over. Apply
the normal competitor of finding 1 to `D_i = Y_i − X_i ∼ N(θ, 2σ²)`, rescaled to unit variance. The
rule depends on the data through the differences only, so its size and power do not depend on `μ`,
and `limsup φ^H(M, α) ≤ 1/2`. As in finding 1, the effect size grows with `log(1/α)`, and nothing is
claimed at a fixed one. The "no uniform improvement" reading is what the proof supports.

Basis: hand derivation (finding 1's, with its cited step); not in Lean. An earlier version of this
note called the proposition open.

### 3. Proposition 4 is false when `M = c log(1/α)` (moderate)

Proposition 4 (`journal_optimality_revised.tex` l.206–210) takes `G = N(0, τ²)`,
`H = N(0, γ*²)`, and the fixed-horizon sample size `n*` with the same average power, and claims
`E_G ρ*/E_G ρ_f → 0` when `M = O(log(1/α))`. Write `L = log(1/α)` and take unit variance and
`M = cL`. A truncated test that stops early only to reject runs to `M` whenever it does not
reject, so `ρ(θ) ≥ 1 − ν(θ)` (`relRunLength_ge_typeII`). By a change of measure
(`withDensity_le_mul_add` with `c = α^{−1/2}`), any size-`α` test on `M` observations has power at
most `√α + P_θ(log ℓ_M > L/2)`, which tends to `1{θ² > 1/c}`. So `E_G ρ* ≥ P_G(θ² ≤ 1/c) − o(1)`.
By eq. (10) the mSPRT's power tends to `1{θ² > 2/c}` for almost every `θ`, and that of the two-sided
`z`-test on `2M` observations tends to `1{θ² > 1/c}`. The second has the larger average under `G`,
so for small `α` `n* ≤ 2M` and `E_G ρ_f ≤ 2`. The ratio stays above `P_G(θ² ≤ 1/c)/2 > 0`. The mirror checks the
finite-`α` bounds (ratio above 0.15 for `c = 0.5, 1, 4` and `α` from `10⁻⁶` to `10⁻³⁰⁰`).

The proof (`journal_supp_optimality.tex` l.133–175) uses
`P_G(Ā) ∼ (2√2/τ)(L/M)^{1/2} = o(1)` and `E_G(1_A θ⁻²) L = o(M)`, both of which need
`M/L → ∞`: the aggressive regime of Proposition 2, where `ρ → 0` at every `θ` anyway. It also
needs `ρ_f` bounded below, where it writes `ρ_f = O(1)`, and Term 1's factor `4` (l.150) should be
`2`, as in eq. (12).

The mSPRT still beats the fixed-horizon test by a constant factor here. A fixed-horizon test on `n`
observations has power tending to `1{θ² > 2L/n}`, so matching the average power gives `n*/M → 1` and
`E_G ρ_f → 1`, while `E_G ρ* → P_G(θ² < 2/c) + E_G[1{θ² ≥ 2/c}(2/c)/θ²] < 1`.

Basis: hand derivation, using the cited eq. (10) for the mSPRT's limits, with the finite-`α` bounds
checked in floats. Lean has the two exact steps only.

### 4. Lemma 3 is false in its stated regime (moderate)

Lemma 3 (`journal_supp_optimality.tex` l.77–108) gives, for `G = N(0, τ²)`,
`ν(M, α) ∼ C(α)(2√2/τ)(L/M)^{1/2}` for the mSPRT when `M = O(L)` and
`ν_f(n, α) ∼ C_f(α)(2√2/τ)(L/n)^{1/2}` for the fixed-horizon test when `n = Ω(L)`, with
`C_f(α) = ∫_0^1 Φ(√L (x − 1)) dx` and `C(α)` similar. Four slips, checked by hand and numerically:

- The quantities are average type II errors, not average powers: the proof writes
  `ν_f(θ) = Φ̄(|θ|√n − z)`, the type II error of the `z`-test.
- `Φ` should be `1 − Φ` in `C` and `C_f`; with `Φ` both tend to `0`.
- The proof's `φ(θ/τ) ∼ 1` should be `φ(θ/τ) → φ(0)`, so the constant lacks `φ(0) = (2π)^{−1/2}`
  (in the mirror the exact average is 0.41 times the printed form with `1 − Φ`).
- `S(θ, M, α)` has `L/M` where `M/L` is meant: the tail `P_θ(T > M)` must fall as `M` grows, and
  the normal approximation the paper uses for Theorem 2 (`journal_supp_optimality.tex` l.10, from
  Lai & Siegmund 1977) gives `(1/(2√2))(θ² M/L − 2)` for standard normal data.

Even repaired, the asymptotic is the small-`δ` expansion `2Φ(δ/τ) − 1 ≈ 2δφ(0)/τ` with
`δ = (2L/n)^{1/2}`, valid only when `n/L → ∞`. With `n = L` the average type II error of the
fixed-horizon test tends to `2Φ(√2) − 1 ≈ 0.843` (0.813, 0.831, 0.839, and 0.841 at
`α = 10⁻¹⁰, 10⁻³⁰, 10⁻¹⁰⁰, 10⁻³⁰⁰`), while the printed right side tends to `0` and the
corrected one is `2√2 φ(0) ≈ 1.13`, more than one. For the mSPRT with `M = cL`, eq. (10) gives
`P_θ(T^H(α) > M) → 1{θ² < 2/c}`, so the average type II error tends to `2Φ(√(2/c)/τ) − 1`, again
not the claimed form; and `M = O(L)` excludes `M/L → ∞`. The lemma is used only in Proposition
4's proof, which carries the same regime error.

Basis: hand derivation and numerical integration; not in Lean.

### 5. Lemma 2's error is of order one, not `o(1)`; Theorem 3 needs `o(1)` (moderate)

Lemma 2 (`journal_supp_optimality.tex` l.43–75) claims
`Mρ(M, α) = E_G{1_A E_θ T^H(α)} + M P_G(Ā) + o(1)`. The proof fixes `ε`
and shows only `(1 − ε)M + o(1) ≤ E_θ T(M, α) ≤ M` on `Ā`, and loses `n₂ − M ≤ εM` on
`A \ B^ε`; it then says the result holds "on letting `ε → 0`". That gives an error `o(M)`, enough
for Proposition 4, not `o(1)`. Letting `ε` shrink with `α` does not help: with the normal-data
exponent of finding 12, the `o(1)` terms need `ε² log(1/α) → ∞`, while `εM → 0` needs
`ε = o(1/log(1/α))`. Also `O(α^{−λ/2} log α^{−1/2})` (l.65) should be `O(α^{λ/2} log(1/α))` (nit).

Theorem 3 (`journal_optimality_revised.tex` l.178–189) chooses `γ` to minimize the
`γ`-dependent part of `Mρ`, the term `−I(θ, θ₀)⁻¹ log h_γ(θ)` of eq. (20), which is `O(1)`. So it
needs Lemma 2 to `o(1)`. Read literally, "up to `o(1)` terms" in `E_G ρ_γ` makes the claim empty,
since `γ` changes `E_G ρ_γ` only by `O(1/M)` (the remark after the theorem says as much); the proof
(`journal_supp_optimality.tex` l.128) works with `Mρ`.

The true error is of order one. For any data and prior the difference between the two sides, without
the `o(1)`, is exactly

`Mρ(M, α) − (E_G{1_A E_θ T} + M P_G(Ā)) = −E_G[1_A E_θ(T − M)^+ + 1_{Ā} E_θ(M − T)^+]`,

which is negative. Take `N(θ, 1)` data, null `0`, a normal mixture, and `G` with a continuous
density `g` symmetric about `0`, and let `a² = 2L/M` be fixed, so that `A = {|θ| ≥ a}`. Put
`θ = a + u/√M`. Then `(T − M)/√M` is approximately `(2/a)(−u − Z)` with `Z` standard normal, and
integrating over `u` at both ends `±a` gives the limit `−2g(a)/a`. For `G = N(0, 1)` and `a = 1` that
is −0.484. A lattice computation gives −0.515, −0.507, −0.500, and −0.495 at
`M = 50, 100, 200, 400`; the mirror repeats `M = 100, 200`.

The leading term does not involve `H`, and changing `γ` moves the boundary by `O(1)`, which should
change the error by `o(1)`. So Theorem 3's minimizer may well survive. That is a heuristic, not a
proof.

Basis: the identity is exact; the limit is an asymptotic derivation, not a rigorous proof, supported
by the lattice computation. Not in Lean.

### 6. Theorem 3's conjugate display has the wrong sign (minor, within Theorem 3)

For a conjugate family `h_γ(θ) = q(γ₁, γ₂) exp(γ₁θ − γ₂ψ(θ))` and weight `w = 1_A I⁻¹`, the
objective of eq. (11) is `−E[w] log q − γ₁ E[wθ] + γ₂ E[wψ]`. Its first-order conditions give
`(∂q/∂γ₁)/(∂q/∂γ₂) = −E[wθ]/E[wψ]`, the moment matching `E_h[θ] = E_w[θ]`, `E_h[ψ] = E_w[ψ]`. The
paper (`journal_optimality_revised.tex` l.186) prints the ratio without the minus sign. The two
agree only when `E[wθ] = 0`, as for
the paper's centered normal prior. `conjugate_firstOrder` proves the corrected relation and
`conjugate_printed_sign` shows the printed one then forces `∂q/∂γ₂ · E[wθ] = 0`; the mirror finds
the minimizer for an asymmetric weight and confirms the sign. Also, Theorem 3's proof
(`journal_supp_optimality.tex` l.128) writes `−2E[1_A I⁻¹ log h_γ]`, but eq. (20) gives
coefficient `−1`, since
`(1/2) log(H′(θ)²) = log h(θ)` (nit; the minimizer is the same). Eq. (12) itself is correct:
`P_G(A) = 2Φ(−b)` and `E_G[1_A θ⁻²] = (2/τ²)(φ(b)/b − Φ(−b))`, so the minimizer of
`a log γ² + p/γ²` is `τ²Φ(−b)/(φ(b)/b − Φ(−b))` (`mixture_ratio_eq`; the integrals by integration by
parts and numerically).

Basis: Lean for the algebra of the first-order conditions. That the printed sign is wrong needs a
weight with `E[wθ] ≠ 0`, which is checked numerically.

### 7. Theorems 4 and 6: the maximum over `ρ` is not attained at an endpoint (moderate)

In the proof of Theorem 4 (`journal_supp_multiple.tex` l.145–151), for `i ∈ J`, the paper bounds
`P(|J ∪ S^BH| = r | θ^i ∉ CI^i)` by `max_ρ P(|J ∪ S^BH| = r | p^i = ρ)` and says "it is easily
seen that this maximum must be attained at either `ρ = 0` or `ρ = 1`", then bounds it by the sum of
the two endpoint values. The claim about the maximum is false, even with independent p-values.
Mirror example: `m = 6`, `α = 1/2`, `J` has `i` and two others, `r = 5`, and the other five
p-values are independent with two-point laws. `P(|J ∪ S| = 5 | p^i = ρ)` is `309/1250` for
`ρ ≤ 4α/6` (including `ρ = 0`), `681/2500` for `4α/6 < ρ ≤ 5α/6`, and `513/2500` for larger `ρ`
(including `ρ = 1`).

The final bound still holds, more simply. The BH-I rejection set with `p^i = ρ` is the one with
`p^i = 0` if `i` is rejected and the one with `p^i = 1` if not (`stepUpRej_update_zero`,
`stepUpRej_update_one`), so `1{|J ∪ S| = r} ≤ 1{|J ∪ S₀| = r} + 1{|J ∪ S₁| = r}` pointwise, and
the conditional probabilities follow with no maximum over `ρ`. Theorem 6's proof (l.183–184)
repeats the step "as before". Lean proves both theorems through the pointwise bound (`fcp_le`,
`fcr_le_of_cond`). Theorem 4's proof also uses, without the statement saying so, that the
non-coverage events of experiment `i` are independent of the other experiments' p-values; the
statement says only "BH-I", which Section 7.2 introduces for independent data. The Lean statement
assumes it.

Basis: exact enumeration for the false maximum; Lean for the repaired bounds.

### 8. Theorem 6 is false with the printed `r` (moderate)

Conditions (16)–(17) (`journal_multiple.tex` l.131–132) use
`(T_r)^{−i,J}_v ≤ T < (T_r^+)^{−i,J}_v`, "`r` experiments other than `i` are selected". The proof
(`journal_supp_multiple.tex` l.173–186) uses `(T_{r−1})^{−i,J}_v`, as does condition (14) of
Theorem 5.

With `r` as printed the theorem is false. Take `m = 2` and `J = ∅`. Experiment 1 is null, with
`p^1_n = U₁` for all `n`, which is also the p-value `g^1` of its true parameter. Experiment 2 is
non-null, with `p^2 = (1, 0, 0, …)` and true-parameter p-value `g^2_n = U₂`. The two streams are
independent and every p-value is nonincreasing in `n`. Stop at the first time if `U₁ ≤ α/2`, and at
the second otherwise. Only one other experiment exists, so each printed sum has the single term
`r = 1`. It is a probability, so (16) holds, and (17) is empty for `J = ∅`. The FCR is
`5α/4 − α²/4 > α` for every `α ∈ (0, 1)`. With `r − 1` the sum for experiment 1 is `3/2`, so the
corrected condition excludes this stopping time.

`Counterexamples.thm6_printed_fails` proves a finite version, with `U₁` and `U₂` uniform on
`{1/4, 1/2, 3/4, 1}` and `α = 1/2`, where the FCR is `9/16`. `fcr_sequential` proves the theorem with
`r − 1` and the events of (16)–(17) read at `T`, and `fcr_hitting` proves it with `r − 1` and the
printed hitting times when the p-values are nonincreasing in `n`. Both changes are needed for
p-values in general: finding 13 is about the second.

Basis: Lean at `α = 1/2`; exact computation in the mirror at `α = 1/20, 1/10, 1/2, 9/10`; the
formula for every `α` by hand.

### 9. Theorem 1(2): the round trip fails at jumps (minor)

The last sentence of Theorem 1(2) (`journal_always_valid.tex` l.28) says that if `p` comes from
part (1) and `T = ∞` whenever `δ = 0`, then `(T̃(α), δ̃(α)) = (T(α), δ(α))`. Counterexample
(`Counterexamples.seqPValue_roundtrip_ne`): a fair coin, with `T(α) = 1` and `δ(α) = 1` on heads if
`α > 1/2`, and `T(α) = ∞`, `δ(α) = 0` otherwise. This is a sequential test that never gives up
(`rt_isSequentialTest`). Its p-value is `1/2` on heads at `n = 1`, so `T̃(1/2) = 1` on heads while
`T(1/2) = ∞`. Repair: `δ(α) = 1` gives `T̃(α) ≤ T(α)`, and `T(α′) ≤ T̃(α)` for `α < α′ < 1`
(`pTest_seqPValue_le`, `le_pTest_seqPValue`), so `T̃ = T` wherever `α ↦ T(α)` is right-continuous.
For the mSPRT the round trip is exact because its threshold is not strict (`pTest_mPValue`).
`pTest_seqPValue_eq` states the repair as an equality.

The remark after the theorem (l.42) then claims a one-to-one correspondence between monotone always
valid p-values and the tests that never give up. The map from p-values to tests is one-to-one
(`seqPValue_pTest`), but it is not onto: no process nonincreasing in `n` gives the coin test
(`Counterexamples.rt_not_represented`). With right-continuity of `T(·)` added it is a one-to-one
correspondence (`pTest_seqPValue_correspondence`).

Basis: Lean.

### 10. Example 1's FDR formula is wrong (minor)

Example 1 (`journal_supp_multiple.tex` l.88–90) claims that BH at its stopping time has FDR
`α + (α/16)(2 − 9α + 45α²) > α` for all `α ∈ (0,1)`. The printed value exceeds one at `α = 9/10`
(`printed_example_fdr_gt_one`), so it is not the FDR of BH-I for any p-values and any stopping rule
(`printed_example_ne_fdr`). Exact enumeration (mirror, and by hand) gives `P(T = 1) = 3α/4` and
`FDR = 9α/8 − 3α²/16` (`example_fdr_cell_sum` adds the cells), which exceeds `α` only when
`α < 2/3` (`lt_example_fdr_iff`). The example still shows that BH-I does not commute with
always validity. Also "`p_{2,n} = 0` for `n ≥ 2`" should be `p_{4,n}` (the non-null), and
"`p_{1,1} ∼ U(0,1)`" should be `p_{i,1}`, independent for `i ≤ 3` (nits).

Basis: Lean for the falsity of the printed value at `α = 9/10`, and for the arithmetic of the
corrected one. That `9α/8 − 3α²/16` is the example's FDR rests on exact enumeration and a hand
calculation; Lean does not define the example's experiment.

### 11. Proposition 6: `b` needs `4σ²` (minor)

Proposition 6 (`journal_supp_abtests.tex` l.20–25) prints `b = (2σ² log(1/α)/(Mτ²))^{1/2}`. The
pair differences have variance `2σ²`, so `I(θ, 0) = θ²/(4σ²)` (`twoStream_info`; the mirror checks
the KL divergence numerically) and `b = (4σ² log(1/α)/(Mτ²))^{1/2}` with `M` counting pairs. The
proof, "immediate from Theorem 3", also inherits finding 5.

Basis: Lean for `I`; the correction to `b` is a hand consequence.

### 12. Lemma 1's `λ` cannot be uniform in `ε` (minor)

Lemma 1 (`journal_supp_optimality.tex` l.30–34) gives, for fixed `H` and `θ ≠ θ₀`, one `λ > 0`
such that for every `ε ∈ (0,1)`, `P_θ(|T^H(α) − L/I| > εL/I) = O(α^λ)`. For `N(θ, 1)` data, null
`0`, and a normal mixture, the closed-form boundary gives
`P_θ(T^H(α) ≤ (1 − ε)L/I) ≥ P_θ(Λ_{n₁} ≥ 1/α) = α^{(1 − √(1 − ε))² + o(1)}`: the radius at
`n₁ ≈ (1 − ε)L/I` is about `θ/√(1 − ε)`, and the sample mean exceeds it with probability
`exp(−L(1 − √(1 − ε))²(1 + o(1)))`. So any `λ` fails once `(1 − √(1 − ε))² < λ`. The mirror,
with `ε = 1/10` and `λ = 1/100`, finds `log(P/α^λ)` equal to 5.2, 70, and 732 at
`log(1/α) = 10³, 10⁴, 10⁵`, and the exponent at `10⁵` within `10⁻⁴` of `(1 − √0.9)² ≈ 0.00263`.
Swapping the quantifiers repairs it; Lemma 2's proof fixes `ε` first and needs only `λ(ε)`.

Basis: hand derivation and floats; not in Lean.

### 13. Theorem 5 is false for p-values that are not monotone (minor)

Theorem 5 (`journal_multiple.tex` l.84–92) states condition (14) through the first hitting times
`(T_{r−1})^{−i}_0 ≤ T < (T^+_{r−1})^{−i}_0`. Its proof (`journal_supp_multiple.tex` l.62–64) says that
these sets are disjoint and cover every value of `T`. They are disjoint, but they cover every value
only if the BH count is nondecreasing in `n`, as it is for nonincreasing p-values. Definition 1 does
not ask for that, and the theorem is about any independent always valid p-values.

Counterexample with `m = 2`: the null has `p_n = U`, uniform and constant in `n`, and the non-null
has p-values `0, 1, 0, 0, …`. Stop at the second time if `U ≤ α/2`, and at the third otherwise. When
the null's p-value is set to `0`, the other hypothesis is rejected at the first time, not at the
second, and again at the third, so its count reaches `1` at once and never exceeds it. Hence
`(T_1)_0^{−1} ≤ T < (T_1^+)_0^{−1}` always and `(T_0)_0^{−1} ≤ T < (T_0^+)_0^{−1}` never. The sum in
(14) is `1`, `I` is empty, and the printed bound is `α/2`. The null is rejected alone when
`U ≤ α/2` and together with the other when `α/2 < U ≤ α`, so the FDR is
`α/2 + α/4 = 3α/4 > α/2`. In this example the FDR stays below `α`, so it refutes the bound
`α m₀/m` and not the closing claim that BH-I controls the FDR at `α` when `I` is empty.

A second example has seven hypotheses, three of them null: FDR `9α/14 − 3α²/49` against the printed
`3α/7`. It too stays below `α`. I have no example in which `I` is empty and the FDR exceeds `α`.

This is minor because the paper's own p-values, those of Theorem 1(1), are nonincreasing. The repair
is to read the events at `T`: "`r − 1` other hypotheses are rejected at `T` when `p^i` is set to
`0`". `bhi_fdr_sequential'` proves the theorem in that form, with no independence, and
`bhi_fdr_hitting` proves it with the printed events for nonincreasing p-values. Theorem 6's
conditions use the same hitting times.

Basis: Lean for `m = 2` at `α = 1/2` with a four-point null (`Counterexamples.thm5_hitting_fails`,
FDR `3/8` against `1/4`); exact computation in the mirror for both examples at several `α`; the
formulas for every `α` by hand.

### 14. The binary-data rule of Section 6.1 is not approximately valid for small `α` (moderate)

For binary data Section 6.1 (`journal_abtests.tex`) computes the mSPRT from a normal density for the
difference of the sample means, with the variance `v = x̄(1 − x̄) + ȳ(1 − ȳ)` plugged in, and says
that "for `α` small, simulation shows that these p-values are approximately always valid". With
`H = N(0, τ²)` the statistic is
`Λ_n = √(v/(v + nτ²)) exp(n²τ²(ȳ − x̄)²/(2v(v + nτ²)))`. Let both success probabilities equal `p`, so
the null holds.

- **Nondegenerate outcomes.** If `x̄_n = 1/n` and `ȳ_n = 1 − 1/n` then `v = 2(n − 1)/n² > 0` and
  `log Λ_n ∼ n²/4`. At `p = 1/2` this outcome has probability `n² 4^{−n}`. At the levels
  `α_n = 1/Λ_n → 0` the type I error divided by `α_n` is therefore at least
  `n² 4^{−n} Λ_n → ∞`. This does not depend on any convention.
- **Zero variance.** At `n = 1` the plug-in variance is `0` whatever the data, and the two
  observations differ with probability `2p(1 − p)`. Read as a limit, the statistic is then infinite,
  and the rule rejects with that probability at every `α`. The paper states no convention for
  `v = 0`, so the finding does not rest on this case.
- **Size of the effect.** With `τ = 1`, `p = 1/2`, and the zero-variance outcomes left out, the type I
  error by `n = 150` is 2.2, 3.8, 25, 83, and 2,072 times `α` at
  `α = 0.05, 10⁻², 10⁻³, 10⁻⁴, 10⁻⁶`.
- **Burn-in.** Ignoring the first 19 pairs brings the error below `α` at `α = 0.05` and `0.01`
  (ratios 0.39 and 0.60), but the ratio is again 34 at `10⁻⁶`. Any fixed burn-in fails as `α → 0`,
  because the outcome above exists at every `n`, and so does any burn-in of at most `c log(1/α)`
  pairs. At `n = cL` with `L = log(1/α)`, outcomes near `x̄ = 1/2 − δ` and `ȳ = 1/2 + δ` have
  `log Λ_n ≈ n u/(1 − u)` with `u = 4δ²`, and probability `exp(−n K(u)(1 + o(1)))` with
  `K(u) = 2 ∑_k u^k/(2k(2k − 1)) < u/(1 − u)`. Choosing `δ` so that `Λ_n` just exceeds `1/α` leaves a
  probability of larger order than `α`. A smaller `τ`
  also delays the problem: with `τ = 0.1` the ratio exceeds one from about `α = 10⁻³` without a
  burn-in.

This is moderate because the rule is the one the paper gives practitioners for conversion data. The
claim it contradicts is the approximate validity as `α` becomes small, not the behavior at one
moderate `α` with a burn-in. The paper's simulation settings are not given in enough detail for me to
say why it did not show this.

Basis: hand derivation, with enumeration of the counts in floats (the mirror repeats it to
`n = 40`). Not in Lean.

### 15. Nits

- Eq. (7): the printed `(f_θ(S_n)/f_θ₀(S_n))^n` reads `0/0` when the sample mean is outside the
  support, as for Bernoulli data; the exponential form is meant (`expFam_lr_prod_support`).
- Eq. (22) (`journal_supp_abtests.tex` l.4–7): the test rejects when the statistic "ever exceeds
  `α`"; `α⁻¹` is meant. It also writes `f̃` for the normal density of the differences.
- §7.1 (`journal_multiple.tex` l.20): the FDR denominator `#{…} ∧ 1` should be `max(#{…}, 1)`.
- Definition 4 (`journal_multiple.tex` l.71) defines `(S^BH_n)^{−i}_0` as the BH-I rejections with
  `p^i_n = 0`, which include `i`. The proof of Theorem 5 (`journal_supp_multiple.tex` l.69–72) and
  the example after the theorem (`journal_multiple.tex` l.94–99, "1 if `r = x`") count only the
  other experiments, and so does `looWindow`.
- The example after Theorem 5 (`journal_multiple.tex` l.94–99) takes `T_x`, the first time that `x`
  hypotheses are rejected, and equates the probability of `(T_{r−1})_0^{−i} ≤ T_x < (T_{r−1}^+)_0^{−i}`
  given `T_r^i ≤ T_x < ∞` with the probability given `T_x < ∞` alone, saying it "is 1 if `r = x`". That
  holds for the first probability only: when `i` is not rejected at `T_x`, the number of others
  rejected need not be `x − 1`. The conclusion for this stopping time holds
  (`bhi_fdr_fixed_count`).
- The same paragraph promises a proof and simulations, in Appendix C, for a stopping time at which
  `I` is not empty. Appendix C has Example 1 but no such proof or simulations.
- Definition 5's text says "at least `r`" for the first of its two times, and its formula has
  `= r`.
- Proposition 8's proof (`journal_supp_multiple.tex` l.46–47) writes `T ≤ ∞` for `T < ∞`, and its
  display uses the BH-I thresholds `kα/m`; BH-G follows on replacing `α` by `α/H_m`, as in
  Benjamini & Yekutieli (2001).
- Theorem 5's proof (`journal_supp_multiple.tex` l.68) writes `M` for `m`.

## Remarks

- **Definition 1** allows `T = ∞` without defining `p_∞`. Lean requires the bound on `{T < ∞}` and
  shows it also holds for `p_∞ = inf_n p_n` (`IsAnytimeValid.iInf_le`).
- **Theorem 1(1)** relies on the nesting of Section 3, "`T(α)` is a.s. nonincreasing in `α`". With
  one null set for the whole family the theorem holds (`seqPValue_anytime_ae`, which needs only
  `δ` nested). With a separate null set for each pair `α ≤ β` it fails: on Lebesgue `[0,1]`, with
  `δ(α)(ω) = 1` iff `ω = 100α`, every test has size `0`, yet `P(p_1 ≤ 1/1000) ≥ 1/10`
  (`not_isAnytimeValid_of_ae_nesting`).
- **Lemma 4**'s proof (`journal_supp_multiple.tex` l.32–35) says the functions in `𝓕` are bounded;
  `f(x) = (1 − x)^{−1/2}/2` is in `𝓕` and unbounded, but boundedness is not needed. The constraint `0 ≤ F_j ≤ kα/m` has `j` for
  `k`. The density assumption is also unnecessary: the discrete form (`sum_sub_div_le_harmonic`) covers any
  super-uniform distribution, atoms included.
- **§5.4**: v3 does not print the normal-mixture closed form
  `Λ_n = √(σ²/(σ² + nτ²)) exp(n²τ²(s_n − θ₀)²/(2σ²(σ² + nτ²)))` or the confidence-sequence radius
  `(2σ²(σ² + nτ²)/(n²τ²)) log(√((σ² + nτ²)/σ²)/α)`; both are proved in Lean.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Section 3, sequential test; Theorem 1(1) | `T(·)` and `δ(·)` are nested at every sample point (`IsSequentialTest`) | measurability of `p_n` as an infimum over levels | regularity: the paper says "a.s."; the bound itself is proved with one null set for the family (`seqPValue_anytime_ae`) and fails with one null set per pair of levels |
| Theorem 1(2), round trip; remark after Theorem 1 | `T(·)` is right-continuous at `α` | the round trip fails at jumps | omitted by the paper (finding 9) |
| Remark after Theorem 1 | p-values in `[0, 1]` and nonincreasing at every sample point | the infimum over levels in `(0, 1)` | the first is Definition 1's setting; the second is the paper's "monotone" |
| Definition 2 | none on measurability of the random sets | the bound is stated for outer measure | dropped, so more general than the paper |
| Eq. (7), density form | `f₀(x_i) ≠ 0` and `f₀(x̄) ≠ 0` | the printed ratio is `0/0` otherwise | regularity the expression presupposes (nit in finding 15) |
| Eqs. (7) and (8), exponential family | `f₀` and `ψ` measurable, `f₀ ≥ 0`, every density in the mixing set integrates to one | Fubini for the mixture | implied by the setting |
| Normal mixture, two streams | `σ² ≠ 0`, `τ² ≠ 0` | divisions | implied by the setting |
| Proposition 2 | `T_k/L_k → c` in probability and in mean, for integrable `T_k ≥ 0` | the limits of run-length and power | cited result taken as a hypothesis (eq. (10), Pollak & Siegmund 1975); witness `witness_prop_2_applied` |
| Proposition 3 | `X₁` integrable under `θ` | the strong law | implied by the paper's fourth moment (Section 5.2) |
| Proposition 3 | `T ≤ M` almost surely under `θ`; `f₀` measurable and nonnegative; `0 < α` | feasibility and the product density | implied by the setting |
| Theorem 4 | the event that the interval of `i` misses is independent of the other experiments' p-values | the conditional probabilities given a miss | omitted by the printed statement (finding 7) |
| Theorem 4 | the miss events are nested in the level and have probability at most `αr/m` | nested `1 − s` intervals | implied by the setting |
| Theorem 5 | condition (14) with its events read at `T` | the sets must cover every value of `T` | repair (finding 13); equal to the printed events for nonincreasing p-values |
| Theorem 5, hitting-time form | p-values nonincreasing in `n` | the same | omitted by the paper (finding 13) |
| Theorem 6 | conditions (16)–(17) with `r − 1`, read at `T` | the theorem is false with `r` | repair (findings 8 and 13) |
| Theorem 6, hitting-time form | `p` and `g` nonincreasing in `n` | the events at `T` equal the printed ones | omitted by the paper |
| Theorems 5 and 6, Propositions 7 and 8 | `0 ≤ α ≤ 1` | thresholds are levels | implied by the setting |

Independence of the p-values, which Theorems 5 and 6 state, is not assumed in Lean: conditions
(14), (16), and (17) carry what the proofs use.

## Not formalized

- Eqs. (1)–(2), the fixed-horizon definitions; Definitions 1 and 2 at a deterministic time cover
  them.
- Definition 3, Theorem 2, Theorem 3 as a limit, Lemmas 1–3, Propositions 4–6 as limits, eq. (10)
  as a limit, eq. (11), and eq. (20). They rest on cited limit theorems: Pollak & Siegmund (1975),
  Lai & Siegmund (1977, 1979), Lai & Wang (1994), and Hoeffding (1960). "Upstream search" says what
  was looked for. The exact steps are in `Efficiency.lean`. Findings 1–6, 11, and 12 about these
  results were checked by hand and numerically in the mirror, where finding 2 is covered by the
  one-sample test of finding 1.
- Power one for a general exponential family (Robbins & Siegmund 1974); only the normal mixture is
  proved.
- The two Gaussian integrals behind eq. (12); they were checked by integration by parts and
  numerically.
- The binary-data normal approximation of §6.1 (finding 14) and the empirical Sections 5.6 and 6.2.
- Example 1's experiment and its FDR, which are enumerated in the mirror.
- The q-values of Appendix C.2; the mirror checks that thresholding them at `α` reproduces the
  Bonferroni, BH-I, and BH-G rejections.

## Upstream search

Searched with `scripts/find-upstream.py`; the terms are listed at the top of the log,
`~/data/experiment-lib/logs/upstream-search/2026-12-23-johari-koomen-pekelis-walsh.txt`. PaperLib
paths are relative to `.lake/packages/PaperLib/PaperLib/`. The statements read are those of
`div_toReal_klDiv_le_toReal_lintegral` and Statlib's change of measure; the other files outside this
library were identified by their module docstrings.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Ville's inequality | present, used | PaperLib `Supermartingale.mul_measure_exists_ge_le` (`Statistics/Sequential/Ville.lean`) |
| Mixtures of martingales | present | PaperLib `Probability/Martingale/MixtureSelfNormalized.lean`; LMLExplore `Probability/Martingale/Mixture.lean`; the form used is this library's `Probability/Martingale/Mixture.lean` |
| Strong law of large numbers (power one, Proposition 3) | present, used | Mathlib `ProbabilityTheory.strong_law_ae_real` |
| Change of measure `P₁(A) ≤ c P₀(A) + P₁(ℓ > c)` (Proposition 3) | present in another form | Statlib `Testing/ChangeMeasure.lean` bounds `∫ f dμ − μ{c < llr}` by `e^c` times the integral under the other measure, for finite log likelihood ratios. `withDensity_le_mul_add` is the short version for an extended nonnegative density, which is the form that the product likelihood ratio has |
| Density of an iid sample (Proposition 3) | present in another form | TauCeti `MeasureTheory/Measure/PiWithDensity.lean` and cslib-frontier `Foundations/MeasureTheory/Constructions/PiWithDensity.lean`, for product measures. `measure_eq_withDensity_prod` states it for events in the data filtration of a common sample space |
| Hoeffding's (1960) lower bound on expected sample size (Theorem 2's proof) | partial | PaperLib `ProbabilityTheory.div_toReal_klDiv_le_toReal_lintegral` (`Statistics/Sequential/InformationBound.lean`) is the first-order bound by the Kullback–Leibler divergence. Hoeffding's sharper form for a third distribution was not found: "sample size lower bound" has no match |
| Wald's identity | present | PaperLib `Statistics/Sequential/WaldIdentity.lean`; Statlib `Testing/Sequential/Wald.lean`; this library's `Probability/StoppingRule/Wald.lean` |
| Limit of the mSPRT's expected sample size, eqs. (10) and (20) (Pollak & Siegmund; Lai & Siegmund) | partial | PaperLib `Statistics/Sequential/LordenOvershoot.lean` has the first-order limit for a random walk crossing a constant boundary. No version for a mixture statistic or a curved boundary was found with "Pollak\|Siegmund", "nonlinear renewal\|renewal theory", or "expected sample size"; the matches are renewal theory for fixed walks, CUSUM, and the Robbins–Siegmund theorem |
| BH under arbitrary dependence (Proposition 8) | partial | LMLExplore `EValues/MultipleTesting/BenjaminiYekutieli.lean` treats e-values, not p-values at a stopping time |
| False coverage rate (Theorems 4 and 6) | partial | LMLExplore `EValues/MultipleTesting/FalseCoverageRate.lean` is for e-values; this library's `Statistics/Selective/FCR.lean` starts from coverage conditional on selection, a different hypothesis |

## Statement grades

Back-translated from the Lean by a reviewer (2026-12-22), who had not seen the paper, and then
graded against the outline. The agent that applied the review fixes (2026-12-23) wrote the entries
for the aliases that are new or changed since then:
`sec_3_sequential_test`, `thm_1_1`, `thm_1_2_right_continuous`, `remark_thm_1_not_onto`,
`remark_thm_1_repaired`, `prop_3`, `prop_3_events`, `prop_3_likelihood_ratio`, `def_4`,
`def_4_first_eq`, `def_4_first_gt`, `def_4_hit`, `def_4_at_T`, `thm_5_counterexample`,
`thm_5_monotone`, `def_5`, `def_5_count`, `def_5_at_T`, `thm_6_counterexample`, `thm_6_monotone`,
and `example_1_not_fdr`. It also regraded, with unchanged statements,
`remark_thm_1_correspondence`, `prop_3_change_of_measure`, `thm_5`, `thm_5_general`,
`thm_5_empty`, `example_1_printed`, `example_1_fdr`, and `example_1_cells`. In the entries for
`thm_1_1_anytime`, `thm_1_2`, and `eq_8_test` it updated the definition of a sequential test.

```yaml
- alias: "sec_3_sequential_test"
  label: "Section 3, sequential test"
  grade: "regularity"
  back_translation: |
    Definition. A sequential test for (G, mu) is a pair (T, delta), T: R -> Omega -> N u {inf}, delta: R -> Omega -> {0,1}, such that for every a in (0,1): T(a) is a G-stopping time; {delta(a) = 1} is measurable with respect to the past at T(a); delta(a) = 0 for almost every w with T(a)(w) = infinity; and mu{delta(a) = 1} <= a. For every w and 0 < a <= b < 1, T(b) <= T(a), and delta(a) = 1 implies delta(b) = 1.
    Nesting is asked at every outcome, where the paper asks it almost surely.
- alias: "def_1"
  label: "Definition 1"
  grade: "matched"
  back_translation: |
    Definition. p is an always valid p-value process for (G, mu) iff AV(p): [0,1]-valued everywhere, adapted, and mu{T finite, p_T <= s} <= s for all stopping times T and s in [0,1].
    Notation:
    - AV(p): p is an always valid p-value process for (G, mu): [0,1]-valued everywhere, adapted to G, and mu{T finite, p_T <= s} <= s for every G-stopping time T and s in [0,1].
- alias: "def_1_iff"
  label: "Definition 1"
  grade: "side result"
  back_translation: |
    For any measure mu, filtration G and process p: AV(p) iff (p_n(w) in [0,1] everywhere, p adapted, and AT(p)).
    Notation:
    - AT(p): for all s in [0,1], mu{exists n: p_n <= s} <= s.
    - AV(p): p is an always valid p-value process for (G, mu): [0,1]-valued everywhere, adapted to G, and mu{T finite, p_T <= s} <= s for every G-stopping time T and s in [0,1].
- alias: "def_1_random_time"
  label: "Definition 1"
  grade: "side result"
  back_translation: |
    If AT(p), then for every function T: Omega -> N u {inf} (no measurability or stopping property) and s in [0,1], mu{exists n: T = n and p_n <= s} <= s.
    Notation:
    - AT(p): for all s in [0,1], mu{exists n: p_n <= s} <= s.
- alias: "def_1_limit"
  label: "Definition 1"
  grade: "side result"
  back_translation: |
    If mu is a probability measure and AT(p), then for every s >= 0, mu{inf_n p_n <= s} <= s.
    Notation:
    - AT(p): for all s in [0,1], mu{exists n: p_n <= s} <= s.
- alias: "thm_1_1"
  label: "Theorem 1(1)"
  grade: "regularity"
  back_translation: |
    Let mu be a probability measure and SeqTest(T, delta) for (G, mu). Then AV(seqP(T, delta)).
    Notation:
    - AV(p): p is an always valid p-value process for (G, mu): [0,1]-valued everywhere, adapted to G, and mu{T finite, p_T <= s} <= s for every G-stopping time T and s in [0,1].
    - SeqTest(T, delta): for a in (0,1), T(a) is a G-stopping time, {delta(a) = 1} is measurable with respect to the past at T(a), and delta(a) = 0 almost surely where T(a) = infinity; for every outcome and 0 < a <= b < 1, T(b) <= T(a) and delta(a) = 1 implies delta(b) = 1; and mu{delta(a) = 1} <= a for a in (0,1).
    - seqP(T, delta)_n = inf of {1} and {a in (0,1): T(a) <= n and delta(a) = 1}.
- alias: "thm_1_1_anytime"
  label: "Theorem 1(1)"
  grade: "side result"
  back_translation: |
    If mu is a probability measure and SeqTest(T, delta), then AT(seqP(T, delta)).
    Notation:
    - AT(p): for all s in [0,1], mu{exists n: p_n <= s} <= s.
    - SeqTest(T, delta): for a in (0,1), T(a) is a G-stopping time, {delta(a) = 1} is measurable with respect to the past at T(a), and delta(a) = 0 almost surely where T(a) = infinity; for every outcome and 0 < a <= b < 1, T(b) <= T(a) and delta(a) = 1 implies delta(b) = 1; and mu{delta(a) = 1} <= a for a in (0,1).
    - seqP(T, delta)_n = inf of {1} and {a in (0,1): T(a) <= n and delta(a) = 1}.
- alias: "thm_1_1_ae"
  label: "Theorem 1(1)"
  grade: "side result"
  back_translation: |
    Let mu be a probability measure. Suppose for a.e. w, simultaneously for all 0 < a <= b < 1, delta(a)=1 implies delta(b)=1; and mu{delta(a)=1} <= a for a in (0,1). Then, for arbitrary T, AT(seqP(T, delta)).
    Notation:
    - AT(p): for all s in [0,1], mu{exists n: p_n <= s} <= s.
    - seqP(T, delta)_n = inf of {1} and {a in (0,1): T(a) <= n and delta(a) = 1}.
- alias: "thm_1_1_pairwise_ae"
  label: "Theorem 1(1)"
  grade: "side result"
  back_translation: |
    On Omega = R with Lebesgue measure restricted to [0,1], let T(a)(w) = 1 if w = 100a else infinity, delta(a)(w) = [w = 100a]. Then seqP(T, delta) is NOT anytime valid.
    Notation:
    - seqP(T, delta)_n = inf of {1} and {a in (0,1): T(a) <= n and delta(a) = 1}.
- alias: "thm_1_2"
  label: "Theorem 1(2)"
  grade: "matched"
  back_translation: |
    If AV(p), then: (i) for every real a, pT(p)(a) is a G-stopping time; (ii) SeqTest(pT(p), pD(p)) holds under mu; (iii) for all a, w, pD(p)(a)(w)=0 iff pT(p)(a)(w)=infinity.
    Notation:
    - AV(p): p is an always valid p-value process for (G, mu): [0,1]-valued everywhere, adapted to G, and mu{T finite, p_T <= s} <= s for every G-stopping time T and s in [0,1].
    - SeqTest(T, delta): for a in (0,1), T(a) is a G-stopping time, {delta(a) = 1} is measurable with respect to the past at T(a), and delta(a) = 0 almost surely where T(a) = infinity; for every outcome and 0 < a <= b < 1, T(b) <= T(a) and delta(a) = 1 implies delta(b) = 1; and mu{delta(a) = 1} <= a for a in (0,1).
    - pT(p)(a) = first n >= 0 with p_n <= a (infinity if none); pD(p)(a) = 1 iff pT(p)(a) is finite.
- alias: "thm_1_2_counterexample"
  label: "Theorem 1(2)"
  grade: "counterexample"
  back_translation: |
    On Omega = {heads, tails}, let T(a)(w) = 1 if w = heads and a > 1/2, else infinity, delta(a)(w) = [w = heads and a > 1/2]. Then at a = 1/2, w = heads: pT(seqP(T,delta))(1/2) != T(1/2) and pD(seqP(T,delta))(1/2) != delta(1/2).
    The hypotheses (a sequential test under the fair coin with delta = 0 implying T = infinity) are proved separately in the lemma Counterexamples.rt_isSequentialTest.
    Notation:
    - seqP(T, delta)_n = inf of {1} and {a in (0,1): T(a) <= n and delta(a) = 1}.
    - pT(p)(a) = first n >= 0 with p_n <= a (infinity if none); pD(p)(a) = 1 iff pT(p)(a) is finite.
- alias: "thm_1_2_le"
  label: "Theorem 1(2)"
  grade: "repair"
  back_translation: |
    For arbitrary T, delta, any a in (0,1) and w: if delta(a)(w)=1 then pT(seqP(T,delta))(a)(w) <= T(a)(w).
    Notation:
    - seqP(T, delta)_n = inf of {1} and {a in (0,1): T(a) <= n and delta(a) = 1}.
    - pT(p)(a) = first n >= 0 with p_n <= a (infinity if none); pD(p)(a) = 1 iff pT(p)(a) is finite.
- alias: "thm_1_2_ge"
  label: "Theorem 1(2)"
  grade: "repair"
  back_translation: |
    Suppose T(b)(w) <= T(a)(w) for all w and 0 < a <= b < 1. Then for any a < a' < 1 and w, T(a')(w) <= pT(seqP(T,delta))(a)(w).
    Notation:
    - seqP(T, delta)_n = inf of {1} and {a in (0,1): T(a) <= n and delta(a) = 1}.
    - pT(p)(a) = first n >= 0 with p_n <= a (infinity if none); pD(p)(a) = 1 iff pT(p)(a) is finite.
- alias: "thm_1_2_right_continuous"
  label: "Theorem 1(2)"
  grade: "repair"
  back_translation: |
    Suppose T(b)(w') <= T(a)(w') for all w' and 0 < a <= b < 1. Fix a in (0,1) and w such that delta(a)(w) = 0 implies T(a)(w) = infinity, and such that for every natural n < T(a)(w) there is a' in (a, 1) with n < T(a')(w). Then pT(seqP(T,delta))(a)(w) = T(a)(w).
    Notation:
    - seqP(T, delta)_n = inf of {1} and {a in (0,1): T(a) <= n and delta(a) = 1}.
    - pT(p)(a) = first n >= 0 with p_n <= a (infinity if none); pD(p)(a) = 1 iff pT(p)(a) is finite.
- alias: "thm_1_2_msprt"
  label: "Theorem 1(2)"
  grade: "side result"
  back_translation: |
    For any process f (no martingale or sign condition), a in (0,1), w: pT(mP(f))(a)(w) = thrT(f)(a)(w) and pD(mP(f))(a)(w) = thrD(f)(a)(w).
    Notation:
    - pT(p)(a) = first n >= 0 with p_n <= a (infinity if none); pD(p)(a) = 1 iff pT(p)(a) is finite.
    - thrT(f)(a) = first n >= 0 with f_n >= 1/a; thrD(f)(a) = 1 iff thrT(f)(a) is finite.
    - mP(f)_n = 1/max(1, max_{k<=n} f_k).
- alias: "remark_thm_1_monotone"
  label: "Remark after Theorem 1"
  grade: "matched"
  back_translation: |
    For arbitrary T, delta and w, the process in n, seqP(T,delta)_n(w) is nonincreasing.
    Notation:
    - seqP(T, delta)_n = inf of {1} and {a in (0,1): T(a) <= n and delta(a) = 1}.
- alias: "remark_thm_1_minimal"
  label: "Remark after Theorem 1"
  grade: "matched"
  back_translation: |
    For any p with p_n(w) in [0,1] everywhere, and all n, w: seqP(pT(p), pD(p))_n(w) <= p_n(w).
    Notation:
    - seqP(T, delta)_n = inf of {1} and {a in (0,1): T(a) <= n and delta(a) = 1}.
    - pT(p)(a) = first n >= 0 with p_n <= a (infinity if none); pD(p)(a) = 1 iff pT(p)(a) is finite.
- alias: "remark_thm_1_correspondence"
  label: "Remark after Theorem 1"
  grade: "side result"
  back_translation: |
    If p_n(w) is in [0,1] and nonincreasing in n for every w, then seqP(pT(p), pD(p))_n(w) = p_n(w) for all n, w.
    Notation:
    - seqP(T, delta)_n = inf of {1} and {a in (0,1): T(a) <= n and delta(a) = 1}.
    - pT(p)(a) = first n >= 0 with p_n <= a (infinity if none); pD(p)(a) = 1 iff pT(p)(a) is finite.
- alias: "remark_thm_1_not_onto"
  label: "Remark after Theorem 1"
  grade: "counterexample"
  back_translation: |
    Let T0(a)(w) = 1 if w = heads and a > 1/2, and infinity otherwise. For every p: N -> {heads, tails} -> R nonincreasing in n for each w, it is not the case that pT(p)(a)(heads) = T0(a)(heads) for all a in (0,1).
    That T0, with delta0 = 1 exactly where T0 is finite, is a sequential test for a fair coin that never gives up is the separate lemma Counterexamples.rt_isSequentialTest.
    Notation:
    - pT(p)(a) = first n >= 0 with p_n <= a (infinity if none).
- alias: "remark_thm_1_repaired"
  label: "Remark after Theorem 1"
  grade: "repair"
  back_translation: |
    Two statements about functions on a set, with no measure.
    (i) If p_n(w) is in [0,1] and nonincreasing in n for every w, then seqP(pT(p), pD(p)) = p everywhere, and for every w, a < 1 and natural n < pT(p)(a)(w) there is a' in (a,1) with n < pT(p)(a')(w).
    (ii) If for every w and 0 < a <= b < 1, T(b)(w) <= T(a)(w); delta(a)(w) = 0 implies T(a)(w) = infinity for a in (0,1); and for a in (0,1) and natural n < T(a)(w) there is a' in (a,1) with n < T(a')(w); then pT(seqP(T, delta))(a)(w) = T(a)(w) for all w and a in (0,1).
    That the two maps respect validity is Theorem 1.
    Notation:
    - seqP(T, delta)_n = inf of {1} and {a in (0,1): T(a) <= n and delta(a) = 1}.
    - pT(p)(a) = first n >= 0 with p_n <= a (infinity if none); pD(p)(a) = 1 iff pT(p)(a) is finite.
- alias: "def_2"
  label: "Definition 2"
  grade: "regularity"
  back_translation: |
    Definition. For measures P_theta (theta in an arbitrary set), random sets CI_n(w) of parameters and real a: CI is always valid at a iff for every theta and every G-stopping time T, P_theta{exists n: T = n and theta not in CI_n} <= a (negative a truncates to 0).
- alias: "prop_1"
  label: "Proposition 1"
  grade: "matched"
  back_translation: |
    If for every theta, AV(p^theta) under P_theta, and a in [0,1], then CI_n(w) = {theta: a < p^theta_n(w)} is always valid at a in the sense of def_2.
    Notation:
    - AV(p): p is an always valid p-value process for (G, mu): [0,1]-valued everywhere, adapted to G, and mu{T finite, p_T <= s} <= s for every G-stopping time T and s in [0,1].
- alias: "prop_1_stopping"
  label: "Proposition 1"
  grade: "matched"
  back_translation: |
    Same hypotheses; for one theta and one stopping time T: P_theta{exists n: T = n and theta not in {theta': a < p^theta'_n}} <= a.
- alias: "prop_1_uniform"
  label: "Proposition 1"
  grade: "matched"
  back_translation: |
    Same hypotheses; for every theta: P_theta{exists n: p^theta_n <= a} <= a, i.e. the sets cover theta at all times simultaneously with probability at least 1 - a.
- alias: "prop_1_supermartingale"
  label: "Proposition 1"
  grade: "side result"
  back_translation: |
    For probability measures P_theta, processes M^theta that are nonnegative P_theta-supermartingales with E M^theta_0 <= 1, a
    > 0 and any theta: P_theta{exists n: max_{k<=n} M^theta_k
    >= 1/a} <= a.
- alias: "sec_5_2_ville"
  label: "Section 5.2, martingale inequality"
  grade: "matched"
  back_translation: |
    For a finite measure mu, a nonnegative supermartingale f and eps >= 0: eps * mu{exists n: f_n >= eps} <= E f_0.
- alias: "sec_5_2_ville_finite"
  label: "Section 5.2, martingale inequality"
  grade: "side result"
  back_translation: |
    Under the same hypotheses, for every n: eps * mu{max_{k<=n} f_k
    >= eps} <= E f_0.
- alias: "sec_5_2_ville_prob"
  label: "Section 5.2, martingale inequality"
  grade: "matched"
  back_translation: |
    For a finite measure mu (not necessarily a probability), a nonnegative supermartingale f with E f_0 <= 1, and c
    > 0: mu{exists n: f_n >= c} <= 1/c.
- alias: "eq_7_lr"
  label: "Equation (7)"
  grade: "regularity"
  back_translation: |
    For any functions f0, psi, reals th, th0, n >= 1 and points x_0..x_{n-1} with f0(x_i) != 0 and f0(xbar) != 0 (xbar their mean): prod_{i<n} f_th(x_i)/f_th0(x_i) = (f_th(xbar)/f_th0(xbar))^n.
    Notation:
    - f_th(x) = f0(x) exp(th x - psi(th)); E(n, s, th) = exp(n((th - th0)s - (psi(th) - psi(th0)))).
- alias: "eq_7_support"
  label: "Equation (7)"
  grade: "side result"
  back_translation: |
    With f0 = 1 on {0,1} and 0 elsewhere, psi = 0: prod over x in {0,1} of f_1(x)/f_0(x) equals e, while (f_1(1/2)/f_0(1/2))^2 equals 0.
- alias: "eq_7_exp_form"
  label: "Equation (7)"
  grade: "side result"
  back_translation: |
    If f0(s) != 0 then (f_th(s)/f_th0(s))^n = E(n, s, th) for every natural n.
    Notation:
    - f_th(x) = f0(x) exp(th x - psi(th)); E(n, s, th) = exp(n((th - th0)s - (psi(th) - psi(th0)))).
- alias: "eq_7_lr_martingale"
  label: "Equation (7)"
  grade: "side result"
  back_translation: |
    Let mu be a probability measure, X_i measurable, independent, each with law having density f_th0 w.r.t. nu; f0 measurable and >= 0; and integral f_th d nu = 1 for the given th. Then the process in n, E(n, S_n, th) is a martingale for the data filtration under mu.
    Notation:
    - S_n = (X_1 + ... + X_n)/n (S_0 = 0); the data filtration is generated by X_0, ..., X_n.
    - f_th(x) = f0(x) exp(th x - psi(th)); E(n, s, th) = exp(n((th - th0)s - (psi(th) - psi(th0)))).
- alias: "eq_7_martingale"
  label: "Equation (7)"
  grade: "side result"
  back_translation: |
    Same data, psi measurable, Theta a set of reals with integral f_th d nu = 1 for all th in Theta, H a probability measure on Theta. Then Lambda_n = integral_Theta E(n, S_n, th) dH(th) is a martingale under mu and E Lambda_0 = 1.
    Notation:
    - S_n = (X_1 + ... + X_n)/n (S_0 = 0); the data filtration is generated by X_0, ..., X_n.
    - f_th(x) = f0(x) exp(th x - psi(th)); E(n, s, th) = exp(n((th - th0)s - (psi(th) - psi(th0)))).
- alias: "eq_7_mixture"
  label: "Equation (7)"
  grade: "side result"
  back_translation: |
    Let M^th (th in a measurable space) be nonnegative martingales under a probability measure mu, jointly measurable in (th, w) w.r.t. (param sigma-field x G_n), with E M^th_0 = 1; H a probability measure on the parameters. Then integral M^th_n dH(th) is a martingale and its time-0 expectation is 1.
- alias: "eq_7_product"
  label: "Equation (7)"
  grade: "side result"
  back_translation: |
    Under a probability measure mu, let Y_{n+1} be G_{n+1}-measurable, integrable, independent of G_n, with mean 1, for every n >= 0. Then prod_{i=1}^n Y_i (empty product 1) is a G-martingale.
- alias: "eq_8"
  label: "Equation (8)"
  grade: "matched"
  back_translation: |
    Definition. For any process f and real a: T(a) = first n >= 0 with f_n >= 1/a, infinity if none.
- alias: "eq_8_test"
  label: "Equation (8)"
  grade: "matched"
  back_translation: |
    For a probability measure mu and a nonnegative supermartingale f with E f_0 <= 1: SeqTest(thrT(f), thrD(f)).
    Notation:
    - SeqTest(T, delta): for a in (0,1), T(a) is a G-stopping time, {delta(a) = 1} is measurable with respect to the past at T(a), and delta(a) = 0 almost surely where T(a) = infinity; for every outcome and 0 < a <= b < 1, T(b) <= T(a) and delta(a) = 1 implies delta(b) = 1; and mu{delta(a) = 1} <= a for a in (0,1).
    - thrT(f)(a) = first n >= 0 with f_n >= 1/a; thrD(f)(a) = 1 iff thrT(f)(a) is finite.
- alias: "eq_8_size"
  label: "Equation (8)"
  grade: "regularity"
  back_translation: |
    With the data and hypotheses of eq_7_martingale and a > 0: mu{exists n >= 0: integral_Theta E(n, S_n, th) dH(th) >= 1/a} <= a.
    Notation:
    - S_n = (X_1 + ... + X_n)/n (S_0 = 0); the data filtration is generated by X_0, ..., X_n.
    - f_th(x) = f0(x) exp(th x - psi(th)); E(n, s, th) = exp(n((th - th0)s - (psi(th) - psi(th0)))).
- alias: "eq_8_size_abstract"
  label: "Equation (8)"
  grade: "side result"
  back_translation: |
    With the hypotheses of eq_7_mixture and a > 0: mu{exists n: integral M^th_n dH(th) >= 1/a} <= a.
- alias: "eq_8_pvalue"
  label: "Equation (8)"
  grade: "side result"
  back_translation: |
    For any process f, n, w: seqP(thrT(f), thrD(f))_n(w) = mP(f)_n(w) = 1/max(1, max_{k<=n} f_k(w)).
    Notation:
    - seqP(T, delta)_n = inf of {1} and {a in (0,1): T(a) <= n and delta(a) = 1}.
    - thrT(f)(a) = first n >= 0 with f_n >= 1/a; thrD(f)(a) = 1 iff thrT(f)(a) is finite.
    - mP(f)_n = 1/max(1, max_{k<=n} f_k).
- alias: "eq_8_pvalue_valid"
  label: "Equation (8)"
  grade: "side result"
  back_translation: |
    With the data and hypotheses of eq_7_martingale (no a): mP(Lambda) is AV for the data filtration under mu, where Lambda is the exponential-family mixture.
    Notation:
    - AV(p): p is an always valid p-value process for (G, mu): [0,1]-valued everywhere, adapted to G, and mu{T finite, p_T <= s} <= s for every G-stopping time T and s in [0,1].
    - mP(f)_n = 1/max(1, max_{k<=n} f_k).
    - f_th(x) = f0(x) exp(th x - psi(th)); E(n, s, th) = exp(n((th - th0)s - (psi(th) - psi(th0)))).
- alias: "eq_8_mpvalue"
  label: "Equation (8)"
  grade: "side result"
  back_translation: |
    For a probability measure mu and a nonnegative supermartingale f with E f_0 <= 1: AV(mP(f)).
    Notation:
    - AV(p): p is an always valid p-value process for (G, mu): [0,1]-valued everywhere, adapted to G, and mu{T finite, p_T <= s} <= s for every G-stopping time T and s in [0,1].
    - mP(f)_n = 1/max(1, max_{k<=n} f_k).
- alias: "eq_9"
  label: "Equation (9)"
  grade: "matched"
  back_translation: |
    Definition. delta(a)(w) = 1 iff thrT(f)(a)(w) is finite.
    Notation:
    - thrT(f)(a) = first n >= 0 with f_n >= 1/a; thrD(f)(a) = 1 iff thrT(f)(a) is finite.
- alias: "sec_5_2_power_one"
  label: "Section 5.2, power one"
  grade: "weaker"
  back_translation: |
    Data IID_N(theta, v) under mu with v != 0, mixing variance t != 0, theta != th0, a > 0. Then mu-a.e. w there is n with L(v, t, th0, n, S_n(w)) >= 1/a.
    Notation:
    - S_n = (X_1 + ... + X_n)/n (S_0 = 0); the data filtration is generated by X_0, ..., X_n.
    - IID_N(theta, v): X_0, X_1, ... measurable, independent, each N(theta, v).
    - L(v, t, th0, n, s) = sqrt(v/(v + n t)) exp(n^2 t (s - th0)^2/(2v(v + n t))).
- alias: "sec_5_2_power_one_measure"
  label: "Section 5.2, power one"
  grade: "weaker"
  back_translation: |
    Same, mu a probability measure: mu{exists n: L(v, t, th0, n, S_n) >= 1/a} = 1.
    Notation:
    - S_n = (X_1 + ... + X_n)/n (S_0 = 0); the data filtration is generated by X_0, ..., X_n.
    - L(v, t, th0, n, s) = sqrt(v/(v + n t)) exp(n^2 t (s - th0)^2/(2v(v + n t))).
- alias: "sec_5_2_power_one_growth"
  label: "Section 5.2, power one"
  grade: "side result"
  back_translation: |
    For reals v, t, a > 0, any th0 and d > 0, there is N such that for all n >= N and all s with |s - th0| >= d: L(v, t, th0, n, s) >= 1/a.
    Notation:
    - L(v, t, th0, n, s) = sqrt(v/(v + n t)) exp(n^2 t (s - th0)^2/(2v(v + n t))).
- alias: "eq_10_info"
  label: "Equation (10)"
  grade: "substitute"
  back_translation: |
    Definition. For arbitrary functions psi, dpsi: I(th, th0) = (th - th0) dpsi(th) - (psi(th) - psi(th0)).
- alias: "eq_10_info_normal"
  label: "Equation (10)"
  grade: "substitute"
  back_translation: |
    For v != 0 and reals m, m0: with psi(e) = v e^2/2 and dpsi(e) = v e, I(m/v, m0/v) = (m - m0)^2/(2v).
- alias: "eq_10_kl"
  label: "Equation (10)"
  grade: "substitute"
  back_translation: |
    For v != 0 (a variance) and reals th, th0: integral of log(N(th,v) density / N(th0,v) density at x) dN(th, v)(x) = (th - th0)^2/(2v).
- alias: "normal_lr"
  label: "Section 5.4, normal mixture mSPRT"
  grade: "matched"
  back_translation: |
    For v != 0, any th, th0, n >= 1 and x_0..x_{n-1}: prod_{i<n} phi_{th,v}(x_i)/phi_{th0,v}(x_i) = LR(v, th0, n, xbar, th).
    Notation:
    - LR(v, th0, n, s, th) = exp(n((th - th0)s - (th^2 - th0^2)/2)/v).
    - phi_{th,v} is the N(th, v) density.
- alias: "normal_closed_form"
  label: "Section 5.4, normal mixture mSPRT"
  grade: "matched"
  back_translation: |
    For variances v, t != 0, any th0, n, s: integral LR(v, th0, n, s, th) dN(th0, t)(th) = L(v, t, th0, n, s).
    Notation:
    - LR(v, th0, n, s, th) = exp(n((th - th0)s - (th^2 - th0^2)/2)/v).
    - L(v, t, th0, n, s) = sqrt(v/(v + n t)) exp(n^2 t (s - th0)^2/(2v(v + n t))).
- alias: "normal_complete_square"
  label: "Section 5.4, normal mixture mSPRT"
  grade: "side result"
  back_translation: |
    For v, t != 0, any th0, n, s, th: LR(v,th0,n,s,th) * phi_{th0,t}(th) = L(v,t,th0,n,s) * phi_{m_n, w_n}(th), with m_n = th0 + n t (s - th0)/(v + n t) and w_n = t v/(v + n t).
    Notation:
    - LR(v, th0, n, s, th) = exp(n((th - th0)s - (th^2 - th0^2)/2)/v).
    - L(v, t, th0, n, s) = sqrt(v/(v + n t)) exp(n^2 t (s - th0)^2/(2v(v + n t))).
    - phi_{th,v} is the N(th, v) density.
- alias: "normal_lr_martingale"
  label: "Section 5.4, normal mixture mSPRT"
  grade: "side result"
  back_translation: |
    For a probability measure mu, data IID_N(th0, v), v != 0 and any th: the process in n, LR(v, th0, n, S_n, th) is a martingale for the data filtration.
    Notation:
    - S_n = (X_1 + ... + X_n)/n (S_0 = 0); the data filtration is generated by X_0, ..., X_n.
    - IID_N(theta, v): X_0, X_1, ... measurable, independent, each N(theta, v).
    - LR(v, th0, n, s, th) = exp(n((th - th0)s - (th^2 - th0^2)/2)/v).
- alias: "normal_martingale"
  label: "Section 5.4, normal mixture mSPRT"
  grade: "side result"
  back_translation: |
    Same data, v, t != 0: the process in n, L(v,t,th0,n,S_n) is a martingale and its time-0 expectation is 1.
    Notation:
    - S_n = (X_1 + ... + X_n)/n (S_0 = 0); the data filtration is generated by X_0, ..., X_n.
    - L(v, t, th0, n, s) = sqrt(v/(v + n t)) exp(n^2 t (s - th0)^2/(2v(v + n t))).
- alias: "normal_size"
  label: "Section 5.4, normal mixture mSPRT"
  grade: "side result"
  back_translation: |
    Probability measure mu, data IID_N(th0, v), v, t != 0, a > 0: mu{exists n: L(v,t,th0,n,S_n) >= 1/a} <= a.
    Notation:
    - S_n = (X_1 + ... + X_n)/n (S_0 = 0); the data filtration is generated by X_0, ..., X_n.
    - IID_N(theta, v): X_0, X_1, ... measurable, independent, each N(theta, v).
    - L(v, t, th0, n, s) = sqrt(v/(v + n t)) exp(n^2 t (s - th0)^2/(2v(v + n t))).
- alias: "normal_pvalue"
  label: "Section 5.4, normal mixture mSPRT"
  grade: "side result"
  back_translation: |
    Probability measure mu, data IID_N(th0, v), v, t != 0: mP(L(v,t,th0,.,S)) is AV for the data filtration.
    Notation:
    - AV(p): p is an always valid p-value process for (G, mu): [0,1]-valued everywhere, adapted to G, and mu{T finite, p_T <= s} <= s for every G-stopping time T and s in [0,1].
    - mP(f)_n = 1/max(1, max_{k<=n} f_k).
    - S_n = (X_1 + ... + X_n)/n (S_0 = 0); the data filtration is generated by X_0, ..., X_n.
    - IID_N(theta, v): X_0, X_1, ... measurable, independent, each N(theta, v).
    - L(v, t, th0, n, s) = sqrt(v/(v + n t)) exp(n^2 t (s - th0)^2/(2v(v + n t))).
- alias: "normal_boundary"
  label: "Section 5.4, normal mixture mSPRT"
  grade: "side result"
  back_translation: |
    For reals v, t, a > 0, any th0, s and n >= 1: 1/a <= L(v,t,th0,n,s) iff r_n(v,t,a) <= (s - th0)^2.
    Notation:
    - L(v, t, th0, n, s) = sqrt(v/(v + n t)) exp(n^2 t (s - th0)^2/(2v(v + n t))).
    - r_n(v, t, a) = (2v(v + n t)/(n^2 t)) log(sqrt((v + n t)/v)/a).
- alias: "normal_conf_seq"
  label: "Section 5.4, normal mixture mSPRT"
  grade: "side result"
  back_translation: |
    Probability measure mu, data IID_N(th, v), v, t != 0, a > 0: mu{exists n >= 1: (S_n - th)^2 >= r_n(v,t,a)} <= a.
    Notation:
    - S_n = (X_1 + ... + X_n)/n (S_0 = 0); the data filtration is generated by X_0, ..., X_n.
    - IID_N(theta, v): X_0, X_1, ... measurable, independent, each N(theta, v).
    - r_n(v, t, a) = (2v(v + n t)/(n^2 t)) log(sqrt((v + n t)/v)/a).
- alias: "normal_conf_seq_interval"
  label: "Section 5.4, normal mixture mSPRT"
  grade: "side result"
  back_translation: |
    Same hypotheses: mu{exists n >= 1: |S_n - th| >= sqrt(r_n(v,t,a))} <= a.
    Notation:
    - S_n = (X_1 + ... + X_n)/n (S_0 = 0); the data filtration is generated by X_0, ..., X_n.
    - r_n(v, t, a) = (2v(v + n t)/(n^2 t)) log(sqrt((v + n t)/v)/a).
- alias: "normal_conf_seq_set"
  label: "Section 5.4, normal mixture mSPRT"
  grade: "side result"
  back_translation: |
    Deterministic. For reals v, t > 0, a in (0,1), any sequence X, n, w, th: th belongs to {th': a < mP(k -
    > L(v,t,th',k,S_k))_n(w)} iff (S_k(w) - th)^2 < r_k(v,t,a) for all 1 <= k <= n.
    Notation:
    - mP(f)_n = 1/max(1, max_{k<=n} f_k).
    - S_n = (X_1 + ... + X_n)/n (S_0 = 0); the data filtration is generated by X_0, ..., X_n.
    - L(v, t, th0, n, s) = sqrt(v/(v + n t)) exp(n^2 t (s - th0)^2/(2v(v + n t))).
    - r_n(v, t, a) = (2v(v + n t)/(n^2 t)) log(sqrt((v + n t)/v)/a).
- alias: "normal_conf_seq_valid"
  label: "Section 5.4, normal mixture mSPRT"
  grade: "side result"
  back_translation: |
    Let P_th be probability measures, X measurable, with IID_N(th, v) under P_th for every real th; v, t != 0; a in [0,1]; th real; T a stopping time of the data filtration. Then P_th{exists n: T = n and th not in {th': a < mP(L(v,t,th',.,S))_n}} <= a.
    Notation:
    - mP(f)_n = 1/max(1, max_{k<=n} f_k).
    - S_n = (X_1 + ... + X_n)/n (S_0 = 0); the data filtration is generated by X_0, ..., X_n.
    - IID_N(theta, v): X_0, X_1, ... measurable, independent, each N(theta, v).
    - L(v, t, th0, n, s) = sqrt(v/(v + n t)) exp(n^2 t (s - th0)^2/(2v(v + n t))).
- alias: "sec_6_1_lr"
  label: "Section 6.1, two-stream normal p-values"
  grade: "matched"
  back_translation: |
    For v != 0, reals mu, th, th0, x, y: [phi_{mu-th/2,v}(x) phi_{mu+th/2,v}(y)] / [phi_{mu-th0/2,v}(x) phi_{mu+th0/2,v}(y)] = phi_{th,2v}(y-x)/phi_{th0,2v}(y-x).
    Notation:
    - phi_{th,v} is the N(th, v) density.
- alias: "sec_6_1_diff"
  label: "Section 6.1, two-stream normal p-values"
  grade: "side result"
  back_translation: |
    Suppose X_i, Y_i measurable, the pairs (X_i, Y_i) independent across i, X_i independent of Y_i, X_i ~ N(m0, v), Y_i ~ N(m1, v). Then D_i = Y_i - X_i satisfies IID_N(m1 - m0, 2v).
    Notation:
    - IID_N(theta, v): X_0, X_1, ... measurable, independent, each N(theta, v).
- alias: "sec_6_1_size"
  label: "Section 6.1, two-stream normal p-values"
  grade: "matched"
  back_translation: |
    Under the two-stream model with m0 = m1 = m (any m), mu a probability measure, v, t != 0, a > 0: mu{exists n: L(2v, t, 0, n, Dbar_n) >= 1/a} <= a, Dbar_n the mean of D_1..D_n.
    Notation:
    - S_n = (X_1 + ... + X_n)/n (S_0 = 0); the data filtration is generated by X_0, ..., X_n.
    - L(v, t, th0, n, s) = sqrt(v/(v + n t)) exp(n^2 t (s - th0)^2/(2v(v + n t))).
- alias: "sec_6_1_conf_seq"
  label: "Section 6.1, two-stream normal p-values"
  grade: "side result"
  back_translation: |
    Two-stream model (any m0, m1), mu a probability measure, v, t != 0, a > 0: mu{exists n >= 1: |Dbar_n - (m1 - m0)| >= sqrt(r_n(2v, t, a))} <= a.
    Notation:
    - S_n = (X_1 + ... + X_n)/n (S_0 = 0); the data filtration is generated by X_0, ..., X_n.
    - r_n(v, t, a) = (2v(v + n t)/(n^2 t)) log(sqrt((v + n t)/v)/a).
- alias: "eq_22"
  label: "Equation (22)"
  grade: "matched"
  back_translation: |
    For v != 0, reals mu, th, th0, sequences x, y and n >= 1: prod_{i<n} of the pair likelihood ratio of sec_6_1_lr = LR(2v, th0, n, mean_{i<n}(y_i - x_i), th).
    Notation:
    - LR(v, th0, n, s, th) = exp(n((th - th0)s - (th^2 - th0^2)/2)/v).
- alias: "prop_2"
  label: "Proposition 2"
  grade: "cited hypothesis"
  back_translation: |
    mu a probability measure. Let T_k >= 0 be integrable real random variables (arbitrary), L_k > 0, M_k > 0 with M_k/L_k -> infinity, E T_k / L_k -> c, and for every eps > 0, mu{|T_k/L_k - c| > eps} -> 0. Then E min(T_k, M_k)/M_k -> 0 and mu{T_k <= M_k} -
    > 1.
- alias: "prop_3"
  label: "Proposition 3"
  grade: "regularity"
  back_translation: |
    X_0, X_1, ... are iid with density f_th0 w.r.t. nu under mu0, and iid with density f_th under the probability measure mu1; f0 is measurable and nonnegative, and X_0 is mu1-integrable. Let a_k > 0 with a_k tends to 0, M_k natural with M_k tends to infinity, and M_k/log(1/a_k) tends to 0. For each k let T_k be a stopping time of the data filtration, delta_k a decision measurable with respect to the past at T_k, T_k <= M_k mu1-almost surely, and mu0{delta_k = 1} <= a_k. Then mu1{delta_k = 1} tends to 0.
    Notation:
    - f_th(x) = f0(x) exp(th x - psi(th)); the data filtration at n is generated by X_0, ..., X_n.
- alias: "prop_3_events"
  label: "Proposition 3"
  grade: "side result"
  back_translation: |
    The same iid model, a_k and M_k. If A_k is an event generated by X_0, ..., X_{M_k} with mu0(A_k) <= a_k for every k, then mu1(A_k) tends to 0.
- alias: "prop_3_likelihood_ratio"
  label: "Proposition 3"
  grade: "side result"
  back_translation: |
    X_0, X_1, ... iid with density f_th0 w.r.t. nu under mu0 and with density f_th under mu1; f0 measurable and nonnegative. For every event A generated by X_0, ..., X_n, mu1(A) is the integral over A of prod_{i=0}^{n} exp((th - th0) X_i - (psi(th) - psi(th0))) d mu0.
    Notation:
    - f_th(x) = f0(x) exp(th x - psi(th)).
- alias: "prop_3_change_of_measure"
  label: "Proposition 3"
  grade: "side result"
  back_translation: |
    For any measure m0, measurable density l >= 0 (extended), measurable A and c in [0, infinity]: (l m0)(A) <= c m0(A) + (l m0){l
    > c}.
- alias: "thm_3_first_order"
  label: "Theorem 3"
  grade: "substitute"
  back_translation: |
    Pure real algebra: if W (q1/q) + Wt = 0 and W (q2/q) - Wpsi = 0 then q1 Wpsi = -(q2 Wt).
- alias: "thm_3_printed_sign"
  label: "Theorem 3"
  grade: "substitute"
  back_translation: |
    Under the same two equations, if also q1 Wpsi = q2 Wt, then q2 Wt = 0.
- alias: "eq_12_integrand"
  label: "Equation (12)"
  grade: "side result"
  back_translation: |
    For a variance g2 != 0 and th != 0: -(th^2/2)^{-1} log phi_{0,g2}(th) = th^{-2} log g2 + 1/g2 + th^{-2} log(2 pi).
    Notation:
    - phi_{th,v} is the N(th, v) density.
- alias: "eq_12_min"
  label: "Equation (12)"
  grade: "weaker"
  back_translation: |
    For a, p, g2 > 0: a log(p/a) + p/(p/a) <= a log g2 + p/g2.
- alias: "eq_12"
  label: "Equation (12)"
  grade: "side result"
  back_translation: |
    For reals t != 0, Phib, phib, b with phib/b - Phib != 0: 2 Phib / ((2/t)(phib/b - Phib)) = t (Phib/(phib/b - Phib)).
- alias: "prop_4_run_length"
  label: "Proposition 4"
  grade: "substitute"
  back_translation: |
    mu a probability measure, M >= 1, tau: Omega -> N measurable with tau <= M, rej measurable with tau = M off rej. Then 1 - mu(rej) <= E tau / M.
- alias: "prop_6_info"
  label: "Proposition 6"
  grade: "substitute"
  back_translation: |
    For v != 0 and real th: integral log(phi_{th,2v}/phi_{0,2v}) dN(th, 2v) = th^2/(4v).
    Notation:
    - phi_{th,v} is the N(th, v) density.
- alias: "sec_7_1_fdp"
  label: "Section 7.1, FDR"
  grade: "matched"
  back_translation: |
    Definition. FDP(N0, S) = |N0 n S| / max(|S|, 1) for finite sets of the m hypotheses.
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
    - FDP(N0, S) = |N0 n S|/max(|S|, 1); FDR(c, N0, p, T) = lower integral of 1{T finite} FDP(N0, S(c, p_T)) d mu.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "sec_7_1_fdr"
  label: "Section 7.1, FDR"
  grade: "side result"
  back_translation: |
    Definition. FDR(c, N0, p, T) = lower integral over mu of 1{T finite} FDP(N0, S(c, p_T)).
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
    - FDP(N0, S) = |N0 n S|/max(|S|, 1); FDR(c, N0, p, T) = lower integral of 1{T finite} FDP(N0, S(c, p_T)) d mu.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "sec_7_2_count"
  label: "Section 7.2, BH procedures"
  grade: "matched"
  back_translation: |
    Definition. R(c,q) = the largest k in {0..m} with #{i: q_i <= c_k}
    >= k, for arbitrary thresholds c and values q.
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
- alias: "sec_7_2_rejections"
  label: "Section 7.2, BH procedures"
  grade: "matched"
  back_translation: |
    Definition. S(c,q) = {i: q_i <= c_{R(c,q)}}.
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
- alias: "sec_7_2_card"
  label: "Section 7.2, BH procedures"
  grade: "side result"
  back_translation: |
    If c is nondecreasing on N then |S(c,q)| = R(c,q).
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
- alias: "thm_4"
  label: "Theorem 4"
  grade: "extra hypothesis"
  back_translation: |
    Probability measure mu, m >= 1, a >= 0. P_j measurable with P_j <= 1; measurable events N(i,r) nondecreasing in r; J a fixed set; mu N(i,r) <= a r/m for r in 1..m; and for every i, r and measurable B in R^m, N(i,r) is independent of {(P with coordinate i set to 0) in B}. With c_k = a k/m and q = P: integral of FCP(w) with nc = {(i,r): w in N(i,r)} <= a (1 + |J|/m).
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
    - FCP = #{i in J u S: (i, k_i) in nc}/max(|J u S|, 1), k_i = R if i is rejected and R+1 otherwise; FCR_D = integral over D of FCP with nc = {(i,r): w in N(i,r)}.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "thm_4_deterministic"
  label: "Theorem 4"
  grade: "side result"
  back_translation: |
    c nondecreasing and >= 0, q_i <= 1, nc upward closed in r. Then FCP(q, nc) <= sum_{i not in J} t0(i) + sum_{i in J} (t0(i) + t1(i)), where tv(i) = sum_{r=1}^m r^{-1} 1{|J u S(c, q with q_i := v)| = r and (i,r) in nc}.
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
    - FCP = #{i in J u S: (i, k_i) in nc}/max(|J u S|, 1), k_i = R if i is rejected and R+1 otherwise; FCR_D = integral over D of FCP with nc = {(i,r): w in N(i,r)}.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "thm_4_leave_out_zero"
  label: "Theorem 4"
  grade: "side result"
  back_translation: |
    c nondecreasing and >= 0; if i is in S(c,q) then replacing q_i by 0 leaves both R and S unchanged.
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
- alias: "thm_4_leave_out_one"
  label: "Theorem 4"
  grade: "side result"
  back_translation: |
    If q_i <= 1 and i is not in S(c,q) (any c), then replacing q_i by 1 leaves both R and S unchanged.
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
- alias: "thm_4_fcp"
  label: "Theorem 4"
  grade: "side result"
  back_translation: |
    Definition. FCP(c, J, q, nc) = #{i in J u S(c,q): (i, k_i) in nc} / max(|J u S(c,q)|, 1), k_i = R if rejected, R+1 otherwise.
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
    - FCP = #{i in J u S: (i, k_i) in nc}/max(|J u S|, 1), k_i = R if i is rejected and R+1 otherwise; FCR_D = integral over D of FCP with nc = {(i,r): w in N(i,r)}.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "def_4"
  label: "Definition 4"
  grade: "repair"
  back_translation: |
    Definition. For thresholds c, processes p^1..p^m, a random time T, an index i and r: the event {inf{n: N_n = r} <= T, T < inf{n: N_n exceeds r}, T finite}, where N_n is the number of hypotheses other than i in S(c, p_n with coordinate i set to 0).
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
- alias: "def_4_first_eq"
  label: "Definition 4"
  grade: "side result"
  back_translation: |
    Definition. For a process N of natural numbers and r: the first n >= 0 with N_n = r, infinity if there is none.
- alias: "def_4_first_gt"
  label: "Definition 4"
  grade: "side result"
  back_translation: |
    Definition. For a process N of natural numbers and r: the first n >= 0 with N_n > r, infinity if there is none.
- alias: "def_4_hit"
  label: "Definition 4"
  grade: "side result"
  back_translation: |
    Definition. For a real process p, a random time T and real t: the event {inf{n: p_n <= t} <= T, T finite}.
- alias: "def_4_at_T"
  label: "Definition 4"
  grade: "side result"
  back_translation: |
    If c is nondecreasing and nonnegative, every p^j is nonincreasing in n at every outcome, and r >= 1, then the event of def_4 with r - 1 equals {T finite and R(c, p_T with coordinate i set to 0) = r}.
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
- alias: "thm_5"
  label: "Theorem 5"
  grade: "repair"
  back_translation: |
    Finite measure mu, m >= 1; all p_j adapted; p_i AV for i in N0; I subset of N0; T a stopping time; a in [0,1]; c_k = a k/m. Assume for every i in N0 \ I: sum_{r=1}^m P(B(i,r) | {T finite, p^i_T <= a r/m}) <= 1, B(i,r) = {T finite and R(c, p_T with coordinate i set to 0) = r}. Then FDR(c, N0, p, T) <= a (|N0|/m + |I| (H_m - 1)/m).
    The events B(i,r) are read at time T, not through first hitting times of the count.
    Notation:
    - AV(p): p is an always valid p-value process for (G, mu): [0,1]-valued everywhere, adapted to G, and mu{T finite, p_T <= s} <= s for every G-stopping time T and s in [0,1].
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
    - FDP(N0, S) = |N0 n S|/max(|S|, 1); FDR(c, N0, p, T) = lower integral of 1{T finite} FDP(N0, S(c, p_T)) d mu.
    - H_m = 1 + 1/2 + ... + 1/m.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "thm_5_counterexample"
  label: "Theorem 5"
  grade: "counterexample"
  back_translation: |
    On four equally likely points with U in {1/4, 1/2, 3/4, 1}, m = 2 and a = 1/2, let p^1_n = U for all n and p^2_n = 1 if n = 1 and 0 otherwise, and let T = 1 if U = 1/4 and T = 2 otherwise. Then p^1 is always valid, both processes are adapted, they are independent, T is a stopping time, sum_{r=1}^2 P(L(1, r-1) | H_1(a r/2)) <= 1 with L the event of def_4, and (1/2)(1/2) < FDR(c, {1}, p, T), c_k = a k/2.
    Notation:
    - H_i(t) = {inf{n: p^i_n <= t} <= T, T finite}.
    - FDP(N0, S) = |N0 n S|/max(|S|, 1); FDR(c, N0, p, T) = lower integral of 1{T finite} FDP(N0, S(c, p_T)) d mu.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "thm_5_monotone"
  label: "Theorem 5"
  grade: "repair"
  back_translation: |
    Finite measure mu, m >= 1; all p^j adapted and nonincreasing in n at every outcome; p^i AV for i in N0; I a subset of N0; T a stopping time; a in [0,1]; c_k = a k/m. If for every i in N0 outside I, sum_{r=1}^m P(L(i, r-1) | H_i(a r/m)) <= 1, with L(i, r) the event of def_4, then FDR(c, N0, p, T) <= a (|N0|/m + |I| (H_m - 1)/m).
    Notation:
    - AV(p): p is an always valid p-value process for (G, mu): [0,1]-valued everywhere, adapted to G, and mu{T finite, p_T <= s} <= s for every G-stopping time T and s in [0,1].
    - H_i(t) = {inf{n: p^i_n <= t} <= T, T finite}.
    - FDP(N0, S) = |N0 n S|/max(|S|, 1); FDR(c, N0, p, T) = lower integral of 1{T finite} FDP(N0, S(c, p_T)) d mu.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
    - H_m = 1 + 1/2 + ... + 1/m.
- alias: "thm_5_general"
  label: "Theorem 5"
  grade: "repair"
  back_translation: |
    Same hypotheses, with I any set of hypotheses: FDR <= |N0 \ I| a/m + |N0 n I| a H_m/m.
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
    - FDP(N0, S) = |N0 n S|/max(|S|, 1); FDR(c, N0, p, T) = lower integral of 1{T finite} FDP(N0, S(c, p_T)) d mu.
    - H_m = 1 + 1/2 + ... + 1/m.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "thm_5_empty"
  label: "Theorem 5"
  grade: "repair"
  back_translation: |
    Same setting; if the conditional-sum condition holds for every i in N0, then FDR <= a.
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
    - FDP(N0, S) = |N0 n S|/max(|S|, 1); FDR(c, N0, p, T) = lower integral of 1{T finite} FDP(N0, S(c, p_T)) d mu.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "thm_5_fixed_count"
  label: "Theorem 5"
  grade: "side result"
  back_translation: |
    Same setting without the condition; if there is x with R(c, p_n(w)) = x whenever T(w) = n, then FDR <= a.
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
    - FDP(N0, S) = |N0 n S|/max(|S|, 1); FDR(c, N0, p, T) = lower integral of 1{T finite} FDP(N0, S(c, p_T)) d mu.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "thm_5_leave_one_out"
  label: "Theorem 5"
  grade: "side result"
  back_translation: |
    c nondecreasing and >= 0; if q_i <= c_r then R(c, q with q_i := 0) = r iff R(c,q) = r.
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
- alias: "def_5"
  label: "Definition 5"
  grade: "matched"
  back_translation: |
    Definition. For thresholds c, a set J, processes p^1..p^m, a random time T, an index i, a real v and r: the event {inf{n: N_n = r} <= T, T < inf{n: N_n exceeds r}, T finite}, where N_n is the number of indices other than i in J u S(c, p_n with coordinate i set to v).
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
- alias: "def_5_count"
  label: "Definition 5"
  grade: "matched"
  back_translation: |
    Definition. N_n = |(J u S(c, p_n with coordinate i set to v)) minus {i}|.
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
- alias: "def_5_at_T"
  label: "Definition 5"
  grade: "side result"
  back_translation: |
    If c is nondecreasing and nonnegative, every p^j is nonincreasing in n at every outcome, r >= 1, and either v = 0 or i is in J, then the event of def_5 with r - 1 equals {T finite and |J u S(c, p_T with coordinate i set to v)| = r}.
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
- alias: "thm_6"
  label: "Theorem 6"
  grade: "repair"
  back_translation: |
    Finite measure mu, m >= 1; p_j adapted with p_j <= 1; g_i AV processes; T a stopping time; a in [0,1]; c_k = a k/m; D = {T finite}; q = p_T; N(i,r) = {T finite, g^i_T <= a r/m}. Assume for every i: sum_{r=1}^m P(A(i,0,r) | N(i,r)) <= 1, and for every i in J: sum_{r=1}^m P(A(i,1,r) | N(i,r)) <= 1. Then FCR_D <= a (1 + |J|/m).
    The events A(i,v,r) are read at time T (not through first hitting times), N(i,r) is read at T, and r counts the whole selected set including i.
    Notation:
    - AV(p): p is an always valid p-value process for (G, mu): [0,1]-valued everywhere, adapted to G, and mu{T finite, p_T <= s} <= s for every G-stopping time T and s in [0,1].
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
    - A(i,v,r) = D n {|J u S(c, q with q_i := v)| = r}.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "thm_6_counterexample"
  label: "Theorem 6"
  grade: "counterexample"
  back_translation: |
    On 16 equally likely points, with U1 and U2 independent and uniform on {1/4, 1/2, 3/4, 1}, m = 2, J empty and a = 1/2, let p^1 = g^1 = U1 for all n, p^2 = 1 at n = 0 and 0 afterwards, g^2 = U2 for all n, and T = 0 if U1 = 1/4 and T = 1 otherwise. Then g^1 and g^2 are always valid, p^1 and p^2 are adapted, [0,1]-valued and nonincreasing in n, (p^1, g^1) is independent of (p^2, g^2), T is a stopping time, for each i and v in {0, 1} sum_{r=1}^2 P(W(i, v, r) | G_i(a r/2)) <= 1, and 1/2 < FCR on {T finite}, with c_k = a k/2, where experiment i misses at level k when g^i_T <= a k/2.
    Notation:
    - N^{i,v}_n = |(J u S(c, p_n with coordinate i set to v)) minus {i}|; W(i,v,r) = {inf{n: N^{i,v}_n = r} <= T < inf{n: N^{i,v}_n exceeds r}, T finite}.
    - G_i(t) = {inf{n: g^i_n <= t} <= T, T finite}.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "thm_6_monotone"
  label: "Theorem 6"
  grade: "repair"
  back_translation: |
    Finite measure mu, m >= 1; p^j adapted, at most 1, and nonincreasing in n; g^i AV and nonincreasing in n; T a stopping time; a in [0,1]; c_k = a k/m. If for every i, sum_{r=1}^m P(W(i, 0, r-1) | G_i(a r/m)) <= 1, and for every i in J the same with W(i, 1, r-1), then FCR on {T finite} <= a (1 + |J|/m), where experiment i misses at level k when g^i_T <= a k/m.
    Notation:
    - AV(p): p is an always valid p-value process for (G, mu): [0,1]-valued everywhere, adapted to G, and mu{T finite, p_T <= s} <= s for every G-stopping time T and s in [0,1].
    - N^{i,v}_n = |(J u S(c, p_n with coordinate i set to v)) minus {i}|; W(i,v,r) = {inf{n: N^{i,v}_n = r} <= T < inf{n: N^{i,v}_n exceeds r}, T finite}.
    - G_i(t) = {inf{n: g^i_n <= t} <= T, T finite}.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "thm_6_cond"
  label: "Theorem 6"
  grade: "side result"
  back_translation: |
    Finite measure mu, m >= 1, a >= 0; any set D; random q with q_i <= 1; events N(i,r) nondecreasing in r with D n N(i,r) measurable; A(i,0,r), A(i,1,r) measurable; mu(D n N(i,r)) <= a r/m for r in 1..m; sum_r P(A(i,0,r) | D n N(i,r)) <= 1 for all i and sum_r P(A(i,1,r) | D n N(i,r)) <= 1 for i in J; c_k = a k/m. Then FCR_D <= a (1 + |J|/m).
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
    - A(i,v,r) = D n {|J u S(c, q with q_i := v)| = r}.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "prop_7"
  label: "Proposition 7"
  grade: "matched"
  back_translation: |
    p_i AV for i in N0 (of m hypotheses), T a stopping time, a in [0,1]: mu{exists n: T = n and some i in N0 has p^i_n <= a/m} <= a.
    Notation:
    - AV(p): p is an always valid p-value process for (G, mu): [0,1]-valued everywhere, adapted to G, and mu{T finite, p_T <= s} <= s for every G-stopping time T and s in [0,1].
- alias: "prop_7_count"
  label: "Proposition 7"
  grade: "matched"
  back_translation: |
    Same hypotheses: that probability is <= |N0| a/m.
- alias: "prop_8"
  label: "Proposition 8"
  grade: "matched"
  back_translation: |
    Finite measure mu, m >= 1, p_i AV for i in N0 (others arbitrary), T a stopping time, a in [0,1], thresholds c_k = a k/(m H_m): FDR(c, N0, p, T) <= a. No dependence assumption.
    Notation:
    - AV(p): p is an always valid p-value process for (G, mu): [0,1]-valued everywhere, adapted to G, and mu{T finite, p_T <= s} <= s for every G-stopping time T and s in [0,1].
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
    - FDP(N0, S) = |N0 n S|/max(|S|, 1); FDR(c, N0, p, T) = lower integral of 1{T finite} FDP(N0, S(c, p_T)) d mu.
    - H_m = 1 + 1/2 + ... + 1/m.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "prop_8_step_up"
  label: "Proposition 8"
  grade: "matched"
  back_translation: |
    Same setting with thresholds c_k = b k, b >= 0, b m <= 1: FDR <= |N0| b H_m.
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
    - FDP(N0, S) = |N0 n S|/max(|S|, 1); FDR(c, N0, p, T) = lower integral of 1{T finite} FDP(N0, S(c, p_T)) d mu.
    - H_m = 1 + 1/2 + ... + 1/m.
    - P(E | F) = mu(F n E)/mu(F), 0 when mu(F) = 0.
- alias: "prop_8_bucket"
  label: "Proposition 8"
  grade: "side result"
  back_translation: |
    c nondecreasing, i in S(c,q): 1/R(c,q) <= sum_{j=0}^{m-1} (j+1)^{-1} 1{q_i in B_j}, with B_0 = (-inf, c_1] and B_j = (c_j, c_{j+1}].
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
- alias: "prop_8_per_hypothesis"
  label: "Proposition 8"
  grade: "side result"
  back_translation: |
    Finite measure mu, p AV, T a stopping time, b >= 0, b m <= 1: sum_{j<m} (j+1)^{-1} mu{T finite, p_T in B_j} <= b H_m, with c_k = b k.
    Notation:
    - AV(p): p is an always valid p-value process for (G, mu): [0,1]-valued everywhere, adapted to G, and mu{T finite, p_T <= s} <= s for every G-stopping time T and s in [0,1].
    - H_m = 1 + 1/2 + ... + 1/m.
- alias: "lemma_4"
  label: "Lemma 4"
  grade: "matched"
  back_translation: |
    For real F on N with F(0) = 0 and F(j+1) <= b (j+1) for all j < m (b any real): sum_{j<m} (F(j+1) - F(j))/(j+1) <= b H_m.
    Notation:
    - H_m = 1 + 1/2 + ... + 1/m.
- alias: "lemma_4_abel"
  label: "Lemma 4"
  grade: "side result"
  back_translation: |
    F(0) = 0: sum_{j<m} (F(j+1)-F(j))/(j+1) = sum_{j<m} F(j+1)/((j+1)(j+2)) + F(m)/(m+1).
- alias: "lemma_4_attained"
  label: "Lemma 4"
  grade: "matched"
  back_translation: |
    For any b, m: sum_{j<m} (b(j+1) - b j)/(j+1) = b H_m.
    Notation:
    - H_m = 1 + 1/2 + ... + 1/m.
- alias: "example_1_not_fdr"
  label: "Example 1"
  grade: "counterexample"
  back_translation: |
    For any probability measure, any set N0 of the 4 hypotheses, any processes p^1..p^4 and any random time T, FDR(c, N0, p, T) with c_k = (9/10) k/4 is not equal to 9/10 + ((9/10)/16)(2 - 9(9/10) + 45 (9/10)^2).
    Notation:
    - For thresholds c_k and q in R^m, R(c,q) = max{k in 0..m: k <= #{i: q_i <= c_k}} and S(c,q) = {i: q_i <= c_R}.
    - FDP(N0, S) = |N0 n S|/max(|S|, 1); FDR(c, N0, p, T) = lower integral of 1{T finite} FDP(N0, S(c, p_T)) d mu.
- alias: "example_1_printed"
  label: "Example 1"
  grade: "side result"
  back_translation: |
    The number 9/10 + ((9/10)/16)(2 - 9(9/10) + 45 (9/10)^2) is greater than 1.
- alias: "example_1_fdr"
  label: "Example 1"
  grade: "side result"
  back_translation: |
    For a > 0: a < 9a/8 - 3a^2/16 iff a < 2/3.
- alias: "example_1_cells"
  label: "Example 1"
  grade: "side result"
  back_translation: |
    Polynomial identity in c: 3c + (3/4)(16c^3) + (2/3)(9c^2(1-4c)) + (1/2)(6c^2(1-4c) + 3c(1-4c)^2) = 9(4c)/8 - 3(4c)^2/16.
```

## Proof sketches

Written by the re-derivation reviewer (2026-12-22). The agent that applied the review fixes rewrote
the sketches for Section 3's sequential test, Theorem 1(1), Theorem 1(2), the remark after Theorem 1,
equation (10), Proposition 3, Definitions 4 and 5, Theorems 5 and 6, and Example 1.

```yaml
- label: "Section 3, sequential test"
  sketch: |
    `IsSequentialTest` is a definition: for each level `α` in `(0,1)` a stopping time `T α` and a
    decision `δ α` measurable with respect to the past at `T α`, zero almost surely where `T α` is
    infinite, with `T` nonincreasing and `δ` nondecreasing in `α` at every outcome, and rejection
    probability at most `α`. `pTest_isSequentialTest` and `threshold_isSequentialTest` supply
    instances.
- label: "Definition 1"
  sketch: |
    The definition bounds `P(T < ∞, p_T ≤ s)` at every stopping time. `isAlwaysValidPValue_iff`
    shows this is the same as `P(∃ n, p_n ≤ s) ≤ s`: the forward direction applies the definition
    at the first time `p` drops to `s` (`hittingAfter`), and the converse is set inclusion
    (`IsAnytimeValid.at_randomTime`). `IsAnytimeValid.iInf_le` extends the bound to `inf_n p_n ≤
    s` by bounding at `s + ε` and letting `ε` go to zero.
- label: "Theorem 1(1)"
  sketch: |
    If `p_n ≤ s` then for every `ε > 0` some level below `s + ε` has rejected, so by nesting of
    `δ` the test at level `s + ε` rejects; its size gives `s + ε`, and `ε` goes to zero
    (`seqPValue_anytime_ae`, one null set for all levels). For adaptedness, `{T(α) ≤ n, δ(α) = 1}`
    is known at time `n` because `δ(α)` is measurable at `T(α)`, and `{p_n < s}` is a union of
    such events over rational levels (`measurable_seqPValue`). `isAlwaysValidPValue_iff` turns the
    uniform bound into always validity. `Counterexamples.not_isAnytimeValid_of_ae_nesting` shows
    that a separate null set for each pair of levels is not enough.
- label: "Theorem 1(2)"
  sketch: |
    The test is the first time `p` reaches `α` (`hittingAfter`), a stopping time whose size is the
    uniform-in-time bound. The printed round trip fails: for a fair coin that rejects on heads
    only if `α > 1/2`, the p-value is `1/2` on heads, so the recovered test rejects at level `1/2`
    while the original does not (`Counterexamples.seqPValue_roundtrip_ne`). The recovered time
    lies between `T(α′)` and `T(α)` for `α′ > α` (`pTest_seqPValue_le`, `le_pTest_seqPValue`), so
    the two agree where `T(·)` is right-continuous (`pTest_seqPValue_eq`). The round trip is exact
    for a threshold test with a non-strict threshold (`pTest_mPValue`).
- label: "Remark after Theorem 1"
  sketch: |
    The derived p-value is an infimum over a set that grows with `n`, so it is nonincreasing. If
    another p-value yields the same tests, rejection by time `n` at a level forces the derived
    p-value below that level, which gives minimality (`seqPValue_pTest_le`). A nonincreasing
    p-value is recovered from its test, using levels just above `p_n` (`seqPValue_pTest`), so the
    map to tests is one-to-one. It is not onto: the time at which a nonincreasing process first
    falls to `α` is right-continuous in `α` (`pTest_rightContinuous`), and the coin test of
    Theorem 1(2) jumps at `1/2` (`Counterexamples.rt_not_represented`). Adding right-continuity
    gives the correspondence (`pTest_seqPValue_correspondence`).
- label: "Definition 2"
  sketch: |
    `IsAlwaysValidCI` is the definition: at every parameter and stopping time, the probability
    that the interval at that time excludes the parameter is at most `α`.
- label: "Proposition 1"
  sketch: |
    Non-coverage at `T` means `p^θ_T ≤ α`, so the bound is Definition 1 at level `α`
    (`confSeq_coverage_stopping`). Coverage at all times at once uses the uniform form of always
    validity (`confSeq_coverage_uniform`). The supermartingale version applies `ville_prob`.
- label: "Section 5.2, martingale inequality"
  sketch: |
    The aliases are the library's Ville inequality for nonnegative supermartingales, in
    finite-horizon, infinite-horizon, and probability forms (`ville_finite`, `ville`,
    `ville_prob`).
- label: "Equation (7)"
  sketch: |
    Each density ratio is `exp((θ − θ₀)x − (ψ(θ) − ψ(θ₀)))` where `f₀(x) ≠ 0`, so the product
    depends on the data through the sample mean (`expFam_lr_prod`); `expFam_lr_prod_support` shows
    the printed power of a density ratio fails when the mean is off the support. The ratio process
    is a product of independent factors of mean one, hence a martingale (`expLR_martingale`), and
    integrating over the mixing law keeps it a martingale with mean one (`mixture_martingale`).
- label: "Equation (8)"
  sketch: |
    The test stops at the first time the mixture ratio reaches `1/α`; larger `α` gives an earlier
    time, and `ville_prob` bounds the size by `α`. Its p-value is one over the running maximum of
    the ratio, truncated at one (`seqPValue_threshold`), which is always valid for any nonnegative
    supermartingale with initial mean at most one (`mPValue_isAlwaysValid`).
- label: "Equation (9)"
  sketch: |
    `thresholdδ` is the definition of the decision: reject if the threshold is ever reached.
- label: "Section 5.2, power one"
  sketch: |
    Only the normal mixture is proved. By the strong law (`IsIIDNormal.tendsto_sampleMean`) the
    sample mean tends to the true value, and the closed-form statistic then exceeds `1/α`, using
    `x ≤ exp x` for an explicit lower bound (`exists_nat_normalMixLR_ge`). General exponential
    families are not covered.
- label: "Equation (10)"
  sketch: |
    Not formalized: the run-length limit that eq. (10) states is cited and not proved.
    `expFamInfo` defines the information number with the derivative of `ψ` passed as an argument.
    For normal data algebra gives `(m − m₀)²/(2v)`, and `normal_kl` shows that it equals the
    expected log likelihood ratio by integrating a linear function under the Gaussian.
- label: "Section 5.4, normal mixture mSPRT"
  sketch: |
    The mixture integral is a Gaussian integral with a closed form (`normal_mixture_closed_form`),
    so the statistic is a mixture martingale and Ville bounds the size. Solving `Λ_n ≥ 1/α` for
    the sample mean gives the radius (`one_div_le_normalMixLR_iff`), which yields the confidence
    sequence; `mem_normal_confSeq_iff` writes the sequence of Proposition 1 as the intersection of
    these intervals over past times.
- label: "Section 6.1, two-stream normal p-values"
  sketch: |
    At a fixed average mean the pair likelihood ratio equals that of the difference, which is
    normal with mean `θ` and variance `2σ²` (`twoSample_lr`). The differences form an i.i.d.
    normal sequence (`IsTwoStreamNormal.diff`), so size and confidence sequence follow from the
    one-sample normal results, uniformly in the average mean.
- label: "Equation (22)"
  sketch: |
    The product over pairs of the two-stream likelihood ratio equals the product of normal ratios
    for the differences, so the statistic depends on the data only through the mean difference
    (`twoSample_lr_prod`).
- label: "Proposition 2"
  sketch: |
    Convergence in probability of `T/log(1/α)` is assumed rather than cited. The truncated
    run-length over `M` is at most `(E T / L)(L / M)`, which vanishes when `M/L` diverges. Power
    tends to one because `{T > M}` eventually lies in the event that `T/L` is more than one from
    its limit (`tendsto_runLength_power`).
- label: "Proposition 3"
  sketch: |
    On events determined by the first `M` observations the law under `θ` has the product
    likelihood ratio `ℓ_M` as its density (`IsIIDExpFam.measure_eq_withDensity`). Splitting on
    whether `ℓ_M` exceeds `c` gives `P_θ(A) ≤ cα + P_θ(ℓ_M > c)` (`withDensity_le_mul_add`). By
    the strong law `log ℓ_M` is about `M` times the information number, so with `log c` slightly
    larger than that the second term tends to zero, and the first does because `M/log(1/α) → 0`
    (`tendsto_power_zero`). For a decision rule with `T ≤ M` the rejection event is determined by
    the first `M` observations up to a null set (`tendsto_power_zero_of_rules`).
- label: "Theorem 3"
  sketch: |
    Only algebra on the first-order conditions is proved. From the two stationarity equations the
    corrected ratio carries a minus sign (`conjugate_firstOrder`), and the printed ratio then
    forces `∂q/∂γ₂ · E[wθ] = 0` (`conjugate_printed_sign`), so it fails whenever that product is
    nonzero, as for an asymmetric weight. The limit is not proved.
- label: "Equation (12)"
  sketch: |
    For a normal mixing density, `−I(θ,0)⁻¹ log h_γ(θ)` is computed directly
    (`neg_inv_info_mul_log_pdf`). The resulting objective `a log γ² + p/γ²` is minimized at `p/a`
    by `log x ≤ x − 1` (`mixObjective_min`), and `mixture_ratio_eq` rewrites that ratio in the
    printed form. The two Gaussian integrals are not proved in Lean.
- label: "Proposition 4"
  sketch: |
    Only one inequality is proved: a truncated test that stops early only to reject has run-length
    `M` on non-rejection, so relative run-length is at least the type II error
    (`relRunLength_ge_typeII`).
- label: "Proposition 6"
  sketch: |
    Only the two-stream information number is proved, `θ²/(4σ²)`, from the normal formula with
    variance `2σ²` (`twoStream_info`); the printed constant uses half that variance.
- label: "Section 7.1, FDR"
  sketch: |
    `fdp` and `stepUpFDR` are definitions, with denominator `max(|S|, 1)` and expectation over `{T
    < ∞}`.
- label: "Section 7.2, BH procedures"
  sketch: |
    The step-up count is the largest `k` with at least `k` values at or below the `k`th threshold.
    For monotone thresholds the rejection set has exactly that many elements, because the count at
    the chosen threshold would otherwise qualify a larger `k` (`stepUp_card`).
- label: "Theorem 4"
  sketch: |
    A pointwise bound replaces the paper's maximum over `ρ`: the step-up set equals the one with
    `p_i` set to 0 if `i` is rejected and to 1 if not (`stepUpRej_update_zero`,
    `stepUpRej_update_one`), and non-coverage events are nested in the level (`fcp_le`).
    Integrating, independence of the miss event from the other p-values makes each conditional
    probability at most the unconditional one, and the selection-count events for different `r`
    are disjoint (`fcr_fixed_horizon`). Independence is a hypothesis the statement in the paper
    does not mention.
- label: "Definition 4"
  sketch: |
    `looWindow` is the event that `T` is finite, that the first time exactly `r` hypotheses other
    than `i` are rejected with `p_i` set to 0 is at most `T`, and that the first time more than
    `r` are is after `T`. For p-values nonincreasing in `n` the count is nondecreasing, so the
    event says that the count at `T` is `r`, and with `r − 1` it is the event that `r` hypotheses
    are rejected at `T`, `i` included (`looWindow_eq_hitCountZero`).
- label: "Theorem 5"
  sketch: |
    The printed bound fails for p-values that are not monotone. With one uniform null and one
    non-null whose p-values are `0, 1, 0, …`, the hitting-time events satisfy condition (14) at a
    stopping time where the FDR is `3/8` against a bound of `1/4`
    (`Counterexamples.thm5_hitting_fails`). With the events read at `T`, leaving out a null
    outside `I` turns `1/R` into `1/r` on `{p_i ≤ c_r, count = r}`, and `P(p_i ≤ c_r) ≤ αr/m` with
    conditional probabilities summing to at most one gives `α/m` each
    (`sum_inv_mul_measure_inter_le`). Nulls in `I` use the bucket bound of BH under arbitrary
    dependence, giving `α H_m/m` (`stepUp_bucket_bound`, `hitBucket_sum_le`). For nonincreasing
    p-values the two kinds of event agree (`bhi_fdr_hitting`). No independence is used.
- label: "Definition 5"
  sketch: |
    `othersWindow` is the event of Definition 4 for the count of experiments other than `i` in `J`
    or in the step-up set with `p_i` replaced by `v`. For nonincreasing p-values, with `v = 0` or
    `i ∈ J`, the event with `r − 1` says that `r` experiments are selected at `T`, `i` included
    (`othersWindow_eq_selCountEvent`).
- label: "Theorem 6"
  sketch: |
    With the printed `r` the theorem is false. For `m = 2` and `J` empty each printed sum is one
    probability, so the conditions hold at every stopping time, and one null, one non-null, and a
    time chosen from the null's p-value give FCR `9/16` at `α = 1/2`
    (`Counterexamples.thm6_printed_fails`). For the repair, the pointwise bound of Theorem 4
    splits the false coverage proportion into terms with `p_i` set to 0 and, for `i ∈ J`, to 1.
    The conditional sums, with `r − 1` others and events read at `T`, and always validity of the
    true-parameter p-values give `α/m` per term (`fcr_le_of_cond`, `fcr_sequential`).
    `fcr_hitting` replaces the events at `T` by the hitting-time events for nonincreasing
    p-values.
- label: "Proposition 7"
  sketch: |
    A false rejection at `T` is a union over nulls of `{p^i_T ≤ α/m}`, each of probability at most
    `α/m` by always validity (`bonferroni_fwer`, `bonferroni_fwer_le`).
- label: "Proposition 8"
  sketch: |
    For a rejected `i`, `1/R` is at most the sum over threshold buckets of `1{p_i in bucket
    j}/(j+1)` (`stepUp_bucket_bound`). At the stopping time the bucket probabilities are
    increments of a function bounded by `βk`, and summation by parts gives `β H_m` per null
    (`hitBucket_sum_le`, `sum_sub_div_le_harmonic`). Taking `β = α/(m H_m)` gives the result under
    any dependence.
- label: "Lemma 4"
  sketch: |
    Summation by parts rewrites `∑ (F_k − F_{k−1})/k` as `∑ F_k/(k(k+1)) + F_m/(m+1)`
    (`sum_sub_div_eq_abel`), and `F_k ≤ βk` gives the harmonic bound. The discrete form needs no
    density.
- label: "Example 1"
  sketch: |
    An FDR is at most one (`stepUpFDR_le_one`), and the printed value at `α = 9/10` exceeds one,
    so it is not the FDR of BH-I in any experiment (`printed_example_ne_fdr`). The other aliases
    are arithmetic: the cell values found by hand add to `9α/8 − 3α²/16`, which exceeds `α` if and
    only if `α < 2/3`. That this is the FDR of the example is checked by exact enumeration in the
    Python mirror, not in Lean.
```

## Verification

- **Lean.** `scripts/lake-locked.sh build ExperimentLib.Papers.JohariKoomenPekelisWalsh.Paper` passes.
  `scripts/axcheck.sh JohariKoomenPekelisWalsh` passes on 161 aliases: standard axioms only, none
  flagged vacuous, no sequence label without a witness.
- **Mirror.** 80 tests pass. Theorems 5 and 6, Example 1, and the Bernoulli counterexample to Theorem
  2 at small horizons use exact arithmetic. The normal counterexample to Theorem 2, Lemma 2, and the
  binary rule use floats.
- **Review.** A re-derivation from the LaTeX and a separate back-translation of the Lean, both by
  agents (2026-12-22). The findings they added (1 for normal data, 2, 8, 13, and 14, and the size of
  the error in 5) were rederived by the agent that applied the fixes, and most were
  checked again separately (the binary rule, Lemma 2's limit, and Theorems 2, 5, and 6). A separate
  reader checked the statements of the Lean added in that step, and their grades, against the outline.
- **Not checked.** The cited limit theorems were not read. The figures and
  simulations of Sections 5.6 and 6.2 were not reproduced. The boundary attributed to Robbins (1970) in Section 5.6 looks
  as if it lacks a square root inside the logarithm; it is only suspected, since that source was not
  read, and the printed boundary is conservative.
