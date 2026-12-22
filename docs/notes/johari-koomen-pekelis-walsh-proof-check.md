# Proof check: Johari, Koomen, Pekelis & Walsh, "Always Valid Inference: Continuous Monitoring of A/B Tests" (arXiv:1512.04922)

Lean: `ExperimentLib/Papers/JohariKoomenPekelisWalsh/` (namespace
`ExperimentLib.JohariKoomenPekelisWalsh`). Sorry-free; `#print axioms` on all 109 aliases in
`Paper.lean` shows only `propext`, `Classical.choice`, and `Quot.sound`. Built by the
`ExperimentLib.Papers.JohariKoomenPekelisWalsh.+` glob in `lakefile.toml`. `Paper.lean`
indexes the numbered results by the paper's numbering. Python mirror:
`tests/test_exact_johari_koomen_pekelis_walsh.py` (exact `Fraction` enumeration of Bernoulli mSPRT
path spaces, the step-up procedures, Example 1, and small FCR examples; floats and numerical
integration for the normal mixture and the asymptotic lemmas; 59 tests pass).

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

The always valid layer of the paper is correct, apart from the last sentence of Theorem 1(2).
Ville's inequality makes any nonnegative
supermartingale with mean at most one into a test of size `α` at threshold `1/α`. The mixture
likelihood ratio of eq. (7) is a nonnegative martingale with mean one for any exponential family
and any mixing distribution, so the mSPRT of eqs. (8)–(9) has size at most `α`, its p-value
`1/max(1, max_{k ≤ n} Λ_k)` is always valid, and inverting it gives always valid confidence
sequences (Proposition 1). For the normal mixture all of this holds in closed form, with power
one. Theorem 1(1), Propositions 7 and 8 (Bonferroni and BH-G at any stopping time), and Theorem 5
(with its events read at `T`) are proved as stated, and Theorems 4 and 6 are proved with the
readings below.

The errors are in the efficiency results of Section 5 and Appendices A and B, plus slips
elsewhere. I found one major error, five moderate ones, several minor ones, and some nits:

1. **Theorem 2 is false with Definition 3's infimum over `θ` (major).** For Bernoulli data the
   rule that also stops once rejection by `M` is impossible has the same power everywhere and
   about 0.43 times the run-length near the null. The proof bounds the ratio at one `θ₁`, which
   gives only "no uniform improvement".
2. **Proposition 5 inherits that gap (moderate).** It is proved by reduction to Theorem 2, so its
   infimum reading is unproved; for normal data the question is open.
3. **Proposition 4 is false when `M = c log(1/α)` (moderate).** The ratio of average run-lengths
   stays above a positive constant; the proof's `o(1)` steps need `M/log(1/α) → ∞`.
4. **Lemma 3 is false in its stated regime (moderate),** and also mislabels type II error as
   power, prints `Φ` for `1 − Φ`, and drops `φ(0)`.
5. **Lemma 2's proof gives an error of order `εM`, not `o(1)`; Theorem 3 needs `o(1)`
   (moderate).** Theorem 3's conjugate display also has the wrong sign (minor).
6. **The proofs of Theorems 4 and 6 claim that a maximum over `ρ` is attained at `ρ = 0` or
   `ρ = 1`. It is not, even for independent p-values (moderate).** Both theorems survive by a
   pointwise bound.
7. **Minor:** Theorem 6's conditions print `r` where the proof uses `r − 1`; Theorem 1(2)'s round
   trip fails at jumps; Example 1's FDR formula is wrong (the printed value exceeds one); in
   Proposition 6, `b` needs `4σ²`; Lemma 1's `λ` cannot be uniform in `ε`.
8. **Nits** in eq. (7), eq. (22), §7.1, Definition 4, and several proof displays.

Remarks: Definition 1 leaves `p_∞` undefined; Theorem 1(1) needs the nesting of Section 3 off one
null set; Theorem 5's proof needs the BH count nondecreasing in `n`; Lemma 4's proof makes a
false but unneeded boundedness claim; v3 does not print the normal-mixture closed form.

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
        evidence: "The proof needs the sets between T_r and T_r^+ to be disjoint and to cover every value of T."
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
        evidence: "The proof of Theorem 6 and condition (14) of Theorem 5 use r - 1 (note, finding 8)."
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
  family `(T(α), δ(α))`, `α ∈ (0,1)`, nested at every sample point, with size at most `α`
  (`IsSequentialTest`). Stopping-time measurability is a separate hypothesis, and
  `seqPValue_anytime_ae` takes the nesting off one null set.
- Ville's inequality is derived from Mathlib's optional stopping theorem (now `Probability/Martingale/Ville.lean`, which uses PaperLib's `Supermartingale.mul_measure_exists_ge_le`). Mixtures
  of nonnegative mean-one martingales are martingales by Fubini, for any probability measure `H`
  on the parameters (`mixture_martingale`).
- Exponential families have densities `f₀(x) exp(θx − ψ(θ))` with respect to a reference measure,
  on any parameter set where they normalize; the data are iid under `θ₀` (`IsIIDExpFam`). Normal
  data are `IsIIDNormal`, and two streams are `IsTwoStreamNormal`.
- Multiple testing works with the vector of p-values at a stopping time. The step-up procedure
  takes thresholds `c_k` (`stepUpR`, `stepUpRej`), with `c_k = αk/m` for BH-I and
  `c_k = αk/(m H_m)` for BH-G, and the FDR is `E[FDP; T < ∞]`. Theorem 5's condition (14) and
  Theorem 6's conditions (16)–(17) are hypotheses. In Theorem 4 non-coverage is a set of pairs
  `(i, r)`, "the level-`(1 − αr/m)` interval of `i` misses", nested in `r`, with probability at
  most `αr/m`, and independent of the other experiments' p-values.
- Section 5 and Appendices A and B are formalized only in their exact steps: the information
  number, the change of measure behind Proposition 3, `ρ ≥ 1 − ν` for truncated tests, the
  minimization behind eq. (12), the conjugate first-order conditions of Theorem 3, and
  Proposition 2 from eq. (10) taken as hypotheses (`Efficiency.lean`).

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §3 | sequential test | definition | `IsSequentialTest` |
| Definition 1 | always valid p-value | correct (remark: `p_∞`) | `IsAlwaysValidPValue`, `isAlwaysValidPValue_iff`, `IsAnytimeValid.at_randomTime`, `IsAnytimeValid.iInf_le` |
| Theorem 1(1) | `inf {α : T(α) ≤ n, δ(α) = 1}` is always valid | correct (remark: nesting) | `seqPValue_isAlwaysValid`, `seqPValue_anytime`, `seqPValue_anytime_ae`; `Counterexamples.not_isAnytimeValid_of_ae_nesting` |
| Theorem 1(2) | `(T̃, δ̃)` is a sequential test; round trip | corrected (finding 9) | `pTest_isSequentialTest`, `Counterexamples.seqPValue_roundtrip_ne`, `pTest_seqPValue_le`, `le_pTest_seqPValue`, `pTest_mPValue` |
| Remark after Theorem 1 | monotone, minimal, one-to-one | correct (remark) | `seqPValue_anti`, `seqPValue_pTest_le`, `seqPValue_pTest` |
| Definition 2, Proposition 1 | always valid CIs by inversion | correct | `IsAlwaysValidCI`, `confSeq_isAlwaysValidCI`, `confSeq_coverage_stopping`, `confSeq_coverage_uniform`, `supermartingale_confSeq` |
| §5.2 | "standard martingale techniques" | correct (Ville) | `ville`, `ville_finite`, `ville_prob` |
| Eq. (7) | mixture likelihood ratio, a martingale | correct (nit) | `expFam_lr_prod`, `expFam_lr_prod_support`, `expFam_ratio_pow`, `expLR_martingale`, `expFam_mixture_martingale`, `mixture_martingale`, `prodProc_martingale` |
| Eqs. (8)–(9) | mSPRT has size `α`; its p-value | correct | `thresholdT`, `thresholdδ`, `threshold_isSequentialTest`, `expFam_msprt_typeI`, `mixture_typeI`, `seqPValue_threshold`, `expFam_pValue_isAlwaysValid`, `mPValue_isAlwaysValid` |
| §5.2 | power one | partial: normal mixture | `normalMixLR_power_one`, `normalMixLR_power_one_measure`, `exists_nat_normalMixLR_ge` |
| Eq. (10) | `T^H(α)/log(1/α) → I⁻¹` (cited) | partial: `I` only | `expFamInfo`, `expFamInfo_normal_mean`, `normal_kl` |
| §5.4 | normal mixture in closed form | correct (not printed in v3) | `normal_mixture_closed_form`, `normalMixLR_martingale`, `normalMixLR_typeI`, `normalPValue_isAlwaysValid`, `one_div_le_normalMixLR_iff`, `normal_confSeq_closedForm`, `normal_confSeq_alwaysValid` |
| §6.1 | two-stream normal p-values | correct | `twoSample_lr`, `IsTwoStreamNormal.diff`, `twoStream_typeI`, `twoStream_confSeq` |
| Eq. (22) | two-stream statistic | correct (nit) | `twoSample_lr_prod` |
| Proposition 2 | aggressive users | conditional on eq. (10) | `tendsto_runLength_power` |
| Proposition 3 | conservative users | partial: exact step | `withDensity_le_mul_add` |
| Definition 3, Theorem 2 | relative efficiency `→ 1` | false (finding 1) | not formalized; Python enumeration |
| Eq. (11), Theorem 3 | optimal mixing distribution | gap, sign (findings 5, 6) | `conjugate_firstOrder`, `conjugate_printed_sign` |
| Eq. (12) | `γ*²` for normal data | correct | `neg_inv_info_mul_log_pdf`, `mixObjective_min`, `mixture_ratio_eq` |
| Proposition 4 | `E ρ*/E ρ_f → 0` | false (finding 3) | `relRunLength_ge_typeII`, `withDensity_le_mul_add`; Python bounds |
| Proposition 5 | two-stream efficiency | gap (finding 2) | not formalized |
| Proposition 6 | two-stream `γ*²` | `b` needs `4σ²` (finding 11) | `twoStream_info` |
| Lemma 1 | exponential convergence | quantifiers (finding 12) | not formalized; Python |
| Lemma 2 | `Mρ` to `o(1)` | proof gives `O(εM)` (finding 5) | not formalized |
| Lemma 3 | average power asymptotics | false (finding 4) | not formalized; Python |
| Eq. (20) | Lai & Siegmund (1979, eq. 67) | cited | not formalized |
| §7.1 | FDR | correct (nit) | `fdp`, `stepUpFDR` |
| §7.2 | BH-I, BH-G | definitions | `stepUpR`, `stepUpRej`, `stepUp_card` |
| Theorem 4 | fixed-horizon FCR `≤ α(1 + j/m)` | conditional: proved with independence of the p-values, which the printed statement leaves out; false proof step (finding 7) | `fcr_fixed_horizon`, `fcp_le`, `stepUpRej_update_zero`, `stepUpRej_update_one`, `fcp` |
| Definition 4 | leave-one-out stopping times | corrected to the others-only count (nit) | `hitCountZero` |
| Theorem 5 | BH-I FDR at stopping times | partial: proved with the events read at `T`; the paper's stopping-time events agree only when the p-values are nonincreasing (remark) | `bhi_fdr_sequential'`, `bhi_fdr_sequential`, `bhi_fdr_of_cond`, `bhi_fdr_fixed_count`, `stepUpR_update_zero_iff` |
| Definition 5 | counts with `p^i ∈ {0, 1}` | definition | `selCountEvent` |
| Theorem 6 | sequential FCR | corrected to `r − 1`, the printed `r` is unchecked; false proof step (findings 7, 8) | `fcr_sequential`, `fcr_le_of_cond` |
| Proposition 7 | Bonferroni at any stopping time | correct | `bonferroni_fwer_le`, `bonferroni_fwer` |
| Proposition 8 | BH-G at any stopping time | correct (nits in proof) | `bhg_fdr`, `stepUp_fdr`, `stepUp_bucket_bound`, `hitBucket_sum_le` |
| Lemma 4 | the `H_m` bound | correct (remark) | `sum_sub_div_le_harmonic`, `sum_sub_div_eq_abel`, `sum_linear_sub_div_eq_harmonic` |
| Example 1 | BH-I does not commute | corrected (finding 10) | `printed_example_fdr_gt_one`, `lt_example_fdr_iff`, `example_fdr_cell_sum` |

Non-vacuity: `Counterexamples.rt_isSequentialTest` (the Theorem 1(2) coin test is a sequential
test that never gives up), `Counterexamples.ae_nested`, `exists_isIIDNormal`,
`exists_isTwoStreamNormal`, `exists_isIIDExpFam`, and `expFam_normal_norm` (the normal family is
normalized at every `θ`).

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
counterexample is consistent with it. For normal data curtailment never triggers, since
rejection by `M` stays possible on every path, so this counterexample does not apply; I suspect,
from a large-deviation heuristic, that the infimum reading may hold for normal data, but I have
not shown it. Not formalized (asymptotic, on cited results); verified by hand and by enumeration.

### 2. Proposition 5 inherits Theorem 2's gap (moderate)

Appendix B (`journal_supp_abtests.tex` l.7–17) defines two-stream efficiency with the infimum over
`θ ≠ θ₀` and `μ`, and proves Proposition 5 by "The result follows by Theorem 2". Fixing `μ` is a
sound reduction to one-sample normal data with variance `2σ²`, but Theorem 2's proof gives only the
supremum reading, so the infimum reading of Proposition 5 is unproved. Finding 1 does not carry
over to normal data, so whether Proposition 5 holds is open. Not formalized.

### 3. Proposition 4 is false when `M = c log(1/α)` (moderate)

Proposition 4 (`journal_optimality_revised.tex` l.206–210) takes `G = N(0, τ²)`,
`H = N(0, γ*²)`, and the fixed-horizon sample size `n*` with the same average power, and claims
`E_G ρ*/E_G ρ_f → 0` when `M = O(log(1/α))`. Write `L = log(1/α)` and take unit variance and
`M = cL`. A truncated test that stops early only to reject runs to `M` whenever it does not
reject, so `ρ(θ) ≥ 1 − ν(θ)` (`relRunLength_ge_typeII`). By a change of measure
(`withDensity_le_mul_add` with `c = α^{−1/2}`), any size-`α` test on `M` observations has power at
most `√α + P_θ(log ℓ_M > L/2)`, which tends to `1{θ² > 1/c}`. So `E_G ρ* ≥ P_G(θ² ≤ 1/c) − o(1)`.
The two-sided `z`-test on `2M` observations already has at least that average power, so
`n* ≤ 2M` and `E_G ρ_f ≤ 2`. The ratio stays above `P_G(θ² ≤ 1/c)/2 > 0`. The mirror checks the
finite-`α` bounds (ratio above 0.15 for `c = 0.5, 1, 4` and `α` from `10⁻⁶` to `10⁻³⁰⁰`).

The proof (`journal_supp_optimality.tex` l.133–175) uses
`P_G(Ā) ∼ (2√2/τ)(L/M)^{1/2} = o(1)` and `E_G(1_A θ⁻²) L = o(M)`, both of which need
`M/L → ∞`: the aggressive regime of Proposition 2, where `ρ → 0` at every `θ` anyway. It also
needs `ρ_f` bounded below, where it writes `ρ_f = O(1)`, and Term 1's factor `4` (l.150) should be
`2`, as in eq. (12). I did not check whether the mSPRT still beats the fixed-horizon test by a
constant factor in this regime. Formalized: the two exact steps; the limit is not.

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
4's proof, which carries the same regime error. Not formalized.

### 5. Lemma 2's error is `O(εM)`, not `o(1)`; Theorem 3 needs `o(1)` (moderate)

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
(`journal_supp_optimality.tex` l.128) works with `Mρ`. I
suspect the true error in Lemma 2 is `O(1)`, from `θ` near the boundary of `A`, where `T^H(α)` and
`M` differ by `O(√M)` on a `G`-set of mass `O(M^{−1/2})`. Whether that error depends on `γ` I have
not checked, so Theorem 3's conclusion may or may not survive. Not formalized beyond finding 6.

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

### 8. Theorem 6's conditions print `r` where the proof uses `r − 1` (minor)

Conditions (16)–(17) (`journal_multiple.tex` l.131–132) use
`(T_r)^{−i,J}_v ≤ T < (T_r^+)^{−i,J}_v`, "`r` experiments other than `i` are selected". The proof
(`journal_supp_multiple.tex` l.173–186) uses `(T_{r−1})^{−i,J}_v`, as does condition (14) of
Theorem 5. `fcr_sequential` states the conditions with `r − 1`. I did not check whether the
theorem holds with the printed conditions.

### 9. Theorem 1(2): the round trip fails at jumps (minor)

The last sentence of Theorem 1(2) (`journal_always_valid.tex` l.28) says that if `p` comes from
part (1) and `T = ∞` whenever `δ = 0`, then `(T̃(α), δ̃(α)) = (T(α), δ(α))`. Counterexample
(`Counterexamples.seqPValue_roundtrip_ne`): a fair coin, with `T(α) = 1` and `δ(α) = 1` on heads if
`α > 1/2`, and `T(α) = ∞`, `δ(α) = 0` otherwise. This is a sequential test that never gives up
(`rt_isSequentialTest`). Its p-value is `1/2` on heads at `n = 1`, so `T̃(1/2) = 1` on heads while
`T(1/2) = ∞`. Repair: `δ(α) = 1` gives `T̃(α) ≤ T(α)`, and `T(α′) ≤ T̃(α)` for `α < α′ < 1`
(`pTest_seqPValue_le`, `le_pTest_seqPValue`), so `T̃ = T` wherever `α ↦ T(α)` is right-continuous.
For the mSPRT the round trip is exact because its threshold is not strict (`pTest_mPValue`). The
remark after the theorem (l.42) then gives a one-to-one correspondence between monotone always
valid p-values and tests that never give up; it is onto the right-continuous tests only.

### 10. Example 1's FDR formula is wrong (minor)

Example 1 (`journal_supp_multiple.tex` l.88–90) claims that BH at its stopping time has FDR
`α + (α/16)(2 − 9α + 45α²) > α` for all `α ∈ (0,1)`. The printed value exceeds one at `α = 9/10`
(`printed_example_fdr_gt_one`). Exact enumeration (mirror, and by hand) gives `P(T = 1) = 3α/4` and
`FDR = 9α/8 − 3α²/16` (`example_fdr_cell_sum` adds the cells), which exceeds `α` only when
`α < 2/3` (`lt_example_fdr_iff`). The example still shows that BH-I does not commute with
always validity. Also "`p_{2,n} = 0` for `n ≥ 2`" should be `p_{4,n}` (the non-null), and
"`p_{1,1} ∼ U(0,1)`" should be `p_{i,1}`, independent for `i ≤ 3` (nits).

### 11. Proposition 6: `b` needs `4σ²` (minor)

Proposition 6 (`journal_supp_abtests.tex` l.20–25) prints `b = (2σ² log(1/α)/(Mτ²))^{1/2}`. The
pair differences have variance `2σ²`, so `I(θ, 0) = θ²/(4σ²)` (`twoStream_info`; the mirror checks
the KL divergence numerically) and `b = (4σ² log(1/α)/(Mτ²))^{1/2}` with `M` counting pairs. The
proof, "immediate from Theorem 3", also inherits finding 5. Not formalized beyond `I`.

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

### 13. Nits

- Eq. (7): the printed `(f_θ(S_n)/f_θ₀(S_n))^n` reads `0/0` when the sample mean is outside the
  support, as for Bernoulli data; the exponential form is meant (`expFam_lr_prod_support`).
- Eq. (22) (`journal_supp_abtests.tex` l.4–7): the test rejects when the statistic "ever exceeds
  `α`"; `α⁻¹` is meant. It also writes `f̃` for the normal density of the differences.
- §7.1 (`journal_multiple.tex` l.20): the FDR denominator `#{…} ∧ 1` should be `max(#{…}, 1)`.
- Definition 4 (`journal_multiple.tex` l.71) defines `(S^BH_n)^{−i}_0` as the BH-I rejections with
  `p^i_n = 0`, which include `i`. The proof of Theorem 5 (`journal_supp_multiple.tex` l.69–72) and
  the example after the theorem (`journal_multiple.tex` l.94–99, "1 if `r = x`") count only the
  other experiments, and so does `hitCountZero`.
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
- **Theorem 5** is stated with the stopping-time events `(T_{r−1})^{−i}_0 ≤ T < (T^+_{r−1})^{−i}_0`.
  The proof's claim that the sets `{T_r ≤ T < T_r^+}` are disjoint and cover every value of `T`
  (`journal_supp_multiple.tex` l.62–64) needs the BH count nondecreasing in `n`, which holds for
  nonincreasing p-values such as
  those of Theorem 1(1). Lean states the theorem with the events at `T`, which agree with the
  paper's in that case, and once condition (14) is assumed the proof needs no independence.
- **Lemma 4**'s proof (`journal_supp_multiple.tex` l.32–35) says the functions in `𝓕` are bounded; `f(x) = (1 − x)^{−1/2}/2` is
  in `𝓕` and unbounded, but boundedness is not needed. The constraint `0 ≤ F_j ≤ kα/m` has `j` for
  `k`. The density assumption is also unnecessary: the discrete form (`sum_sub_div_le_harmonic`) covers any
  super-uniform distribution, atoms included.
- **§5.4**: v3 does not print the normal-mixture closed form
  `Λ_n = √(σ²/(σ² + nτ²)) exp(n²τ²(s_n − θ₀)²/(2σ²(σ² + nτ²)))` or the confidence-sequence radius
  `(2σ²(σ² + nτ²)/(n²τ²)) log(√((σ² + nτ²)/σ²)/α)`; both are proved in Lean.

## Not formalized

- Eqs. (1)–(2), the fixed-horizon definitions; Definitions 1 and 2 at a deterministic time cover
  them.
- Definition 3, Theorem 2, Theorem 3 as a limit, Lemmas 1–3, Propositions 2–6 as limits, eq. (10)
  as a limit, eq. (11), and eq. (20). They rest on cited limit theorems that the library does not
  have: Pollak & Siegmund (1975), Lai & Siegmund (1977, 1979), Lai & Wang (1994), and Hoeffding
  (1960). The exact steps are in `Efficiency.lean`. Findings 1–6, 11, and 12 about these results
  were checked by hand, and all but finding 2 also in the mirror.
- Power one for a general exponential family (Robbins & Siegmund 1974); only the normal mixture is
  proved.
- The binary-data normal approximation of §6.1 and the empirical Sections 5.6 and 6.2.
- The q-values of Appendix C.2; the mirror checks that thresholding them at `α` reproduces the
  Bonferroni, BH-I, and BH-G rejections.
