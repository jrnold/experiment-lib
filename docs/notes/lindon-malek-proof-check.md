# Proof check: Lindon & Malek, "Anytime-Valid Inference for Multinomial Count Data" (arXiv:2011.03567)

Lean: `ExperimentLib/Papers/LindonMalek/` (namespace `ExperimentLib.LindonMalek`).
Sorry-free; the axiom check on all 70 `paper_result` and 25 `paper_witness` aliases in
`Paper.lean` shows only `propext`, `Classical.choice`, and `Quot.sound`. Built by the `ExperimentLib.Papers.LindonMalek.+` glob
in `lakefile.toml`. `Paper.lean` indexes the numbered results by the paper's numbering. Python
mirror: `tests/test_exact_lindon_malek.py` (exact `Fraction` enumeration of the Bayes factor, its
martingale property, Ville's bound, the p-value, and the confidence sequences on small path
spaces; floats, numerical integration, or seeded simulation for Theorem 2.3, Theorem 4.1, program
(14), and the simulation settings; 42 tests pass). Ville's inequality and the always valid p-value are reused from the
Johari, Koomen, Pekelis & Walsh formalization (`Probability.Martingale.ville_prob`,
`ville_real`, `mPValue`, `IsAlwaysValidPValue`).

Read from: LaTeX source. The 2026-12-24 backfill of the outline below read
`~/data/experiment-lib/papers/2011.03567/src/example_paper.tex` (v2) on that date. The original
check also read the LaTeX source, as the next paragraph records.

Source: arXiv v2, LaTeX source in `~/data/experiment-lib/papers/2011.03567/src/`
(`example_paper.tex`, the ICML 2022 template; line numbers below refer to it). The arXiv journal
reference is NeurIPS 2022. Licence: arXiv non-exclusive distribution licence 1.0 (so
`formalPapers := .ineligible`). Theorems, corollaries, and lemmas share one counter per section:
Theorems 2.1–2.4 and Corollary 2.5, Theorem 3.1 and Corollary 3.2, Theorem 4.1, and Lemmas
A.1–A.3 in the single appendix section A. Equations run (1)–(16) in the main text and (17)–(39) in
the appendix; (28) is an empty numbered line.

## Summary

The sequential multinomial test is correct. The Dirichlet–multinomial Bayes factor `O_n(θ₀)` of
eq. (3) is a nonnegative supermartingale under the null with `O_0 = 1`, so Ville's inequality
gives Theorem 2.2, the sequential p-value of eq. (7) is anytime valid, and inverting the test
gives the confidence sequences of Theorem 2.4, Corollary 2.5, Theorem 3.1, and Corollary 3.2. All
of these are proved as stated, for every `u ∈ [0, 1]` and every `θ₀` in the closed simplex. The
consistency result, Theorem 2.3, is true, and the test has power one. The Bernoulli reduction of
eq. (12) and the identifiability of contrasts hold, and programs (11) and (14) have the values the
paper claims.

There is one moderate error, in a proof, four minor errors in statements or figures, two
simulation settings that violate their own model (minor), and some nits:

1. **The proof of Theorem 2.3 uses a false form of Stirling's formula (moderate).** Appendix A.8
   writes `log Γ(z) = z log z − z + o(log z)`, but the remainder is `−½ log z + O(1)`, and it also
   drops terms of order `log n` as `o(log n)`. The theorem survives because the error is
   `O(log n)` and is divided by `n`. Lean proves the theorem by another route.
2. **Theorem 2.1 is false for a null on the boundary of the simplex (minor).** For `θ₀ = (1, 0)`,
   `O_n(θ₀)` is a supermartingale but not a martingale. Lean counterexample.
   Theorem 2.2 needs only the supermartingale property, so nothing downstream breaks.
3. **Program (15) maximizes `q`, which is unbounded (minor).** The constraint holds iff
   `q ≥ O_n(σ_ρ(δ))`, so the program should minimize `q`. Lean proves both the unboundedness and
   the repaired p-value.
4. **Theorem 4.1 and Lemma A.3 need `Λ(T, ∞) = ∞` (minor).** With finite cumulative intensity
   there may be no next point, and the probability that the next point has mark `i` is
   `θᵢ(1 − e^{−AΛ(T,∞)})`. Lean counterexample: for two independent Poisson processes with
   intensity `e^{−t}` the probability is `(1 − e^{−2})/2 ≈ 0.432`, not `1/2`. Given that there is a
   next point, the claim holds for every `λ` (Lean). The independence of the `d` processes is also
   unstated.
5. **Section 4.2 drops the allocation from the intensity ratio (minor).** The case study's figure
   caption writes `λ₁(t)/λ₀(t) = e^{δ₁−δ₀}`; with the paper's intensities it is
   `(ρ₁/ρ₀) e^{δ₁−δ₀}`. Harmless if the arms have equal shares, which the paper does not say. Exact
   arithmetic, not Lean.
6. **Both simulation settings violate their model (minor).** In §3.1 a success probability exceeds
   one for about 21% of the units, and in §4.1 the intensity `λ₁` exceeds the thinning rate on about
   24% of `[0, 1]`. Numerical checks, not Lean.
7. **Nits:** Lemma A.1 prints `Z_0/u` for `E[Z_0]/u`; Appendix A.4 calls the Bayes factor `BF₀₁`;
   Appendix A.5 has conditioning slips; Theorem 2.1 writes `F_{t−1}` and draws the data from `θ` while
   taking expectations under `M₀`; §4 writes `∫_B λ ≤ ∞` and reuses a bound variable; Lemma A.3 drops
   a `(t)`; and a figure caption in §3.1 gives the wrong contrast vector.

Remarks: Theorem 2.3 does not need `θ ≠ θ₀`; Theorem 2.2's proof must use the supermartingale
form of Theorem 2.1 on the boundary; programs (11) and (14) relax `<` to `≤`, which does not
change the optimum when `C_n(u)` or `K_n(u)` is nonempty (Lean, for both); the bounds of
Corollary 3.2 can be infinite.

## Paper outline

```yaml
estimand: 'the multinomial probability vector theta (and tests of theta = theta_0), and the contrasts sum_i a_i delta_i, sum_i a_i = 0, of arm effects in Bernoulli and Poisson processes'
settings:
  multinomial:
    random: 'the observations x_1, x_2, ...'
    fixed: 'theta, theta_0, alpha_0'
    law: 'x_n i.i.d. Multinomial(1, theta) with theta in the simplex; the null M_0 is theta = theta_0, and the alternative M_1 puts a Dirichlet(alpha_0) prior on theta'
    results: ['Notation', 'Equation (1)', 'Equation (2)', 'Equation (3)', 'Equation (4)', 'Theorem 2.1', 'Lemma A.1', 'Theorem 2.2', 'Equation (7)', 'Theorem 2.3', 'Remark after Theorem 2.3', 'Theorem 2.4', 'Remark after Theorem 2.4', 'Corollary 2.5', 'Equation (11)']
  bernoulli:
    random: 'the arm assignments and Bernoulli outcomes; the arm of each success'
    fixed: 'delta, rho, and the common time effect mu(t)'
    law: 'assignment with probabilities rho, success probability e^{mu(t)} e^{delta_i}; the arm of a success is Multinomial(1, sigma_rho(delta))'
    results: ['Equation (12)', 'Section 3, identifiability', 'Definition of sigma_rho', 'Theorem 3.1', 'Corollary 3.2', 'Equation (14)', 'Section 3, composite hypotheses', 'Equation (15)', 'Section 3.1, simulation']
  poisson:
    random: 'the event times of d inhomogeneous Poisson processes'
    fixed: 'delta, rho, and lambda(t)'
    law: 'intensities rho_i e^{delta_i} lambda(t)'
    results: ['Section 4, Poisson processes', 'Theorem 4.1', 'Lemma A.2', 'Lemma A.3', 'Section 4.1, simulation', 'Section 4.2, case study']
results:
  - label: 'Notation'
    kind: 'definition'
    source: 'own'
    statement: |-
      For step 1, consider a sequence $\bx_1, \bx_2, \bx_3, \dots$ of independent $\mathrm{Multinomial}(1,\btheta)$ random variables with $\btheta \in \triangle^d$, the $d-1$ simplex. We use bold typeset to denote vectors. Under the null hypothesis, $M_0$, it is assumed that
      Let $S_i^n=\sum_{j=1}^{n}x_{j,i}$ and $\bS_n=(S_1^n,\ldots, S_d^n)\in\Reals^d$.
      In addition, let $|\bv| = \sum_{i} v_i$ denote the element-wise sum of a vector $\bv$,
      $\bv^{\bw} = \prod_{i} v_{i}^{w_i}$ to denote element-wise exponentiation of two vectors $\bv$ and $\bw$,
      and $\Beta$ to denote the multivariate Beta function $\Beta(\bv) \df (\prod_{i}\Gamma(v_i))/\Gamma(\sum_i v_i)$.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Equation (1)'
    kind: 'assumption'
    source: 'own'
    statement: |-
      Under the null hypothesis, $M_0$, it is assumed that
      \begin{equation}
        \label{eq:multinomialassignment}
        \bx_1,\bx_2, \dots | M_0 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Multinomial}(1,\btheta_0).
      \end{equation}
    inherits: []
    depends_on: ['Notation']
    readings: []
  - label: 'Equation (2)'
    kind: 'assumption'
    source: 'own'
    statement: |-
      To construct a model over alternatives, $M_1$, we place a conjugate Dirichlet prior over alternative values of $\btheta$
      \begin{align}
      \label{eq:alternativemodel}
          \bx_1,\bx_2, \dots &| \btheta, M_1 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Multinomial}(1,\btheta),\\
        \btheta &| M_1 \sim \text{Dirichlet}(\balpha_0).\notag
      \end{align}
      The following expressions are simplest with a uniform prior over the simplex achieved by setting $\alpha_{0,i}=1$.
    inherits: []
    depends_on: ['Notation']
    readings: []
  - label: 'Equation (3)'
    kind: 'result'
    source: 'own'
    statement: |-
      The resulting Bayes factor comparing models $M_1$ to $M_0$ is given by
      \begin{equation}
        \label{eq:bayes_factor}
       BF_{10}(\bx_{1:n}) = \frac{\Beta(\balpha_0 + \bS_n)}{\Beta(\balpha_0)}\frac{1}{\btheta_0^{\bS_n}}.
      \end{equation}
      which appears as early as \cite{good} (derivation in \cref{app:bayes_factor}).
    inherits: []
    depends_on: ['Equation (1)', 'Equation (2)', 'Notation']
    readings: []
  - label: 'Equation (4)'
    kind: 'result'
    source: 'own'
    statement: |-
      In sequential applications, it often makes sense to compute \cref{eq:bayes_factor} recursively. Let $O_n(\btheta_0)$ denote the posterior odds at $n$, then
      \begin{equation}
        \label{eq:update_rule}
        O_{n}(\btheta_0) = \frac{\Beta(\balpha_{n-1} + \bx_n)}{\Beta(\balpha_{n-1})}\frac{1}{\btheta_0^{\bx_n}} O_{n-1}(\btheta_0),
      \end{equation}
      where $\balpha_n = \balpha_{n-1}+\bx_n$ and $O_0(\btheta_0)=p(M_1)/p(M_0)=1$.
    inherits: []
    depends_on: ['Equation (3)']
    readings:
      - choice: 'the prior odds p(M_1)/p(M_0)'
        reading: 'p(M_1)/p(M_0) = 1, so O_n equals the Bayes factor'
        evidence: 'the paragraph after equation (3) takes the prior odds to be unity'
  - label: 'Theorem 2.1'
    kind: 'result'
    source: 'own'
    statement: |-
      \begin{theorem}
        \noindent Let $\bx_1,\bx_2, \dots$ be a sequence of independent $\mathrm{Multinomial}(1,\btheta)$ random variables, $\mathcal{F}_{n-1} = \sigma(\bx_1,\bx_2,\dots,\bx_{n-1})$ and consider the sequence of posterior odds $O_n(\btheta_0)$ defined in Equation \eqref{eq:update_rule} with $O_0(\btheta_0)=1$, then
        \begin{equation}
            \mathbb{E}_{M_0}[O_n(\btheta_0) | \mathcal{F}_{t-1}] = O_{n-1}(\btheta_0)
        \end{equation}
        \label{thm:posterior_odds_martingale}
      \end{theorem}
      \cref{thm:posterior_odds_martingale} states that $O_n(\btheta_0)$ is a nonnegative martingale under the null hypothesis with respect to the canonical filtration.
    inherits: []
    depends_on: ['Equation (4)', 'Notation']
    readings:
      - choice: 'F_{t-1} in the display'
        reading: 'F_{n-1}, the sigma-field the theorem defines'
        evidence: 'the same sentence defines F_{n-1} and no t; the appendix proof conditions on F_n for O_{n+1}'
      - choice: 'the law of the data, stated as Multinomial(1, theta) while the expectation is under M_0'
        reading: 'theta = theta_0'
        evidence: 'E_{M_0} is taken under equation (1), and the proof integrates against p(x | x_{1:n}, M_0)'
  - label: 'Lemma A.1'
    kind: 'result'
    source: 'cited: ville, howard2 (the paper gives no theorem number)'
    statement: |-
      \begin{lemma}(Ville's Maximal Inequality)
      \label{lem:ville}
        \noindent If $Z_{n}$ is a nonnegative supermartingale with respect to the filtration $\mathcal{F}_n$, then
        \begin{equation}
          \label{eq:test_martingale}
          \mathbb{P}[\exists n \in \mathbb{N}_0 : Z_n \geq u] \leq \frac{Z_0}{u}
        \end{equation}
      \end{lemma}
    inherits: []
    depends_on: []
    readings:
      - choice: 'the range of u'
        reading: 'u > 0'
        evidence: 'the bound divides by u'
  - label: 'Theorem 2.2'
    kind: 'result'
    source: 'own'
    statement: |-
      \begin{theorem}  
        \label{thm:type_1_error}
      Let $\bx_1,\bx_2, \dots$ be a sequence of independent $\mathrm{Multinomial}(1,\btheta)$ random variables and consider the sequence of posterior odds $O_n(\btheta_0)$ defined in Equation \eqref{eq:update_rule} with $O_0(\btheta_0)=1$. Then
      \begin{equation}
        \label{eq:type_1_error}
        \mathbb{P}_{\btheta = \btheta_0}\left( \exists n \in \mathbb{N}: O_n(\btheta_0) \geq 1/u \right) \leq u
      \end{equation}
      for all $u \in [0,1]$.
      \end{theorem}
    inherits: []
    depends_on: ['Equation (4)', 'Theorem 2.1', 'Lemma A.1']
    readings:
      - choice: 'the value of 1/u at u = 0'
        reading: '1/0 = infinity, so the event is O_n = infinity'
        evidence: 'the theorem says for all u in [0,1]'
  - label: 'Equation (7)'
    kind: 'result'
    source: 'own'
    statement: |-
      \citet{shafer, johari} bring this idea back to more familiar territory by constructing a \textit{sequential $p$-value} by tracking the running supremum of the posterior odds and taking its inverse, or equivalently
      \begin{align*}
        p_0 &=1 \text{ and}\\
        p_n &= \min(p_{n-1}, 1/O_n(\btheta_0)).
      \end{align*}
      It follows from this definition and equation \eqref{eq:type_1_error} that
      \begin{equation}
        \label{eq:conservative_p_value}
        \mathbb{P}_{\btheta = \btheta_0}\left( \exists n \in \mathbb{N}: p_n \leq u \right) \leq u,
      \end{equation}
    inherits: []
    depends_on: ['Theorem 2.2']
    readings: []
  - label: 'Theorem 2.3'
    kind: 'result'
    source: 'own'
    statement: |-
      \begin{theorem}
        \label{thm:consistency}
      \noindent Let $\bx_1,\bx_2, \dots$ be a sequence of independent $\mathrm{Multinomial}(1,\btheta)$ random variables and consider the sequence of posterior odds $O_n(\btheta_0)$ defined in Equation \eqref{eq:update_rule} with $O_0(\btheta_0)=1$. If $\btheta \neq \btheta_0$, then
      \begin{equation}
        \label{eq:consistency}
        \frac{1}{n} \log O_n(\btheta_0) \rightarrow D_{KL}(\btheta || \btheta_0) \hspace{1cm} a.s.
      \end{equation}
      where $D_{KL}(\btheta || \btheta_0)$ is the Kullback Leibler divergence of the true Multinomial distribution with true parameter $\btheta$ from the Multinomial distribution under the null hypothesis with null parameter $\btheta_0$.
      \end{theorem}
    inherits: []
    depends_on: ['Equation (4)']
    readings: []
  - label: 'Remark after Theorem 2.3'
    kind: 'result'
    source: 'own'
    statement: |-
      Theorem \ref{thm:consistency} states that if the null hypothesis is not true, with $\btheta \neq \btheta_0$, then the Bayes factor will diverge to infinity and exceed the $1/u$ threshold in theorem \ref{thm:type_1_error} (a.s.), or equivalently that the sequential $p$-value converges to zero and falls below the $u$ threshold (a.s.). In other words, this test is guaranteed to reject the null almost surely if the null is incorrect, which is considered to be \textit{asymptotically power 1} by \citet{robbins2}. This result follows simply from the posterior consistency of Bayes factors. We now state step 4 of the construction.
    inherits: []
    depends_on: ['Theorem 2.2', 'Theorem 2.3', 'Equation (7)']
    readings: []
  - label: 'Theorem 2.4'
    kind: 'result'
    source: 'own'
    statement: |-
      \begin{theorem}
        \label{thm:confidence_sequence}
        \noindent Let $\bx_1,\bx_2, \dots$ be a sequence of independent $\mathrm{Multinomial}(1,\btheta)$ random variables and consider the sequence of posterior odds $O_n(\btheta_0)$ defined in Equation \eqref{eq:update_rule} with $O_0(\btheta_0)=1$. Let $C_n(u) = \lbrace \btheta \in \triangle^d : O_n(\btheta) < 1/u  \rbrace$ denote the set of parameter vectors that would not be rejected by the test at the $u$ level, then
      \begin{equation}
        \label{eq:confidence_sequence}
        \mathbb{P}_{\btheta}\left( \btheta \in  C_n(u) \,\, \text{for all} \,\, n \in \mathbb{N} \right) \geq 1 - u
      \end{equation}
      for all $u \in [0,1]$.
      \end{theorem}
    inherits: []
    depends_on: ['Equation (4)', 'Theorem 2.2']
    readings:
      - choice: 'the value of O_n(theta) where theta^{S_n} = 0, and of 1/u at u = 0'
        reading: 'O_n(theta) = infinity and 1/0 = infinity, so such theta are outside C_n(u)'
        evidence: 'equation (3) divides by theta^{S_n}, and the theorem says for all u in [0,1]'
  - label: 'Remark after Theorem 2.4'
    kind: 'result'
    source: 'own'
    statement: |-
      A simple corollary of theorem \ref{thm:confidence_sequence} is that $\mathbb{P}_{\btheta}\left( \btheta \in \bigcap_{n=1}^{\infty} C_n(u) \right) \geq 1- u$. This result provides a confidence statement for sequentially estimating the true parameter vector $\btheta$ as the experiment progresses. The confidence set $C_n(u)$ for $\btheta$ is a convex subset of $\triangle^d$, with convexity following from the concavity of the multinomial log-likelihood.
    inherits: []
    depends_on: ['Theorem 2.4']
    readings: []
  - label: 'Corollary 2.5'
    kind: 'result'
    source: 'own'
    statement: |-
      \begin{corollary}
      \label{cor:marginal_ci}
      \noindent For $C_n(u)$ as in Theorem~\ref{thm:confidence_sequence}, let
      \begin{align*}
      j_{n,i}^+(u) &= \sup \{\theta_i : \btheta \in C_n(u)\},\\
      j_{n,i}^-(u) &= \inf \{\theta_i : \btheta \in C_n(u)\},
      \end{align*}
      then
      \begin{equation}
        \label{eq:marginal_confidence_sequence}
        \mathbb{P}_{\btheta}\left(
          \forall i: \theta_i \in \bigcap_{n=1}^{\infty} [j_{n,i}^-(u),j_{n,i}^+(u)]
        \right) \geq 1- u.
      \end{equation}
      \end{corollary}
    inherits: []
    depends_on: ['Theorem 2.4']
    readings: []
  - label: 'Equation (11)'
    kind: 'result'
    source: 'own'
    statement: |-
      $j_{n,i}^+(u)$ can be computed by solving the following convex optimization program
      \begin{equation}
      \label{eq:marginal_ci_optimization}
          \begin{split}
          \text{max} \quad &\theta_i\\
              \text{s.t.} \quad & c+\log u \leq \sum_{i}S^n_i \log \theta_i\\
              &\sum_{i} \theta_i = 1
          \end{split}
      \end{equation}
      where $c = \log\Beta(\balpha_0 + \bS_n) - \log\Beta(\balpha_0)$. The constraints in the optimization program simply define $C_n(u)$. Similarly, $j_{n,i}^-(u)$ is obtained by minimizing $\theta_i$ over this set.
    inherits: []
    depends_on: ['Corollary 2.5']
    readings:
      - choice: 'the constraint uses <= while C_n(u) is defined with <'
        reading: 'the value of the program is the supremum j^+_{n,i}(u) over C_n(u), for C_n(u) nonempty'
        evidence: 'the sentence before the display says the program computes j^+_{n,i}(u)'
  - label: 'Equation (12)'
    kind: 'result'
    source: 'own'
    statement: |-
      Suppose a new experimental unit is randomly assigned to one of $d$ experiment arms at time $t$, according to assignment probabilities $\brho \in \triangle^d$, and a Bernoulli outcome is observed. The Bernoulli probability for arm $i$ at time $t$ is parameterized by $p_i(t) = e^{\mu(t)}e^{\delta_i}$ so that the time-varying effect is multiplicative and common to all arms. The improvement of arm $j$ over arm $i$ at \text{any} time is then $p_j(t)/p_i(t) = \exp(\delta_j-\delta_i)$, and the difference on the log-scale is simply $\delta_j-\delta_i$. Suppose Bernoulli failures are ignored and arms are compared only through their counts of Bernoulli successes. The (conditional) probability that the next Bernoulli success comes from arm $i$ is
      \begin{equation}
          \label{eq:softmax}
          \theta_i = \frac{\rho_i e^{\delta_i}}{\sum_{j=1}^{d}\rho_j e^{\delta_j}},
      \end{equation}
      which is independent of the time-varying effect. The arm from which the next Bernoulli success arrives is, therefore, a $\mathrm{Multinomial}(1,\btheta)$ random variable, and the counts of Bernoulli successes for each arm are an ancillary statistic with respect to the time-varying nuisance parameter $\mu(t)$.
    inherits: []
    depends_on: []
    readings:
      - choice: 'the joint law of the units, and the time effects of the units before the next success'
        reading: 'the units are independent, with an arbitrary time effect mu(t_k) at unit k'
        evidence: 'the claim is that the arm of the next success is free of the time-varying effect, and Section 2 needs independent observations'
  - label: 'Section 3, identifiability'
    kind: 'result'
    source: 'own'
    statement: |-
      Framing the problem this way allows the sequential multinomial test to perform inference on $\bdelta$. Simple hypotheses about $\bdelta$ can therefore be translated into testing simple hypotheses about $\btheta$. Equality among success probabilities can be tested by simply testing the null multinomial hypothesis $\btheta_0 = \brho$. The individual components $\delta_i$ are not identifiable, as adding a constant to each element results in the same $\btheta$, yet contrasts of the form $\sum_i a_i\delta_i$ for $\sum_i a_i = 0$ are identifiable.
    inherits: []
    depends_on: ['Equation (12)']
    readings: []
  - label: 'Definition of sigma_rho'
    kind: 'definition'
    source: 'own'
    statement: |-
      Let $\sigma_\brho : \mathbb{R}^d \rightarrow \triangle^d$ denote a generalization of the softmax function to include $\brho$, with $\sigma_\brho(\bdelta)_i$ equal to the right hand side of \cref{eq:softmax}.
    inherits: []
    depends_on: ['Equation (12)']
    readings: []
  - label: 'Theorem 3.1'
    kind: 'result'
    source: 'own'
    statement: |-
      \begin{theorem}
      \label{thm:bernoulli_contrast_confidence_sequence}
      \noindent Let $K_n(u) = \sigma_\brho^{-1}(C_n(u))$, then
      \begin{equation}
         \mathbb{P}[\bdelta \in K_n(u) \text{ for all } n\in\mathbb{N}] \geq 1-u
      \end{equation}
      \end{theorem}
    inherits: []
    depends_on: ['Theorem 2.4', 'Definition of sigma_rho']
    readings:
      - choice: 'the law under P'
        reading: 'the successes are independent Multinomial(1, sigma_rho(delta))'
        evidence: 'equation (12) and the statement that the proof is a direct consequence of Theorem 2.4'
  - label: 'Corollary 3.2'
    kind: 'result'
    source: 'own'
    statement: |-
      \begin{corollary}
      \label{cor:bernoulli_contrast_marginal_ci}
      \noindent Let $K_n(u) = \sigma_\brho^{-1}(C_n(u))$ and $\mathcal{A}^d = \lbrace \ba \in \mathbb{R}^d : \sum_i a_i = 0 \rbrace$ denote the set of all $d$-dimensional contrasts. For all $\ba \in \mathcal{A}^d$ define
      \begin{align*}
      l_{n,\ba}^+(u) &= \sup \{ \sum_i a_i\delta_i : \bdelta \in K_n(u)\},\\
      l_{n,\ba}^-(u) &= \inf \{\sum_i a_i \delta_i : \bdelta \in K_n(u)\},
      \end{align*}
      then
      \begin{equation*}
        \label{eq:bernoulli_marginal_confidence_sequence}
        \mathbb{P}_{\btheta}\left(
          \forall \ba \in \mathcal{A}^d: \sum_i a_i \delta_i \in \bigcap_{n=1}^{\infty} [l_{n,a}^-(u),l_{n,a}^+(u)]
        \right) \geq 1- u.
      \end{equation*}
      \end{corollary}
    inherits: []
    depends_on: ['Theorem 3.1']
    readings:
      - choice: 'l_{n,a} in the display against l_{n,\ba} in the definitions'
        reading: 'the same bounds, indexed by the vector a'
        evidence: 'the display quantifies over the vectors a in A^d'
  - label: 'Equation (14)'
    kind: 'result'
    source: 'own'
    statement: |-
      The upper bound $l_{n,a}^+(u)$ is the solution to the following convex optimization
      \begin{equation}
      \label{eq:bernoulli_marginal_ci_optimization}
          \begin{split}
          \text{max} \quad &\sum_i a_i \delta_i\\
              \text{s.t.} \quad & c\leq \sum_{i}S^n_i\left( \delta_i+  \log \rho_i - \log \sum_j \rho_j e^{\delta_j} \right) \\
          \end{split}
      \end{equation}
      where $c = \log\Beta(\balpha_0 + \bS_n) - \log\Beta(\balpha_0)+\log u $. Convexity follows from the log-sum-exponential function. The lower bound $l_{n,a}^-(u)$ is the solution to the corresponding minimization problem.
    inherits: []
    depends_on: ['Corollary 3.2']
    readings:
      - choice: 'the constraint uses <= while K_n(u) is defined with <'
        reading: 'the value of the program is the supremum l^+_{n,a}(u) over K_n(u), for K_n(u) nonempty'
        evidence: 'the sentence before the display says l^+_{n,a}(u) is the solution'
  - label: 'Section 3, composite hypotheses'
    kind: 'result'
    source: 'own'
    statement: |-
      A hypothesis can be rejected at the $u$ level as soon as the set that it defines fails to intersect with the confidence set $K_n(u)$.
      Note that $K_n(u_1) \subset K_n(u_2)$ for $u_1 > u_2$.
    inherits: []
    depends_on: ['Theorem 3.1']
    readings: []
  - label: 'Equation (15)'
    kind: 'result'
    source: 'own'
    statement: |-
      To obtain a sequential $p$-value, we seek the largest $u$ such that the null is not rejected. That is, we seek the smallest set $K_n(u)$ such that there is a non-empty intersection with the subset of $\mathbb{R}^d$ defined by the hypothesis.
      This too can be achieved by a convex optimization program.
      One can simply maximize $u$ over the feasible set defined by the intersection of the $K_n(u)$ and the set defined by the hypothesis. Suppose one wishes to test the hypothesis $\delta_0 \geq \delta_1$ and $\delta_0 \geq \delta_2$. The sequential $p$-value at time $n$ is the inverse of the solution to the following convex program
      \begin{equation}
      \label{eq:bernoulli_pvalue_optimization}
          \begin{split}
          \text{max} \quad  q & \\
              \text{s.t.} \quad  c\leq & \log(q)+ \sum_{i}S^n_i\left( \delta_i+  \log \rho_i - \log \sum_j \rho_j e^{\delta_j} \right) \\
               \delta_0 \geq& \delta_1\\
               \delta_0 \geq& \delta_2\\
          \end{split}
      \end{equation}
      where $c = \log\Beta(\balpha_0 + \bS_n) - \log\Beta(\balpha_0)$.
    inherits: []
    depends_on: ['Section 3, composite hypotheses']
    readings: []
  - label: 'Section 4, Poisson processes'
    kind: 'definition'
    source: 'own'
    statement: |-
      A counting process is a stochastic process $\left\{ N(t): t\geq 0 \right\}$ satisfying $N(0)=0$, $N(t)\in\mathbb{N}_0$ and $N(s) \leq N(t)$ for $s \leq t$. The inhomogeneous Poisson counting process is defined by an \textit{intensity function} $\lambda: \mathbb{R} \rightarrow \mathbb{R}^{+}$ that is locally integrable, $\int_B \lambda(t) dt \leq \infty$ for all bounded Borel measurable sets $B \in \mathbb{R}$, defining a measure $\Lambda(B) = \int_B \lambda(t) dt$ \cite{kingman}. For any collection of disjoint Borel measurable sets $B_1, B_2, \dots$ the inhomogeneous Poisson counting process has the property that $N(B_i)$ are independent $\mathrm{Poisson}(\Lambda(B_i))$ random variables. The inhomogeneous Poisson counting process can be defined in terms of an inhomogeneous Poisson point process on the real line by simply counting the number of points in a set. For our applications these points correspond to times of events. At any time $t$ the probability density of the time-difference $s$ to the next point is given by $g(s) = \lambda(t+s)\exp(-\int_0^{s} \lambda(t+s) ds)$.
      The independent increments property implies a \textit{memoryless} property of the process, that the counts in the next time interval or waiting time until the next point are independent of the process history. This is a necessary property to establish the following theorem.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Theorem 4.1'
    kind: 'result'
    source: 'own'
    statement: |-
      \begin{theorem}
      Consider $d$ inhomogeneous Poisson point processes with intensity functions $\lambda_i(t) = \rho_i e^{\delta_i}\lambda(t)$ for $i \in \lbrace 1, 2, \dots, d \rbrace$. Let each point produced by process $i$ be marked with the corresponding process index $i$. At any time $t$, such as immediately after the previous point, the probability that the next point has mark $i$ is given by
      \label{thm:poissonmultinomial}
      \begin{equation}
          \label{eq:softmax2}
          \theta_i = \frac{\rho_i e^{\delta_i}}{\sum_{j=1}^{d}\rho_j e^{\delta_j}}.
      \end{equation}
      \end{theorem}
      This gives the probability that the next point in time is from process $i$.
    inherits: []
    depends_on: ['Section 4, Poisson processes', 'Lemma A.3']
    readings:
      - choice: 'joint law of the d processes, not stated in the theorem'
        reading: 'the d processes are independent'
        evidence: 'the appendix proof superposes the other processes and multiplies the densities of the two next-event times'
  - label: 'Lemma A.2'
    kind: 'result'
    source: 'own'
    statement: |-
      Consider a poisson point process the intensity function $\lambda(t)$. The probability density over the event time $t_{i}$ conditional on the previous event having arrived at time $t_{i-1}$ is given by
      \begin{equation}
          p(t_{i}|t_{i-1}) = \lambda(t_{i})e^{-\int_{t_{i-1}}^{t_i}\lambda(s)ds}1_{(t_{i-1}, \infty]}(t_i)
      \end{equation}
      This is used to prove the following lemma
      \begin{lemma}
      \label{lem:next_time}
      Let $t_{i-1}$ denote the time of the previously observed event. Suppose the current time is $T > t_{i-1}$. The probability density over the next event time $t_{i}$ conditional on no observation having occured in $(t_{i-1},T]$ is given by
      \begin{equation}
        p(t_{i} | t_{i} > T) = \lambda(t_{i})e^{-\int_T^{t_i}\lambda(s) ds}1_{(T, \infty]}(t_i)
      \end{equation}
      \end{lemma}
    inherits: []
    depends_on: ['Section 4, Poisson processes']
    readings:
      - choice: 'conditioning on the previous event having arrived at time t_{i-1}'
        reading: 't_{i-1} is a fixed time, and t_i is the first point of the process after it'
        evidence: 'the display before the lemma depends on the process only through lambda after t_{i-1}, by the memoryless property stated in Section 4'
  - label: 'Lemma A.3'
    kind: 'result'
    source: 'own'
    statement: |-
      \begin{lemma}
      \label{lem:whichprocess}
      Consider two inhomogeneous Poisson point processes with intensities $\lambda_0(t)=e^{\delta_0}\lambda(t)$ and $\lambda_1=e^{\delta_1}\lambda(t)$. Let the current time be denoted $T$. The probability that the next event is from process $1$ is given by
      \begin{equation}
          \frac{e^{\delta_1}}{e^{\delta_0}+e^{\delta_1}}
      \end{equation}
      \end{lemma}
    inherits: []
    depends_on: ['Lemma A.2']
    readings:
      - choice: 'joint law of the two processes, not stated'
        reading: 'independent'
        evidence: 'the proof integrates the product of the two densities'
      - choice: 'lambda_1 = e^{delta_1} lambda(t)'
        reading: 'lambda_1(t) = e^{delta_1} lambda(t)'
        evidence: 'parallel to lambda_0(t) in the same sentence'
  - label: 'Section 3.1, simulation'
    kind: 'definition'
    source: 'own'
    statement: |-
      Consider the following example. An experimental unit $i$ is randomly assigned to one of $3$ arms with probabilities $\brho = (0.1, 0.3, 0.6)$. Let $g(i)$ map the unit to the arm index to which it is assigned. A Bernoulli success is observed for unit $i$ with probability $e^{\mu(i)}e^{\delta_{g(i)}}$ with $\bdelta = (\log 0.2, \log 0.3, \log 0.4 )$ and $\mu(i)=\frac{1}{2}\sin(\frac{7\pi i}{n}) + \frac{1}{2}$.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Section 4.1, simulation'
    kind: 'definition'
    source: 'own'
    statement: |-
      Consider the following example with only two arms, such as a canary test designed to test if a new software version produces more errors. Units are assigned to arms with probability $\brho = (0.8, 0.2)$.  $\lambda_1(t)$ can be expressed in terms of $\lambda_0(t)$ as $\lambda_1(t) = \rho e^{\delta}\lambda_0(t)$ with $\rho=\frac{\rho_1}{\rho_0}$ and $e^{\delta}=e^{\delta_1-\delta_0}$. Let $\delta = 1.5$ and $\lambda_0(t) = 2000\mathrm{sigmoid}(\sin(10\pi t) +8t - 4)$. Point process realizations are obtained by thinning a homogeneous Poisson point process with rate 2000 \cite{thinning}. \cref{fig:intensities} shows the point process realizations, intensities, and counting processes for each arm. \cref{fig:poisson_ci} shows the confidence sequence for $\delta$ and the sequential $p$-value for testing equality $\delta = 0$ ($\btheta = \brho$).
    inherits: []
    depends_on: []
    readings: []
  - label: 'Section 4.2, case study'
    kind: 'definition'
    source: 'own'
    statement: |-
      Figure \ref{fig:sps_poisson_intensity} shows that the confidence sequence on $\lambda_1(t)/\lambda_0(t)$ falls below 1.0 in less than a second, indicating that the instantaneous rate of SPS events for arm 1 is less than the instantaneous rate of SPS events for arm 0.
      \caption{Shaded region shows the confidence sequence for the quotient of inhomogeneous Poisson process intensity functions $\lambda_1(t)/\lambda_0(t)$ obtained from \cref{cor:bernoulli_contrast_marginal_ci}. Blue solid line shows the MLE of $\lambda_1(t)/\lambda_0(t) = e^{\delta_1 - \delta_0}$. (Right axis) Black solid line shows sequential $p$-value.}
    inherits: []
    depends_on: ['Theorem 4.1', 'Corollary 3.2']
    readings: []
symbols:
  - name: 'Beta'
    meaning: 'the multivariate Beta function, prod_i Gamma(v_i) / Gamma(sum_i v_i) (macro \Beta prints "Beta")'
  - name: 'v^w'
    meaning: 'the product prod_i v_i^{w_i}, a scalar'
  - name: 'triangle^d'
    meaning: 'the (d-1)-simplex'
  - name: 'O_n(theta_0)'
    meaning: 'the posterior odds at n, equal to the Bayes factor BF_10 because the prior odds are 1; called BF_01 in Appendix A.4'
  - name: 'u'
    meaning: 'the test level; thresholds are O_n >= 1/u'
  - name: 'c'
    meaning: 'in program (11) and in (15), log Beta(alpha_0+S_n) - log Beta(alpha_0); in (14) it also includes + log u'
  - name: 'rho'
    meaning: 'assignment probabilities in Section 3; in Section 4.1 also the ratio rho_1/rho_0'
```

## Setting as formalized

- Categories form a finite type `ι`. The observations are `X : ℕ → Ω → ι`, and the statistics use
  `X 1, …, X n`; a `Multinomial(1, θ)` vector is the one-hot vector of `X n`. `IsIIDCat μ X θ`
  asks for measurable, mutually independent `X n` with `P(X n = j) = θⱼ`. The count vector is
  `counts X n ω j = #{k < n : X (k+1) ω = j}`, the paper's `S_n`, and the filtration is
  `catFiltration`, generated by `X 0, …, X n`.
- The Bayes factor is the paper's closed form (3): `bayesFactor α θ₀ s = dirRatio α s / θ₀^s`,
  with `dirRatio α s = B(α + s)/B(α)` and `B` the multivariate Beta function built from
  `Real.Gamma`. `bfProc α θ₀ X n ω = bayesFactor α θ₀ (counts X n ω)` is `O_n(θ₀)`.
  `bfProc_eq_marginal_div` identifies it with the ratio of marginal likelihoods, with TauCeti's
  `dirichletMeasure α` as the prior on `θ`.
- `C_n(u)` is `confSet α u s = {θ ∈ Δ : u · B(α+s)/B(α) < θ^s}`, the paper's
  `{θ : O_n(θ) < 1/u}` multiplied out. It agrees with the paper's set under its convention
  `O_n(θ) = ∞` when `θ^s = 0` (`mem_confSet_iff`), and it gives the paper's `u = 0` case
  (`1/0 = ∞`) directly. In Lean `1/0 = 0`, so the `u = 0` cases of Theorems 2.2 and 2.4 are stated
  separately (`measure_exists_prod_pow_eq_zero`, `measure_exists_notMem_confSet_zero`).
- §3: `IsBernoulliArms μ J Y ρ δ m` is the model of eq. (12): independent pairs `(J k, Y k)` of arm
  and outcome, with `P(J k = i) = ρᵢ` and `P(J k = i, Y k = 1) = ρᵢ e^{m k} e^{δᵢ}` for an arbitrary
  sequence `m` of time effects. `softmaxρ ρ δ` is `σ_ρ(δ)`, `contrastSet` is `K_n(u) = σ_ρ⁻¹(C_n(u))`, and the contrast
  bounds `l^±_{n,a}(u)` are suprema and infima in `EReal`.
- §4: a Poisson process with intensity `a λ` is a Poisson random measure on `ℝ`
  (`TauCeti.Probability.IsPoissonRandomMeasure`) with mean measure `a λ(t) dt` (`intensity a lam`).
  `nextTime T M` is the time of the first point of the configuration `M` after `T`, `⊤` if there is
  none, and `nextMark` is the event that the next point exists and comes from process `j`. The
  processes are independent, and `λ` is nonnegative and locally integrable, as in the paper; no
  continuity is needed. The proofs use only that the next points are independent with survival
  functions `e^{−a_k Λ(T,t]}` (`IsFirstPoints`). `Poisson.lean` keeps the paper's density calculation
  for continuous `λ` (`raceDensity`), which is about integrals and not about points.
- Theorem 2.3 uses Mathlib's strong law (`strong_law_ae_real`), Cesàro means
  (`Filter.Tendsto.cesaro`), and `InformationTheory.klFun` for Gibbs' inequality. The divergence
  is `catKL θ θ₀ = ∑ⱼ θⱼ log(θⱼ/θ₀ⱼ)` (terms with `θⱼ = 0` vanish).

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (1) | iid `Multinomial(1, θ₀)` under `M₀` | correct (definition) | `IsIIDCat` |
| Eq. (2) | Dirichlet prior under `M₁` | not formalized | enters through (3) |
| Eq. (3) | `BF₁₀ = B(α+S)/B(α)/θ₀^S` | correct (nit, finding 8) | `bfProc_eq_marginal_div`, `bayesFactor`, `dirRatio_eq_poch`, `bayesFactor_eq_poch`, `bayesFactor_pos` |
| Eq. (4) | conjugate update | correct (nit, finding 9) | `bayesFactor_succ`, `dirRatio_add`, `bayesFactor_add`, `mvBeta_add_single`, `bfProc_eq_predLR` |
| Theorem 2.1 | `O_n(θ₀)` is a martingale | corrected (finding 2) | `martingale_bfProc`, `supermartingale_bfProc`, `not_martingale_bfProc_boundary`, `predLR_supermartingale` |
| Lemma A.1 | Ville's inequality | corrected (nit, finding 7) | `ville_maximal`, `ville_maximal_of_const` |
| Theorem 2.2 | `P(∃ n, O_n ≥ 1/u) ≤ u` | correct (remark) | `measure_exists_le_bfProc_le`, `measure_exists_prod_pow_eq_zero` |
| Eq. (7) | sequential p-value | correct | `isAnytimeValid_seqP`, `isAlwaysValidPValue_seqP`, `seqP_eq_mPValue` |
| Theorem 2.3 | `(1/n) log O_n → D_KL(θ ‖ θ₀)` a.s. | conditional: proved when `D_KL < ∞`, without `θ ≠ θ₀`; false proof step (finding 1) | `tendsto_log_bfProc_div` |
| Remark after Theorem 2.3 | power one, `O_n → ∞`, `p_n → 0` | conditional (remark) | `ae_exists_le_bfProc`, `measure_exists_le_bfProc_eq_one`, `ae_tendsto_bfProc_atTop`, `ae_tendsto_seqP_zero`, `catKL_pos` |
| Theorem 2.4 | confidence sequence `C_n(u)` | correct, all `u ∈ [0, 1]` | `confSet_coverage_of_nonneg`, `confSet_coverage_of_pos`, `measure_exists_notMem_confSet_zero`, `mem_confSet_iff` |
| Remark after Theorem 2.4 | `C_n(u)` is convex | correct | `convex_confSet` |
| Corollary 2.5 | coordinate projections | correct | `jInterval_coverage` |
| Eq. (11) | programs for `j^±_{n,i}(u)` | correct (remark: `≤` for `<`) | `sSup_closedConfSet_eq_jUpper`, `sInf_closedConfSet_eq_jLower`, `convex_closedConfSet`, `confSet_constraint_iff` |
| Eq. (12) | arm of the next success | correct | `IsBernoulliArms.cond_firstSuccess_arm`, `IsBernoulliArms.cond_success_arm`, `IsBernoulliArms.success_arms_prob_eq`, `arm_prob_eq_softmaxρ`, `first_success_arm_prob_eq` |
| §3 | identifiability of contrasts | correct | `softmaxρ_eq_iff`, `contrast_eq_of_softmaxρ_eq`, `softmaxρ_eq_self_iff` |
| Theorem 3.1 | confidence sequence `K_n(u)` | correct | `contrastSet_coverage` |
| Corollary 3.2 | simultaneous contrast bounds | correct (remark: bounds in `EReal`) | `contrast_interval_coverage`, `lUpper_eq_top` |
| §3 | composite hypotheses | correct | `composite_test`, `contrastSet_anti` |
| Eq. (14) | programs for `l^±_{n,a}(u)` | correct (remark: `≤` for `<`) | `sSup_closedContrastSet_eq_lUpper`, `sInf_closedContrastSet_eq_lLower`, `convex_closedContrastSet`, `contrastSet_constraint_iff` |
| Eq. (15) | p-value program | corrected (finding 3) | `exists_feasible_q_ge`, `bayesFactor_softmaxρ_le_iff`, `sInf_feasible_q_eq`, `pComp_valid` |
| §4 | waiting time to the next point, memoryless property | correct (nits, finding 10) | `measureReal_nextTime_le_eq_integral`, `indepFun_history_nextTime` |
| Theorem 4.1 | mark of the next point is `σ_ρ(δ)` | corrected (finding 4) | `poisson_nextMark_eq`, `poisson_nextMark`, `poisson_cond_nextMark`, `poisson_nextMark_of_tendsto`, `poisson_thm_4_1_counterexample` |
| Lemma A.2 | density after `T` | correct | `poisson_cond_nextTime_eq_integral` |
| Lemma A.3 | two processes | corrected (finding 4) | `poisson_finite_mass_counterexample`, `poisson_two_nextMark_eq`, `race_integral` |
| §3.1, §4.1, §4.2 | simulations and case study | not formalized (minor, findings 5 and 6) | none |

Non-vacuity: `exists_isIIDCat` (independent `Multinomial(1, θ)` observations exist for every `θ`
in the closed simplex, as coordinates of an infinite product measure), `exists_isIIDCat_softmax`,
and `mem_confSet_zero` (`C_0(u)` is the whole simplex for `u < 1`, so `sSup_closedConfSet_eq_jUpper` applies). `exists_independent_poisson` gives independent Poisson processes with any
intensities `a_k λ`, and `WitnessApplied.lean` applies the main theorems to concrete models.

## Findings

### 1. The proof of Theorem 2.3 uses a false form of Stirling's formula (moderate)

Theorem 2.3 (l.274–282) states that for independent `Multinomial(1, θ)` data and `θ ≠ θ₀`,
`(1/n) log O_n(θ₀) → D_KL(θ ‖ θ₀)` almost surely. Appendix A.8 (l.679–707) expands
`log O_n` with "Stirling's approximation `log Γ(z) = z log z − z + o(log z)`". This is false:
`log Γ(z) = (z − ½) log z − z + ½ log 2π + O(1/z)`, so the remainder is `−½ log z + O(1)`, and its
ratio to `log z` tends to `−½`. The next display also drops
`∑ᵢ α_{0,i} log((α_{0,i} + S_iⁿ)/(|α₀| + n))` into `o(log n)`; when `θᵢ = 0`, `S_iⁿ = 0` and this
term is `−α_{0,i} log n + O(1)`. Both errors are `O(log n)`, so after dividing by `n` the proof
goes through, and the theorem is true. Verified: Stirling's formula with its remainder is
standard, and the Python mirror checks both terms numerically (`lgamma` up to `z = 10¹²`).

Lean proves Theorem 2.3 by another route, without Stirling (`tendsto_log_bfProc_div`). Unrolling eq. (4),
`log O_n = ∑_{k<n} log(p_k(x_{k+1})/θ₀(x_{k+1}))` with `p_k` the posterior predictive. Each term
splits as `log(p_k/θ) + log(θ/θ₀)` at `x_{k+1}`. The second terms are iid with mean
`D_KL(θ ‖ θ₀)` (strong law). The first terms tend to `0` because `p_k → θ` almost surely (strong
law for the counts), so their Cesàro mean tends to `0`.

The formal statement assumes `θ₀ⱼ > 0` wherever `θⱼ > 0`, that is `D_KL(θ ‖ θ₀) < ∞`; otherwise
`O_n(θ₀) = ∞` once a category with `θ₀ⱼ = 0` is observed, and the paper's statement holds in
extended arithmetic, which real-valued Lean does not express. Hence the verdict `conditional`.
The hypothesis `θ ≠ θ₀` is not needed: for `θ = θ₀` the limit is `0`. A.8 also credits Slutsky's
theorem for what is the algebra of almost sure limits (remark).

The remark after Theorem 2.3 (l.284), that the test rejects almost surely when `θ ≠ θ₀`, follows
from Gibbs' inequality, `D_KL(θ ‖ θ₀) > 0` (`catKL_pos`), and is proved under the same finiteness
hypothesis (`ae_exists_le_bfProc`, `measure_exists_le_bfProc_eq_one`).

### 2. Theorem 2.1 is false for a null on the boundary of the simplex (minor)

Theorem 2.1 (l.239–245) claims `E_{M₀}[O_n(θ₀) | F_{n−1}] = O_{n−1}(θ₀)` for `θ₀` in the simplex
`Δ^d`, which includes its boundary (l.199). The proof in A.6 (l.649–658) cancels
`p(x | M₀)` against itself, which is valid only where `p(x | M₀) > 0`. If `θ₀ⱼ = 0` for some `j`,
the conditional mean is `O_{n−1}(θ₀) (1 − ∑_{j : θ₀ⱼ = 0} p_{n−1}(j)) < O_{n−1}(θ₀)`, since the
predictive gives every category positive probability (by hand; Lean proves the supermartingale
property and one strict case). Lean counterexample
(`not_martingale_bfProc_boundary`): for `θ₀ = (1, 0)` and `α = (1, 1)`, `E[O_1(θ₀)] = 1/2` while
`O_0(θ₀) = 1`; the Python mirror checks `E[O_n] = 1/(n+1)` exactly. Repair: `O_n(θ₀)` is a
martingale when every `θ₀ⱼ > 0` (`martingale_bfProc`) and a nonnegative supermartingale on the closed
simplex (`supermartingale_bfProc`, from the general `predLR_supermartingale`). Theorem 2.2's
proof (A.7, l.659–676) uses only the supermartingale property, so Theorem 2.2 holds on the closed
simplex as stated (`measure_exists_le_bfProc_le`; remark). In SRM tests `θ₀` is the design allocation, which is
positive, so the slip does not affect the paper's application.

### 3. Program (15) maximizes `q`, which is unbounded (minor)

Program (15) (l.403–412) computes the composite-null p-value as "the inverse of the solution" of
`max q` subject to `c ≤ log q + ∑ᵢ Sᵢ(δᵢ + log ρᵢ − log ∑ⱼ ρⱼ e^{δⱼ})` and the hypothesis
constraints. With `c = log B(α + S) − log B(α)`, the constraint is equivalent to
`q ≥ O_n(σ_ρ(δ))` (`bayesFactor_softmaxρ_le_iff`), so every large `q` is feasible and the maximum is
`+∞` (`exists_feasible_q_ge`). (If `c` keeps the `log u` of program (14), the program mixes `u` and
`q` and makes no sense.) The text before it says to maximize `u`, which is minimizing `q = 1/u`.
Repair: `min q = inf_{δ ∈ H} O_n(σ_ρ(δ))` (`sInf_feasible_q_eq`), and the p-value `1/max(1, min q)` is
valid for the composite null `H` (`pComp_valid`). Verified in Lean.

### 4. Theorem 4.1 and Lemma A.3 need `Λ(T, ∞) = ∞` (minor)

Theorem 4.1 (l.481–488) says that for Poisson processes with intensities `ρᵢ e^{δᵢ} λ(t)`, the
next point after any time has mark `i` with probability `σ_ρ(δ)ᵢ` (eq. (16)). The proof reduces
to Lemma A.3 (l.748–775), whose computation uses `∫_T^∞ λ₀(τ) e^{−Λ₀(T,τ]} dτ = 1`. That holds only
if `Λ(T, ∞) = ∞`. The paper calls the waiting-time density `g(s)` a probability density, which
presumes this, but neither statement says so, and local integrability allows `Λ(T, ∞) < ∞`. Then
with positive probability there is no next point, and
`P(there is a next point and it has mark j) = σ_ρ(δ)_j (1 − e^{−A Λ(T,∞)})`, `A = ∑ ρ_k e^{δ_k}`
(`poisson_nextMark_of_tendsto`).

Lean counterexample, about Poisson processes and not only their densities
(`poisson_thm_4_1_counterexample`, `poisson_finite_mass_counterexample`): there are two independent
Poisson processes with intensity `e^{−t}` for which the next point after `T = 0` comes from process
1 with probability `(1 − e^{−2})/2 ≈ 0.432`, not `1/2`. With probability `e^{−2}` there is no next
point.

Repairs, all in Lean: the claim holds when `Λ(T, t] → ∞` (`poisson_nextMark_eq`,
`poisson_two_nextMark_eq`), and it holds for every `λ` conditional on there being a next point, if
`Λ(T, t] > 0` for some `t` (`poisson_cond_nextMark`). The conditional form is what inference from
observed points needs. The theorem also leaves unstated that the `d` processes are independent, which
both the race argument and the superposition step (l.776–782) need. The mirror test simulates the
next points for two pairs of intensities.

### 5. Section 4.2 drops the allocation from the intensity ratio (minor)

The caption of the case study's figure (l.531) says that the shaded region is the confidence
sequence for `λ₁(t)/λ₀(t)` from Corollary 3.2, and that the line is "the MLE of
`λ₁(t)/λ₀(t) = e^{δ₁−δ₀}`". The intensities of Theorem 4.1 are `λᵢ = ρᵢ e^{δᵢ} λ`, so
`λ₁/λ₀ = (ρ₁/ρ₀) e^{δ₁−δ₀}`, as §4.1 writes it (l.492). Witness: with `ρ = (0.8, 0.2)`, the split of
§4.1, and `δ₀ = δ₁`, the ratio is `1/4` and `e^{δ₁−δ₀}` is `1`. The text's reading that the sequence
"falls below 1.0", so that arm 1 has the lower rate (l.517), needs the same condition. Repair: the
corollary bounds `e^{δ₁−δ₀} = (ρ₀/ρ₁) λ₁/λ₀`, the rate per unit of allocation, which is the quantity
that shows a defect in the release. The error is harmless if the two arms have equal shares; the case
study does not state the allocation. Basis: exact arithmetic (mirror test), not formalized.

The caption of the Bernoulli figure at l.466, `p₁(t)/p₀(t) = exp(δ₁ − δ₀)`, is correct: the success
probability of §3 is `p_i(t) = e^{μ(t)} e^{δᵢ}`, with no factor `ρᵢ`.

### 6. The simulation settings violate their models (minor)

In §3.1 (l.434) the success probability of arm 2 is `e^{μ(i)} · 0.4` with
`μ(i) = ½ sin(7πi/n) + ½ ∈ [0, 1]`. It exceeds one whenever `μ(i) > log 2.5 ≈ 0.916`, for a share
`4(π − 2 asin(2 log 2.5 − 1))/(7π) ≈ 21.4%` of the units, and reaches `0.4e ≈ 1.087`; `n` is not
defined there. In §4.1 (l.492), `λ₁ = (ρ₁/ρ₀) e^{1.5} λ₀ ≈ 1.1204 λ₀` with
`λ₀(t) = 2000 sigmoid(sin(10πt) + 8t − 4)`. On `[0, 1]` (the range the sigmoid's `8t − 4` suggests)
`λ₁` exceeds 2000 on about 23.9% of the interval, first at `t ≈ 0.643`, and reaches about 2200.5 at
`t = 1`, so thinning a rate-2000 homogeneous process cannot produce it. The simulated data can't
follow the stated models at those points, whatever the code did there. The theorems are not
affected. Basis: numerical evaluation in the mirror test; the simulation code was not available.

### 7. Lemma A.1 bounds by `Z_0/u` (nit)

Lemma A.1 (l.662–669) prints `P[∃ n : Z_n ≥ u] ≤ Z_0/u`. For a random `Z_0` the right side is a
random variable; the bound is `E[Z_0]/u`, and it needs `u > 0` (`ville_maximal`). Exact check in
the mirror test: with `Z_n = Z_0 ∈ {0, 2}` equally likely, the left side is `1/2` at `u = 1`, which
exceeds `Z_0/u = 0` on half the space. The paper applies the lemma with `Z_0 = O_0 = 1`, where the printed form holds
(`ville_maximal_of_const`).

### 8. Appendix A.4 (nit)

The derivation of eq. (3) (l.593–612) labels the ratio `p(x | M₁)/p(x | M₀)` as `BF₀₁`, the
reverse of eq. (3)'s `BF₁₀`. Both marginals carry the multinomial coefficient of the counts,
which is the likelihood of `S_n`, not of the sequence `x_{1:n}`; it cancels, so the ratio is
right. Lean proves eq. (3) for the sequence, from the Dirichlet integral (`bfProc_eq_marginal_div`).
An earlier version of this note called the index `j` in `Γ(∑ⱼ α_{0,j} + ∑ᵢ x_{i,j})` free. It is not:
the outer sum binds the whole summand.

### 9. Appendix A.5 and Theorem 2.1 (nits)

In A.5 (l.614–646) the first line writes `p(θ, M₁)` for `p(θ | M₁)`, and the third writes
`p(xᵢ | x_{1:i−1} | M₁)`. The update itself is right (`bayesFactor_succ`, `mvBeta_add_single`).
Theorem 2.1 conditions on `F_{t−1}` for `F_{n−1}`, and draws the data from `Multinomial(1, θ)` while
taking the expectation under `M₀`, that is `θ = θ₀`. Basis: reading. An earlier version also called
the index `i` in `Γ(∑ᵢ α_{n−1,i} + x_{n,i})` free, which is wrong for the same reason as in finding 8.

### 10. Section 4 background (nits)

The definition of the intensity (l.478) requires `∫_B λ(t) dt ≤ ∞`, which should be `< ∞`, and the
waiting-time density `g(s) = λ(t + s) exp(−∫_0^s λ(t + s) ds)` integrates over the variable it
defines (read `∫_0^s λ(t + r) dr`). Lemma A.3 writes `λ₁ = e^{δ₁} λ(t)` for `λ₁(t)`. Basis: reading;
the corrected density is proved in Lean (`measureReal_nextTime_le_eq_integral`).

### 11. The confidence set figure of §3.1 (nit)

The caption gives the green dashed lines as the bounds `l^±_{573,c}` with `c = (0, −1, 1)`, that is on
`δ₂ − δ₁`. In `images/bernoulli_plane.png` they are vertical lines at the two extremes of the
horizontal axis `δ₁ − δ₀`, so `c` should be `(−1, 1, 0)`. The caption also names the axes as
`(δ₂ − δ₀, δ₁ − δ₀)` but gives the truth as `(log 3/2, log 2)`, the reverse order. Basis: reading the
caption against the figure.

## Remarks

- Theorem 2.2 and Theorem 2.4 are stated "for all `u ∈ [0, 1]`". The case `u = 0` reads `1/0 = ∞`:
  the event `O_n(θ₀) = ∞` is null (`measure_exists_prod_pow_eq_zero`), and `C_n(0) = {θ : O_n(θ) < ∞}` covers `θ`
  almost surely (`measure_exists_notMem_confSet_zero`). `confSet_coverage_of_nonneg` covers every `u ∈ [0, 1]`, and Corollaries
  2.5 and 3.2 and Theorem 3.1 are proved for every `u ≥ 0`.
- Programs (11) and (14) write the constraint with `≤`, which is the closure of `C_n(u)` and
  `K_n(u)`. When `C_n(u)` is nonempty, the maximum of `θᵢ` over the closure is `j⁺_{n,i}(u)`
  (`sSup_closedConfSet_eq_jUpper`, via the weighted AM–GM step of `prod_rpow_le_prod_add`), and the same
  holds for (14) and for both minimizations (`sSup_closedContrastSet_eq_lUpper`,
  `sInf_closedConfSet_eq_jLower`, `sInf_closedContrastSet_eq_lLower`).
- The contrast bounds of Corollary 3.2 can be infinite: before any data `K_0(u) = ℝ^d` for
  `u < 1`, and an arm with no successes leaves its `δᵢ` unbounded below. The corollary restricts
  to contrasts because `l⁺_{n,a}(u) = +∞` whenever `∑ aᵢ ≠ 0` (`lUpper_eq_top`).
- Eq. (12) is a statement about the next success after any time. Lean proves it for independent units
  with arbitrary time effects, given that there is a next success (`cond_firstSuccess_arm`). Given which
  units succeed, the arms are independent with law `σ_ρ(δ)` (`success_arms_prob_eq`), which is the
  sense in which the success counts are ancillary to `μ(t)`.
- §4 calls the total counts in each arm ancillary to `λ(t)`. At a fixed calendar time the count of arm
  `i` is Poisson with mean `ρᵢ e^{δᵢ} Λ`, which depends on `λ`. The claim is right for the counts among
  the first `n` points, or conditional on the total. No result uses the other reading (by hand).

## Extension: mixtures of priors

`Mixture.lean` goes beyond the paper, so nothing in it is tagged in `Paper.lean`. It covers two ways
of combining finitely many Dirichlet priors `α c` with weights `w c ≥ 0`, `∑ w c = 1`:

- `mixProc`, the prior mixture `∑ c, w c O_n^c`. It is a nonnegative supermartingale started at one
  under any null in the closed simplex (a martingale when `θ₀ > 0`), so its running-supremum p-value
  is always valid (`mixProc_isAlwaysValid`) and anytime valid (`mixProc_isAnytimeValid`).
- `stepProc`, the step mixture `∏_j ∑ c, w c O_{τ(j+1)}^c / O_{τ(j)}^c`, which averages each batch's
  evidence with the prior weights. For `θ₀ > 0` and any strictly increasing schedule `τ` fixed in
  advance with `τ 0 = 0`, it is a martingale over looks, and its p-value is always valid for the
  filtration read at the looks (`stepProc_isAlwaysValid`, `stepProc_isAnytimeValid`).

The step mixture is not the Bayes factor of a fixed prior. The proof writes it, at the looks, as the
likelihood ratio `predLR` of a forecast whose component weights restart at `w` after each look
(`resetForecast`, `stepProc_eq_predLR`), and then uses `predLR_martingale`. `spikeSlab_isAlwaysValid`
and `spikeSlab_step_isAlwaysValid` are the sample ratio mismatch case, with a spike
`Dirichlet(k θ₀)` and a flat slab, and `witness_spikeSlab` instantiates both. That the prior mixture
equals the marginal likelihood ratio of the mixture prior is not proved; it now needs only
linearity of the integral over `dirRatio_eq_integral`. Looks at data-dependent times are not covered for the step mixture.

Upstream search (`scripts/find-upstream.py -s lindon-malek-mixture`, 2026-12-21): finite mixtures of
test supermartingales were in PaperLib v4.36.0 (`Statistics/Sequential/EProcessMixture.lean`), which
v4.37.0 removed. `supermartingale_mixProc` is now proved by induction from Mathlib's
`Supermartingale.add` and `Supermartingale.smul_nonneg`, and the martingale form from
`Martingale.add` and `Martingale.smul`. The searches for the
step mixture (`fixed.?share`, `prequential`) found nothing relevant.

## Not formalized

- Eq. (2), the model under `M₁`, as a joint law of `θ` and the data. The prior enters through the
  marginal likelihood in eq. (3).
- The claim after Theorem 4.1 that the marks of successive points are independent
  `Multinomial(1, θ)` variables. Theorem 4.1 is proved for the next point after a fixed time `T`, not
  after the random time of the previous point, which needs the strong Markov property. The transfer
  of §3's results to §4 rests on this claim.
- The passage from eq. (12) to an infinite sequence of independent success arms, which Theorem 3.1
  takes as its law (a reading in the outline). `success_arms_prob_eq` proves independence given which
  units succeed, for finitely many units.
- The convexity of program (15); that of (11) and (14) is proved.
- The literature review (A.1–A.3), the simulations and case studies (§§3.1–3.2, §§4.1–4.2, A.9),
  and the figures. Findings 5, 6, and 11 record the slips found there. The numbers in the
  simulations and the case study were not checked, for lack of code.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 2.1 | every `θ₀ⱼ > 0` | the martingale property fails otherwise | omitted by the paper (finding 2) |
| Eq. (7), stopping-time form | every `θ₀ⱼ > 0` | in Lean `1/0 = 0`, so an infinite `O_n` has to be excluded on every path | side result; the display itself is proved without it |
| Lemma A.1 | `u > 0`, bound `E[Z_0]/u` | the bound divides by `u`, and `Z_0` may be random | omitted by the paper (finding 7) |
| Theorem 2.3 and its remark | `θ₀ⱼ > 0` wherever `θⱼ > 0` | otherwise the limit is `+∞`, which a real-valued statement doesn't express | restriction of the Lean, so the verdict is conditional (finding 1) |
| All results of §2 and §3 | `α_{0,i} > 0`, finitely many categories, at least one | the Dirichlet prior is not defined otherwise | implied by the setting |
| Eqs. (11) and (14), values | `u > 0`, and `C_n(u)` or `K_n(u)` nonempty | `log u` is in the constraint; a relaxed set can be one point when the strict set is empty | reading recorded in the outline |
| Eq. (12) | independent units | the probability of the next success factors over units | reading recorded in the outline |
| Theorem 3.1, Corollary 3.2, composite tests | success arms are iid with law `σ_ρ(δ)` | the results are Theorem 2.4 for that law | reading recorded in the outline |
| Eq. (14), eq. (15), identifiability | every `ρᵢ > 0` | `log ρᵢ` is in the constraint | implied by the setting |
| Eq. (15) | `0 < u < 1`, `H` nonempty for the value | the p-value is at most one | regularity |
| Theorem 4.1, Lemma A.3 | `Λ(T, ∞) = ∞`, or conditioning on a next point | otherwise there may be no next point | omitted by the paper (finding 4) |
| Theorem 4.1, Lemma A.3 | the processes are independent | the race factors over processes | reading recorded in the outline |
| Theorem 4.1, conditional form | `Λ(T, t] > 0` for some `t` | the conditioning event has positive probability | regularity |
| Lemma A.2 | the previous event time is a fixed time `t₀` | conditioning on a point at a random time is not formalized | reading recorded in the outline |

## Upstream search

Logs in `~/data/experiment-lib/logs/upstream-search/`, by `scripts/find-upstream.py`, 2026-12-24:
`2026-12-24-lindon-malek-rederiv-dirichlet.txt`, `2026-12-24-lindon-malek-rederiv-poisson.txt`, and
`2026-12-24-lindon-malek-rederiv-other.txt`.

- **Dirichlet integral: present, used.** `TauCeti.Probability.integral_prod_pow_dirichletMeasure`
  (`TauCeti/Probability/Distributions/Dirichlet/MixedMoments.lean`).
- **Poisson processes with a general intensity: present, used.**
  `TauCeti.Probability.IsPoissonRandomMeasure`, its void probabilities
  (`measureReal_apply_eq_zero_eq_exp`), its independence over disjoint sets (`indepFun_restrict`), and
  its construction (`Measure.isPoissonRandomMeasure_poissonLaw`), in
  `TauCeti/Probability/PointProcess/Poisson/`.
- **Which of several inhomogeneous processes has the next point: partial.** PaperLib has the race of
  exponential clocks at constant rates (`Probability/MarkovChain/ExponentialRace.lean`,
  `ContactProcessPhaseTransition/PoissonMerge.lean`), without a time-varying intensity. TauCeti has
  superposition, marking, and homogeneous interarrival times; the review read those module headers
  only. `FirstPoints.lean` proves the inhomogeneous case directly from the survival functions.
- **Ville's inequality and always valid p-values: present, used**, from the Johari, Koomen, Pekelis &
  Walsh formalization in this library.
- **Finite mixtures of test martingales:** see "Extension: mixtures of priors".

## Statement grades

The grades of the statements that existed before 2026-12-24 come from a reviewer who read only the
Lean. The entries for statements new or changed on that date (eq. (3) marginal form, eqs. (11) and
(14) values, eq. (12), the divergence remarks, and all of §4) were written with the Lean; an
independent reader then checked them and agreed with every grade.

```yaml
- alias: "eq_1"
  label: "Equation (1)"
  grade: "matched"
  back_translation: |
    A definition, not a theorem. IID(μ, X, θ): the X_n are measurable, mutually independent
    under μ, and μ(X_n = j) = θ_j for every n and j.
- alias: "eq_3_marginal"
  label: "Equation (3)"
  grade: "matched"
  back_translation: |
    ι finite, α_i > 0, θ0 any real vector, X any sequence of maps, S_n the counts of X_1..X_n. For every n
    and ω, (∫ Π_{k≤n} θ_{X_k(ω)} dDirichlet(α)(θ)) / Π_{k≤n} θ0_{X_k(ω)} = B(α+S_n)/B(α) · 1/θ0^{S_n}.
    Dirichlet(α) is TauCeti's `dirichletMeasure`. If θ0^{S_n} = 0 both sides are 0 in Lean and ∞ in the
    paper.
- alias: "eq_3"
  label: "Equation (3)"
  grade: "matched"
  back_translation: |
    A definition. BF(α, θ0, s) = (B(α+s)/B(α)) / Π θ0_i^{s_i}, for any real vectors α, θ0 and counts s.
    This is the right side of the paper's display.
- alias: "eq_3_poch"
  label: "Equation (3)"
  grade: "side result"
  back_translation: |
    ι finite nonempty, α_i > 0, θ0 any real vector, s any counts. Then
    BF(α,θ0,s) = Π_i (α_i)_{s_i} / ( (|α|)_{|s|} · Π θ0_i^{s_i} ), where (a)_k = a(a+1)...(a+k-1).
- alias: "eq_3_dirRatio_poch"
  label: "Equation (3)"
  grade: "side result"
  back_translation: |
    ι finite nonempty, α_i > 0. Then B(α+s)/B(α) = Π_i (α_i)_{s_i} / (|α|)_{|s|}.
- alias: "eq_3_pos"
  label: "Equation (3)"
  grade: "side result"
  back_translation: |
    ι finite nonempty, α_i > 0, θ0_i > 0 for all i. Then BF(α,θ0,s) > 0 for all s.
- alias: "eq_4"
  label: "Equation (4)"
  grade: "matched"
  back_translation: |
    ι finite nonempty, α_i > 0, θ0 any real vector, s counts, j a category. Then
    BF(α,θ0,s+e_j) = BF(α,θ0,s) · [ ((α_j+s_j)/(|α|+|s|)) / θ0_j ].
- alias: "eq_4_block"
  label: "Equation (4)"
  grade: "side result"
  back_translation: |
    ι finite nonempty, α_i > 0, counts s, t. Then R(α, s+t) = R(α,s) · R(α+s, t).
- alias: "eq_4_bayesFactor_block"
  label: "Equation (4)"
  grade: "side result"
  back_translation: |
    ι finite nonempty, α_i > 0, θ0 any real vector, counts s, t. BF(α,θ0,s+t) = BF(α,θ0,s) · BF(α+s,θ0,t).
- alias: "eq_4_predictive"
  label: "Equation (4)"
  grade: "side result"
  back_translation: |
    ι finite nonempty, α_i > 0, j a category. Then B(α+e_j)/B(α) = α_j/|α|.
- alias: "eq_4_unrolled"
  label: "Equation (4)"
  grade: "matched"
  back_translation: |
    ι finite nonempty, α_i > 0, θ0 any real vector, X any sequence of maps (no probability). Then,
    for every n and ω,
    BF(α,θ0,S_n) = Π_{k<n} pred(α,S_k)_{X_{k+1}} / θ0_{X_{k+1}}.
- alias: "thm_2_1"
  label: "Theorem 2.1"
  grade: "repair"
  back_translation: |
    μ a probability measure, IID(μ,X,θ0), θ0_j > 0 for every j, α_i > 0, ι finite nonempty.
    Then (O_n(θ0))_{n≥0} is a martingale with respect to F_n = σ(X_0..X_n) under μ.
- alias: "thm_2_1_supermartingale"
  label: "Theorem 2.1"
  grade: "repair"
  back_translation: |
    μ a probability measure, IID(μ,X,θ0) (θ0 anywhere in the closed simplex), α_i > 0, ι finite
    nonempty. Then O_n(θ0) is a supermartingale with respect to F_n.
- alias: "thm_2_1_boundary_counterexample"
  label: "Theorem 2.1"
  grade: "counterexample"
  back_translation: |
    There exist a probability measure μ on {0,1}^N under which the coordinates are IID with
    θ0 = (1,0) such that, with α = (1,1): E[O_1(θ0)] = 1/2, and O_n(θ0) is not a martingale for
    the coordinate filtration.
- alias: "thm_2_1_predLR"
  label: "Theorem 2.1"
  grade: "side result"
  back_translation: |
    μ a probability measure, G any filtration, ι finite, X_{n+1} G_{n+1}-measurable and
    independent of G_n with μ(X_{n+1}=j) = p_j for all n, j; q_n(ω)(j) G_n-measurable, q ≥ 0,
    Σ_j q_n(ω)(j) ≤ 1; p_j ≥ 0. Then M_n = Π_{k<n} q_k(X_{k+1})/p_{X_{k+1}} is a supermartingale
    with respect to G (factors are 0 where p_{X_{k+1}} = 0).
- alias: "lemma_A_1"
  label: "Lemma A.1"
  grade: "repair"
  back_translation: |
    μ a finite measure (not necessarily probability), Z a supermartingale with Z_n(ω) ≥ 0
    everywhere, u > 0. Then μ{∃ n, Z_n ≥ u} ≤ E[Z_0]/u.
- alias: "lemma_A_1_const"
  label: "Lemma A.1"
  grade: "repair"
  back_translation: |
    μ a probability measure, Z a nonnegative supermartingale with Z_0(ω) = c for every ω, u > 0.
    Then μ{∃ n, Z_n ≥ u} ≤ c/u.
- alias: "thm_2_2"
  label: "Theorem 2.2"
  grade: "matched"
  back_translation: |
    μ probability, IID(μ,X,θ0) (closed simplex), α_i > 0, ι finite nonempty, u > 0. Then
    μ{∃ n, O_n(θ0) ≥ 1/u} ≤ u.
- alias: "thm_2_2_zero"
  label: "Theorem 2.2"
  grade: "matched"
  back_translation: |
    μ probability, IID(μ,X,θ0), ι finite. Then μ{∃ n, Π_j θ0_j^{S_n(j)} = 0} = 0.
- alias: "eq_7"
  label: "Equation (7)"
  grade: "matched"
  back_translation: |
    μ probability, IID(μ,X,θ0) (closed simplex), α_i > 0, ι finite nonempty. Define p_0 = 1,
    p_{n+1} = min(p_n, 1/O_{n+1}(θ0)). Then for every u in [0,1], μ{∃ n, p_n ≤ u} ≤ u.
- alias: "eq_7_isAlwaysValid"
  label: "Equation (7)"
  grade: "side result"
  back_translation: |
    Same setting with θ0_j > 0 for all j. The process p_n above takes values in [0,1], is adapted
    to F_n, and for every stopping time T (values in N ∪ {∞}) and s in [0,1],
    μ{T < ∞ and p_T ≤ s} ≤ s.
- alias: "eq_7_running_sup"
  label: "Equation (7)"
  grade: "regularity"
  back_translation: |
    For any real process O and point ω with O_0(ω) = 1 and O_n(ω) > 0 for all n: the recursion
    p_0 = 1, p_{n+1} = min(p_n, 1/O_{n+1}) satisfies p_n(ω) = 1/max(1, max_{k≤n} O_k(ω)) for all n.
- alias: "thm_2_3"
  label: "Theorem 2.3"
  grade: "extra hypothesis"
  back_translation: |
    μ probability, IID(μ,X,θ), α_i > 0, ι finite nonempty, θ0 any real vector with θ0_j > 0
    whenever θ_j > 0. Then μ-a.s. (1/n) log O_n(θ0) → Σ_j θ_j log(θ_j/θ0_j).
- alias: "thm_2_3_power_one"
  label: "Remark after Theorem 2.3"
  grade: "extra hypothesis"
  back_translation: |
    μ probability, IID(μ,X,θ), α_i > 0, θ0 in the closed simplex, θ_j > 0 ⇒ θ0_j > 0, θ ≠ θ0,
    u > 0. Then μ-a.s. there is n with O_n(θ0) ≥ 1/u.
- alias: "thm_2_3_power_one_measure"
  label: "Remark after Theorem 2.3"
  grade: "extra hypothesis"
  back_translation: |
    Same hypotheses. μ{∃ n, O_n(θ0) ≥ 1/u} = 1.
- alias: "thm_2_3_diverges"
  label: "Remark after Theorem 2.3"
  grade: "extra hypothesis"
  back_translation: |
    μ probability, IID(μ,X,θ), α_i > 0, ι finite nonempty, θ0 in the closed simplex, θ_j > 0 ⇒ θ0_j > 0,
    θ ≠ θ0. Then μ-a.s. O_n(θ0) → ∞.
- alias: "thm_2_3_seqP_zero"
  label: "Remark after Theorem 2.3"
  grade: "extra hypothesis"
  back_translation: |
    Same hypotheses. μ-a.s. p_n → 0, with p_0 = 1 and p_{n+1} = min(p_n, 1/O_{n+1}(θ0)).
- alias: "catKL_pos"
  label: "Remark after Theorem 2.3"
  grade: "side result"
  back_translation: |
    θ, θ0 probability vectors on finite ι with θ_j > 0 ⇒ θ0_j > 0 and θ ≠ θ0. Then
    Σ_j θ_j log(θ_j/θ0_j) > 0.
- alias: "thm_2_4"
  label: "Theorem 2.4"
  grade: "matched"
  back_translation: |
    μ probability, IID(μ,X,θ) (closed simplex), α_i > 0, ι finite nonempty, u ≥ 0. Then
    μ{∀ n, θ ∈ C(α,u,S_n)} ≥ 1 − u.
- alias: "thm_2_4_pos"
  label: "Theorem 2.4"
  grade: "matched"
  back_translation: |
    μ probability, IID(μ,X,θ), α_i > 0, ι finite nonempty, u > 0. Then
    μ{∀ n, θ ∈ C(α,u,S_n)} ≥ 1 − u. (C(α,u,s) ⊆ C(α,0,s), so u → 0 also gives the u = 0 bound.)
- alias: "thm_2_4_zero"
  label: "Theorem 2.4"
  grade: "matched"
  back_translation: |
    μ probability, IID(μ,X,θ), α any real vector. Then μ{∃ n, θ ∉ C(α,0,S_n)} = 0, that is, a.s.
    θ^{S_n} > 0 for all n.
- alias: "thm_2_4_confSet"
  label: "Theorem 2.4"
  grade: "side result"
  back_translation: |
    u > 0, θ with θ^s > 0. Then θ ∈ C(α,u,s) iff θ ≥ 0, Σθ = 1 and BF(α,θ,s) < 1/u.
- alias: "convex_confSet"
  label: "Remark after Theorem 2.4"
  grade: "matched"
  back_translation: |
    ι finite nonempty, α_i > 0, u ≥ 0, any counts s. The set C(α,u,s) ⊆ R^ι is convex.
- alias: "cor_2_5"
  label: "Corollary 2.5"
  grade: "matched"
  back_translation: |
    μ probability, IID(μ,X,θ), α_i > 0, ι finite nonempty, u ≥ 0. Let
    j^-_n(i) = inf{θ'_i : θ' ∈ C(α,u,S_n)}, j^+_n(i) the sup. Then
    μ{∀ i ∀ n, j^-_n(i) ≤ θ_i ≤ j^+_n(i)} ≥ 1 − u.
    When C(α,u,S_n) is empty the Lean interval is [0,0]; it cannot contain every θ_i (they sum to 1), so the
    event is the same as with an empty interval.
- alias: "eq_11"
  label: "Equation (11)"
  grade: "regularity"
  back_translation: |
    ι finite nonempty, α_i > 0, u > 0, counts s, and C(α,u,s) nonempty. Then for every i,
    sup{θ_i : θ ≥ 0, Σθ = 1, u·R(α,s) ≤ θ^s} = sup{θ_i : θ ∈ C(α,u,s)}.
- alias: "eq_11_constraint"
  label: "Equation (11)"
  grade: "side result"
  back_translation: |
    ι finite nonempty, α_i > 0, u > 0, θ any real vector with θ^s > 0. Then
    log R(α,s) + log u ≤ Σ s_i log θ_i iff u·R(α,s) ≤ θ^s.
- alias: "eq_11_lower"
  label: "Equation (11)"
  grade: "regularity"
  back_translation: |
    ι finite nonempty, α_i > 0, u > 0, counts s, and C(α,u,s) nonempty. Then for every i,
    inf{θ_i : θ ≥ 0, Σθ = 1, u·R(α,s) ≤ θ^s} = inf{θ_i : θ ∈ C(α,u,s)}.
- alias: "eq_11_convex"
  label: "Equation (11)"
  grade: "regularity"
  back_translation: |
    ι finite nonempty, α_i > 0, u > 0, counts s. The set {θ ≥ 0 : Σθ = 1, u·R(α,s) ≤ θ^s} is convex.
- alias: "eq_12_next_success"
  label: "Equation (12)"
  grade: "matched"
  back_translation: |
    μ probability, ι finite. For units k = 0, 1, ... the pairs (J_k, Y_k) of arm and outcome are independent,
    P(J_k = i) = ρ_i, and P(J_k = i, Y_k = 1) = ρ_i e^{m_k} e^{δ_i}, with m any real sequence. Conditional on
    some unit succeeding, the first unit that succeeds has arm i with probability ρ_i e^{δ_i}/Σ_j ρ_j e^{δ_j}.
- alias: "eq_12_unit"
  label: "Equation (12)"
  grade: "matched"
  back_translation: |
    Same model. For every unit k, P(J_k = i | Y_k = 1) = ρ_i e^{δ_i}/Σ_j ρ_j e^{δ_j}.
- alias: "eq_12_success_arms"
  label: "Equation (12)"
  grade: "matched"
  back_translation: |
    Same model. For finite sets S ⊆ F of units and arms g_k,
    P(within F exactly the units in S succeed, and J_k = g_k for k ∈ S)
    = Π_{k∈S} softmax(ρ,δ)_{g_k} · P(within F exactly the units in S succeed).
- alias: "eq_12"
  label: "Equation (12)"
  grade: "side result"
  back_translation: |
    For any real vectors ρ, δ, real m and category i:
    ρ_i e^m e^{δ_i} / Σ_j ρ_j e^m e^{δ_j} = softmax(ρ,δ)_i.
- alias: "eq_12_first_success"
  label: "Equation (12)"
  grade: "side result"
  back_translation: |
    For any ρ, δ with Σ_j ρ_j e^{δ_j} ≠ 0, any real sequence m_k, natural m and i. Let
    q_k = Σ_j ρ_j e^{m_k} e^{δ_j}, N_k = Π_{l<k}(1−q_l). Then
    Σ_{k<m} N_k ρ_i e^{m_k} e^{δ_i} = softmax(ρ,δ)_i · (1 − N_m).
- alias: "softmax_eq_iff"
  label: "Section 3, identifiability"
  grade: "matched"
  back_translation: |
    ι finite nonempty, ρ_i > 0. For all δ, δ': softmax(ρ,δ) = softmax(ρ,δ') iff there is c with
    δ'_i = δ_i + c for all i.
- alias: "contrast_identified"
  label: "Section 3, identifiability"
  grade: "matched"
  back_translation: |
    ρ_i > 0, ι finite nonempty. If softmax(ρ,δ) = softmax(ρ,δ') and Σ a_i = 0 then
    Σ a_i δ_i = Σ a_i δ'_i.
- alias: "softmax_eq_self_iff"
  label: "Section 3, identifiability"
  grade: "matched"
  back_translation: |
    ρ_i > 0, Σρ = 1, ι finite nonempty. softmax(ρ,δ) = ρ iff δ is constant.
- alias: "thm_3_1"
  label: "Theorem 3.1"
  grade: "matched"
  back_translation: |
    μ probability, ι finite nonempty, IID(μ,X,softmax(ρ,δ)), α_i > 0, u ≥ 0. Then
    μ{∀ n, δ ∈ K(ρ,α,u,S_n)} ≥ 1 − u.
- alias: "cor_3_2"
  label: "Corollary 3.2"
  grade: "matched"
  back_translation: |
    Same hypotheses. With l^-_n(a), l^+_n(a) the inf and sup in the extended reals of Σ a_i d_i
    over d ∈ K(ρ,α,u,S_n):
    μ{∀ a with Σa = 0, ∀ n, l^-_n(a) ≤ Σ a_i δ_i ≤ l^+_n(a)} ≥ 1 − u.
- alias: "cor_3_2_noncontrast"
  label: "Corollary 3.2"
  grade: "side result"
  back_translation: |
    For any ρ, α, u, s: if some δ lies in K(ρ,α,u,s) and Σ a_i ≠ 0, then
    sup{Σ a_i d_i : d ∈ K} = +∞.
- alias: "composite_test"
  label: "Section 3, composite hypotheses"
  grade: "matched"
  back_translation: |
    μ probability, IID(μ,X,softmax(ρ,δ)), α_i > 0, u > 0, H ⊆ R^ι with δ ∈ H. Then
    μ{∃ n, H ∩ K(ρ,α,u,S_n) = ∅} ≤ u.
- alias: "contrastSet_anti"
  label: "Section 3, composite hypotheses"
  grade: "matched"
  back_translation: |
    ι finite nonempty, α_i > 0, u ≤ v, any ρ and s. K(ρ,α,v,s) ⊆ K(ρ,α,u,s).
- alias: "eq_14_value"
  label: "Equation (14)"
  grade: "regularity"
  back_translation: |
    ι finite nonempty, ρ_i > 0, α_i > 0, u > 0, counts s, K(ρ,α,u,s) nonempty, a any real vector. In the
    extended reals, sup{Σ a_i δ_i : log R(α,s) + log u ≤ Σ_i s_i (δ_i + log ρ_i − log Σ_j ρ_j e^{δ_j})}
    = sup{Σ a_i δ_i : δ ∈ K(ρ,α,u,s)}.
- alias: "eq_14_lower"
  label: "Equation (14)"
  grade: "regularity"
  back_translation: |
    Same hypotheses, with inf in place of sup on both sides.
- alias: "eq_14_convex"
  label: "Equation (14)"
  grade: "matched"
  back_translation: |
    ι finite nonempty, ρ_i > 0, any α, u, s. The set of δ satisfying the constraint of (14) is convex.
- alias: "eq_14"
  label: "Equation (14)"
  grade: "side result"
  back_translation: |
    ι finite nonempty, ρ_i > 0, α_i > 0, u > 0, counts s, δ ∈ R^ι.
    log R(α,s) + log u ≤ Σ_i s_i (δ_i + log ρ_i − log Σ_j ρ_j e^{δ_j}) iff
    u·R(α,s) ≤ Π softmax(ρ,δ)_i^{s_i}.
- alias: "eq_15_unbounded"
  label: "Equation (15)"
  grade: "counterexample"
  back_translation: |
    ρ_i > 0, α_i > 0, ι finite nonempty, s, δ, and any real M. There is q ≥ M, q > 0, with
    log R(α,s) ≤ log q + Σ_i s_i (δ_i + log ρ_i − log Σ_j ρ_j e^{δ_j}).
- alias: "eq_15_constraint"
  label: "Equation (15)"
  grade: "side result"
  back_translation: |
    ρ_i > 0, α_i > 0, q > 0: log R(α,s) ≤ log q + Σ_i s_i(δ_i + log ρ_i − log Σ_j ρ_j e^{δ_j})
    iff BF(α, softmax(ρ,δ), s) ≤ q.
- alias: "eq_15_min"
  label: "Equation (15)"
  grade: "repair"
  back_translation: |
    ρ_i > 0, α_i > 0, H ⊆ R^ι nonempty, counts s. Then
    inf{q > 0 : ∃ δ ∈ H satisfying the log constraint} = inf_{δ∈H} BF(α, softmax(ρ,δ), s).
- alias: "eq_15_pvalue"
  label: "Equation (15)"
  grade: "repair"
  back_translation: |
    μ probability, ρ_i > 0, IID(μ,X,softmax(ρ,δ)), α_i > 0, δ ∈ H, 0 < u < 1. Let
    p(s) = 1/max(1, inf_{d∈H} BF(α,softmax(ρ,d),s)). Then μ{∃ n, p(S_n) ≤ u} ≤ u.
- alias: "poisson_waiting_time"
  label: "Section 4, Poisson processes"
  grade: "matched"
  back_translation: |
    N a Poisson random measure on R under a probability μ, with mean measure λ(t) dt, λ ≥ 0 locally
    integrable. τ is the time of its first point after T. For t ≥ T,
    P(τ ∈ (T, t]) = ∫_T^t λ(s) exp(−∫_T^s λ) ds.
- alias: "poisson_memoryless"
  label: "Section 4, Poisson processes"
  grade: "matched"
  back_translation: |
    N a Poisson random measure on R with any mean measure. For all T, t, the restriction of N to (−∞, T] is
    independent of the pair (first point after T, N((T, t])).
- alias: "thm_4_1"
  label: "Theorem 4.1"
  grade: "repair"
  back_translation: |
    N_k (k ∈ ι) are independent Poisson random measures on R under a probability μ, N_k with mean measure
    ρ_k e^{δ_k} λ(t) dt, λ ≥ 0 locally integrable. τ_k is the time of the first point of N_k after T (∞ if none).
    ρ ≥ 0, Σρ = 1, ι finite. If ∫_T^t λ → ∞ as t → ∞, then
    P(τ_j < ∞ and τ_j < τ_k for all k ≠ j) = ρ_j e^{δ_j}/Σ_k ρ_k e^{δ_k}.
- alias: "thm_4_1_general"
  label: "Theorem 4.1"
  grade: "repair"
  back_translation: |
    N_k (k ∈ ι) are independent Poisson random measures on R under a probability μ, N_k with mean measure
    ρ_k e^{δ_k} λ(t) dt, λ ≥ 0 locally integrable. τ_k is the time of the first point of N_k after T (∞ if none).
    ρ ≥ 0, Σρ = 1, ι finite. Then
    P(τ_j < ∞ and τ_j < τ_k for all k ≠ j) = softmax(ρ,δ)_j · P(τ_k < ∞ for some k).
- alias: "thm_4_1_conditional"
  label: "Theorem 4.1"
  grade: "repair"
  back_translation: |
    N_k (k ∈ ι) are independent Poisson random measures on R under a probability μ, N_k with mean measure
    ρ_k e^{δ_k} λ(t) dt, λ ≥ 0 locally integrable. τ_k is the time of the first point of N_k after T (∞ if none).
    ρ ≥ 0, Σρ = 1, ι finite. If ∫_T^t λ > 0 for some t, then
    P(τ_j < ∞ and τ_j < τ_k for all k ≠ j | τ_k < ∞ for some k) = softmax(ρ,δ)_j.
- alias: "thm_4_1_finite"
  label: "Theorem 4.1"
  grade: "repair"
  back_translation: |
    N_k (k ∈ ι) are independent Poisson random measures on R under a probability μ, N_k with mean measure
    ρ_k e^{δ_k} λ(t) dt, λ ≥ 0 locally integrable. τ_k is the time of the first point of N_k after T (∞ if none).
    ρ ≥ 0, Σρ = 1, ι finite. If ∫_T^t λ → L < ∞, then with A = Σ_k ρ_k e^{δ_k}
    P(τ_j < ∞ and τ_j < τ_k for all k ≠ j) = softmax(ρ,δ)_j (1 − e^{−AL}).
- alias: "thm_4_1_counterexample"
  label: "Theorem 4.1"
  grade: "counterexample"
  back_translation: |
    There are two independent Poisson random measures with mean measure (1/2) e^{log 2} e^{−t} dt such that
    the first point after 0 exists and comes from process 1 with probability (1 − e^{−2})/2, while
    softmax((1/2,1/2),(log 2,log 2))_1 = 1/2 is larger.
- alias: "lemma_A_2"
  label: "Lemma A.2"
  grade: "matched"
  back_translation: |
    N a Poisson random measure on R under a probability μ, with mean measure λ(t) dt, λ ≥ 0 locally
    integrable, t0 ≤ T ≤ t. τ is its first point after t0. Then
    P(τ ∈ (T, t] | τ > T) = ∫_T^t λ(s) exp(−∫_T^s λ) ds.
- alias: "lemma_A_3_counterexample"
  label: "Lemma A.3"
  grade: "counterexample"
  back_translation: |
    There are two independent Poisson random measures with mean measure e^0 e^{−t} dt for which
    P(τ_1 < τ_0) = (1 − e^{−2})/2, which is less than e^0/(e^0 + e^0) = 1/2 (T = 0).
- alias: "lemma_A_3"
  label: "Lemma A.3"
  grade: "repair"
  back_translation: |
    N_0, N_1 independent Poisson random measures on R with mean measures e^{δ_0} λ(t) dt and e^{δ_1} λ(t) dt,
    λ ≥ 0 locally integrable, ∫_T^t λ → ∞. Then P(τ_1 < τ_0) = e^{δ_1}/(e^{δ_0} + e^{δ_1}), τ_k the first point
    of N_k after T.
- alias: "lemma_A_3_race"
  label: "Lemma A.3"
  grade: "side result"
  back_translation: |
    λ continuous, a any real vector with A = Σa ≠ 0, any T, t, j. Then
    ∫_T^t f_j = (a_j/A)(1 − e^{−AΛ(T,t)}).
```

## Proof sketches

```yaml
- label: "Equation (1)"
  sketch: |
    A model definition, not a theorem. `IsIIDCat` asks for measurable, mutually independent
    categorical variables `X n` with `P(X n = j) = θ_j`; a `Multinomial(1, θ)` vector is the
    one-hot vector of `X n`. `exists_isIIDCat` builds such variables as the coordinates of an
    infinite product measure.
- label: "Equation (3)"
  sketch: |
    TauCeti's `integral_prod_pow_dirichletMeasure` gives the Dirichlet moment
    `∫ θ^s dDirichlet(α)` as a product of Gamma ratios, which is `B(α+s)/B(α)`
    (`dirRatio_eq_integral`). The likelihood of the sequence `x_{1:n}` is `θ^{S_n}`, by grouping the
    factors by category (`prod_observations_eq_prod_counts`), so the ratio of the two marginal
    likelihoods is the closed form (`bfProc_eq_marginal_div`). `Gamma_add_nat` turns every Gamma ratio
    into a rising factorial, which gives `bayesFactor_eq_poch` and positivity. The paper's derivation
    uses the likelihood of the counts, whose multinomial coefficient cancels.
- label: "Equation (4)"
  sketch: |
    `dirRatio_add` cancels the intermediate normalizer `B(α+s)`, which is the conjugate update.
    `mvBeta_add_single` reads the one-observation ratio `α_j/|α|` off the rising-factorial form,
    so one new observation in category `j` multiplies the Bayes factor by the predictive
    probability over `θ₀_j` (`bayesFactor_succ`). `bfProc_eq_predLR` applies this by induction on
    `n` to write `O_n` as a product of predictive ratios.
- label: "Theorem 2.1"
  sketch: |
    Write `O_n` as the likelihood ratio of the predictive forecast (`bfProc_eq_predLR`). Since
    `X (n+1)` is independent of the past, the integral of `O_{n+1}` over a past event splits into a
    sum over categories (`setIntegral_predLR_succ`); each `θ₀_j` cancels when it is positive, and
    the predictive probabilities sum to one, giving a martingale (`predLR_martingale`). On the
    closed simplex a category with `θ₀_j = 0` drops out of the sum, which leaves a supermartingale
    (`predLR_supermartingale`). The printed statement fails there: with `θ₀ = (1, 0)` and
    `α = (1, 1)`, `E[O_1] = 1/2` while `O_0 = 1` (`not_martingale_bfProc_boundary`), because the
    paper's proof cancels `p(x | M₀)` where it is zero.
- label: "Lemma A.1"
  sketch: |
    Ville's inequality is the library's `ville_real`, which bounds by `E[Z_0]/u`. When `Z_0` is the
    constant `c`, the expectation is `c`, which recovers the printed `Z_0/u`. For a random `Z_0` the
    printed bound fails: `Z_n = Z_0` equal to 0 or 2 with equal probability has left side 1/2 at
    `u = 1`, while `Z_0/u` is 0 on half of the space.
- label: "Theorem 2.2"
  sketch: |
    `O_n` is a nonnegative supermartingale with `O_0 = 1` on the whole closed simplex
    (`supermartingale_bfProc`), so `ville_prob` at level `1/u` gives the bound. The paper cites the
    martingale property, which fails on the boundary; the supermartingale property is enough. For
    `u = 0`, read as `O_n = ∞`, a category of null probability zero is almost surely never observed
    (`measure_exists_prod_pow_eq_zero`).
- label: "Equation (7)"
  sketch: |
    Where every observed category has positive null probability, all `O_n` are positive and the
    recursion equals the running-supremum p-value `1/max(1, max_{k≤n} O_k)`, by induction
    (`seqP_eq_mPValue`). Validity is then `mPValue_anytime` for the supermartingale `O_n`; the
    remaining sample points form a null set. With every `θ₀_j > 0` the two processes agree
    everywhere, and `mPValue_isAlwaysValid` gives validity at stopping times.
- label: "Theorem 2.3"
  sketch: |
    Unroll `log O_n` into a sum of logs of predictive ratios and split each term as
    `log(p_k/θ) + log(θ/θ₀)` at the observed category. The second terms are iid, so their average
    tends to the divergence by the strong law. The predictive `p_k` tends to `θ` because the
    empirical frequencies do, so the first terms tend to zero and so does their Cesàro average.
    This avoids the paper's Stirling expansion, whose stated remainder is wrong. Lean assumes
    `θ₀_j > 0` wherever `θ_j > 0`.
- label: "Remark after Theorem 2.3"
  sketch: |
    Gibbs' inequality (`catKL_pos`) writes the divergence as `∑ θ₀_j klFun(θ_j/θ₀_j)`, which is
    positive unless `θ = θ₀`. By Theorem 2.3, `log O_n / n` eventually exceeds half the divergence,
    so `log O_n` grows linearly and passes `log(1/u)` (`ae_exists_le_bfProc`), and the event has
    probability one. Lean assumes `θ₀_j > 0` wherever `θ_j > 0`.
    The same growth gives `O_n → ∞` (`ae_tendsto_bfProc_atTop`), and `0 ≤ p_n ≤ 1/O_n` then gives
    `p_n → 0` (`ae_tendsto_seqP_zero`).
- label: "Theorem 2.4"
  sketch: |
    Off the null set where an observed category has `θ_j = 0`, `θ` leaves `C_n(u)` exactly when
    `O_n(θ) ≥ 1/u` (`mem_confSet_iff`), so Theorem 2.2 at the true `θ` bounds the probability of a
    miss by `u`. At `u = 0` a miss requires an observed category of probability zero, which almost
    surely never happens.
- label: "Remark after Theorem 2.4"
  sketch: |
    For two points of `C_n(u)` and weights `a + b = 1`, the weighted AM-GM inequality gives
    `(θ^s)^a (θ'^s)^b ≤ (aθ + bθ')^s` (`prod_rpow_le_prod_add`). Both factors on the left exceed the
    corresponding power of `u B(α+s)/B(α)`, so the mixed point is in the set. This is the concavity
    of the log-likelihood in multiplicative form, with no logarithm of zero.
- label: "Corollary 2.5"
  sketch: |
    On the event of Theorem 2.4 the true `θ` lies in every `C_n(u)`. Coordinates on the simplex are
    bounded between 0 and 1, so `θ_i` lies between the infimum and the supremum of the `i`-th
    coordinate over `C_n(u)`, for all `i` and `n` at once.
- label: "Equation (11)"
  sketch: |
    Away from `θ^s = 0`, taking logarithms turns the program's constraint into
    `u B(α+s)/B(α) ≤ θ^s` (`confSet_constraint_iff`). If `C_n(u)` has a point, every point on the
    segment from a point of the relaxed set toward it lies in `C_n(u)`, except the first endpoint
    (`segment_mem_confSet`). Letting the step tend to zero shows that the two suprema of `θ_i`
    agree, and so do the two infima (`sInf_closedConfSet_eq_jLower`). The relaxed set is convex by
    the weighted AM-GM step of the remark after Theorem 2.4 (`convex_closedConfSet`).
- label: "Equation (12)"
  sketch: |
    At one unit, `P(J = i, Y = 1) = ρ_i e^{μ} e^{δ_i}`, and dividing by the sum over arms cancels
    `e^{μ}` (`arm_prob_eq_softmaxρ`, `cond_success_arm`). For a finite set of units, independence of the
    units factors the probability of a pattern of successes and arms, and each success contributes a
    factor `σ_ρ(δ)` (`success_arms_prob_eq`). The event that the next success is at unit `k` is the case
    of one success, in the last place, among the first `k + 1` units. Summing over `k` gives `σ_ρ(δ)_i`
    times the probability of a success (`firstSuccess_arm`), and that probability is positive
    (`cond_firstSuccess_arm`).
- label: "Section 3, identifiability"
  sketch: |
    Adding a constant to `δ` cancels in `σ_ρ`. Conversely, taking logs of
    `σ_ρ(δ)_i = σ_ρ(δ')_i` shows that `δ'_i − δ_i` is the difference of the two log normalizers,
    the same for every `i` (`softmaxρ_eq_iff`). Contrasts annihilate that constant, and comparing
    with `δ = 0` shows that `σ_ρ(δ) = ρ` exactly when `δ` is constant.
- label: "Theorem 3.1"
  sketch: |
    `K_n(u)` is the preimage of `C_n(u)` under `σ_ρ`, so the statement is Theorem 2.4 at
    `θ = σ_ρ(δ)` (`confSet_coverage_of_nonneg`). The successive success arms are assumed
    independent with law `σ_ρ(δ)`, the reading recorded in the outline.
- label: "Corollary 3.2"
  sketch: |
    When `δ` lies in `K_n(u)`, every contrast of `δ` lies between the infimum and supremum over
    `K_n(u)`, taken in the extended reals, so Theorem 3.1 covers all contrasts and times at once.
    For `∑ a_i ≠ 0` and nonempty `K_n(u)`, shifting `δ` by a large constant stays in the set and
    makes the upper bound infinite (`lUpper_eq_top`).
- label: "Section 3, composite hypotheses"
  sketch: |
    If `δ ∈ H` and `H ∩ K_n(u)` is empty, then `δ ∉ K_n(u)`, so the type I error is at most the
    miss probability of Theorem 2.4. Monotonicity in `u` follows from that of `C_n(u)`
    (`confSet_anti`).
- label: "Equation (14)"
  sketch: |
    The logarithm of `σ_ρ(δ)^s` is the sum in the program's constraint (`log_softmaxρ`), so the
    constraint is `u B(α+s)/B(α) ≤ σ_ρ(δ)^s` (`contrastSet_constraint_iff`). Given a point `δ₁` of `K_n(u)`
    and a feasible `δ`, the segment from `σ_ρ(δ)` to `σ_ρ(δ₁)` lies in `C_n(u)` after its first endpoint
    (`segment_mem_confSet`). Mapping it back by `δ_i = log(θ_i/ρ_i)` plus a constant gives points of
    `K_n(u)` that tend to `δ` (`exists_tendsto_of_mem_closedContrastSet`), so the relaxed and strict sets
    have the same supremum and infimum of `∑ a_i δ_i`. Convexity of the feasible set is the convexity of
    log-sum-exp, proved from that of the exponential (`log_sum_rho_exp_le`).
- label: "Equation (15)"
  sketch: |
    For `q > 0` the constraint is `O_n(σ_ρ(δ)) ≤ q` (`bayesFactor_softmaxρ_le_iff`). Every larger
    `q` is therefore feasible and the printed maximization is unbounded (`exists_feasible_q_ge`).
    Minimizing instead gives the infimum of `O_n(σ_ρ(δ))` over `H` (`sInf_feasible_q_eq`). If
    `1/max(1, inf)` is at most `u < 1`, the odds at the true `δ ∈ H` are at least `1/u`, so
    Theorem 2.2 gives validity (`pComp_valid`).
- label: "Section 4, Poisson processes"
  sketch: |
    A Poisson process is TauCeti's `IsPoissonRandomMeasure` with mean measure `λ(t) dt`. The next point
    after `T` comes after `t` essentially when `(T, t]` is empty, which has probability `e^{−∫_T^t λ}`
    (`measureReal_apply_eq_zero_eq_exp`). Comparing with `(T, r]` for `r` decreasing to `t` removes the
    gap between the two events (`measureReal_lt_nextTime`). An integration for a locally integrable `λ`
    turns the difference of two survival probabilities into the integral of the density
    (`integral_firstPoint_density`). The memoryless property is the independence of the restrictions of
    the process to `(−∞, T]` and `(T, ∞)` (`indepFun_restrict`), since the next point and the count
    depend only on the second.
- label: "Theorem 4.1"
  sketch: |
    The times of the next points of the `d` processes are independent, with survival functions
    `e^{−a_k Λ(T,t]}` (`isFirstPoints_nextTime`). Let `F_j(t)` be the probability that the first of them is
    `τ_j` and falls in `(T, t]`. Over `(s, t]` it grows by the probability that `τ_j` falls there and the
    others come later, up to an error of order `Λ(s,t]²`. A function with quadratic increments is
    constant (`eq_of_abs_sub_le_sq`), so `F_j(t) = (a_j/A)(1 − e^{−AΛ(T,t]})` (`measureReal_firstBy`), with no
    continuity of `λ`. Letting `t → ∞` gives `σ_ρ(δ)_j` times the probability that there is a next point,
    which is `1` when `Λ(T, ∞) = ∞` and `1 − e^{−AL}` when it is `L`. The printed statement fails for two
    processes with intensity `e^{−t}`, which exist as a product of Poisson laws
    (`exists_independent_poisson`): the value is `(1 − e^{−2})/2`. The paper superposes the other
    processes and uses Lemma A.3, where the gap sits.
- label: "Lemma A.2"
  sketch: |
    The first point after `t₀` has survival function `e^{−∫_{t₀}^t λ}` (`measureReal_lt_nextTime`). Given
    that it exceeds `T`, the probability of `(T, t]` is one minus the ratio of the survival functions at
    `t` and `T`, which is `1 − e^{−∫_T^t λ}`, and that is the integral of the stated density
    (`cond_firstPoint_eq_integral`, `integral_firstPoint_density`).
- label: "Lemma A.3"
  sketch: |
    This is the case of two processes in the argument for Theorem 4.1, with `a_k = e^{δ_k}`
    (`poisson_two_nextMark_eq`). The printed proof sets the integral of one process's next-point density
    over `(T, ∞)` to one, which needs `Λ(T, ∞) = ∞`. For two independent Poisson processes with intensity
    `e^{−t}` the probability is `(1 − e^{−2})/2`, not `1/2` (`poisson_finite_mass_counterexample`): with
    probability `e^{−2}` there is no next point. `race_integral` is the integral the paper computes, for
    continuous `λ`; the Lean proof does not use it.
```
