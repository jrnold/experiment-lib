# Proof check: Chawla & Syrgkanis, "The Double Diagonal Estimator: Reducing Bias in Two-Sided Marketplace Experiments" (arXiv:2610.41294)

Lean: `ExperimentLib/Papers/ChawlaSyrgkanis/` (namespace `ExperimentLib.ChawlaSyrgkanis`):
`DoubleDiagonal.lean` (the model, the DD identity, the bias coefficients and the threshold),
`SteadyState.lean` (existence and uniqueness of the steady state, Assumption 2, and the biases as
functions of `ε`), `Jacobian.lean` (Lemmas 8 and 9, Corollary 2), `Threshold.lean` (Theorem 1 at the
steady state, Lemma 6, Corollary 1, and the abstract's claim), `Witness.lean` and
`WitnessApplied.lean` (the App. A.9 values at `a = 1` and instances of the theorems), and
`Paper.lean` (the index). Built by the `ExperimentLib.Papers.ChawlaSyrgkanis.+` glob. Sorry-free;
the aliases use only `propext`, `Classical.choice` and `Quot.sound`.

Mirror test: `tests/test_exact_chawla_syrgkanis.py`, written on 2026-12-24. The paper also ships a
SymPy notebook (`double_diagonal_sympy_proofs_supplement.ipynb`, in the source folder), which was
not run.

Provenance: moved on 2026-12-13 from the budget-splitting project's `prior-work/`, written
2026-12-11 (those files are not in the current checkouts). The review of 2026-12-24 changed the
statements listed under "Verification".

Source: arXiv v1 (30 Oct 2026, the only version); LaTeX in
`~/data/experiment-lib/papers/2610.41294/src/`. Licence: CC BY 4.0
(`formalPapers := .eligible`; packaging adds the attribution header). Theorems (1 to 5), lemmas
(1 to 9), corollaries (1, 2), definitions (1 to 3), assumptions (1, 2) and Remark 1 have
separate counters.

Read from: LaTeX source

This line and the outline below were written by a backfill that read `src/main.tex` (arXiv v1) on
2026-12-24. How the original check of 2026-12-11 read the paper is unrecorded.

## Summary

No numbered result is wrong, apart from one boundary point of Corollary 1. The abstract and the
conclusion overstate Theorem 1 by dropping a condition on `αL`. Theorem 1 (i) to (v), Theorems 2 to
5, Lemmas 1 to 9, and Corollary 2 are proved in Lean as stated, at the unique steady state of the
market.

Findings:

1. **The abstract's "at most twice" needs a condition on `αL` (minor; Lean).** The abstract
   (main.tex line 80) and the conclusion (line 731) say that DD's bias is smaller whenever the
   outside option is at most twice as attractive as platform options, with no condition on `αL`. At
   `a = 49/30` and `αL = 19/20`, `ŝ_C = 7/10` and `Ψ = −69/18200 < 0`, so DD has the larger bias for
   all small `ε > 0` (`twice_counterexample`). The claim holds for `αL < √3 − 1 ≈ 0.732`
   (`abs_lt_of_le_two`), and this bound is sharp: `a*(√3 − 1) = 2`, and above it the claim fails at
   `a = 2` (`aStar_sqrt_three_sub_one`, `abs_lt_two_of_sqrt_three_lt`). With `4/3` in place of
   "twice" no condition is needed (`four_thirds_lt_aStar`). The body is careful: Theorem 1 (iv) takes
   `αL = 1/2` and line 587 takes `αL ≤ 1/2`, so no numbered result is affected. A numerical instance
   at finite `ε` (50 digits, mirror test): `a = 2`, `αL = 0.9`, `ε = 10⁻³` give
   `Bias_DD = −5.66e−5` and `Bias_TSRN = 4.80e−5`.
2. **Corollary 1's "if and only if" fails at `a = a*` (remark; exact computation).** There the
   first-order terms of the two biases cancel. With `s = s*(αL)`, the `ε²` coefficient of
   `|Bias_TSRN| − |Bias_DD|` is
   `−s(s − 1)²(6s⁵ − 13s⁴ − s³ + 26s² − 28s + 8)/(2(s − 2)³(s² + 4s − 4))`. It is positive on
   `[2/3, (√17 − 1)/4]`, the range of `s*` (an exact mesh bound in the mirror test), and about
   `0.0435` at `αL = 1/2`. So DD has strictly lower bias at `a = a*` for small `ε > 0`, although
   `a < a*` fails. The formula was checked exactly at six rational points and at `αL = 1/2`; that the
   expansion gives the sign for small `ε` uses the smoothness of the steady state (by hand). Lean
   proves the equivalence for `a ≠ a*` (`eventually_abs_lt_iff_half`). This is the boundary of a
   strict inequality, and Theorem 1 (iii) and Theorem 4 say nothing at `a = a*`.
3. **`L` and `M` are not listed (nit; read from the source).** App. A.9 says that the
   polynomials `L` and `M` are listed in App. C. They are not. The identity they serve,
   `R = 16(a + 4)³ Q(a, αL)`, is true (exact computation at 30 points from the polynomials that are
   listed).

Remarks:

4. **Theorem 4 by a different route (remark; Lean).** Substituting `s = ŝ_C(a)`, so that
   `a = s²/(1 − s)`, makes every first-order quantity rational in `s` and `αL`, and the sign of
   `Ψ` becomes that of a quadratic with one root in `(0, 1)` (`psi_eq`, `psiPoly_factor`).
   Uniqueness of `a*` then needs neither Lemma 6 nor the paper's conjugate, simple-zero and
   connectedness argument.
5. **The steady state is unique (remark; Lean).** The paper asserts this before (4) and uses it in
   App. A.5, without a proof or a reference there. It is true: `existsUnique_steadyState` proves
   existence and uniqueness for any finite numbers of types. So the biases are functions of `ε`
   (`signedBiasDD`, `signedBiasTSRN`), and Theorems 1 to 3 hold at the steady state, not only along
   an assumed solution branch.
6. **Assumption 1 is without loss of generality only for a common turnover rate (remark; by
   hand).** The paper's argument says "homogeneous". With type-specific `τ_j`, which (3) allows and
   scenario S19 uses, summing (4) gives `GTE = ∑_j τ_j(s_control,j − s_treatment,j)`, so Lemma 1 does
   not hold as printed there.
7. **"Opposite directions" is a small-effect statement (remark; numerical).** The abstract drops
   "small". At `a = 1`, `αL = 1/2`, `ε = 100` the DD bias is about `+0.054` (50 digits, mirror test),
   so both estimators overestimate there. The contribution list and Theorems 1 to 3 say "small".

## Paper outline

Statements are the LaTeX environments of `src/main.tex`, extracted by line range with the paper's
macros unexpanded and a few lines broken before a `>` so the outline check does not read them as
template placeholders (`\TTE` prints GTE, `\GTE` prints a hat over GTE, `\sC` is $s_C^*$, `\sT` is
$s_T^*$, `\hatsC` and `\hatsT` are the global steady states, `\aL` is $\alpha_L$, `\aC` is
$\alpha_C$, `\eps` is $\varepsilon$). Equation numbers in readings are those of the compiled order
of the numbered displays.

```yaml
estimand: "GTE = Q_treatment - Q_control, the difference of steady-state total booking rates under global P tilde and global P (eqs. (6), (27))"
settings:
  mean_field_global:
    random: "nothing; the mean-field model is deterministic"
    fixed: "types, masses rho, shares phi, arrival rate mu, turnover tau = 1, outside options, matching matrices P and P tilde"
    law: "steady state of the flow equations (4) under one matrix for everyone"
    results: ["Remark 1", "Assumption 1", "Section 3, unique steady state", "Definition 1", "Lemma 1"]
  two_sided_experiment:
    random: "nothing; assignment probabilities act as deterministic mass fractions"
    fixed: "the global primitives plus alpha_C and alpha_L"
    law: "steady state of the doubled-type market with matrix P_e (8) to (10)"
    results: ["Lemma 2"]
  single_type:
    random: "nothing; deterministic"
    fixed: "a > 0, alpha_L in (0, 1), alpha_C = 1/2, mu = 1, control propensity 1, treatment 1 + eps"
    law: "global steady states (23), (25) and experimental steady state (31), (32); asymptotics are eps to 0 from above"
    results: ["Abstract, outside option at most twice", "Assumption 2", "Lemma 3", "Lemma 4", "Lemma 5", "Definition 2", "Theorem 1", "Definition 3", "Theorem 2", "Theorem 3", "Lemma 6", "Theorem 4", "Corollary 1", "Theorem 5", "Lemma 7", "Lemma 8", "Lemma 9", "Corollary 2"]
results:
  - label: "Abstract, outside option at most twice"
    kind: "result"
    source: "own"
    # main.tex line 80; line 731 (Conclusion) repeats it with "at most about twice"
    statement: |2-
      in particular, DD's bias is smaller whenever the outside option is at most twice as attractive as platform options
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Theorem 1"]
    readings:
      - choice: "which alpha_L"
        reading: "every alpha_L in (0, 1), since the sentence states no condition"
        evidence: "neither the abstract nor the conclusion mentions alpha_L; Theorem 1 (iv) fixes alpha_L = 1/2 and main.tex line 587 takes alpha_L at most 1/2"
      - choice: "outside option at most twice as attractive"
        reading: "a at most 2, the control propensity being 1"
        evidence: "Assumption 2 (iii) and Theorem 1 (iv)"
      - choice: "size of the treatment effect"
        reading: "all small eps > 0"
        evidence: "the conclusion says in the small treatment effect regime; the abstract leaves it out"
  - label: "Section 3, unique steady state"
    kind: "result"
    source: "own"
    # main.tex lines 174 to 177
    statement: |2-
      The dynamical system \eqref{eq:dynamics} admits a unique steady state $s^*$ characterized by zero net flow:
      \begin{equation}\label{eq:steady_state}
      (\rho - s^*) \cdot \tau = \mu \sum_i \phi_i \cdot \pi_i(s^*).
      \end{equation}
    inherits: []
    depends_on: []
    readings:
      - choice: "among which states"
        reading: "states with nonnegative components, at tau = 1, for nonnegative rho, phi, mu and P and positive outside options"
        evidence: "the state is a vector of masses, and the signs of P and of the outside options are stated with (1)"
      - choice: "what is claimed about the dynamics"
        reading: "exactly one state has zero net flow; no convergence claim"
        evidence: "the sentence speaks of a steady state only"
  - label: "Remark 1"
    kind: "definition"
    source: "own"
    # main.tex lines 151 to 153
    statement: |2-
      \begin{remark}[Microfoundation]
      The choice probability \eqref{eq:choice_prob} arises from an attention-logit model: each listing of type $j$ enters customer $i$'s consideration set with probability $\alpha_{ij}$, and the customer chooses proportionally to values $v_{ij}$ among considered listings. With $s_j$ available listings, the expected consideration set contains $\alpha_{ij} s_j$ listings of type $j$, yielding \eqref{eq:choice_prob} with $P_{ij} = v_{ij} \alpha_{ij}$.
      \end{remark}
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    # main.tex lines 179 to 180
    statement: |2-
      \begin{assumption}[Normalization, without loss of generality] We assume that $\tau=1$.
      \end{assumption}
    inherits: []
    depends_on: []
    readings:
      - choice: "what tau = 1 means"
        reading: "every listing type has turnover tau_j = 1, and mu stands for mu/tau"
        evidence: "the paragraph before it (main.tex line 178) rescales a homogeneous turnover rate"
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    # main.tex lines 190 to 196
    statement: |2-
      \begin{definition}[Global Treatment Effect]
      Let $s^*_{\text{control}}$ denote the steady state under $P$ and $s^*_{\text{treatment}}$ the steady state under $\tilde{P}$. The \emph{Global Treatment Effect} (GTE) is:
      \begin{equation}\label{eqn:gte}
      \text{GTE} = Q_{\text{treatment}} - Q_{\text{control}},
      \end{equation}
      where $Q_{\text{treatment}}$ and $Q_{\text{control}}$ are the booking rates at the respective steady states.
      \end{definition}
    inherits: ["Assumption 1"]
    depends_on: []
    readings:
      - choice: "which steady state"
        reading: "the steady states of (rho - s) = mu sum_i phi_i pi_i(s) under P and under P tilde; Q is their total booking rate (5)"
        evidence: "eqs. (4) to (6); uniqueness of the steady state is asserted before (4) without proof, and proved here"
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    # main.tex lines 200 to 206
    statement: |2-
      \begin{lemma}
          Under the mean field market model the GTE is equal to the difference between steady state available inventory under control, vs. steady state available inventory under treatment:
          \begin{align}\label{eqn:gte-alt}
              GTE = \sum_{j=1}^m s_{\text{control}, j}^{*} - \sum_{j=1}^m s_{\text{treatment},j}^{*}
          \end{align}
          i.e., it measures how many less total listings remain available on the platform in steady state.
      \end{lemma}
    inherits: ["Assumption 1"]
    depends_on: ["Definition 1"]
    readings: []
  - label: "Lemma 2"
    kind: "result"
    source: "own"
    # main.tex lines 302 to 311
    statement: |2-
      \begin{lemma}\label{lem:equiv-form}
          Under the mean field market model the normalized difference in experimental steady state availabilities between control and treated listings can be written as the following estimator:
          \begin{align}
              \frac{1}{1-\aL} \sum_{j=1}^m s_{(j,0)}^* - \frac{1}{\aL} \sum_{j=1}^m s_{(j,1)}^* = \frac{Q_{11} + Q_{01}}{\aL} - \frac{Q_{10} + Q_{00}}{1-\aL}
          \end{align}
          We will refer to the right hand side as the \emph{Double Diagonal} (DD) estimator:
      \begin{equation}\label{eq:DD}
      \GTE_{\text{DD}} = \frac{Q_{11} + Q_{01}}{\aL} - \frac{Q_{10} + Q_{00}}{1 - \aL}.
      \end{equation}
      \end{lemma}
    inherits: ["Assumption 1"]
    depends_on: ["Definition 1"]
    readings:
      - choice: "which alpha_C and alpha_L"
        reading: "any alpha_C in [0, 1] and alpha_L in (0, 1), any n and m, total listing mass 1"
        evidence: "the proof uses sum_j rho_j = 1 and divides by alpha_L and 1 - alpha_L only"
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    # main.tex lines 369 to 379
    statement: |2-
      \begin{assumption}[Analytical Framework]\label{ass:model}
      We assume:
      \begin{enumerate}
          \item[(i)] Single customer type and single listing type ($n = m = 1$).
          \item[(ii)] Balanced flow: the arrival rate of customers equals the return rate of occupied listings, $\mu/\tau = 1$.
          \item[(iii)] Normalized control propensity: the matching propensity under control is normalized to $1$.
          \item[(iv)] Small treatment effect: the treatment propensity is $1 + \eps$ for $\eps \geq 0$.
          \item[(v)] Balanced customer randomization: $\aC = \frac{1}{2}$.
          \item[(vi)] Non-trivial listing randomization: $\aL \in (0, 1)$.
      \end{enumerate}
      \end{assumption}
    inherits: ["Assumption 1"]
    depends_on: []
    readings:
      - choice: "the outside option a"
        reading: "a > 0 is the outside option of the single customer type"
        evidence: "stated in the paragraph after the assumption (main.tex line 381)"
      - choice: "sign of eps"
        reading: "eps >= 0; derivatives at eps = 0 are of the two-sided smooth extension"
        evidence: "item (iv) and the implicit function theorem argument of App. A.5"
  - label: "Lemma 3"
    kind: "result"
    source: "own"
    # main.tex lines 393 to 402
    statement: |2-
      \begin{lemma}[Control Steady State]\label{lem:control_ss}
      Under global control, the steady-state inventory $\hatsC$ satisfies:
      \begin{equation}
      1 - \hatsC = \frac{\hatsC}{a + \hatsC}.
      \end{equation}
      The unique positive solution is:
      \begin{equation}\label{eq:hatsC}
      \hatsC = \frac{-a + \sqrt{a^2 + 4a}}{2} = \frac{-a + \sqrt{a}\sqrt{a+4}}{2}.
      \end{equation}
      \end{lemma}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: []
    readings:
      - choice: "meaning of unique"
        reading: "the only s > 0 solving the displayed equation"
        evidence: "the statement says unique positive solution"
  - label: "Lemma 4"
    kind: "result"
    source: "own"
    # main.tex lines 404 to 413
    statement: |2-
      \begin{lemma}[Treatment Steady State]\label{lem:treatment_ss}
      Under global treatment with propensity $(1+\eps)$, the steady-state inventory $\hatsT$ satisfies:
      \begin{equation}
      1 - \hatsT = \frac{(1 + \eps)\hatsT}{a + (1 + \eps)\hatsT}.
      \end{equation}
      The unique positive solution is:
      \begin{equation}\label{eq:hatsT}
      \hatsT = \frac{-a + \sqrt{a^2 + 4a(1 + \eps)}}{2(1 + \eps)} = \frac{-a + \sqrt{a}\sqrt{a + 4(1 + \eps)}}{2(1 + \eps)}.
      \end{equation}
      \end{lemma}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: []
    readings:
      - choice: "meaning of unique"
        reading: "the only s > 0 solving the displayed equation, for eps >= 0"
        evidence: "the statement says unique positive solution"
  - label: "Lemma 5"
    kind: "result"
    source: "own"
    # main.tex lines 421 to 426
    statement: |2-
      \begin{lemma}[Derivative of GTE]\label{lem:dTTE}
      The derivative of the true treatment effect at $\eps = 0$ is:
      \begin{equation}\label{eq:dTTE}
      \frac{\dd(\TTE)}{\dd\eps}\bigg|_{\eps=0} = \frac{4a^{3/2}}{\sqrt{a+4}\left(\sqrt{a}\sqrt{a+4} + a\right)^2} > 0 \quad \text{for all } a > 0.
      \end{equation}
      \end{lemma}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Lemma 3", "Lemma 4"]
    readings: []
  - label: "Definition 2"
    kind: "definition"
    source: "own"
    # main.tex lines 471 to 477
    statement: |2-
      \begin{definition}[Signed Bias]\label{def:bias}
      The signed biases are:
      \begin{align*}
      \BiasDD(\eps) &\coloneqq \GTE_{\text{DD}}(\eps) - \TTE(\eps), &
      \BiasTSRN(\eps) &\coloneqq \GTE_{\text{TSRN}}(\eps) - \TTE(\eps).
      \end{align*}
      \end{definition}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Lemma 2"]
    readings:
      - choice: "which estimators and effect"
        reading: "GTE_DD(eps) is (20) reduced to (33), GTE_TSRN(eps) is (13) with alpha_C = 1/2, and the effect is (27), all at the experimental steady state"
        evidence: "eqs. (13), (27), (33), and (34)"
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    # main.tex lines 479 to 488
    statement: |2-
      \begin{theorem}[Main Result]\label{thm:main}
      Under Assumption~\ref{ass:model}, fix $a>0$ and $\aL\in(0,1)$. Then:
      \begin{enumerate}
          \item[(i)] \textbf{DD Underestimation:} $\BiasDD(\epsilon) < 0$ for all sufficiently small $\eps
      >0$ (DD underestimates the true treatment effect).
          \item[(ii)] \textbf{TSRN Overestimation:} $\BiasTSRN(\epsilon) > 0$ for all sufficiently small $\eps>0$ (TSRN overestimates the true treatment effect).
          \item[(iii)] \textbf{Threshold:} There is a unique $a^*(\aL) > 0$, not depending on $\eps$, with the following property. If $a < a^*(\aL)$, then $|\BiasDD(\eps)| < |\BiasTSRN(\eps)|$ for all sufficiently small $\eps
      >0$. If $a > a^*(\aL)$, then $|\BiasDD(\eps)| > |\BiasTSRN(\eps)|$ for all sufficiently small $\eps>0$.
          \item[(iv)] \textbf{Explicit Formula:} $a^*(1/2)=\frac43+\frac{8\sqrt7}{21} \approx 2.34$. So for $\aL=\frac12$, DD's bias is smaller whenever the outside option is at most about twice as attractive as platform options.
          \item[(v)] \textbf{Monotonicity:} $\dd a^*/\dd\aL < 0$ for all $\aL \in (0, 1)$.
      \end{enumerate}
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Definition 2", "Theorem 2", "Theorem 3", "Theorem 4", "Corollary 1", "Theorem 5"]
    readings:
      - choice: "quantifier on epsilon"
        reading: "there is eps0 > 0, depending on a and alpha_L, such that the inequality holds for every eps in (0, eps0)"
        evidence: "the proofs argue from the derivative at eps = 0 with a and alpha_L fixed"
      - choice: "which experimental steady state"
        reading: "the steady state (s_C*, s_T*) of (31) and (32) for each small eps"
        evidence: "App. A.5 asserts it is unique and differentiable in eps; both are proved here"
      - choice: "what a* is unique for"
        reading: "a*(alpha_L) is the only positive number with both displayed implications"
        evidence: "item (iii) states the property; the number is that of Theorem 4"
  - label: "Definition 3"
    kind: "definition"
    source: "own"
    # main.tex lines 498 to 504
    statement: |2-
      \begin{definition}[Bias Derivatives]\label{def:bias_deriv}
      Define the first-order bias coefficients:
      \begin{align*}
      \mathcal{B}_{\text{DD}}(a, \aL) &\coloneqq \frac{\dd(\BiasDD)}{\dd\eps}\bigg|_{\eps=0}, &
      \mathcal{B}_{\text{TSRN}}(a, \aL) &\coloneqq \frac{\dd(\BiasTSRN)}{\dd\eps}\bigg|_{\eps=0}.
      \end{align*}
      \end{definition}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Definition 2"]
    readings: []
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    # main.tex lines 508 to 515
    statement: |2-
      \begin{theorem}[DD Underestimates]\label{thm:dd_under}
      For all $a > 0$ and $\aL \in (0, 1)$:
      \begin{equation}
      \mathcal{B}_{\text{DD}}(a, \aL) < 0.
      \end{equation}
      Moreover, $\mathcal{B}_{\text{DD}}$ is independent of $\aL$. Consequently, for small enough $\eps > 0$, the DD estimator underestimates the true treatment effect:
      \[\GTE_{\text{DD}} < \TTE.\]
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Definition 3", "Lemma 7", "Corollary 2", "Lemma 5"]
    readings:
      - choice: "quantifier on epsilon"
        reading: "there is eps0 > 0, depending on a and alpha_L, such that the inequality holds for every eps in (0, eps0)"
        evidence: "the proofs argue from the derivative at eps = 0 with a and alpha_L fixed"
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    # main.tex lines 518 to 524
    statement: |2-
      \begin{theorem}[TSRN Overestimates]\label{thm:tsrn_over}
      For all $a > 0$ and $\aL \in (0, 1)$:
      \begin{equation}
      \mathcal{B}_{\text{TSRN}}(a, \aL) > 0.
      \end{equation}
      Consequently, for small $\eps > 0$, the TSRN estimator overestimates the true treatment effect: \[\GTE_{\text{TSRN}} > \TTE.\]
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Definition 3", "Lemma 7", "Corollary 2", "Lemma 5"]
    readings:
      - choice: "quantifier on epsilon"
        reading: "there is eps0 > 0, depending on a and alpha_L, such that the inequality holds for every eps in (0, eps0)"
        evidence: "the proofs argue from the derivative at eps = 0 with a and alpha_L fixed"
  - label: "Lemma 6"
    kind: "result"
    source: "own"
    # main.tex lines 548 to 555
    statement: |2-
      \begin{lemma}[Boundary Behavior of $\Psi$]\label{lem:asymp}
      For fixed $\aL \in (0, 1)$:
      \begin{enumerate}
          \item[(i)] As $a \to 0^+$: $\Psi(a, \aL) \to \frac{\aL - 1}{\aL - 2} > 0$.
          \item[(ii)] As $a \to +\infty$: $\Psi(a, \aL) \to 0^-$ (i.e., $\Psi \to 0$ from below).
      \end{enumerate}
      In particular, $\Psi$ is strictly positive near $a = 0$ and strictly negative for all sufficiently large $a$.
      \end{lemma}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Theorem 2", "Theorem 3"]
    readings:
      - choice: "definition of Psi"
        reading: "Psi = B_DD + B_TSRN"
        evidence: "the display before the lemma (main.tex line 535)"
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    # main.tex lines 566 to 576
    statement: |2-
      \begin{theorem}[Uniqueness of Critical Threshold]\label{thm:unique}
      For each $\aL \in (0, 1)$, there exists a unique $a^*(\aL) > 0$ such that $\Psi(a^*(\aL), \aL) = 0$. Furthermore:
      \begin{enumerate}
          \item[(i)] For $a < a^*(\aL)$: $\Psi
      > 0$, hence $|\BiasDD| < |\BiasTSRN|$.
          \item[(ii)] For $a > a^*(\aL)$: $\Psi < 0$, hence $|\BiasDD|
      > |\BiasTSRN|$.
      \end{enumerate}
      The threshold has the closed-form expression:
      \begin{equation}
      a^*(\aL) = \frac{4(2\aL^2 - 8\aL + 7) + 4\sqrt{8\aL^2 - 24\aL + 17}}{2(\aL - 2)(\aL - 4)}.
      \end{equation}
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Theorem 2", "Theorem 3", "Lemma 6"]
    readings:
      - choice: "the bias inequalities in (i) and (ii), printed without a quantifier on eps"
        reading: "|B_DD| is smaller than |B_TSRN| in (i) and larger in (ii), hence the same for |Bias(eps)| for all eps in (0, eps0(a, alpha_L))"
        evidence: "App. A.9, sign characterization (main.tex lines 1220 to 1228)"
  - label: "Corollary 1"
    kind: "result"
    source: "own"
    # main.tex lines 579 to 585
    statement: |2-
      \begin{corollary}[Explicit Threshold at $\aL = 1/2$]\label{thm:explicit}
      When $\aL = \frac{1}{2}$:
      \begin{equation*}
      a^* = \frac{4}{3} + \frac{8\sqrt{7}}{21} \approx 2.34.
      \end{equation*}
      Thus, for $\aL = \frac{1}{2}$ and small $\eps > 0$: DD has lower bias than TSRN if and only if $a < a^* \approx 2.34$.
      \end{corollary}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Theorem 4"]
    readings:
      - choice: "the closing \"if and only if\" at a = a*"
        reading: "two claims are taken: the value of a*, and the equivalence for a other than a*"
        evidence: "first-order coefficients decide only a != a*. At a = a* they cancel and the eps^2 coefficient of |Bias_TSRN| - |Bias_DD| is positive (exact computation, finding 2), so the printed only if fails at that one point"
  - label: "Theorem 5"
    kind: "result"
    source: "own"
    # main.tex lines 588 to 593
    statement: |2-
      \begin{theorem}[Monotonicity of Threshold]\label{thm:mono}
      The threshold $a^*(\aL)$ is strictly decreasing in $\aL$:
      \begin{equation}
      \frac{\dd a^*}{\dd\aL} < 0 \quad \text{for all } \aL \in (0, 1).
      \end{equation}
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Theorem 4"]
    readings: []
  - label: "Lemma 7"
    kind: "result"
    source: "own"
    # main.tex lines 804 to 819
    statement: |2-
      \begin{lemma}[Experimental Steady State at $\eps = 0$]\label{lem:exp_ss_0}
      At $\eps = 0$, define:
      \begin{align*}
      \phi &\coloneqq \frac{D}{N}, &
      \begin{aligned}
          D &\coloneqq \frac{a + \sqrt{a^2 + 4a}}{2} = \frac{a + \sqrt{a}\sqrt{a+4}}{2}, \\
      N &\coloneqq D + 1 = \frac{a + 2 + \sqrt{a}\sqrt{a+4}}{2},
      \end{aligned}
      \end{align*}
      Then the experimental steady states at $\eps = 0$ are:
      \begin{equation}\label{eq:ss_at_0}
      \sC\big|_{\eps=0} = (1 - \aL)\phi, \qquad \sT\big|_{\eps=0} = \aL\phi.
      \end{equation}
      Moreover, $\phi=\hatsC$, hence, $\sC  = (1 - \aL)\hatsC$ and
          $\sT = \aL \hatsC$ and $D_1\mid_{\epsilon=0} = D_2\mid_{\epsilon=0} = a + \phi$.
      \end{lemma}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Lemma 3"]
    readings:
      - choice: "whether uniqueness is claimed"
        reading: "the positive solution of the eps = 0 system is the displayed point"
        evidence: "the statement says the steady states are these; the proof derives them from the equations"
  - label: "Lemma 8"
    kind: "result"
    source: "own"
    # main.tex lines 887 to 901
    statement: |2-
      \begin{lemma}\label{lem:jacobian}
      The Jacobian of $F=(F_1, F_2)$ with respect to $(\sC, \sT)$ at $\eps = 0$ is:
      \begin{equation}
      J = \begin{pmatrix} A_{11} & A_{12} \\ A_{21} & A_{22} \end{pmatrix}, \qquad
      \begin{aligned}
      A_{11} &= -1 - \frac{a + \sT}{D^2}, \quad & A_{12} &= \frac{\sC}{D^2}, \\
      A_{21} &= \frac{\sT}{D^2}, \quad & A_{22} &= -1 - \frac{a + \sC}{D^2},
      \end{aligned}
      \end{equation}
      with $D = a + \sC + \sT$. Moreover,
      \[
      \det J = 1+\frac{a+D}{D^2}+\frac{a}{D^3}>0,
      \]
      so $J$ is nonsingular.
      \end{lemma}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Lemma 7"]
    readings: []
  - label: "Lemma 9"
    kind: "result"
    source: "own"
    # main.tex lines 917 to 923
    statement: |2-
      \begin{lemma}\label{lem:forcing}
      The partial derivatives of $F=(F_1, F_2)$ with respect to $\eps$ at $\eps = 0$ are:
      \begin{align}
      B_1 \coloneqq \frac{\partial F_1}{\partial \eps}\bigg|_{\eps=0} = \frac{\sC\sT}{2D^2}, \qquad
      B_2 \coloneqq \frac{\partial F_2}{\partial \eps}\bigg|_{\eps=0} = -\frac{\sT(a + \sC)}{2D^2}.
      \end{align}
      \end{lemma}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Lemma 7"]
    readings: []
  - label: "Corollary 2"
    kind: "result"
    source: "own"
    # main.tex lines 939 to 946
    statement: |2-
      \begin{corollary}[Steady-State Derivatives]\label{cor:cramer}
      By the implicit function theorem~\eqref{eq:IFT} and the standard $2\times 2$ inverse formula:
      \begin{align}
      \frac{\dd\sC}{\dd\eps}\bigg|_{\eps=0} &= \frac{-B_1 A_{22} + B_2 A_{12}}{\det(J)}, \label{eq:dsC}\\
      \frac{\dd\sT}{\dd\eps}\bigg|_{\eps=0} &= \frac{-B_2 A_{11} + B_1 A_{21}}{\det(J)}, \label{eq:dsT}
      \end{align}
      where $A_{ij}$ are from Lemma~\ref{lem:jacobian}, $B_i$ from Lemma~\ref{lem:forcing}, and $\det(J) = A_{11}A_{22} - A_{12}A_{21}$.
      \end{corollary}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Lemma 8", "Lemma 9", "Lemma 7"]
    readings:
      - choice: "which solution is differentiated"
        reading: "the continuously differentiable solution of F = 0 through the eps = 0 steady state"
        evidence: "eq. (60) and the paragraph before Lemma 8"
symbols:
  - name: "\\TTE"
    meaning: "GTE(eps), the true effect (27); the macro name is TTE but it prints GTE"
  - name: "\\GTE"
    meaning: "an estimator (hat GTE), subscripted DD (20) or TSRN (13)"
  - name: "s_C^*, s_T^*"
    meaning: "experimental availabilities of the control and treatment listing cohorts, not rescaled"
  - name: "hat s_C, hat s_T"
    meaning: "availabilities under global control and global treatment"
  - name: "epsilon_i versus eps"
    meaning: "epsilon_i is the outside option of customer type i; eps is the treatment effect size"
  - name: "phi"
    meaning: "customer type shares in Section 3; in Lemma 7 it is D/N, equal to hat s_C"
  - name: "D, D_1, D_2"
    meaning: "D_1 = a + s_C + (1+eps) s_T and D_2 = a + s_C + s_T; in Lemma 7, D = (a + sqrt(a^2 + 4a))/2 = a + hat s_C; D(t) in the appendix is a polynomial denominator"
  - name: "s"
    meaning: "availability vector in Section 3; the argument of the quadratic Q(s, alpha_L), standing for a, in App. A.9"
  - name: "Q"
    meaning: "total booking rate (5); cohort matrix Q_dz (12); the quadratic Q(s, alpha_L) of App. A.9"
```

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Corollary 1, equivalence (`eventually_abs_lt_iff_half`) | `a ≠ 4/3 + 8√7/21` | First-order terms cancel at `a = a*`, where the printed "only if" fails (finding 2) | Omitted by the paper; hence `conditional`, severity `remark` |
| Abstract's claim (`abs_lt_of_le_two`) | `αL < √3 − 1` | False above it (finding 1) | Omitted by the abstract and the conclusion |
| Steady state (`existsUnique_steadyState`) | `φ, ρ, μ, P ≥ 0`, outside options `> 0` (`Market.Admissible`) | Positive denominators and monotonicity | Stated or implied by Section 3 |
| Steady state | Nonnegative components | Negative solutions are not states | Implied: the state is a vector of masses |
| Lemma 2 | `∑_j ρ_j = 1`, `αL ∉ {0, 1}` | The cohort masses are `αL` and `1 − αL` | Stated in Section 3; implied by the estimator |
| Lemma 4 | `1 + ε > 0` | Division by `1 + ε` | Weaker than the paper's `ε ≥ 0` |
| Lemma 9 | `a + s_C + s_T ≠ 0` | The denominator `D` | Holds at the steady state |

The derivatives at `ε = 0` are two-sided, for the steady state extended to `ε > −1`; the paper has
`ε ≥ 0`. The two-sided derivative gives the one-sided one.

## What is formalized

| Paper | Verdict | Severity | Lean |
|---|---|---|---|
| Abstract, outside option at most twice | corrected | minor | `twice_counterexample`, `abs_lt_of_le_two`, `abs_lt_two_of_sqrt_three_lt`, `four_thirds_lt_aStar` |
| Section 3, unique steady state | asStated | remark | `existsUnique_steadyState` |
| Definition 1 | asStated | none | `globalEffect` (closed form (27): `globalEffect_single`) |
| Lemma 1 | asStated | none | `gte_eq_sum_sub_sum`, any numbers of types |
| Lemma 2 | asStated | none | `availability_diff_eq_ddEst`, via `cohort_flow`, any numbers of types |
| Assumption 2 | asStated | none | `AnalyticalFramework` (`AnalyticalFramework.bias_eq`) |
| Lemmas 3 and 4 | asStated | none | `sHat_spec`, `sHatT_spec` (the model's steady states: `steadyState_control`, `steadyState_treatment`) |
| Lemma 5 | asStated | none | `hasDerivAt_gte`, `gteDeriv_eq` |
| Definitions 2 and 3 | asStated | none | `signedBiasDD`, `signedBiasTSRN`, `bDD`, `bTSRN` |
| Theorem 1 | asStated | none | `bias_comparison`, `isThreshold_iff`, `aStar_half`, `hasDerivAt_aStar` |
| Theorems 2 and 3 | asStated | none | `hasDerivAt_signedBiasDD`, `bDD_neg`, `hasDerivAt_signedBiasTSRN`, `bTSRN_pos` |
| Lemma 6 | asStated | none | `psi_tendsto_zero_right`, `psi_tendsto_atTop` |
| Theorem 4 | asStated | remark | `psi_eq_zero_iff`, `psi_pos_iff`, `psi_neg_iff`, `aStar_eq_closedForm` |
| Corollary 1 | conditional | remark | `aStar_half`, `eventually_abs_lt_iff_half` |
| Theorem 5 | asStated | none | `aStar_strictAntiOn`, `hasDerivAt_aStar` |
| Lemma 7 | asStated | none | `eq_scaled_sHat_of_F1_F2_eq_zero`, `F1_F2_scaled_sHat_eq_zero` |
| Lemmas 8 and 9 | asStated | none | `jacobian_flowMap`, `hasDerivAt_F1_F2_eps` |
| Corollary 2 | asStated | none | `hasDerivAt_expC_expT`, `cramer_eq`, `exists_steadyBranch` |

Not formalized: Remark 1 (the attention-logit microfoundation); Assumption 1 as a statement (it is
built into the model); the dynamics (3) as an ODE and convergence to the steady state; the
`t = √a`, `u = √(a + 4)` polynomials of App. C (checked exactly in the mirror test); the upper bound
`a* < 4` in (85) for general `αL`; finding 2's second-order expansion; and the simulations of
Section 8, for which the paper ships no code, so its tables and figures are unchecked.

## Statement grades

The statements marked as new or changed under "Verification" were graded by the agent that wrote
them; a separate reader (2026-12-24) checked those entries and agreed with each. The others are the
blind reviewer's.

```yaml
- alias: abstract_twice_false
  label: "Abstract, outside option at most twice"
  grade: counterexample
  back_translation: |
    The outside option a = 49/30 is positive and at most 2. There Ψ(a, 19/20) = −69/18200, and
    at αL = 19/20, |Bias_DD(ε)| is strictly larger than |Bias_TSRN(ε)| for all sufficiently
    small ε > 0. Bias_DD(ε) and Bias_TSRN(ε) are the estimators' values at the experiment's
    unique nonnegative steady state (x, y) = (s_C*(ε), s_T*(ε)), that is, the only x, y ≥ 0 with
    1 − α − x − (1/2)x/(a+x+(1+ε)y) − (1/2)x/(a+x+y) = 0 and α − y − (1/2)(1+ε)y/(a+x+(1+ε)y) −
    (1/2)y/(a+x+y) = 0, minus the GTE.
- alias: abstract_twice_corrected
  label: "Abstract, outside option at most twice"
  grade: repair
  back_translation: |
    For every a with 0 < a ≤ 2 and every αL with 0 < αL < √3 − 1: |Bias_DD(ε)| < |Bias_TSRN(ε)|
    for all sufficiently small ε > 0.
- alias: abstract_twice_sharp
  label: "Abstract, outside option at most twice"
  grade: side result
  back_translation: |
    For every αL with √3 − 1 < αL < 1, at a = 2: |Bias_TSRN(ε)| < |Bias_DD(ε)| for all
    sufficiently small ε > 0.
- alias: abstract_four_thirds
  label: "Abstract, outside option at most twice"
  grade: side result
  back_translation: |
    For every αL in (0, 1), a*(αL) > 4/3.
- alias: steady_state_unique
  label: "Section 3, unique steady state"
  grade: matched
  back_translation: |
    For any finite sets of customer and listing types, with φ_i ≥ 0, ρ_j ≥ 0, μ ≥ 0, P_ij ≥ 0
    and outside options > 0, there is exactly one vector s with s_j ≥ 0 and ρ_j − s_j = μ Σ_i
    φ_i P_ij s_j/(out_i + Σ_k P_ik s_k) for every j. Turnover is 1; nothing is said about
    convergence of the dynamics.
- alias: def_1
  label: "Definition 1"
  grade: matched
  back_translation: |
    A definition. For a market and matrices P, P′: total booking at the nonnegative steady state
    under P′ minus total booking at the nonnegative steady state under P. The steady state is
    the unique one when the market meets the sign conditions of Section 3, and 0 by convention
    if none exists.
- alias: lemma_1
  label: "Lemma 1"
  grade: matched
  back_translation: |
    For any finite sets of customer and listing types, any market (shares φ, masses ρ, arrival
    rate μ, outside options), any matching matrices P, P′, and any vectors sC, sT: if sC has
    zero net flow (ρ_j − s_j = Q_j(s) for every j) under P and sT has zero net flow under P′,
    then Q(P′, sT) − Q(P, sC) = Σ_j sC_j − Σ_j sT_j, where Q is total booking with choice
    probabilities P_ij s_j/(out_i + Σ_k P_ik s_k). No sign, normalization, existence or
    uniqueness conditions.
- alias: lemma_2
  label: "Lemma 2"
  grade: matched
  back_translation: |
    For any finite sets of types, any market with Σ_j ρ_j = 1, any αC, any αL ∉ {0, 1}, any P,
    P′, and any steady state s of the doubled market (customers (i,d) with share φ_i times αC or
    1−αC, listings (j,z) with mass ρ_j times αL or 1−αL, matrix P′ only when d = z = 1 and P
    otherwise): (Σ_j s_(j,0))/(1−αL) − (Σ_j s_(j,1))/αL = (Q11+Q01)/αL − (Q10+Q00)/(1−αL), where
    Q_dz is the booking rate from customer cohort d to listing cohort z at s.
- alias: assumption_2
  label: "Assumption 2"
  grade: matched
  back_translation: |
    A property of a market with one customer type and one listing type, 1×1 propensities P, P′,
    and numbers αC, αL, a, ε: φ = 1, ρ = 1, μ = 1, P = 1, P′ = 1 + ε, ε ≥ 0, αC = 1/2, 0 < αL <
    1, outside option a, and a > 0. Turnover is 1 by the model.
- alias: lemma_3
  label: "Lemma 3"
  grade: matched
  back_translation: |
    For every a > 0, with s = ŝ(a) = (−a + √(a² + 4a))/2: s > 0, 1 − s = s/(a+s), and every x >
    0 with 1 − x = x/(a+x) equals s.
- alias: lemma_4
  label: "Lemma 4"
  grade: matched
  back_translation: |
    For every a > 0 and ε with 1+ε > 0, with ŝT = (−a + √(a² + 4a(1+ε)))/(2(1+ε)): ŝT > 0, 1 −
    ŝT = (1+ε)ŝT/(a+(1+ε)ŝT), every x > 0 with 1 − x = (1+ε)x/(a+(1+ε)x) equals ŝT, and at ε = 0
    ŝT equals ŝ(a).
- alias: lemma_5
  label: "Lemma 5"
  grade: matched
  back_translation: |
    For every a > 0, the function GTE(ε) = (1+ε)ŝT(ε)/(a+(1+ε)ŝT(ε)) − s/(a+s) has derivative
    s(1−s)/(2−s) at ε = 0, where s = ŝ(a) = (−a + √(a² + 4a))/2.
- alias: lemma_5_form
  label: "Lemma 5"
  grade: side result
  back_translation: |
    For every a > 0, with s = ŝ(a) = (−a + √(a² + 4a))/2: s(1−s)/(2−s) = 4a√a/(√(a+4) (√a √(a+4)
    + a)²), and this number is positive. An identity between two expressions; no derivative is
    stated.
- alias: def_2_dd
  label: "Definition 2"
  grade: matched
  back_translation: |
    A definition. For a, α, ε: in the single-type market (φ = ρ = μ = 1, outside option a) with
    propensities 1 and 1 + ε and αC = 1/2, αL = α, the DD estimator (Q11+Q01)/α −
    (Q10+Q00)/(1−α) at the experiment's nonnegative steady state, minus the GTE at the two
    global steady states.
- alias: def_2_tsrn
  label: "Definition 2"
  grade: matched
  back_translation: |
    A definition. As for DD, with the TSRN estimator Q11/(α/2) − (Q01+Q10+Q00)/(1−α/2).
- alias: thm_1
  label: "Theorem 1"
  grade: matched
  back_translation: |
    For every a > 0 and α in (0,1): for all small ε > 0, Bias_DD(ε) is negative and Bias_TSRN(ε)
    is positive; if a is below a*(α) then |Bias_DD(ε)| is strictly below |Bias_TSRN(ε)| for all
    small ε > 0; if a is above a*(α) then the reverse strict inequality holds for all small ε >
    0. Here a*(α) = s*²/(1−s*) with s* = (2α−1+√(8α²−24α+17))/(4−α), and bias_DD(ε) and
    Bias_TSRN(ε) are the estimators' values at the experiment's unique nonnegative steady state
    (x, y) = (s_C*(ε), s_T*(ε)), that is, the only x, y ≥ 0 with 1 − α − x − (1/2)x/(a+x+(1+ε)y)
    − (1/2)x/(a+x+y) = 0 and α − y − (1/2)(1+ε)y/(a+x+(1+ε)y) − (1/2)y/(a+x+y) = 0, minus the
    GTE.
- alias: thm_1_i
  label: "Theorem 1"
  grade: matched
  back_translation: |
    For a > 0 and α in (0,1): Bias_DD(ε) is negative for all sufficiently small ε > 0, at the
    unique experimental steady state.
- alias: thm_1_ii
  label: "Theorem 1"
  grade: matched
  back_translation: |
    For a > 0 and α in (0,1): Bias_TSRN(ε) > 0 for all sufficiently small ε > 0, at the unique
    experimental steady state.
- alias: thm_1_iii_lt
  label: "Theorem 1"
  grade: matched
  back_translation: |
    For α in (0,1) and 0 < a < a*(α): |Bias_DD(ε)| < |Bias_TSRN(ε)| for all sufficiently small ε
    > 0.
- alias: thm_1_iii_gt
  label: "Theorem 1"
  grade: matched
  back_translation: |
    For α in (0,1), a > 0 and a > a*(α): |Bias_TSRN(ε)| < |Bias_DD(ε)| for all sufficiently
    small ε > 0.
- alias: thm_1_iii_unique
  label: "Theorem 1"
  grade: matched
  back_translation: |
    For α in (0,1) and any real b: b = a*(α) if and only if b > 0 and, for every a > 0: if a is
    below b, |Bias_DD(ε)| is strictly smaller than |Bias_TSRN(ε)| for all small ε > 0, and if a
    is above b it is strictly larger for all small ε > 0.
- alias: thm_1_iv
  label: "Theorem 1"
  grade: matched
  back_translation: |
    a*(1/2) = 4/3 + 8√7/21.
- alias: thm_1_v
  label: "Theorem 1"
  grade: matched
  back_translation: |
    For every α in (0,1), a* has a derivative at α and that derivative is negative.
- alias: def_3_dd
  label: "Definition 3"
  grade: matched
  back_translation: |
    A definition. B_DD(a) = −s²(1−s)/(2(2−s)), s = ŝ(a) = (−a + √(a² + 4a))/2. A closed formula;
    Theorem 2 shows it is the derivative of Bias_DD at 0.
- alias: def_3_tsrn
  label: "Definition 3"
  grade: matched
  back_translation: |
    A definition. B_TSRN(a, α) = (1−s)²(2+s−2α)/((2−α)(2−s)), s = ŝ(a) = (−a + √(a² + 4a))/2. A
    closed formula; Theorem 3 shows it is the derivative of Bias_TSRN at 0.
- alias: thm_2
  label: "Theorem 2"
  grade: matched
  back_translation: |
    For a > 0 and α in (0,1): Bias_DD, as a function of ε at the unique experimental steady
    state, has derivative B_DD(a) = −s²(1−s)/(2(2−s)) at ε = 0, with s = ŝ(a); it does not
    depend on α.
- alias: thm_2_neg
  label: "Theorem 2"
  grade: matched
  back_translation: |
    For every a > 0: B_DD(a) < 0.
- alias: thm_2_small
  label: "Theorem 2"
  grade: matched
  back_translation: |
    For a > 0 and α in (0,1): the DD estimator is below the GTE for all sufficiently small ε >
    0.
- alias: thm_3
  label: "Theorem 3"
  grade: matched
  back_translation: |
    For a > 0 and α in (0,1): Bias_TSRN, as a function of ε at the unique experimental steady
    state, has derivative B_TSRN(a, α) = (1−s)²(2+s−2α)/((2−α)(2−s)) at ε = 0, with s = ŝ(a).
- alias: thm_3_pos
  label: "Theorem 3"
  grade: matched
  back_translation: |
    For every a > 0 and α in (0,1): B_TSRN(a, α) > 0.
- alias: thm_3_small
  label: "Theorem 3"
  grade: matched
  back_translation: |
    For a > 0 and α in (0,1): the TSRN estimator is above the GTE for all sufficiently small ε >
    0.
- alias: lemma_6_i
  label: "Lemma 6"
  grade: matched
  back_translation: |
    For α < 1: Ψ(a, α) tends to (α−1)/(α−2) as a → 0 from above, and that limit is positive.
- alias: lemma_6_ii
  label: "Lemma 6"
  grade: matched
  back_translation: |
    For α in (0,1): Ψ(a, α) tends to 0 as a → ∞, and is negative for all large a.
- alias: thm_4
  label: "Theorem 4"
  grade: matched
  back_translation: |
    For α in (0,1): a*(α) > 0, and for every a > 0, Ψ(a, α) = B_DD(a) + B_TSRN(a, α) is zero if
    and only if a = a*(α).
- alias: thm_4_pos
  label: "Theorem 4"
  grade: matched
  back_translation: |
    For a > 0 and α in (0,1): Ψ(a, α) > 0 if and only if a < a*(α).
- alias: thm_4_neg
  label: "Theorem 4"
  grade: matched
  back_translation: |
    For a > 0 and α in (0,1): Ψ(a, α) is negative if and only if a is above a*(α).
- alias: thm_4_i
  label: "Theorem 4"
  grade: matched
  back_translation: |
    For α in (0,1) and 0 < a < a*(α): |Bias_DD(ε)| < |Bias_TSRN(ε)| for all sufficiently small ε
    > 0.
- alias: thm_4_ii
  label: "Theorem 4"
  grade: matched
  back_translation: |
    For α in (0,1), a > 0 and a > a*(α): |Bias_TSRN(ε)| < |Bias_DD(ε)| for all sufficiently
    small ε > 0.
- alias: thm_4_closed
  label: "Theorem 4"
  grade: matched
  back_translation: |
    For α in (0,1): a*(α) = (4(2α²−8α+7) + 4√(8α²−24α+17))/(2(α−2)(α−4)).
- alias: cor_1
  label: "Corollary 1"
  grade: matched
  back_translation: |
    a*(1/2) = 4/3 + 8√7/21.
- alias: cor_1_iff
  label: "Corollary 1"
  grade: extra hypothesis
  back_translation: |
    At αL = 1/2, for every a > 0 with a ≠ 4/3 + 8√7/21: |Bias_DD(ε)| < |Bias_TSRN(ε)| holds for
    all sufficiently small ε > 0 if and only if a < 4/3 + 8√7/21. The case a = 4/3 + 8√7/21 is
    excluded.
- alias: thm_5
  label: "Theorem 5"
  grade: matched
  back_translation: |
    a* is strictly decreasing on (0,1).
- alias: thm_5_deriv
  label: "Theorem 5"
  grade: matched
  back_translation: |
    For every α in (0,1), a* has a derivative at α and that derivative is negative.
- alias: lemma_7
  label: "Lemma 7"
  grade: matched
  back_translation: |
    For a > 0, any c and α, and any x > 0, y > 0 solving the ε = 0 flow equations with customer
    treatment share c: x = (1−α)ŝ(a) and y = α ŝ(a).
- alias: lemma_7_solves
  label: "Lemma 7"
  grade: matched
  back_translation: |
    For a > 0 and any c and α: (x, y) = ((1−α)ŝ(a), α ŝ(a)) solves both ε = 0 flow equations.
- alias: lemma_8
  label: "Lemma 8"
  grade: matched
  back_translation: |
    For a > 0 and any α, with s_C = (1−α)ŝ(a), s_T = αŝ(a) and D = a + s_C + s_T: the partial
    derivative of (F1, F2) in (s_C, s_T) at ε = 0 (αC = 1/2) is multiplication by the matrix
    with rows (−1 − (a+s_T)/D², s_C/D²) and (s_T/D², −1 − (a+s_C)/D²); its determinant is 1 +
    (a+D)/D² + a/D³, which is positive, so the matrix is nonsingular.
- alias: lemma_9
  label: "Lemma 9"
  grade: matched
  back_translation: |
    For any x, y with D = a+x+y ≠ 0 (αC = 1/2, any α): at ε = 0, F1(ε, x, y) has derivative
    xy/(2D²) in ε and F2(ε, x, y) has derivative −y(a+x)/(2D²).
- alias: cor_2
  label: "Corollary 2"
  grade: matched
  back_translation: |
    For a > 0 and α in (0,1): the two components s_C*(ε), s_T*(ε) of the unique experimental
    steady state are differentiable at ε = 0, with derivatives (−B1 A22 + B2 A12)/det J and (−B2
    A11 + B1 A21)/det J, where J is the matrix of Lemma 8 and B1, B2 the terms of Lemma 9 at
    ((1−α)ŝ(a), αŝ(a)).
- alias: cor_2_closed
  label: "Corollary 2"
  grade: side result
  back_translation: |
    For a > 0 and any α, with s = ŝ(a): the two Cramer expressions of Corollary 2 equal
    α(1−α)s(1−s)²/(2(2−s)) and −αs(1−s)(2−s−α(1−s))/(2(2−s)).
- alias: cor_2_exists
  label: "Corollary 2"
  grade: side result
  back_translation: |
    For a > 0 and α in (0,1) there exist sC, sT, dC, dT forming a steady-state branch
    (differentiable at 0, positive at 0, solving both flow equations with αC = 1/2 for all ε
    near 0).
```

## Proof sketches

```yaml
- label: "Abstract, outside option at most twice"
  sketch: |
    The counterexample takes `ŝ_C = 7/10`, so `a = s²/(1 − s) = 49/30`, and `αL = 19/20`. By
    `psi_eq`, `Ψ = −69/18200 < 0`, and `psi_neg_iff` puts `a` above `a*(αL)`, so Theorem 1 (iii)
    gives DD the larger bias (`twice_counterexample`). The paper's sentence carries over the
    value `a*(1/2) ≈ 2.34`, but `a*` decreases in `αL` toward `4/3`. The repair computes `a*(√3
    − 1) = 2`, from `ŝ_C(2) = √3 − 1` being a root of the quadratic `psiPoly` at `αL = √3 − 1`,
    and uses `aStar_strictAntiOn`: for `αL < √3 − 1` the threshold is above `2`, and for `αL >
    √3 − 1` it is below. The bound `4/3` comes from `psiPoly (2/3) αL = 8(1 − αL)/9 > 0`.
- label: "Section 3, unique steady state"
  sketch: |
    Write the booking rate of type `j` as `s_j · pull_j(s)`, so that a steady state solves
    `s_j(1 + pull_j(s)) = ρ_j`. The map `s ↦ ρ_j/(1 + pull_j(s))` is monotone and maps the box
    `[0, ρ]` into itself, so it has a least fixed point by Knaster-Tarski (`OrderHom.map_lfp`).
    For uniqueness take two solutions `s`, `s'` and the type `j` with the largest ratio `r =
    s'_j/s_j`, and suppose `r > 1`. Then `s' ≤ r s`, so `pull_j(s) ≤ r pull_j(s')`
    (`Market.Admissible.pull_le_mul`), and the two balance equations at `j` give `r ≤ 1`, a
    contradiction. The paper gives no proof.
- label: "Definition 1"
  sketch: |
    This is a definition, `globalEffect`: total booking at the steady state under treatment
    minus that under control, with `steadyState` the unique nonnegative one
    (`existsUnique_steadyState`). `globalEffect_single` computes it as the closed form (27) in
    the single-type market.
- label: "Lemma 1"
  sketch: |
    `gte_eq_sum_sub_sum` sums the steady-state condition `ρ_j − s_j = Q_j(s)` over listing
    types, once under control and once under treatment. The listing masses `ρ_j` cancel in the
    difference, which leaves the difference of total availabilities. No positivity, existence or
    uniqueness of the steady states is used, and the statement holds for any numbers of types.
- label: "Lemma 2"
  sketch: |
    `cohort_flow` sums flow balance over the listing types of one listing cohort: cohort mass
    (using `∑_j ρ_j = 1`) minus cohort availability equals the booking rate from control
    customers plus that from treated customers. Dividing the control-listing identity by `1 −
    αL` and the treated-listing identity by `αL` and subtracting gives the DD estimator.
- label: "Assumption 2"
  sketch: |
    This is a definition, `AnalyticalFramework`, with one field for each item and one for `a >
    0`. `AnalyticalFramework.bias_eq` shows that any market satisfying it is `singleMarket a`,
    so that its biases are `signedBiasDD` and `signedBiasTSRN`. `isSteadyState_single_iff` and
    `cohortRate_single` expand the doubled-type model to show that its experimental steady
    states are the zeros of `F1` and `F2` and its cohort rates are `cohortQ`.
- label: "Lemma 3"
  sketch: |
    `sHat` is the positive root of `w² + a w − a = 0`, and `sHat_spec` cross-multiplies that
    quadratic into the flow equation. Uniqueness among positive solutions comes from
    `eq_posRoot`, which factors the difference of the two quadratics as `(w − r)(w + r + a) =
    0`, whose second factor is positive.
- label: "Lemma 4"
  sketch: |
    Substituting `w = (1 + ε) ŝ_T` turns the treatment flow equation into `w² + a w − a(1 + ε) =
    0`, whose positive root is `posRoot a (1 + ε)`. `sHatT_spec` checks that this root solves
    the equation and applies `eq_posRoot` for uniqueness; at `ε = 0` it is `ŝ_C`.
- label: "Lemma 5"
  sketch: |
    Near `0` the effect equals `W(ε)/(a + W(ε))` minus a constant, where `W(ε) = posRoot a (1 +
    ε)`. `hasDerivAt_gte` differentiates the square root and the quotient and then substitutes
    `a = s²/(1 − s)` with `s = ŝ_C(a)`, which gives `s(1 − s)/(2 − s)`. `gteDeriv_eq` checks
    that this equals the paper's expression in `√a` and `√(a + 4)`.
- label: "Definition 2"
  sketch: |
    These are definitions: `signedBiasDD` and `signedBiasTSRN` are the biases of the general
    model (`ddBias`, `tsrnBias`) in the market of Assumption 2, each an estimator at the
    experiment's steady state minus `globalEffect`. `signedBiasDD_eq` and `signedBiasTSRN_eq`
    rewrite them, for `ε > −1`, as `biasDD` and `biasTSRN` at the solution of `F1 = F2 = 0`,
    which is the form the proofs use.
- label: "Theorem 1"
  sketch: |
    `steadyBranch_exp` shows that the unique experimental steady state is differentiable at `ε =
    0`: the implicit function theorem gives a solution branch, and uniqueness (`expC_expT_spec`)
    identifies it with the steady state near `0`. Both biases vanish at `ε = 0` (`bias_zero`),
    so the sign of each derivative there gives the sign of the bias for small `ε > 0`
    (`eventually_neg_of_hasDerivAt`). With those signs, `|Bias_TSRN| − |Bias_DD|` is the sum of
    the two biases, whose derivative is `Ψ`, and `psi_pos_iff` and `psi_neg_iff` compare `a`
    with `a*`. If another number `b` had the property in (iii), any `a` strictly between `b` and
    `a*` would give both strict inequalities at once (`isThreshold_iff`). Parts (iv) and (v) are
    `aStar_half` and `hasDerivAt_aStar`.
- label: "Definition 3"
  sketch: |
    The tagged definitions `bDD` and `bTSRN` are closed forms in `s = ŝ_C(a)`. That they are the
    derivatives of the biases at `ε = 0`, which is how the paper defines them, is proved in
    `hasDerivAt_signedBiasDD` and `hasDerivAt_signedBiasTSRN`.
- label: "Theorem 2"
  sketch: |
    At a steady state the DD estimator equals `s_C/(1 − αL) − s_T/αL` (`dd_single`), so its
    derivative follows from `steadyBranch_deriv`, and `αL` cancels to leave `s(1 − s)/2`.
    Subtracting the derivative of the effect (`hasDerivAt_gte`) gives `B_DD = −s²(1 − s)/(2(2 −
    s))`, which is negative because `0 < s < 1` (`bDD_neg`). `steadyBranch_exp` applies this to
    the unique steady state, and the bias is negative for small `ε > 0` because it vanishes at
    `0`.
- label: "Theorem 3"
  sketch: |
    `hasDerivAt_tsrn` differentiates the four cohort rates by the quotient rule and substitutes
    the values and derivatives of the steady state from `steadyBranch_deriv`, giving `(1 − s)(1
    + s − αL)/(2 − αL)`. Subtracting `hasDerivAt_gte` gives `(1 − s)²(2 + s − 2αL)/((2 − αL)(2 −
    s))`, whose factors are all positive (`bTSRN_pos`). The paper's polynomials in `t = √a` and
    `√(a + 4)` are not needed.
- label: "Lemma 6"
  sketch: |
    `Ψ` is a rational function of `s = ŝ_C(a)` that is continuous for `s < 2`
    (`continuousAt_psiOfS`). As `a → 0⁺`, `ŝ_C(a) → 0` by continuity, and the function's value
    at `s = 0` is `(αL − 1)/(αL − 2)`. As `a → ∞`, `ŝ_C(a) → 1`, since `1 − ŝ_C = ŝ_C²/a ≤ 1/a`,
    and the value at `s = 1` is `0`. The approach is from below because `Ψ < 0` for `a > a*`
    (`psi_neg_iff`). The paper compares leading powers of `t = √a` instead.
- label: "Theorem 4"
  sketch: |
    With `a = s²/(1 − s)`, `psi_eq` writes `Ψ` as a positive factor times the quadratic `g(s) =
    (αL − 4)s² + (4αL − 2)s + 4(1 − αL)`, which has one negative root and one root `s*` in `(0,
    1)`. Because `s²/(1 − s)` is increasing on `(0, 1)`, the sign of `g` at `ŝ_C(a)` compares
    `a` with `a* = s*²/(1 − s*)`, and this gives existence and uniqueness of the zero.
    `aStar_eq_closedForm` rationalizes `a*` into the paper's formula. The paper instead uses the
    boundary limits of `Ψ`, a conjugate (norm) argument, and connectedness in `αL`.
- label: "Corollary 1"
  sketch: |
    `aStar_half` sets `αL = 1/2` in the closed form, where the discriminant is `7`, and
    simplifies. For `a ≠ a*` the equivalence follows from the two halves of Theorem 1 (iii):
    above `a*` the opposite strict inequality holds for all small `ε > 0`, so DD's cannot
    (`eventually_abs_lt_iff`). At `a = a*` the first-order terms cancel; the mirror test, not
    Lean, shows that the second-order term favors DD, so the printed "only if" fails there.
- label: "Theorem 5"
  sketch: |
    For `α₁ < α₂`, the quadratic `g(·, α)` is linear in `α` with slope `s² + 4s − 4`, which is
    negative at `s*(α₁)`. So `g(s*(α₁), α₂) < 0`, hence `s*(α₂) < s*(α₁)`, and `s²/(1 − s)`
    preserves the order (`aStar_strictAntiOn`). `hasDerivAt_aStar` differentiates `g(s*(α), α) =
    0` implicitly to get `2√Δ (ds*/dα) = s*² + 4s* − 4 < 0`, with `Δ = 8α² − 24α + 17`, and
    applies the chain rule. The paper differentiates its quadratic in `a` instead.
- label: "Lemma 7"
  sketch: |
    At `ε = 0` both customer cohorts have the denominator `a + s_C + s_T`. Adding the two flow
    equations shows that `S = s_C + s_T` solves the control quadratic, so `S = ŝ_C` by
    `eq_posRoot`; each equation then solves linearly for its cohort, giving `(1 − αL)ŝ_C` and
    `αL ŝ_C`. `F1_F2_scaled_sHat_eq_zero` checks by substitution that this point solves the
    system.
- label: "Lemma 8"
  sketch: |
    `hasDerivAt_flowMap_line` differentiates the flow map along a line through the `ε = 0`
    steady state, and `fderiv_flowMap_apply` identifies the result with the partial derivative
    of `F`. `jacobian_flowMap` matches it entry by entry with the paper's matrix. The
    determinant formula is algebra for any `D ≠ 0` (`det_jacobianMat`), and every term is
    positive at the steady state.
- label: "Lemma 9"
  sketch: |
    Holding `s_C` and `s_T` fixed, only the terms with `D₁ = a + s_C + (1 + ε)s_T` depend on
    `ε`. `hasDerivAt_F1_F2_eps` applies the quotient-rule lemmas `hasDerivAt_q1` and
    `hasDerivAt_q3` with constant states and simplifies.
- label: "Corollary 2"
  sketch: |
    `exists_steadyBranch` gives a differentiable solution branch from `isInvertible_flowMap` and
    Mathlib's `ContDiffAt.implicitFunction`, and by uniqueness it is the steady state near `0`
    (`steadyBranch_exp`). `steadyBranch_deriv` differentiates `F1 = F2 = 0` along it and solves
    the two-by-two linear system by elimination after substituting `a = s²/(1 − s)`, which gives
    closed forms in `s` and `αL`. `cramer_eq` shows that these equal the paper's Cramer
    formulas, using `det J = (2 − s)/s`.
```

## Verification

- Lean: `ExperimentLib.Papers.ChawlaSyrgkanis.Paper` builds, and `scripts/axcheck.sh
  ChawlaSyrgkanis` passes on all 59 aliases (standard axioms only, none flagged vacuous).
- Mirror test: 120 tests pass. Exact in `Fraction` or `Q(√d)`: Lemmas 1 and 2 on two-by-three-type
  markets, Lemmas 3 to 9, Corollary 2, the coefficients against App. C, the norm identity, `Q` and
  its derivative, Corollary 1, the App. A.9 values, and findings 1 and 2. Numerical (`mpmath`): the
  biases at finite `ε`, and convergence of the monotone iteration from below and above.
- Review (2026-12-24): one agent re-derived every numbered result from the LaTeX before reading this
  note, and another back-translated the tagged statements from the Lean alone. The review found
  findings 1 to 3. Changes made from it: `assumption_2` now bundles all of Assumption 2 (it was graded drift); the
  aliases for Definition 2, Theorems 1 to 3, and Corollary 2 are stated at the unique steady state,
  not along a hypothesized branch; Lemma 8 now has the matrix and determinant (it was partial); and
  Definition 1, Lemmas 6 and 9, the uniqueness of the steady state, the uniqueness of the threshold,
  Theorem 1 (iv) and (v), the comparisons in Theorem 4 and Corollary 1, and the abstract's claim are
  new.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-24-chawla-syrgkanis-rederivation.txt` and
`2026-12-24-chawla-syrgkanis.txt` in the same folder.

- **Implicit function theorem: present and used.** `ContDiffAt.implicitFunction` (Mathlib,
  `Analysis/Calculus/ImplicitContDiff.lean`).
- **Existence of the steady state: present and used.** The Knaster-Tarski fixed point,
  `OrderHom.lfp` (Mathlib, `Order/FixedPoints.lean`), on the box `[0, ρ]`.
- **Uniqueness of the steady state: partial.** `IsStandardInterference.fixedPoint_unique` (PaperLib,
  `Optimization/MonotoneOperator/StandardInterference.lean`) gives uniqueness for maps that are
  strictly positive, monotone, and scalable. The steady-state map `ρ_j/(1 + pull_j(s))` is not
  strictly positive when some `ρ_j = 0`, which Section 3 allows, so the same max-ratio argument is
  proved directly (`Market.Admissible.le_of_isSteadyState`).
- **The same model in this repo.** `Prim.exists_isSteady` and `Prim.isSteady_unique`
  (`Papers/JohariLiLiskovichWeintraub/TwoSided.lean`) prove existence and uniqueness for the mean-field
  market of Johari et al. Papers don't import each other, so the result is proved here on this
  paper's `Market`. Two papers now need it, so it should move to a subject folder.
