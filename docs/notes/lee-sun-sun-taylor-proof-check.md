# Proof check: Lee, Sun, Sun & Taylor, "Exact post-selection inference, with application to the lasso" (arXiv:1311.6238)

Lean: `ExperimentLib/Papers/LeeSunSunTaylor/` (namespace `ExperimentLib.LeeSunSunTaylor`), with
the general pieces in subject folders: `ExperimentLib/Probability/ConditionalPIT.lean`,
`ExperimentLib/Statistics/Selective/{Polyhedral,Coverage,FCR,Lasso}.lean` and
`ExperimentLib/Statistics/Regression/LassoSelection.lean`. Sorry-free; `scripts/axcheck.sh
LeeSunSunTaylor` shows only `propext`, `Classical.choice` and `Quot.sound` on all aliases in
`Paper.lean`. Built by the `ExperimentLib.Papers.LeeSunSunTaylor.+` glob in `lakefile.toml`.
Python mirror: `tests/test_exact_lee_sun_sun_taylor.py` (exact `Fraction` arithmetic for the lasso
matrices and both lasso counterexamples, mpmath for the Theorem 5.3 counterexample and Eq. (5.8),
seeded Monte Carlo for the pivots and coverage; 14 tests pass). Linear: JRN-702.

Source: arXiv v8 (3 May 2016, the latest on 2026-12-13, matching the Annals of Statistics 44(3)
version), LaTeX source in `~/data/experiment-lib/papers/1311.6238/src/aos1371.tex`, licence arXiv
non-exclusive distribution 1.0 (so `formalPapers := .ineligible`).

Read from: LaTeX source (arXiv 1311.6238v8, `aos1371.tex`)

The numbered results are Lemma 2.1 (false coverage rate), Lemma 4.1, Proposition 4.2,
Theorem 4.3 and Corollary 4.4 (the lasso selection event), Lemma 5.1 (the polyhedral lemma),
Theorems 5.2 and 5.3 (the truncated Gaussian pivot, for one polyhedron and for a union),
Theorem 6.1 (the confidence interval) and Lemma A.1 (monotonicity of the truncated Gaussian CDF
in its mean).

## Summary

The core of the paper is right. The polyhedral lemma (Lemma 5.1) and the pivot for a single
polyhedron (Theorem 5.2) hold as stated, for any Gaussian law with `ηᵀΣη > 0`, singular `Σ`
included, and so does its "Furthermore" clause (the conditional law given `z`). The
pivot conditional on the model and the signs is proved for every design with `X_EᵀX_E` invertible
(`lasso_signs_pivot_uniform`); the interval obtained by inverting it is not stated in Lean. Lemma 2.1, Proposition 4.2 and Lemma A.1 also hold.

I found four errors in the statements (Corollary 4.4 inherits Theorem 4.3's) and two gaps in
proofs:

1. **Theorem 5.3 drops the condition `V⁰ₛ(z) ≥ 0` (moderate), and Theorem 6.1 uses its set
   (major: the paper's main interval undercovers).** The pivot for a union of polyhedra is truncated to `⋃ₛ [V⁻ₛ(z), V⁺ₛ(z)]`. The slice of polyhedron `s`
   through `z` is that interval only when `V⁰ₛ(z) ≥ 0`, and is empty otherwise. The printed
   pivot is not uniform: with `y ~ N(0, I₂)`, `η = e₀`, `P₁ = {y₀ ≤ 0}` and
   `P₂ = {y₀ ≥ 1, y₁ ≤ 0}`, the printed pivot is at most 1/2 with conditional probability
   0.5685, not 1/2. Lean counterexample (`theorem_5_3_false`) and repair (`union_pivot_uniform`,
   `union_selectiveCI_coverage`, `lasso_model_coverage`). For the lasso the condition matters:
   when `η` is in the column span of `X_E` and `Σ = σ²I`, every row of `A₀` has `A₀c = 0`, so
   `V⁰ₛ` carries the whole inactive constraint, and `b₀` depends on `s` whenever `X_{-E}ᵀX_E ≠ 0`.
   The Lean counterexample is for a general union of polyhedra, not a lasso event. For the lasso
   the failure of Theorem 6.1's interval is shown numerically, in the mirror only: with unit
   columns `x₀ = e₀`, `x₁ = (0.6, 0.8)`, `λ = σ = 1`, `E = {0}` and `μ = (1/2, 1)`, the printed
   90% interval covers `β₀^E` with conditional probability 0.8614 (80% interval: 0.7229).
2. **Lemma 4.1 misses the boundary `wᵢ = 0` (minor).** The paper's own remark before the lemma
   says the equicorrelation set can contain variables with zero coefficients, and for those
   `wᵢ = 0`, so `sign(w) = s` fails. With `X = I₂`, `λ = 1` and `y = (1, 0)`, the lasso selects
   `E = {0}` with sign `+1` (KKT pair `β = 0`, `γ = (1, 0)`), but `w = 0`. The correct event is
   `{sᵢwᵢ ≥ 0, ‖u‖_∞ < 1}`. Lean counterexample (`lemma_4_1_false`) and repair
   (`lassoSelects_iff`).
3. **Theorem 4.3 writes `Ay ≤ b` for the inactive rows, which must be strict (minor).** At
   `y = (2, 1)` in the same design, `w = 1` and `u = 1`, so the closed polyhedron holds, but the
   lasso solution `β = (1, 0)` has `γ = (1, 1)` and equicorrelation set `{0, 1}`. The correct
   event is `{A₁y ≤ b₁, A₀y < b₀}`. Lean counterexample (`theorem_4_3_false`) and repair
   (`lassoSelects_iff_polyhedron`). Corollary 4.4 prints `{Ê = E}` as the union of the same
   closed polyhedra and fails at the same `y` (`corollary_4_4_false`); the union of the exact
   sign events is right (`lassoModel_iff`). Proposition 4.2, with strict inequalities in both
   blocks, is right as stated. Items 2 and 3 change the event
   only on a null set when every row `a` of `A₀` has `aᵀΣa > 0`, or is zero with a nonzero offset
   `b₀` (`lassoSelects_ae_eq_polyhedron`). In the paper's setting (general position and `Σ = σ²I`)
   this always holds: a nonzero row has `aᵀΣa > 0`, and general position makes the offset of a zero
   row nonzero (checked by hand, not in Lean). The pivot for one sign pattern needs no condition on
   `A₀` (`lasso_signs_pivot_uniform`); the coverage theorem for the model event
   (`lasso_model_coverage`) assumes the condition above for every sign pattern.
4. **The proof of Lemma A.1 claims a strict inequality that fails (minor).** It concludes
   `F_{μ₀}(x) > F_{μ₁}(x)` for all `x`, but both sides are 0 below the truncation set and 1 above
   it. The lemma (monotone non-increasing) is true, and holds for any measurable truncation set,
   not only the interval `[a, b]` the lemma states but the union Theorem 6.1 needs
   (`truncCdf_gaussianReal_antitone`).
5. **Theorem 6.1 asserts unique `L` and `U` without proof (remark).** Uniqueness needs strict
   monotonicity in the mean at the observed `ηᵀy` and the limits 0 and 1 as the mean goes to
   `∓∞`. Both hold, but neither Lemma A.1 nor the proof shows them. Lean proves exact coverage of
   the inverted set `{β : α/2 ≤ F_β(ηᵀy) ≤ 1 − α/2}` and that the set is an interval
   (`ordConnected_selectiveCI`), not the existence of finite endpoints.

And three nits:

6. **Theorem 5.2's "Furthermore" writes the variance `σ²‖η‖²`** where the theorem's general
   `Σ` needs `ηᵀΣη`. The clause itself is proved (`polyhedral_conditional_law`).
7. **Lemma 4.1 defines `P_E = X_E(X_EᵀX_E)⁻¹X_E`**, missing the transpose on the last factor.
8. **The KKT display before Lemma 4.1 mixes the indices `ŝᵢ` and `β̂ⱼ`.**

## Paper outline

Reconstructed from the LaTeX after the Lean was written (this template postdates the
formalization), so it is not the frozen pre-Lean outline the guide asks for.

```yaml
estimand: "\\eta^T \\mathbf{u}, in particular \\beta^E_j = e_j^T X_E^\\dagger \\mathbf{u}"
settings:
  gaussian-polyhedral:
    random: "y in R^n"
    fixed: "mu, Sigma, eta, A, b"
    law: "y ~ N(mu, Sigma)"
    results: ["Lemma 5.1", "Theorem 5.2", "Theorem 5.3", "Lemma A.1"]
  lasso:
    random: "y in R^n"
    fixed: "X (n x p, columns in general position), lambda > 0, sigma^2 known"
    law: "y ~ N(mu, sigma^2 I_n), Eq. (2.1)"
    results: ["Lemma 4.1", "Proposition 4.2", "Theorem 4.3", "Corollary 4.4", "Theorem 6.1"]
  selection-generic:
    random: "the selected model M-hat and the intervals"
    fixed: "the targets beta^M_j"
    law: "any"
    results: ["Lemma 2.1"]
results:
  - label: "Eq. (2.1)"
    kind: assumption
    source: own
    statement: |
      $y\sim N(\mu, \sigma^2I_n)$
    inherits: []
    depends_on: []
    readings: []
  - label: "Eqs. (2.4)-(2.5)"
    kind: definition
    source: own
    statement: |
      $\mathrm{FCR} \equiv\Ee\bigl[ \frac{|\{ j \in\hat M: \beta^{\hat M}_j \notin
      C^{\hat M}_j \}|}{ |\hat M| }; |\hat M| > 0 \bigr]$,
      $\mathrm{pFCR} \equiv\Ee\bigl[ \frac{|\{ j \in\hat M: \beta^{\hat M}_j \notin
      C^{\hat M}_j \}|}{ |\hat M| } \big| |\hat M| > 0 \bigr]$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Eq. (4.1)"
    kind: definition
    source: own
    statement: |
      $\hat\beta\in\argmin_{\beta} \frac{1}{2}\|y-X\beta\|^2_2+ \lambda\|\beta\|_1$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Eqs. (4.2)-(4.3)"
    kind: definition
    source: own
    statement: |
      $X^T(X\hat\beta- y) + \lambda\hat s= 0$,
      $\hat s_i = \mathrm{sign}(\hat\beta_j)$ if $\hat\beta_j \neq0$,
      $\hat s_i \in [-1, 1]$ if $\hat\beta_j = 0$.
    inherits: []
    depends_on: []
    readings:
      - choice: "the mixed indices i and j"
        reading: "one index throughout, s-hat_j paired with beta-hat_j"
        evidence: "the KKT conditions for the l1 penalty are coordinatewise"
  - label: "Eq. (4.4)"
    kind: definition
    source: own
    statement: |
      $\hat M \equiv\{i\in\{1,\dots,p\}: |\hat s_i|= 1 \}$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Eqs. (4.5)-(4.6)"
    kind: definition
    source: own
    statement: |
      $w(E, s) := (X_E^T X_E)^{-1} (X_E^T y- \lambda s)$,
      $u(E, s) := X_{-E}^T(X_E^T)^\dagger s+ \frac{1}{\lambda} X_{-E}^T (I - P_{E}) y$,
      where $P_E\equiv X_E(X_E^T X_E)^{-1} X_E$ is projection onto the column span of $X_E$.
    inherits: []
    depends_on: []
    readings:
      - choice: "the last factor of P_E"
        reading: "X_E^T"
        evidence: "X_E (X_E^T X_E)^{-1} X_E does not typecheck unless X_E is square; the text calls P_E the projection onto the column span"
  - label: "general position"
    kind: assumption
    source: "cited: tibshirani2013lasso, definition of general position"
    statement: |
      Assume the columns of $X$ are in general position [Tibshirani (2013)].
    inherits: []
    depends_on: []
    readings:
      - choice: "what the proofs use"
        reading: "X_E^T X_E invertible for the candidate E; Theorem 6.1 also needs |x_j^T X_E (X_E^T X_E)^-1 s| != 1 for x_j in the span of X_E"
        evidence: "the Lemma 4.1 proof inverts X_E^T X_E and uses nothing else; the second condition makes the closed and exact events agree almost surely"
  - label: "Section 5.1 model"
    kind: assumption
    source: own
    statement: |
      Suppose we observe $y\sim N(\mu, \Sigma)$, and $\eta\in\R^n$ is some direction of
      interest.
    inherits: []
    depends_on: []
    readings:
      - choice: "Sigma singular"
        reading: "allowed (positive semidefinite)"
        evidence: "nothing in Section 5 inverts Sigma; only eta^T Sigma eta is inverted"
  - label: "Eqs. (5.2)-(5.3)"
    kind: definition
    source: own
    statement: |
      $z\equiv(I_n - c\eta^T)y$, where $c\equiv\Sigma\eta(\eta^T \Sigma\eta)^{-1}$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma 2.1"
    kind: result
    source: own
    statement: |
      Consider a family of intervals $\{ C^{\hat M}_j \}_{j\in\hat M}$ that each have
      conditional $(1-\alpha)$ coverage: $\Pp(\beta^{\hat M}_j \notin C^{\hat M}_j \mid \hat M = M)
      \leq\alpha$ for all $M$ and $j \in M$. Then $\mathrm{FCR} \leq \mathrm{pFCR} \leq\alpha$.
    inherits: ["Eqs. (2.4)-(2.5)"]
    depends_on: []
    readings:
      - choice: "conditioning on a null event M-hat = M"
        reading: "the bound is read for models with P(M-hat = M) > 0; null models contribute 0"
        evidence: "the proof iterates expectations over M-hat, which only weights models of positive probability"
  - label: "Lemma 4.1"
    kind: result
    source: own
    statement: |
      Assume the columns of $X$ are in general position. Let $E\subset\{1,\dots,p\}$ and
      $s\in\{-1,1\}^{|E|}$ ... Define $w(E,s) := (X_E^TX_E)^{-1}(X_E^Ty-\lambda s)$ and
      $u(E,s) := X_{-E}^T(X_E^T)^\dagger s + \frac{1}{\lambda}X_{-E}^T(I-P_E)y$, where
      $P_E\equiv X_E(X_E^TX_E)^{-1}X_E$ is projection onto the column span of $X_E$. Then
      $\{(\hat E,\hat s)=(E,s)\} = \{\mathrm{sign}(w(E,s))=s, \|u(E,s)\|_\infty<1\}$.
    inherits: ["Eq. (2.1)", "Eq. (4.1)", "Eqs. (4.2)-(4.3)", "Eq. (4.4)", "general position"]
    depends_on: []
    readings:
      - choice: "what (E-hat, s-hat) means when the lasso solution is not unique"
        reading: "E-hat = {i : |s-hat_i| = 1} for the KKT subgradient s-hat, which is the same for every solution"
        evidence: "Eq. (4.3) defines E-hat through s-hat; Tibshirani (2013) shows the fit, hence s-hat, is unique"
      - choice: "general position"
        reading: "only its consequence used in the proof, X_E^T X_E invertible"
        evidence: "the proof inverts X_E^T X_E and uses nothing else"
  - label: "Proposition 4.2"
    kind: result
    source: own
    statement: |
      $\{\mathrm{sign}(w)=s, \|u\|_\infty<1\} = \{ (A_0(E,s); A_1(E,s)) y < (b_0(E,s); b_1(E,s)) \}$
      with $A_0 = \frac{1}{\lambda}(X_{-E}^T(I-P_E); -X_{-E}^T(I-P_E))$,
      $b_0 = (1 - X_{-E}^T(X_E^T)^\dagger s; 1 + X_{-E}^T(X_E^T)^\dagger s)$,
      $A_1 = -\mathrm{diag}(s)(X_E^TX_E)^{-1}X_E^T$, $b_1 = -\lambda\,\mathrm{diag}(s)(X_E^TX_E)^{-1}s$.
    inherits: ["Eqs. (4.5)-(4.6)", "general position"]
    depends_on: ["Lemma 4.1"]
    readings: []
  - label: "Theorem 4.3"
    kind: result
    source: own
    statement: |
      Let $A(E,s) = (A_0(E,s); A_1(E,s))$ and $b(E,s) = (b_0(E,s); b_1(E,s))$. Then
      $\{\hat E = E, \hat s = s\} = \{A(E,s)y \leq b(E,s)\}$.
    inherits: ["Eqs. (4.5)-(4.6)", "general position"]
    depends_on: ["Lemma 4.1", "Proposition 4.2"]
    readings: []
  - label: "Corollary 4.4"
    kind: result
    source: own
    statement: |
      $\{\hat E = E\} = \bigcup_{s\in\{-1,1\}^{|E|}}\{A(E,s)y\leq b(E,s)\}$.
    inherits: ["Eqs. (4.5)-(4.6)", "general position"]
    depends_on: ["Theorem 4.3"]
    readings: []
  - label: "Lemma 5.1"
    kind: result
    source: own
    statement: |
      Let $z$ be defined as in (5.2) and $c$ as in (5.1). Then
      $\{Ay\leq b\} = \{V^-(z)\leq\eta^Ty\leq V^+(z), V^0(z)\geq0\}$, where
      $V^-(z) = \max_{j:(Ac)_j<0}\frac{b_j-(Az)_j}{(Ac)_j}$,
      $V^+(z) = \min_{j:(Ac)_j>0}\frac{b_j-(Az)_j}{(Ac)_j}$,
      $V^0(z) = \min_{j:(Ac)_j=0} b_j-(Az)_j$.
    inherits: ["Section 5.1 model", "Eqs. (5.2)-(5.3)"]
    depends_on: []
    readings:
      - choice: "max or min over an empty index set"
        reading: "-infinity for V^-, +infinity for V^+ and V^0"
        evidence: "if some sign class of (Ac)_j is empty, its rows impose no constraint on eta^T y, so the displayed equality holds only with these conventions"
  - label: "Theorem 5.2"
    kind: result
    source: own
    statement: |
      Let $F^{[a,b]}_{\mu,\sigma^2}$ denote the CDF of a $N(\mu,\sigma^2)$ random variable
      truncated to $[a,b]$ (Eq. 5.8). Then
      $F^{[V^-(z),V^+(z)]}_{\eta^T\mu,\eta^T\Sigma\eta}(\eta^Ty)\mid\{Ay\leq b\}\sim\mathrm{Unif}(0,1)$.
      Furthermore, $[\eta^Ty \mid Ay\leq b, z=z_0] \sim
      \mathrm{TN}(\eta^T\mu, \sigma^2\|\eta\|^2, V^-(z_0), V^+(z_0))$.
    inherits: ["Section 5.1 model", "Eqs. (5.2)-(5.3)"]
    depends_on: ["Lemma 5.1"]
    readings:
      - choice: "conditioning on the null event z = z_0"
        reading: "a regular conditional distribution of eta^T y given z on the event, stated as a disintegration over the law of z"
        evidence: "z has no density in general, so only a disintegration makes the clause precise"
      - choice: "eta^T Sigma eta > 0"
        reading: "assumed"
        evidence: "c divides by it"
  - label: "Theorem 5.3"
    kind: result
    source: own
    statement: |
      Let $F^S_{\mu,\sigma^2}$ denote the CDF of a $N(\mu,\sigma^2)$ random variable truncated to
      the set $S$. Then $F^{\bigcup_s[V^-_s(z),V^+_s(z)]}_{\eta^T\mu,\eta^T\Sigma\eta}(\eta^Ty)
      \mid \bigcup_s\{A_sy\leq b_s\}\sim\mathrm{Unif}(0,1)$.
    inherits: ["Section 5.1 model", "Eqs. (5.2)-(5.3)"]
    depends_on: ["Lemma 5.1", "Theorem 5.2"]
    readings: []
  - label: "Theorem 6.1"
    kind: result
    source: own
    statement: |
      Let $\eta = (X_E^\dagger)^Te_j$. Let $L$ and $U$ be the (unique) values satisfying
      $F^{\bigcup_s[V^-_s(z),V^+_s(z)]}_{L,\sigma^2\|\eta\|^2}(\eta^Ty) = 1-\frac{\alpha}{2}$,
      $F^{\bigcup_s[V^-_s(z),V^+_s(z)]}_{U,\sigma^2\|\eta\|^2}(\eta^Ty) = \frac{\alpha}{2}$.
      Then $[L,U]$ is a $(1-\alpha)$ confidence interval for $\beta^E_j$, conditional on
      $\{\hat E = E\}$, that is, $\Pp(\beta^E_j\in[L,U]\mid\hat E = E) = 1-\alpha$.
    inherits: ["Eq. (2.1)", "Eqs. (4.5)-(4.6)", "general position", "Eqs. (5.2)-(5.3)"]
    depends_on: ["Corollary 4.4", "Theorem 5.3", "Lemma A.1"]
    readings: []
  - label: "Lemma A.1"
    kind: result
    source: own
    statement: |
      Let $F_\mu(x) := F^{[a,b]}_{\mu,\sigma^2}(x)$ denote the cumulative distribution function
      of a truncated Gaussian random variable, as defined in (5.8). Then $F_\mu(x)$ is
      monotone decreasing in $\mu$.
    inherits: []
    depends_on: []
    readings:
      - choice: "decreasing: strict or weak"
        reading: "non-increasing"
        evidence: "strict decrease is false for x outside (a, b), where F is constant 0 or 1"
symbols:
  - name: "sigma^2 ||eta||^2 in Theorems 5.2 and 6.1"
    meaning: "eta^T Sigma eta; equal to it when Sigma = sigma^2 I"
  - name: "P_E"
    meaning: "X_E (X_E^T X_E)^{-1} X_E^T (the printed formula drops the last transpose)"
```

## Upstream search

Searched on 2026-12-13 with `scripts/find-upstream.py -s lee-sun-sun-taylor` for
`'truncated (normal|Gaussian)'`, `polyhedral`, `polyhedron`, `'selective inference'`,
`'post.?selection'`, `'probability integral transform'`, `lasso`, `KKT`, `Karush`,
`'false coverage'`, `'conditional coverage'`, `cdf_sublevel`, `subgradient` and `Lee`; log
`~/data/experiment-lib/logs/upstream-search/2026-12-13-lee-sun-sun-taylor.txt`. The search was
run after the formalization was written (the rule postdates it), and it found two upstream
versions of local modules that I had missed.

PaperLib v4.37.0 removed `PolyhedralSelection.lean`, so the first three matches below exist only up
to v4.36.0, and their aliases `lemma_5_1_paperlib` and `theorem_5_2_paperlib` were dropped on
2026-12-21. The verdicts rest on the local proofs and did not change.

- **Polyhedral lemma (Lemma 5.1): present up to PaperLib v4.36.0.** `ProbabilityTheory.mem_polyhedron_iff_polyhedralBounds`
  and `..._residual` in PaperLib `Statistics/LinearModel/PolyhedralSelection.lean`, with the same
  `EReal` bounds and any direction `c`. The local
  `polyhedron_iff` is kept because the local pivots are stated through `polySlice`.
- **Independence of `ηᵀy` and `z`: present up to PaperLib v4.36.0.**
  `ProbabilityTheory.indepFun_polyhedralResidual_inner_multivariateGaussian` (same file, positive
  semidefinite `S`). The local `indepFun_dotProduct_residual` proves the same fact from TauCeti's
  `indepFun_matrix_of_hasLaw_multivariateGaussian_iff` for a random vector `y` on an arbitrary
  probability space rather than for the identity on the Gaussian law.
- **Pivot for one polyhedron (Theorem 5.2): partial, up to PaperLib v4.36.0.**
  `ProbabilityTheory.polyhedralPivotStat_hasLaw_uniformMeasure` (same file) proves the pivot is
  `Uniform(0, 1)` under the conditioned measure, but needs `S` positive definite, `η ≠ 0`,
  positive probability of the polyhedron, and a single polyhedron with the truncation set
  `[V⁻, V⁺]`. The local `polyhedral_pivot_uniform` is kept
  because it allows singular `S` (only `ηᵀSη > 0`), needs no positive probability, and comes from
  a conditional probability integral transform for any measurable region, which is what the
  union pivot (Theorem 5.3, corrected) and the lasso coverage theorem need; PaperLib has no union
  version.
- **Truncated Gaussian law: present.** TauCeti `truncatedNormalMeasure`
  (`Probability/Distributions/TruncatedNormal/Basic.lean`). The local `truncCdf ν T x` is the CDF
  of `ν` conditioned on any measurable `T`, for any atomless `ν`, which the conditional
  probability integral transform needs; for `ν` Gaussian it is the CDF of
  `truncatedNormalMeasure`. Not bridged.
- **Probability integral transform: present.** TauCeti `Measure.cdf_sublevel_measure`
  (`Probability/Cdf.lean`), used. PaperLib `Probability/Cdf/IntegralTransform.lean` has the
  randomized transform for atoms, not needed here.
- **Conditional transform given an independent variable and a measurable region
  (`measure_truncCdf_le_of_indepFun`): absent.** No match for the search terms above beyond the
  single-polyhedron Gaussian case.
- **Monotonicity of the truncated Gaussian CDF in the mean (Lemma A.1): absent.** The
  truncated-normal files in TauCeti and PaperLib (`TruncatedGaussianQuantiles.lean`,
  `TruncatedNormalLimit.lean`) have monotonicity in other parameters, not in the mean for a fixed
  truncation set. Terms `'truncated (normal|Gaussian)'`, `antitone`, `monotone` within those files.
- **Lasso KKT characterization (Lemma 4.1's first step): present.**
  `Optimization.isWeightedLassoMin_iff_isWeightedLassoKKT` in PaperLib
  `Optimization/Sparse/LassoScreening.lean`, for the objective `½‖y − Az‖² + Σⱼ wⱼ|zⱼ|`, with
  KKT in sign form and no subgradient vector. Cited as `lemma_4_1_kkt_paperlib`. The local
  `IsLassoKKT` keeps the subgradient `γ` explicitly because the equicorrelation set
  `{i : |γᵢ| = 1}`, which includes zero coefficients, is defined through it; the local
  `isMinOn_lassoObj_of_kkt` and `IsLassoKKT.of_isMinOn` duplicate the upstream equivalence and
  could be derived from it with `γ = λ⁻¹Xᵀ(y − Xβ)`.
- **Lasso selection event as a polyhedron (Lemma 4.1, Theorem 4.3): absent.** PaperLib's
  `PrimalDualWitness.lean` and `LassoSignConsistency.lean` certify signed supports under
  deterministic conditions but do not describe `{(Ê, ŝ) = (E, s)}` as a set of `y`. Terms `lasso`,
  `KKT`, `polyhedral`, `'selective inference'`.
- **False coverage rate (Lemma 2.1): absent upstream.** Within this repo,
  `ExperimentLib/Papers/JohariKoomenPekelisWalsh/FCR.lean` bounds the FCR of the
  Benjamini–Yekutieli adjusted intervals, a different statement; subject folders cannot import
  papers, so `Statistics/Selective/FCR.lean` is separate. Terms `'false coverage'`,
  `'conditional coverage'`.

## Modelling choices in the Lean

- **Conditioning.** "`Z | A ∼ Unif(0, 1)`" is stated as `P(A ∩ {Z ≤ t}) = t · P(A)` for every
  `t ∈ [0, 1]`, which needs no positivity of `P(A)`. `cond_truncCdf_le_of_indepFun` gives the
  `ProbabilityTheory.cond` form when `P(A) > 0`.
- **The pivot.** `truncCdf ν T x = ν(T ∩ (−∞, x]) / ν(T)` for an arbitrary measurable `T`;
  `truncCdf_interval` recovers the paper's Eq. (5.8) on `[a, b]` with infinite ends allowed.
- **Independence instead of densities.** Theorem 5.2's proof conditions on `z` through densities,
  but `z = y − cηᵀy` lies in a hyperplane and has no Lebesgue density. Lean instead proves a
  conditional probability integral transform for any atomless `Y` independent of `Z` and any
  measurable region `S` (`measure_truncCdf_le_of_indepFun`) and obtains the independence of
  `ηᵀy` and `z` from TauCeti's characterisation of independence for jointly Gaussian vectors
  (`indepFun_dotProduct_residual`).
- **The Gaussian law.** `y` has law `multivariateGaussian μ S` for any positive semidefinite `S`,
  with `0 < ηᵀSη` (the paper assumes this implicitly when it divides by it).
- **The lasso.** Selection is defined through the KKT conditions (`LassoSelects`), with
  `isMinOn_lassoObj_of_kkt` and `IsLassoKKT.of_isMinOn` showing that KKT pairs are exactly the
  minimisers, and `IsLassoKKT.subgrad_eq` that the subgradient, hence `(Ê, ŝ)`, does not depend
  on which minimiser is taken. Lean replaces general position by invertibility of
  `X_EᵀX_E` and, in `lasso_model_coverage`, by the condition that each row of `A₀` has positive
  variance or is zero with nonzero offsets.
- **Unions.** `union_pivot_uniform` takes any countable family of polyhedra; they need not be
  disjoint, unlike the sign events of the lasso.

## Lemma 2.1 (false coverage rate)

**Verdict: as stated.** Write `M̂` for the selected set and `miss j` for the event that interval
`j` misses its target. The hypothesis is `P(M̂ = M, miss j) ≤ α P(M̂ = M)` for `j ∈ M`. Summing
over the finitely many `M` gives `FCR = E[|{j ∈ M̂ : miss j}| / |M̂|; M̂ ≠ ∅] ≤ α P(M̂ ≠ ∅) ≤ α`
(`falseCoverageRate_le`, `falseCoverageRate_le_alpha`). The paper's `pFCR`, the same ratio
conditional on `M̂ ≠ ∅`, is the middle quantity divided by `P(M̂ ≠ ∅)`. Verified by an exact
`Fraction` instance in the mirror.

## Lemma 4.1 (the selection event in terms of `w` and `u`)

**Verdict: corrected, minor.** The proof partitions the KKT conditions by `Ê` and reads off
`β̂_E = w` and `ŝ_{-E} = u`. The step from `ŝ_E = sign(β̂_E)` to `sign(w) = s` is where it fails:
the KKT conditions only give `ŝᵢβ̂ᵢ = |β̂ᵢ|`, that is `sᵢwᵢ ≥ 0`. Counterexample above, in exact
arithmetic in both Lean (`lemma_4_1_false`, via `exW`, `exU`) and the mirror.

The repaired statement (`lassoSelects_iff`) assumes `λ > 0`, `X_EᵀX_E` invertible and
`s ∈ {±1}^E`. The forward direction shows `β_{-E} = 0` from `|γ_{-E}| < 1` and
`γᵢβᵢ = |βᵢ|`, then `β_E = w` from the `E` rows of stationarity and `γ_{-E} = u` from the other
rows. The converse builds `β = (w, 0)` and `γ = (s, u)` and checks the three KKT conditions.
Eq. (4.6) for `u` is `lassoU_eq`.

## Proposition 4.2 (the polyhedron with strict inequalities)

**Verdict: as stated.** With `A₁ = −diag(s)(X_EᵀX_E)⁻¹X_Eᵀ`, `b₁ = −λ diag(s)(X_EᵀX_E)⁻¹s`, and
`A₀`, `b₀` as printed, the identities `sᵢwᵢ = b₁ᵢ − (A₁y)ᵢ` (`mul_lassoW_eq`) and
`(A₀y − b₀)_{±k} = ±u_k − 1` (`lassoA0_inl`, `lassoA0_inr`) give
`{sign(w) = s, ‖u‖_∞ < 1} = {A₁y < b₁, A₀y < b₀}` (`sign_and_abs_iff_polyhedron`). The mirror
checks both identities exactly on a correlated 4 × 3 design for every model and sign vector.

## Theorem 4.3 (the selection event is a polyhedron)

**Verdict: corrected, minor.** The printed `{Ay ≤ b}` is the closure of the event in
Proposition 4.2, but the event of Lemma 4.1 (corrected) is `{A₁y ≤ b₁, A₀y < b₀}`
(`lassoSelects_iff_polyhedron`). Counterexample at `y = (2, 1)` above (`theorem_4_3_false`): the
uniqueness of the subgradient (`IsLassoKKT.subgrad_eq`) pins `γ = (1, 1)` for every KKT pair.
Under a Gaussian law the two events differ on `⋃_k {a_kᵀy = b₀ₖ}`, which is null when each
`a_kᵀΣa_k > 0`, or `a_k = 0` and `b₀ₖ ≠ 0` (`lassoSelects_ae_eq_polyhedron`); `witness_lasso` shows the condition holds in
the example.

## Corollary 4.4 (the model event)

**Verdict: corrected, minor.** The printed union of closed polyhedra inherits Theorem 4.3's
error: at `y = (2, 1)` the polyhedron for `s = +1` contains `y`, but `Ê = {0, 1}`
(`corollary_4_4_false`). The union over `s ∈ {±1}^E` of the polyhedra `{A₁y ≤ b₁, A₀y < b₀}` is
`{Ê = E}` (`lassoModel_iff_exists_polyhedron`).

## Lemma 5.1 (the polyhedral lemma)

**Verdict: as stated.** For any `c` (not only `Ση/(ηᵀΣη)`) and `z = y − cηᵀy`,
`{Ay ≤ b} = {V⁻(z) ≤ ηᵀy ≤ V⁺(z), V⁰(z) ≥ 0}` (`polyhedron_iff`), since
`Ay = Az + (Ac)ηᵀy` and each row is a linear inequality in `ηᵀy` whose direction depends on the
sign of `(Ac)_j`. `V⁻`, `V⁺` and `V⁰` are maxima and minima over possibly empty index sets, so
they are `EReal`-valued in Lean (`vMinus`, `vPlus`, `vZero`). The independence of `ηᵀy` and `z`
for the paper's `c` is `indepFun_dotProduct_residual`. The mirror checks the equivalence on 2000
random points with a row orthogonal to `c`.

## Theorem 5.2 (the pivot for one polyhedron)

**Verdict: as stated, nit.** `polyhedral_pivot_uniform`: for `y ~ N(μ, S)`, `0 < ηᵀSη` and any
`A`, `b`, the pivot `F^{[V⁻(z), V⁺(z)]}_{ηᵀμ, ηᵀSη}(ηᵀy)` satisfies
`P(Ay ≤ b, pivot ≤ t) = t P(Ay ≤ b)`. The proof in Lean: `ηᵀy ∼ N(ηᵀμ, ηᵀSη)` has no atoms, is
independent of `z`, and given `z` the event is `ηᵀy ∈ polySlice(z)`, so the conditional
probability integral transform applies. The printed proof's density argument is informal (see
the modelling notes), but the result is true. The "Furthermore" clause is
`polyhedral_conditional_law`: for measurable `B` and every `x`,
`P(Ay ≤ b, z ∈ B, ηᵀy ≤ x) = ∫_B ν(slice z) F^{slice z}(x) d(law of z)` with
`ν = N(ηᵀμ, ηᵀΣη)`, which says that given the event and `z = z₀` the CDF of `ηᵀy` is
`F^{[V⁻(z₀), V⁺(z₀)]}`; it comes from the general disintegration
`measure_inter_le_eq_setLIntegral`. The display writes `σ²‖η‖²` for `ηᵀΣη` (item 6).
`lasso_signs_pivot_uniform` specialises the pivot to the exact lasso event with no condition on
`A₀`. The mirror also checks uniformity separately on the two halves of a split of `z`. The mirror checks
uniformity by a Kolmogorov–Smirnov test on 20,000 seeded draws with a non-diagonal `Σ`.

## Theorem 5.3 (the pivot for a union of polyhedra)

**Verdict: corrected, moderate.** The slice of `⋃ₛ{Aₛy ≤ bₛ}` through `z` is
`⋃ {[V⁻ₛ(z), V⁺ₛ(z)] : V⁰ₛ(z) ≥ 0}` (`iUnion_polySlice_eq`), and the pivot truncated to that set is
uniform (`union_pivot_uniform`). The printed set keeps intervals of polyhedra the line through `z`
misses.

Counterexample (`theorem_5_3_false`). Let `y ~ N(0, I₂)`, `η = e₀`, so `c = e₀` and `z = (0, y₁)`.
`P₁ = {y₀ ≤ 0}` has `[V⁻, V⁺] = (−∞, 0]`; `P₂ = {−y₀ ≤ −1, y₁ ≤ 0}` has `[V⁻, V⁺] = [1, ∞)` and
`V⁰ = −y₁`. The printed truncation set is `T' = (−∞, 0] ∪ [1, ∞)` for every `z`. Write
`a = Φ(0)` and `q = 1 − Φ(1)`. Since `q < a`, the printed pivot at any `y₀ ≥ 1` is at least
`a/(a + q) > 1/2`, so `{pivot ≤ 1/2} ∩ T' ⊆ {y₀ ≤ 0} ⊆ P₁ ∪ P₂`. Hence
`P(P₁ ∪ P₂, pivot ≤ 1/2) = P(y₀ ∈ T', pivot ≤ 1/2) = (a + q)/2`, while
`P(P₁ ∪ P₂)/2 = (a + qa)/2`. They differ by `q(1 − a)/2 = 0.0397`; the conditional probability
is 0.5685. Lean proves the inequality from the symmetry of `N(0, 1)` and positivity of its mass
on open intervals; the mirror checks the closed form with mpmath at 40 digits and by Monte Carlo,
and checks that the corrected pivot, truncated to `(−∞, 0]` alone when `y₁ > 0`, is uniform.

How much this matters for the lasso in practice I did not settle. In one exploratory seeded run
(a random 5 × 4 design, `λ = 1`, models of size 2; not part of the test suite), the printed set
had at least one extra interval in 76% of the 1326 draws, but the share of printed pivots below
1/2 was 0.517 against 0.504 for the corrected pivot, within Monte Carlo error.

## Theorem 6.1 (the confidence interval)

**Verdict: corrected, major.** Lean proves exact coverage of the inverted set `C`, not of
`[L, U]`, and the lasso version assumes that every row `a` of `A₀` has `aᵀΣa > 0` or is zero with
nonzero offsets. The interval is
built from the truncation set of Theorem 5.3, which is wrong. The failure for a lasso event is shown numerically in the mirror
(`test_theorem_6_1_lasso_counterexample`, closed form with mpmath and Monte Carlo through the
generic `A₀, b₀, A₁, b₁` and `V` bounds). With `x₀ = e₀`, `x₁ = (ρ, k)`, `k = √(1 − ρ²)`, the event
`(E, s) = ({0}, s)` is `{s y₀ ≥ 1, |ρs + k y₁| < 1}`, so `V⁰ₛ = 1 − |ρs + k y₁|` depends on `s`
and the printed set is always `(−∞, −1] ∪ [1, ∞)`. Given `Ê = E`, the printed pivot is uniform on
`[0, a]` and on `[a, 1]` with weights that differ from `a` and `1 − a` whenever the two sign
events have different probabilities in `y₁`; at `ρ = 0.6`, `μ = (1/2, 1)` the printed 90% interval
covers with probability 0.8614. With the corrected set, conditional on `Ê = E`, the set
`{β : α/2 ≤ F^{T}_{β, ηᵀSη}(ηᵀy) ≤ 1 − α/2}` covers `ηᵀμ` with probability exactly `1 − α`
(`lasso_model_coverage`; `union_selectiveCI_coverage` for any countable union of polyhedra), and
is an interval by Lemma A.1 (`ordConnected_selectiveCI`). The existence of finite, unique
endpoints is item 5 and is not formalized. The mirror checks nominal coverage of the corrected
interval at `α = 0.1` and `0.2` by seeded Monte Carlo on a random design.

## Lemma A.1 (monotonicity in the mean)

**Verdict: as stated, minor.** `truncCdf_gaussianReal_antitone`: for any measurable `T` and any
`x`, `μ ↦ F^T_{μ, v}(x)` is non-increasing. The Lean proof uses the exponential tilt: the density
ratio of `N(μ₁, v)` to `N(μ₀, v)` is increasing, so mass below `x` is at most its share under
`μ₀`. The printed proof has the false strict step in item 4. The mirror checks monotonicity on a
grid for a union of three intervals and constancy outside the truncation set.

## Non-vacuity

`Witness.lean`, registered with `paper_witness` for Theorems 4.3, 5.2, 5.3 and 6.1: `witness_gaussian` (`S = I₂`, `η = e₀`, the identity on `(ℝ², N(0, I₂))` has the
required law) and `witness_lasso` (`X = I₂`, `λ = 1`, `E = {0}`: invertible Gram matrix, every
row of `A₀` with `aᵀa = 1 > 0`, and a `y` at which the lasso selects `(E, +1)`).

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorems 5.2, 5.3, 6.1 | `0 < ηᵀΣη` | `c` divides by it | Regularity the paper's expressions presuppose |
| Lemma 4.1 to Corollary 4.4 | `X_EᵀX_E` invertible | inverses in `w`, `u`, `A₁`, `b₁` | Implied by general position (stated) |
| Lemma 4.1 to Corollary 4.4 | `λ > 0`, `s ∈ {±1}^E` | `u` divides by `λ`; signs | Implied by the setting |
| Theorem 6.1 (`lasso_model_coverage`) and `lassoSelects_ae_eq_polyhedron` | every row `a` of `A₀` has `aᵀΣa > 0`, or is zero with nonzero offsets `b₀` | makes `{A₀y = b₀}` null, so the exact event is a.s. the closed polyhedron for every sign | Implied by general position when `Σ = σ²I` (by hand, not in Lean). Not needed for `lasso_signs_pivot_uniform` |
| Theorem 5.3, 6.1 | the family of polyhedra is countable | countable unions of null sets | Implied by the setting (finitely many signs) |
| All Gaussian results | `y` measurable with law `N(μ, Σ)`, `Σ` positive semidefinite | the model | Stated (Eq. 2.1 and Section 5) |

## What is formalized

| Result | Lean declaration (in `Paper.lean`) | Verdict | Severity |
|---|---|---|---|
| Lemma 2.1 | `lemma_2_1`, `lemma_2_1_sharp` | as stated | none |
| Lemma 4.1 | `lemma_4_1_counterexample`, `lemma_4_1`, `lemma_4_1_u`, KKT aliases | corrected | minor |
| Proposition 4.2 | `proposition_4_2` | as stated | none |
| Theorem 4.3 | `theorem_4_3_counterexample`, `theorem_4_3`, `theorem_4_3_ae` | corrected | minor |
| Corollary 4.4 | `corollary_4_4_counterexample`, `corollary_4_4` | corrected | minor |
| Lemma 5.1 | `lemma_5_1`, `lemma_5_1_slice`, `lemma_5_1_indep` | as stated | none |
| Theorem 5.2 | `theorem_5_2`, `theorem_5_2_furthermore`, `theorem_5_2_lasso` | as stated | nit |
| Theorem 5.3 | `theorem_5_3_counterexample`, `theorem_5_3`, `theorem_5_3_set` | corrected | moderate |
| Theorem 6.1 | `theorem_6_1`, `theorem_6_1_general`, `theorem_6_1_interval` | corrected (coverage of the inverted set `C`, not of `[L, U]`; assumes that each row of `A₀` has `aᵀΣa > 0` or is zero with nonzero offsets) | major |
| Lemma A.1 | `lemma_A_1` | as stated | minor |

## What is not formalized, and why

- The existence and uniqueness of finite `L` and `U` in Theorem 6.1. It needs strict monotonicity
  of the truncated CDF in the mean at the observed value and its limits 0 and 1 as the mean goes
  to `∓∞`; Lean proves coverage of the inverted set and that it is an interval instead.
- A Lean refutation of the printed Theorem 6.1 for a lasso event. The failure is shown in the
  mirror (`test_theorem_6_1_lasso_counterexample`); Lean refutes the Theorem 5.3 pivot it uses.
- That general position gives the condition on the rows of `A₀` in `lasso_model_coverage`: a zero row
  with a zero offset would put `|E| + 1` signed columns in the affine hull of `|E|` of them. Checked
  by hand only.
- Sections 7 to 9 and the simulations.

## Statement grades

```yaml
- alias: "lemma_2_1"
  label: "Lemma 2.1"
  grade: "side result"
  back_translation: |
    P a measure, Mhat a random subset of a finite index set with each {Mhat = M} measurable, miss_j measurable events, alpha in [0,inf], with P(Mhat = M, miss_j) ≤ alpha P(Mhat = M) for all M and j in M. FCR = E[#{j in Mhat : miss_j}/#Mhat ; Mhat nonempty]. If P is a probability measure then FCR ≤ alpha. (A corollary of the sharper alias; it does not give pFCR ≤ alpha.)
- alias: "lemma_2_1_sharp"
  label: "Lemma 2.1"
  grade: "regularity"
  back_translation: |
    P a measure, Mhat a random subset of a finite index set with each {Mhat = M} measurable, miss_j measurable events, alpha in [0,inf], with P(Mhat = M, miss_j) ≤ alpha P(Mhat = M) for all M and j in M. FCR = E[#{j in Mhat : miss_j}/#Mhat ; Mhat nonempty]. Then FCR ≤ alpha P(Mhat nonempty), that is, pFCR ≤ alpha when 0 < P(Mhat nonempty). The only addition is measurability.
- alias: "lemma_4_1_counterexample"
  label: "Lemma 4.1"
  grade: "counterexample"
  back_translation: |
    Setting: X a real n x p design, y in R^n, lambda real, E a set of columns, s a real vector on E, G = X_E'X_E. A KKT pair (beta, gamma) satisfies X'(X beta - y) + lambda gamma = 0, |gamma_i| ≤ 1 and gamma_i beta_i = |beta_i|. 'Lasso selects (E,s)' means some KKT pair has {i : |gamma_i| = 1} = E and gamma = s on E (E is the equicorrelation set); 'selects E' drops the signs. w = G^-1(X_E'y - lambda s), u = X_-E'(y - X_E w)/lambda. A1 = -diag(s) G^-1 X_E', b1 = -lambda diag(s) G^-1 s, A0 = (1/lambda)[X_-E'(I-P_E); -X_-E'(I-P_E)], b0 = [1 - X_-E' X_E G^-1 s; 1 + X_-E' X_E G^-1 s], P_E = X_E G^-1 X_E', A = [A0; A1], b = [b0; b1]. For X = I_2, lambda = 1, E = {0}, s = +1 it is false that for all y: lasso selects (E,s) iff (0 < s_i w_i on E and |u_k| < 1 off E). The proof uses y = (1,0).
- alias: "lemma_4_1"
  label: "Lemma 4.1"
  grade: "repair"
  back_translation: |
    Setting: X a real n x p design, y in R^n, lambda real, E a set of columns, s a real vector on E, G = X_E'X_E. A KKT pair (beta, gamma) satisfies X'(X beta - y) + lambda gamma = 0, |gamma_i| ≤ 1 and gamma_i beta_i = |beta_i|. 'Lasso selects (E,s)' means some KKT pair has {i : |gamma_i| = 1} = E and gamma = s on E (E is the equicorrelation set); 'selects E' drops the signs. w = G^-1(X_E'y - lambda s), u = X_-E'(y - X_E w)/lambda. A1 = -diag(s) G^-1 X_E', b1 = -lambda diag(s) G^-1 s, A0 = (1/lambda)[X_-E'(I-P_E); -X_-E'(I-P_E)], b0 = [1 - X_-E' X_E G^-1 s; 1 + X_-E' X_E G^-1 s], P_E = X_E G^-1 X_E', A = [A0; A1], b = [b0; b1]. If 0 < lambda, G is invertible and |s_i| = 1, then for every y: lasso selects (E,s) iff s_i w_i ≥ 0 on E and |u_k| < 1 off E.
- alias: "lemma_4_1_u"
  label: "Lemma 4.1"
  grade: "side result"
  back_translation: |
    Setting: X a real n x p design, y in R^n, lambda real, E a set of columns, s a real vector on E, G = X_E'X_E. A KKT pair (beta, gamma) satisfies X'(X beta - y) + lambda gamma = 0, |gamma_i| ≤ 1 and gamma_i beta_i = |beta_i|. 'Lasso selects (E,s)' means some KKT pair has {i : |gamma_i| = 1} = E and gamma = s on E (E is the equicorrelation set); 'selects E' drops the signs. w = G^-1(X_E'y - lambda s), u = X_-E'(y - X_E w)/lambda. A1 = -diag(s) G^-1 X_E', b1 = -lambda diag(s) G^-1 s, A0 = (1/lambda)[X_-E'(I-P_E); -X_-E'(I-P_E)], b0 = [1 - X_-E' X_E G^-1 s; 1 + X_-E' X_E G^-1 s], P_E = X_E G^-1 X_E', A = [A0; A1], b = [b0; b1]. For lambda != 0 and all s, y: u = X_-E' X_E G^-1 s + (1/lambda) X_-E'(I - P_E)y. (G^-1 is zero when G is singular.)
- alias: "lemma_4_1_kkt_sufficient"
  label: "Lemma 4.1"
  grade: "side result"
  back_translation: |
    Setting: X a real n x p design, y in R^n, lambda real, E a set of columns, s a real vector on E, G = X_E'X_E. A KKT pair (beta, gamma) satisfies X'(X beta - y) + lambda gamma = 0, |gamma_i| ≤ 1 and gamma_i beta_i = |beta_i|. 'Lasso selects (E,s)' means some KKT pair has {i : |gamma_i| = 1} = E and gamma = s on E (E is the equicorrelation set); 'selects E' drops the signs. If lambda ≥ 0 and (beta,gamma) is a KKT pair, beta minimizes (1/2)||y - X b||^2 + lambda ||b||_1.
- alias: "lemma_4_1_kkt_necessary"
  label: "Lemma 4.1"
  grade: "side result"
  back_translation: |
    Setting: X a real n x p design, y in R^n, lambda real, E a set of columns, s a real vector on E, G = X_E'X_E. A KKT pair (beta, gamma) satisfies X'(X beta - y) + lambda gamma = 0, |gamma_i| ≤ 1 and gamma_i beta_i = |beta_i|. 'Lasso selects (E,s)' means some KKT pair has {i : |gamma_i| = 1} = E and gamma = s on E (E is the equicorrelation set); 'selects E' drops the signs. If 0 < lambda and beta minimizes (1/2)||y - X b||^2 + lambda ||b||_1, then (beta, X'(y - X beta)/lambda) is a KKT pair.
- alias: "lemma_4_1_unique"
  label: "Lemma 4.1"
  grade: "side result"
  back_translation: |
    Setting: X a real n x p design, y in R^n, lambda real, E a set of columns, s a real vector on E, G = X_E'X_E. A KKT pair (beta, gamma) satisfies X'(X beta - y) + lambda gamma = 0, |gamma_i| ≤ 1 and gamma_i beta_i = |beta_i|. 'Lasso selects (E,s)' means some KKT pair has {i : |gamma_i| = 1} = E and gamma = s on E (E is the equicorrelation set); 'selects E' drops the signs. If 0 < lambda and (beta1,gamma1), (beta2,gamma2) are KKT pairs at y, then gamma1 = gamma2.
- alias: "lemma_4_1_kkt_paperlib"
  label: "Lemma 4.1"
  grade: "side result"
  back_translation: |
    For weights w_j ≥ 0, z minimizes (1/2)||y - A x||^2 + sum_j w_j |x_j| iff, with rho = A'(y - A z), for every j: z_j = 0 implies |rho_j| ≤ w_j, 0 < z_j implies rho_j = w_j, and z_j < 0 implies rho_j = -w_j.
- alias: "proposition_4_2"
  label: "Proposition 4.2"
  grade: "matched"
  back_translation: |
    Setting: X a real n x p design, y in R^n, lambda real, E a set of columns, s a real vector on E, G = X_E'X_E. A KKT pair (beta, gamma) satisfies X'(X beta - y) + lambda gamma = 0, |gamma_i| ≤ 1 and gamma_i beta_i = |beta_i|. 'Lasso selects (E,s)' means some KKT pair has {i : |gamma_i| = 1} = E and gamma = s on E (E is the equicorrelation set); 'selects E' drops the signs. w = G^-1(X_E'y - lambda s), u = X_-E'(y - X_E w)/lambda. A1 = -diag(s) G^-1 X_E', b1 = -lambda diag(s) G^-1 s, A0 = (1/lambda)[X_-E'(I-P_E); -X_-E'(I-P_E)], b0 = [1 - X_-E' X_E G^-1 s; 1 + X_-E' X_E G^-1 s], P_E = X_E G^-1 X_E', A = [A0; A1], b = [b0; b1]. For lambda != 0 and all s, y: (0 < s_i w_i on E and |u_k| < 1 off E) iff (A1 y < b1 and A0 y < b0). For s in {+1,-1}^E the first condition is sign(w) = s.
- alias: "theorem_4_3_counterexample"
  label: "Theorem 4.3"
  grade: "counterexample"
  back_translation: |
    Setting: X a real n x p design, y in R^n, lambda real, E a set of columns, s a real vector on E, G = X_E'X_E. A KKT pair (beta, gamma) satisfies X'(X beta - y) + lambda gamma = 0, |gamma_i| ≤ 1 and gamma_i beta_i = |beta_i|. 'Lasso selects (E,s)' means some KKT pair has {i : |gamma_i| = 1} = E and gamma = s on E (E is the equicorrelation set); 'selects E' drops the signs. w = G^-1(X_E'y - lambda s), u = X_-E'(y - X_E w)/lambda. A1 = -diag(s) G^-1 X_E', b1 = -lambda diag(s) G^-1 s, A0 = (1/lambda)[X_-E'(I-P_E); -X_-E'(I-P_E)], b0 = [1 - X_-E' X_E G^-1 s; 1 + X_-E' X_E G^-1 s], P_E = X_E G^-1 X_E', A = [A0; A1], b = [b0; b1]. For X = I_2, lambda = 1, E = {0}, s = +1 it is false that for all y: lasso selects (E,s) iff A y ≤ b. The proof uses y = (2,1).
- alias: "theorem_4_3"
  label: "Theorem 4.3"
  grade: "repair"
  back_translation: |
    Setting: X a real n x p design, y in R^n, lambda real, E a set of columns, s a real vector on E, G = X_E'X_E. A KKT pair (beta, gamma) satisfies X'(X beta - y) + lambda gamma = 0, |gamma_i| ≤ 1 and gamma_i beta_i = |beta_i|. 'Lasso selects (E,s)' means some KKT pair has {i : |gamma_i| = 1} = E and gamma = s on E (E is the equicorrelation set); 'selects E' drops the signs. w = G^-1(X_E'y - lambda s), u = X_-E'(y - X_E w)/lambda. A1 = -diag(s) G^-1 X_E', b1 = -lambda diag(s) G^-1 s, A0 = (1/lambda)[X_-E'(I-P_E); -X_-E'(I-P_E)], b0 = [1 - X_-E' X_E G^-1 s; 1 + X_-E' X_E G^-1 s], P_E = X_E G^-1 X_E', A = [A0; A1], b = [b0; b1]. If 0 < lambda, G is invertible and |s_i| = 1, then for every y: lasso selects (E,s) iff A1 y ≤ b1 and A0 y < b0.
- alias: "theorem_4_3_ae"
  label: "Theorem 4.3"
  grade: "repair"
  back_translation: |
    Setting: X a real n x p design, y in R^n, lambda real, E a set of columns, s a real vector on E, G = X_E'X_E. A KKT pair (beta, gamma) satisfies X'(X beta - y) + lambda gamma = 0, |gamma_i| ≤ 1 and gamma_i beta_i = |beta_i|. 'Lasso selects (E,s)' means some KKT pair has {i : |gamma_i| = 1} = E and gamma = s on E (E is the equicorrelation set); 'selects E' drops the signs. w = G^-1(X_E'y - lambda s), u = X_-E'(y - X_E w)/lambda. A1 = -diag(s) G^-1 X_E', b1 = -lambda diag(s) G^-1 s, A0 = (1/lambda)[X_-E'(I-P_E); -X_-E'(I-P_E)], b0 = [1 - X_-E' X_E G^-1 s; 1 + X_-E' X_E G^-1 s], P_E = X_E G^-1 X_E', A = [A0; A1], b = [b0; b1]. Let y be N(mu,S), S positive semidefinite, 0 < lambda, G invertible, |s_i| = 1 and every row a of A0 having a'S a positive, or being zero with its entry of b0 nonzero. Then the events {lasso selects (E,s)} and {A y ≤ b} agree almost surely.
- alias: "corollary_4_4_counterexample"
  label: "Corollary 4.4"
  grade: "counterexample"
  back_translation: |
    Setting: X a real n x p design, y in R^n, lambda real, E a set of columns, s a real vector on E, G = X_E'X_E. A KKT pair (beta, gamma) satisfies X'(X beta - y) + lambda gamma = 0, |gamma_i| ≤ 1 and gamma_i beta_i = |beta_i|. 'Lasso selects (E,s)' means some KKT pair has {i : |gamma_i| = 1} = E and gamma = s on E (E is the equicorrelation set); 'selects E' drops the signs. w = G^-1(X_E'y - lambda s), u = X_-E'(y - X_E w)/lambda. A1 = -diag(s) G^-1 X_E', b1 = -lambda diag(s) G^-1 s, A0 = (1/lambda)[X_-E'(I-P_E); -X_-E'(I-P_E)], b0 = [1 - X_-E' X_E G^-1 s; 1 + X_-E' X_E G^-1 s], P_E = X_E G^-1 X_E', A = [A0; A1], b = [b0; b1]. For X = I_2, lambda = 1, E = {0} it is false that for all y: lasso selects E iff A(s)y ≤ b(s) for some s with |s_i| = 1. The proof uses y = (2,1).
- alias: "corollary_4_4"
  label: "Corollary 4.4"
  grade: "repair"
  back_translation: |
    Setting: X a real n x p design, y in R^n, lambda real, E a set of columns, s a real vector on E, G = X_E'X_E. A KKT pair (beta, gamma) satisfies X'(X beta - y) + lambda gamma = 0, |gamma_i| ≤ 1 and gamma_i beta_i = |beta_i|. 'Lasso selects (E,s)' means some KKT pair has {i : |gamma_i| = 1} = E and gamma = s on E (E is the equicorrelation set); 'selects E' drops the signs. A1, b1, A0, b0 are the matrices and vectors of Theorem 4.3. If lambda > 0 and G is invertible, then for every y: lasso selects E iff for some s with |s_i| = 1, A1 y ≤ b1 and A0 y < b0 (strict).
- alias: "lemma_5_1"
  label: "Lemma 5.1"
  grade: "matched"
  back_translation: |
    For any finite matrix A, offsets b and vectors c, eta, y, with z = y - (eta'y)c: A y ≤ b iff V^-(z) ≤ eta'y ≤ V^+(z) and V^0(z) ≥ 0, where with q = b - Az: V^- is the max of q_j/(Ac)_j over (Ac)_j < 0, V^+ the min over 0 < (Ac)_j, V^0 the min of q_j over (Ac)_j = 0 (values -inf, +inf, +inf on empty index sets).
- alias: "lemma_5_1_slice"
  label: "Lemma 5.1"
  grade: "side result"
  back_translation: |
    For any A, b, c, z: {t : A(z + tc) ≤ b} = {t : V^-(z) ≤ t ≤ V^+(z) and V^0(z) ≥ 0}, with V^-, V^+, V^0 as in Lemma 5.1.
- alias: "lemma_5_1_indep"
  label: "Lemma 5.1"
  grade: "side result"
  back_translation: |
    If y is N(mu,S), S positive semidefinite, eta'S eta != 0 and c = S eta/(eta'S eta), then eta'y and y - (eta'y)c are independent.
- alias: "theorem_5_2"
  label: "Theorem 5.2"
  grade: "regularity"
  back_translation: |
    y is a random vector with law N(mu,S), S positive semidefinite (possibly singular), 0 < eta'S eta, c = S eta/(eta'S eta), z = y - (eta'y)c, and slice(A,b,c,z) = {t : A(z+tc) ≤ b}. F^T_{m,v}(x) is N(m,v)(T and (-inf,x]) / N(m,v)(T), zero if N(m,v)(T) = 0. For any A, b and t in [0,1]: P(A y ≤ b and F^{slice(A,b,c,z)}_{eta'mu, eta'S eta}(eta'y) ≤ t) = t P(A y ≤ b). On the event the slice is [V^-(z), V^+(z)].
- alias: "theorem_5_2_furthermore"
  label: "Theorem 5.2"
  grade: "regularity"
  back_translation: |
    y is a random vector with law N(mu,S), S positive semidefinite (possibly singular), 0 < eta'S eta, c = S eta/(eta'S eta), z = y - (eta'y)c, and slice(A,b,c,z) = {t : A(z+tc) ≤ b}. F^T_{m,v}(x) is N(m,v)(T and (-inf,x]) / N(m,v)(T), zero if N(m,v)(T) = 0. For measurable B and real x, with nu = N(eta'mu, eta'S eta) and T(z) = slice(A,b,c,z): P(A y ≤ b, z(y) in B, eta'y ≤ x) = integral over B of nu(T(z)) F^{T(z)}(x) against the law of z. So given the event and z = z0, eta'y is nu truncated to T(z0).
- alias: "theorem_5_2_lasso"
  label: "Theorem 5.2"
  grade: "side result"
  back_translation: |
    Setting: X a real n x p design, y in R^n, lambda real, E a set of columns, s a real vector on E, G = X_E'X_E. A KKT pair (beta, gamma) satisfies X'(X beta - y) + lambda gamma = 0, |gamma_i| ≤ 1 and gamma_i beta_i = |beta_i|. 'Lasso selects (E,s)' means some KKT pair has {i : |gamma_i| = 1} = E and gamma = s on E (E is the equicorrelation set); 'selects E' drops the signs. w = G^-1(X_E'y - lambda s), u = X_-E'(y - X_E w)/lambda. A1 = -diag(s) G^-1 X_E', b1 = -lambda diag(s) G^-1 s, A0 = (1/lambda)[X_-E'(I-P_E); -X_-E'(I-P_E)], b0 = [1 - X_-E' X_E G^-1 s; 1 + X_-E' X_E G^-1 s], P_E = X_E G^-1 X_E', A = [A0; A1], b = [b0; b1]. y is a random vector with law N(mu,S), S positive semidefinite (possibly singular), 0 < eta'S eta, c = S eta/(eta'S eta), z = y - (eta'y)c, and slice(A,b,c,z) = {t : A(z+tc) ≤ b}. F^T_{m,v}(x) is N(m,v)(T and (-inf,x]) / N(m,v)(T), zero if N(m,v)(T) = 0. If 0 < lambda, G invertible, |s_i| = 1 and t in [0,1]: P(lasso selects (E,s) and F^{slice(A,b,c,z)}_{eta'mu, eta'S eta}(eta'y) ≤ t) = t P(lasso selects (E,s)). No condition on the rows of A0.
- alias: "theorem_5_3_counterexample"
  label: "Theorem 5.3"
  grade: "counterexample"
  back_translation: |
    F^T_{m,v}(x) is N(m,v)(T and (-inf,x]) / N(m,v)(T), zero if N(m,v)(T) = 0. Let (y0,y1) be independent N(0,1), U = {y0 ≤ 0} or {y0 ≥ 1 and y1 ≤ 0}, and T = (-inf,0] union [1,inf). Then P(y in U, F^T_{0,1}(y0) ≤ 1/2) != P(y in U)/2. (That U is a union of two polyhedra and T is the printed union of [V^-_s, V^+_s] for eta = e0, S = I is checked by hand, not in the statement.)
- alias: "theorem_5_3"
  label: "Theorem 5.3"
  grade: "repair"
  back_translation: |
    y is a random vector with law N(mu,S), S positive semidefinite (possibly singular), 0 < eta'S eta, c = S eta/(eta'S eta), z = y - (eta'y)c, and slice(A,b,c,z) = {t : A(z+tc) ≤ b}. F^T_{m,v}(x) is N(m,v)(T and (-inf,x]) / N(m,v)(T), zero if N(m,v)(T) = 0. For a countable family of polyhedra {A_s y ≤ b_s}, T(z) = union of slice(A_s,b_s,c,z) and t in [0,1]: P(y in the union and F^{T(z)}_{eta'mu, eta'S eta}(eta'y) ≤ t) = t P(y in the union).
- alias: "theorem_5_3_set"
  label: "Theorem 5.3"
  grade: "side result"
  back_translation: |
    For any family (A_s,b_s) and c, z: the union over s of {t : A_s(z+tc) ≤ b_s} equals the union, over those s with V^0_s(z) ≥ 0, of [V^-_s(z), V^+_s(z)].
- alias: "theorem_6_1"
  label: "Theorem 6.1"
  grade: "repair"
  back_translation: |
    Setting: X a real n x p design, y in R^n, lambda real, E a set of columns, s a real vector on E, G = X_E'X_E. A KKT pair (beta, gamma) satisfies X'(X beta - y) + lambda gamma = 0, |gamma_i| ≤ 1 and gamma_i beta_i = |beta_i|. 'Lasso selects (E,s)' means some KKT pair has {i : |gamma_i| = 1} = E and gamma = s on E (E is the equicorrelation set); 'selects E' drops the signs. w = G^-1(X_E'y - lambda s), u = X_-E'(y - X_E w)/lambda. A1 = -diag(s) G^-1 X_E', b1 = -lambda diag(s) G^-1 s, A0 = (1/lambda)[X_-E'(I-P_E); -X_-E'(I-P_E)], b0 = [1 - X_-E' X_E G^-1 s; 1 + X_-E' X_E G^-1 s], P_E = X_E G^-1 X_E', A = [A0; A1], b = [b0; b1]. y is a random vector with law N(mu,S), S positive semidefinite (possibly singular), 0 < eta'S eta, c = S eta/(eta'S eta), z = y - (eta'y)c, and slice(A,b,c,z) = {t : A(z+tc) ≤ b}. F^T_{m,v}(x) is N(m,v)(T and (-inf,x]) / N(m,v)(T), zero if N(m,v)(T) = 0. If 0 < lambda, G invertible, every row a of A0 has a'S a positive or is zero with its entry of b0 nonzero for every sign vector, and alpha in [0,1], let T be the union over s in {+1,-1}^E of slice(A(s),b(s),c,z) and C = {beta : alpha/2 ≤ F^T_{beta, eta'S eta}(eta'y) ≤ 1 - alpha/2}. Then P(lasso selects E and eta'mu in C) = (1 - alpha) P(lasso selects E).
- alias: "theorem_6_1_general"
  label: "Theorem 6.1"
  grade: "repair"
  back_translation: |
    y is a random vector with law N(mu,S), S positive semidefinite (possibly singular), 0 < eta'S eta, c = S eta/(eta'S eta), z = y - (eta'y)c, and slice(A,b,c,z) = {t : A(z+tc) ≤ b}. F^T_{m,v}(x) is N(m,v)(T and (-inf,x]) / N(m,v)(T), zero if N(m,v)(T) = 0. For a countable family of polyhedra, T the union of their slices through z, alpha in [0,1] and C = {beta : alpha/2 ≤ F^T_{beta, eta'S eta}(eta'y) ≤ 1 - alpha/2}. P(y in the union and eta'mu in C) = (1 - alpha) P(y in the union).
- alias: "theorem_6_1_interval"
  label: "Theorem 6.1"
  grade: "side result"
  back_translation: |
    F^T_{m,v}(x) is N(m,v)(T and (-inf,x]) / N(m,v)(T), zero if N(m,v)(T) = 0. For v != 0, measurable T and reals x, alpha: {beta : alpha/2 ≤ F^T_{beta,v}(x) ≤ 1 - alpha/2} is an interval (possibly empty or unbounded).
- alias: "lemma_A_1"
  label: "Lemma A.1"
  grade: "matched"
  back_translation: |
    F^T_{m,v}(x) is N(m,v)(T and (-inf,x]) / N(m,v)(T), zero if N(m,v)(T) = 0. For v != 0, measurable T and real x, mu → F^T_{mu,v}(x) is non-increasing. (Strict decrease is not stated.)
```

## Proof sketches

```yaml
- label: "Lemma 2.1"
  sketch: |
    The proof writes the missed-interval proportion as a sum over the finitely many models `M` of
    the indicator of `{M̂ = M}` times the average of `miss j` over `j ∈ M`
    (`missProportion_eq_sum`). Each model's term has integral at most `α P(M̂ = M)`: by linearity
    it is the mean over `j ∈ M` of `P({M̂ = M} ∩ miss j)`, each bounded by the hypothesis. Summing
    over nonempty `M` gives `FCR ≤ α P(M̂ ≠ ∅)` (`falseCoverageRate_le`), and
    `falseCoverageRate_le_alpha` follows since `P(M̂ ≠ ∅) ≤ 1`. This is the paper's route.
- label: "Lemma 4.1"
  sketch: |
    The printed claim fails at `X = I₂`, `λ = 1`, `y = (1, 0)`: the lasso selects `E = {0}` with
    `s = +1`, but `w = 0`, so `sign(w) = s` is false (`lemma_4_1_false`). The printed step from
    `ŝ_E = sign(β̂_E)` to `sign(w) = s` fails because the KKT conditions only give `γᵢβᵢ = |βᵢ|`,
    that is `sᵢwᵢ ≥ 0`. The repair `lassoSelects_iff` is `sᵢwᵢ ≥ 0` on `E` and `|u_k| < 1` off
    `E`. Forward: `|γ_k| < 1` forces `β_k = 0` off `E`, the `E` rows of stationarity then give
    `β_E = w` through `X_EᵀX_E` invertible, and the other rows give `γ = u`. Converse: set
    `β = (w, 0)`, `γ = (s, u)` and check the three KKT conditions. The aliases
    `isMinOn_lassoObj_of_kkt` and `IsLassoKKT.of_isMinOn` show KKT pairs are exactly the
    minimisers, `IsLassoKKT.subgrad_eq` that `(Ê, ŝ)` is the same for every minimiser, and
    `lassoU_eq` is Eq. (4.6).
- label: "Proposition 4.2"
  sketch: |
    Each of the `E` rows of `sᵢwᵢ` equals `b₁ᵢ − (A₁y)ᵢ` (`mul_lassoW_eq`), and the two rows
    `±k` of `A₀y − b₀` equal `±u_k − 1` (`lassoA0_inl`, `lassoA0_inr`, packaged as
    `abs_lt_one_iff_rows`). So `sᵢwᵢ > 0` is `A₁y < b₁` and `|u_k| < 1` is `A₀y < b₀`, which gives
    `sign_and_abs_iff_polyhedron` as a row-by-row rewrite with strict inequalities. This is the
    paper's computation.
- label: "Theorem 4.3"
  sketch: |
    The printed closed polyhedron `{Ay ≤ b}` is the closure of the event. At `y = (2, 1)` it
    holds but the equicorrelation set is `{0, 1}`, because `IsLassoKKT.subgrad_eq` forces
    `γ = (1, 1)` for every KKT pair (`theorem_4_3_false`). The repair
    `lassoSelects_iff_polyhedron` is `lassoSelects_iff` rewritten with `mul_lassoW_eq` and
    `abs_lt_one_iff_rows`, giving `{A₁y ≤ b₁, A₀y < b₀}`. Under `y ~ N(μ, S)`, if each row of
    `A₀` has `aᵀSa > 0` or is zero with `b₀ₖ ≠ 0`, the boundaries `{aᵀy = b₀ₖ}` are null
    (`measure_dotProduct_eq_zero`, or empty for a zero row), and
    the event and the closed polyhedron differ only inside the union of these boundaries
    (`lassoSelects_ae_eq_polyhedron`).
- label: "Corollary 4.4"
  sketch: |
    The printed union of closed polyhedra inherits Theorem 4.3's error: at `y = (2, 1)` the
    polyhedron for `s = +1` contains `y` but `Ê = {0, 1}` (`corollary_4_4_false`). The repair
    `lassoModel_iff` is a direct unfolding: a KKT pair for the model `E` has `γ_E` with
    `|γᵢ| = 1`, so take `s = γ_E`, and conversely forget the signs. Each term of the union is
    `{A₁y ≤ b₁, A₀y < b₀}` by `lassoSelects_iff_polyhedron`, which gives
    `lassoModel_iff_exists_polyhedron`; `lassoModel_iff_exists_signOf` indexes the signs by
    `E → Bool`.
- label: "Lemma 5.1"
  sketch: |
    For any `c`, `Ay = Az + (Ac)ηᵀy` with `z = y − cηᵀy`, so each row `j` is a linear inequality
    in the scalar `ηᵀy`. The slice of the polyhedron through `z` is therefore `[V⁻(z), V⁺(z)]`
    when `V⁰(z) ≥ 0` and empty otherwise (`polySlice_eq`), with `V⁻`, `V⁺`, `V⁰` taken as
    `EReal`-valued sup and inf over possibly empty index sets (`vMinus`, `vPlus`, `vZero`). Then
    `polyhedron_iff` follows from `residual_add_smul`. The independence of `ηᵀy` and `z` for
    `c = Sη/(ηᵀSη)` is `indepFun_dotProduct_residual`, from the characterisation of independence
    for jointly Gaussian vectors.
- label: "Theorem 5.2"
  sketch: |
    The Lean proof avoids the paper's conditioning on `z` through densities, since `z` lies in a
    hyperplane. Instead it uses that `ηᵀy ~ N(ηᵀμ, ηᵀSη)` has no atoms
    (`nullSingletonClass_gaussianReal`) and is independent of `z`
    (`indepFun_dotProduct_residual`), and that the event `{Ay ≤ b}` is `{ηᵀy ∈ polySlice(z)}`
    (`mem_polySlice_residual_iff`). The conditional probability integral transform
    `measure_truncCdf_le_of_indepFun` then gives `P(Ay ≤ b, pivot ≤ t) = t P(Ay ≤ b)`
    (`polyhedral_pivot_uniform`). The "Furthermore" clause is the disintegration
    `measure_inter_le_eq_setLIntegral` (`polyhedral_conditional_law`). For the lasso,
    `lasso_signs_pivot_uniform` replaces the event by the closed polyhedron up to a null set,
    or notes that both sides vanish when some inactive row has a null-mass bound.
- label: "Theorem 5.3"
  sketch: |
    The printed truncation set keeps `[V⁻ₛ, V⁺ₛ]` for every polyhedron, including those the line
    through `z` misses (`V⁰ₛ` negative). With `y ~ N(0, I₂)`, `P₁ = {y₀ ≤ 0}` and
    `P₂ = {y₀ ≥ 1, y₁ ≤ 0}`, the printed set is `(−∞, 0] ∪ [1, ∞)` and the printed pivot at
    `y₀ ≥ 1` is above `1/2`, so `P(union, pivot ≤ 1/2) = (a + q)/2` against
    `(a + qa)/2` with `a = Φ(0)`, `q = 1 − Φ(1) < a`; they differ since `q(1 − a)` is positive
    (`theorem_5_3_false`). The repair keeps only `V⁰ₛ(z) ≥ 0` (`iUnion_polySlice_eq`, from
    `polySlice_eq`) and runs the one-polyhedron proof with the measurable union of the regions
    (`union_pivot_uniform`, again through `measure_truncCdf_le_of_indepFun`), for any countable
    family, disjoint or not.
- label: "Theorem 6.1"
  sketch: |
    The printed interval inverts the pivot over Theorem 5.3's truncation set, which is wrong;
    for the lasso the mirror test shows 0.8614 conditional coverage for a nominal 0.9. The Lean
    route inverts over the corrected set: `selectiveCI` is `{β : α/2 ≤ F^T_β(ηᵀy) ≤ 1 − α/2}`,
    and `union_selectiveCI_coverage` gets coverage exactly `1 − α` from
    `measure_truncCdf_mem_Icc_of_indepFun`, the interval version of the transform used for
    Theorem 5.2. For the lasso, `lasso_model_coverage` writes `{Ê = E}` as the union over
    `σ : E → Bool` of the sign events, replaces it by the union of closed polyhedra up to a null
    set (`lassoSelects_ae_eq_polyhedron`, needing each row of `A₀` to have `aᵀSa > 0` or be zero with
    nonzero offsets), and applies the
    general form. `ordConnected_selectiveCI` shows the set is an interval from
    `truncCdf_gaussianReal_antitone`. Existence of finite unique endpoints is not proved.
- label: "Lemma A.1"
  sketch: |
    For `μ₀ ≤ μ₁`, split the truncation set at `x` into `L = T ∩ (−∞, x]` and `R = T ∩ (x, ∞)`.
    Comparing Gaussian densities with an exponential tilt gives
    `ν₁(L) ≤ r ν₀(L)` and `r ν₀(R) ≤ ν₁(R)` for the same `r` (`gaussianReal_le_tilt`,
    `tilt_le_gaussianReal`), so `ν₁(L) ν₀(R) ≤ ν₀(L) ν₁(R)`. Adding `ν₁(L) ν₀(L)` to both sides and
    dividing by the two total masses gives `F^T_{μ₁}(x) ≤ F^T_{μ₀}(x)`, with the case
    `ν(T) = 0` handled by absolute continuity of Gaussians. This proves only weak monotonicity,
    for any measurable `T`, since the printed strict decrease is false for `x` outside the
    interior of `T`.
```

## Verification

- `scripts/lake-locked.sh build` and `scripts/axcheck.sh LeeSunSunTaylor` (only `propext`,
  `Classical.choice`, `Quot.sound`; no `sorry`).
- `tests/test_exact_lee_sun_sun_taylor.py`: exact `Fraction` checks of both lasso
  counterexamples and the Proposition 4.2 identities; mpmath for the Theorem 5.3 counterexample
  (conditional probability 0.5685) and Eq. (5.8); seeded Monte Carlo for Theorem 5.2 (also within
  halves of `z`), corrected Theorem 6.1 coverage, the lasso polyhedron, and the lasso Theorem 6.1
  counterexample (0.8614 against 0.90).
- Review: a first independent review confirmed the corrections against the LaTeX and recomputed
  0.568465. A second, back-translation review graded the statements against the LaTeX with no
  drift and asked for the changes to Corollary 4.4, the `A₀` hypothesis, Theorem 5.2's
  "Furthermore" clause and the Theorem 6.1 finding made here.
- Statement grades (2026-12-25): the repair of Corollary 4.4 did not mention the polyhedra, and now
  does (`lassoModel_iff_exists_polyhedron`). The condition on the rows of `A₀` was stronger than the
  paper's setting gives (it excluded `|E| = n < p`) and was weakened. The severity of Theorem 6.1
  went from moderate to major, because the paper's main interval undercovers for the lasso itself.
  No verdict changed.
