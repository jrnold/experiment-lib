# Proof check: Bright, Delarue & Lobel, "Reducing Marketplace Interference Bias Via Shadow Prices" (arXiv:2205.02274)

Lean: `ExperimentLib/Papers/BrightDelarueLobel/` (namespace `ExperimentLib.BrightDelarueLobel`):
`ShadowPrices.lean` (the fluid-limit results), `Variance.lean` (the instance for Theorem 5),
`FiniteSample.lean` (the analytic step of Corollary 2, 2026-12-13, JRN-689), `Witness.lean` (a
one-type market with contention, and Proposition 7), `WitnessApplied.lean` (Lemma 5's witness),
`Paper.lean` (the index). Built by the
`ExperimentLib.Papers.BrightDelarueLobel.+` glob. Sorry-free; the aliases use only `propext`,
`Classical.choice` and `Quot.sound`. Shared pieces:
`ExperimentLib/ForMathlib/Analysis/Convex/Supergradient.lean` (supergradients on `[0, 1]`) and
`ExperimentLib/ForMathlib/Probability/Distributions/Poisson.lean` (Lemma 5).
Python mirror: `tests/test_exact_bright_delarue_lobel.py`.

Provenance: moved on 2026-12-13 from the budget-splitting project's `prior-work/`
(`PriorWork/Bright.lean`, `PriorWork/Witness/Bright.lean`, the supergradient part of
`PriorWork/Calculus.lean` and `poisson_mul_tsum` from `PriorWork/BrightSmooth.lean`, written
2026-12-11). Those files are in the private monorepo, not here. Statements were unchanged by the
move; `poisson_mul_tsum` was renamed `ProbabilityTheory.integral_natCast_mul_poissonMeasure`.

Read from: LaTeX source (the v4 e-print). This backfill read the LaTeX on 2026-12-21. How the
original check read the paper is unrecorded beyond the "Source" line below; the formalization it
was moved from read an extracted text, at least for Theorem 2 (see "Withdrawn" below).

Source: arXiv v4 (14 Mar 2024, the latest on 2026-12-13); LaTeX in
`~/data/experiment-lib/papers/2205.02274/src/`. Published in Management Science
(2025), DOI 10.1287/mnsc.2022.01881. Licence: arXiv non-exclusive distribution license 1.0
(`formalPapers := .ineligible`). Theorems (1 to 11), propositions (1 to 8), corollaries (1, 2),
definitions (1 to 8), assumptions (1 to 3) and appendix lemmas (1 to 5) have separate counters.

## Summary

**Theorem 5 is false.** It says the SP estimator's asymptotic variance is no larger than the RCT
estimator's under Assumptions 1 and 2. On a bipartite market with three demand and three supply
types, `ρ = 1/2`, `β ≥ 0`, and unique, nondegenerate fluid solutions, the SP limit is 0.960 and the
RCT limit is 0.898 for the version the paper's proof analyzes, or 0.918 for the estimator of
Definition 2 with random tie-breaking. So the paper's conclusion that the bias correction "does not
come at the expense of low variance" is not established and can fail.

The bias comparisons in the fluid limit (Theorems 2, 4, 8, 9, and 10, Propositions 6 and 7) are
right, and several hold more generally than printed. Theorem 11(b) and Theorem 6 need conditions
their statements omit. The rest are typos, wording, and sharpenings.

Each finding below says what it rests on. "Lean" names the declaration, "exact" means rational
arithmetic in `tests/test_exact_bright_delarue_lobel.py`, and "by hand" is a derivation in this note.

## Findings

### 1. Theorem 5 is false (major)

*Rests on:* the two limit values and their order are proved in Lean
(`VarianceInstance.deltaVar_rct_lt_deltaVar_sp`) and checked exactly; that they are the limits of the
variances is by hand, with a seeded simulation in agreement. Lean does not prove the limits, so the
label is `notFormalized` with severity major, not `falseCounterexample`. The lead agent confirmed the
counterexample by hand separately from the re-derivation reviewer.

*Instance.* Rows are demand types 1 to 3, columns are supply types A, B, and C:

| | A | B | C | `λ` | `β` | `λ + ρβ` |
|---|---|---|---|---|---|---|
| 1 | 1/2 | 0 | 0 | 1/2 | 1 | 1 |
| 2 | 1/50 | 51/50 | 0 | 1/100 | 0 | 1/100 |
| 3 | 0 | 51/50 | 1/100 | 177/20200 | 1/404 | 1/100 |
| supply `π` | 201/200 | 1/100 | 1 | | | |

With `ρ = 1/2` the optimal matching is `x₁A = 1` and `x₂A = x₂B = x₃B = x₃C = 1/200`, with supply C
slack. The dual is `a = (49/100, 1/100, 1/100)` and `b = (1/100, 101/100, 0)`. Every unused match has
positive reduced cost and the basis is nondegenerate, so both solutions are unique (Assumption 2; Lean
`isOptimal_iff` and `isOptimalDual_iff`, in a neighbourhood of the experiment state). `β ≥ 0`, so
Assumption 3 holds too, and Assumption 1 holds for random tie-breaking within a type.

*Values.*

| Limit of `τ Var` | Exact | Decimal |
|---|---|---|
| SP | 120051/125000 | 0.960408 |
| RCT, conditional mean given the counts | 14508853/16160000 | 0.897825 |
| RCT, treated units spread at random within a type | the above plus the tie-breaking term | 0.917870 |
| The proof's formula for RCT, `∑ v̄ᵢ² ζᵢ` | 1021425/1000000 | 1.021425 |

*The step that fails* (Appendix, proof of Theorem 5). The RCT estimator is
`V̄^τ ⬝ W^τ`, with `W^τ = D^treatment/(ρτ) − D^control/((1 − ρ)τ)`. The proof replaces `V̄^τ` by its
limit `v̄*` inside `lim Var(√τ ·)`. But `W^τ → β ≠ 0`, so `√τ (V̄^τ − v̄*) ⬝ β` does not vanish: it
is of the same order as the term kept. The same step is harmless for the SP estimator, whose dual
`A^τ` equals its limit with probability tending to 1. The later step `aᵢ ≤ v̄ᵢ*` is right.

*The correct limits* (by hand). Write `d = λ + ρβ`, `rᵢ = βᵢ/dᵢ`,
`qᵢ = (1/ρ − rᵢ)(rᵢ + 1/(1 − ρ))`, and `F_k(d, s)` for the value earned on type `k` at the optimum.
Then

- SP: `∑ᵢ aᵢ² dᵢ (qᵢ + rᵢ²)`;
- RCT, conditional mean: `∑ᵢ v̄ᵢ² qᵢ dᵢ + ∑ᵢ dᵢ (∑_k r_k ∂F_k/∂dᵢ)² + ∑ⱼ πⱼ (∑_k r_k ∂F_k/∂sⱼ)²`.

*Why these are the limits.* The treated, control, and supply counts are independent Poisson variables
with means `τm`. While the scaled counts stay in a fixed neighbourhood of `m`, the dual is constant and
the flow is affine in them, so both estimators are smooth functions of the scaled counts. A Taylor
expansion with bounded second derivatives and the bounded fourth moments of `√τ(N/τ − m)` gives
`τ Var → ∑ m_k (∂_k f)²`, the quantity `deltaVar` in Lean. The scaled counts leave the neighbourhood
with probability at most `e^{−cτ}`, and there both estimators are bounded by a polynomial in the
counts: average values are at most `max v`, and an optimal dual has `aᵢ Dᵢ ≤ Φ ≤ max v ∑ D`. So that
event contributes nothing in the limit.

*Why the order reverses.* An extra unit of type 1 pushes a unit of type 2 from A to B, which gains
1, and that pushes a unit of type 3 from B to C, which loses 1.01. The marginal value `a₁ = 0.49` is
close to the average value 0.5, so the SP estimator gives up little variance from the prices. The
RCT estimator weights each type's value by `rᵢ`: type 2's gain does not count, since `β₂ = 0`, while
type 3's loss does, and it offsets half of type 1's own value.

*When the order does hold* (by hand): one demand type, `β` proportional to `λ + ρβ`, and `β = 0`. In
those cases `∑_k r_k F_k` is a multiple of `Φ`, whose derivatives are the duals. A repaired theorem
could assume this; none is proved here.

The text around the theorem inherits the error: the claims that the average value being at least the
marginal value makes the RCT estimator "more sensitive to variance in demand", and that sign
consistency is not needed. The instance has `β ≥ 0`, so adding Assumption 3 does not repair it.

### 2. Theorem 11(b): the RCT bias can vanish under undersupply (minor)

*Rests on:* exact instances and hand derivation. Part (b) prints
`0 ≠ lim |Δ̂_RCT − Δ|` as `λ̄/π̄ → ∞` for every `β ≥ 0`. It fails at `β = 0`, where both sides are 0.
It also fails with `β > 0` if `π̄ → 0` with `λ̄` fixed: one type, one supply node, value 1, and
`λ = β = 1` give `Δ̂_RCT − Δ = π̄/(1 + ρ) → 0`. The proof says the limit is nonzero only "in general",
and gives the case it needs, `π̄` tending to a positive constant. The statement needs that and
`β ≠ 0` on a type that is matched. Part (a) and the SP half of (b) hold (by hand).

### 3. Theorem 6 omits integer capacities (minor)

*Rests on:* one instance computed with 30-digit arithmetic, and hand derivation. The theorem says
`E[Δ̂^τ_SP] = Ψ'_τ(ρ)` for any `τ > 0`. Take one type, one supply node, value 1, and capacity
`τk = 1/2`. Whenever a demand unit arrives the demand constraint is slack, so every optimal demand
dual is 0 and `E[Δ̂^τ_SP] = 0`, while `Ψ'_τ(ρ) > 0` for `β > 0`. With integer `τk`, the condition of
Theorem 7, the difference `aᵢ⁻ = Φ_τ(d) − Φ_τ(d − eᵢ)` is an optimal dual and the identity holds. If
`A` is instead defined as that difference, the reading in the outline, the identity holds at any
capacity, but `A` need not be a dual price.

Corollary 2 inherits the gap (minor; by hand). Take the same instance with `τ = 1`, `λ = 1`,
`β = 0.01` and ample supply. Then `Ψ_τ(η) = (1 − e^{−(1 + 0.01η)})/2`, so `Δ^τ = 0.00183` and
`|Ψ''_τ| ≤ M = 1.84 × 10⁻⁵`, while `E[Δ̂^τ_SP] = 0`. The error 0.00183 exceeds `M/2`.

### 4. Typos and wording (nit; by hand unless noted)

- The text after Theorem 8 integrates "`Δ̂_RCT = a^ρ ⬝ β`". That is `Δ̂_SP` (Proposition 5), as the
  proof in the appendix has it.
- Proposition 4 states the Two-LP biases as values. They are limits as the number `n` of types in the
  construction grows, as its `o(1/n)` terms show: at `n = 10` and `ρ = 1/2` the bias is 0.3971, not
  `Δ/2 = 0.4305` (30-digit arithmetic). "Bias" is also defined there without an expectation.
- Theorem 1 claims almost sure convergence to "the" optimal solutions; its proof assumes they are
  unique. With one type, one supply node, and `λ = π`, the dual at a realization is 0 or 1 according to
  which count is larger. The statement also writes `Φ_τ` where the densities call for `Φ`.
- The proof of Theorem 5 swaps `D^control` and `D^treatment`. The proof of Proposition 3 writes
  `S ~ Poisson(π_j)` for `Poisson(π_j τ)`. The imbalanced-markets appendix prints
  `β = λ̃ ⊙ p` where it means `λ̃ ⊙ q`. The proof of Proposition 8 uses `d + eᵢ` where Definition 8 uses
  `d − eᵢ`.
  Step 1 of the proof of Theorem 6 keeps a factor `1/τ` that the chain rule cancels, and the last line
  of Step 2 drops the matching `τ`; the two slips cancel.
- The proof of Theorem 10 assumes `β ≥ 0` "without loss of generality". The case `β ≤ 0` is not a
  mirror image of condition (19), but the theorem holds for it anyway (finding 6).

### 5. Theorem 9 holds at every `ρ ∈ (0, 1)` (remark; Lean)

The paper's proof (terms `T₁` and `T₂`) and the Lean proof use only `0 ≤ ρ < 1`, so SP+ never has more
bias than RCT for `β ≤ 0` (`bias_spPlus_le_bias_rct`). The mirrored SP+
`(2ρ − 1)Δ̂_RCT + 2(1 − ρ)Δ̂_SP` does as well for `β ≥ 0` at every `ρ`, not only `ρ > 1/2`
(`bias_spPlus'_le_bias_rct`). The paper's per-type step `aᵢ ≤ v̄ᵢ` is replaced by the aggregate
`Δ̂_RCT ≤ Δ̂_SP`.

### 6. Theorem 10's condition (19) is useful only for `β ≥ 0` (remark; Lean)

The theorem holds for any sign of `β` and any `ρ ∈ (0, 1)`. For `β ≤ 0` condition (19) forces
`Δ̂_RCT = Δ` and `(a⁰ − a¹) ⬝ β = 0`, so there is no RCT bias to reduce
(`rct_eq_delta_of_cond_of_nonpos`). The useful condition there is the mirror
`(a¹ − v̄) ⬝ β ≥ (a⁰ − a¹) ⬝ β` (`bias_sp_le_bias_rct_of_cond'`).

### 7. Weaker assumptions suffice for several results (remark; Lean)

- Proposition 6 and Theorem 8 need no differentiability, finiteness of breakpoints, or sign
  consistency: `delta_eq_integral_sp` assumes an optimal dual at each `η`.
- Theorem 4 holds for `β ≥ 0` at every `ρ ∈ (0, 1/2]`, as Section 6.4 says, and for `β ≤ 0` at every
  `ρ ∈ [1/2, 1)`.
- Lemma 5 needs no integrability: `E[D f(D)] = λ E[f(D + 1)]` holds for every `f` with Mathlib's
  integral, because the two sides are integrable together and are both 0 otherwise.
- The formalized fluid-limit statements do not need Assumption 2: each holds for any optimal primal
  and any optimal dual. **The limit results do need it.** At a degenerate point the duals in Theorem 1
  and Proposition 5 need not converge (finding 4, third item), and Proposition 2's average values
  need a unique primal. An earlier version of this note said Assumption 2 is never needed; that was
  wrong.

### 8. Proposition 2 is proved for a conditional mean (remark; by hand and exact)

Assumption 1 fixes only the conditional mean of the split between arms. A platform that gives all of
an undersupplied type's matches to the control arm with probability `D^control/D`, and otherwise to
the treatment arm, satisfies it, and the estimator of Definition 2 then does not converge. The appendix
says that it analyzes `E[Δ̂^τ_RCT | D, S]` instead, and that version converges.

### 9. Proposition 8 is empty as an existence statement (remark; by hand)

"There exist an invertible `M` and a vector `ṽ'` with `aᵢ = (M⁻¹ṽ')ᵢ`" holds with `M` the identity.
The content is the construction in the proof, which was not checked in full.

### Withdrawn

The source formalization's notes said Theorem 2 reads `Δ̂_RCT ≥ |Δ|`, false for `β ≤ 0`. That came from
an extracted text; v4 prints `|Δ̂_RCT| ≥ |Δ|`, which is what `abs_delta_le_abs_rct` proves.

## Paper outline

Transcribed from the v4 LaTeX on 2026-12-21, after the Lean was written. Statements are copied by
line range with the environment and label commands removed; the paper's macros are left in place
(`\revision{x}` prints as `x`). The entries "Eq. (2)", "Eq. (5)", and "Notation a^eta" are
unnumbered-environment definitions that numbered results inherit.

```yaml
estimand: "the global treatment effect on value, Delta^tau (Definition 1) and its fluid limit Delta = Phi(lambda + beta, pi) - Phi(lambda, pi) (Corollary 1)"
settings:
  finite_tau:
    random: "demand and supply counts D^tau, S^tau, the split of demand into treatment and control, and the choice among optimal matchings"
    fixed: "graph, values, capacities, rates lambda, beta, pi, the fraction rho, and the density tau"
    law: "independent Poisson counts with means lambda tau and pi tau; each demand unit is treated with probability rho"
    results: ["Definition 1", "Assumption 1", "Definition 2", "Theorem 1", "Definition 4", "Proposition 3", "Theorem 3", "Proposition 4", "Definition 5", "Theorem 5", "Definition 6", "Theorem 6", "Corollary 2"]
  fluid:
    random: "nothing (the large-tau limit is a deterministic linear program)"
    fixed: "rates lambda, beta, pi, values, capacities, and rho"
    law: "none; quantities are optimal values and solutions of Phi at the rates"
    results: ["Corollary 1", "Definition 3", "Proposition 1", "Assumption 2", "Proposition 2", "Assumption 3", "Theorem 2", "Notation a^eta", "Proposition 5", "Proposition 6", "Theorem 4", "Proposition 7", "Definition 7", "Theorem 9", "Theorem 10", "Theorem 11"]
  random_fraction:
    random: "the treatment fraction rho (and the arrivals in the finite-sample version)"
    fixed: "rates, values, and capacities"
    law: "rho uniform on [0,1]"
    results: ["Theorem 8"]
  realized_matching:
    random: "nothing"
    fixed: "a demand vector d, a supply vector s, and the graph"
    law: "none"
    results: ["Eq. (2)", "Eq. (5)", "Theorem 7", "Definition 8", "Proposition 8", "Lemma 1"]
  poisson_lemmas:
    random: "a Poisson variable or sequence"
    fixed: "the rate and the function applied"
    law: "Poisson"
    results: ["Lemma 2", "Lemma 3", "Lemma 4", "Lemma 5"]
results:
  # 3-model.tex:44-53
  - label: "Eq. (2)"
    kind: "definition"
    source: "own"
    statement: |2-
          \begin{subequations}
              \label{eq:general-matching-formulation}
              \begin{align}
                  \Phi_\tau(\bm{d},\bm{s})=&\;\max\sum_{(u,w)\in\mathcal{A}}v_{u,w}x_{u,w},\\
      &\;\text{s.t. }\sum_{w:(w,u)\in\mathcal{A}}x_{w,u} \le d_i  & \forall u=u_i^d\in\mathcal{U}_d,\label{eq:generalized-matching-demand}\\
      &\;\phantom{\text{s.t. }}\sum_{w:(u,w)\in\mathcal{A}}x_{u,w} \le s_j  & \forall u=u_j^s\in\mathcal{U}_s,\label{eq:generalized-matching-supply}\\
      &\;\phantom{\text{s.t. }}\sum_{w:(u,w)\in\mathcal{A}}x_{u,w} - \sum_{w:(w,u)\in\mathcal{A}}x_{w,u} = 0  & \forall u\in\mathcal{U}_*,\label{eq:generalized-matching-flowbalance}\\
      &\;\phantom{\text{s.t. }}0\le x_{u,w} \le \tau k_{u,w} &\forall (u,w)\in\mathcal{A}.\label{eq:generalized-matching-capacity}
              \end{align}
          \end{subequations}
    inherits: []
    depends_on: []
    readings: []
  # 3-model.tex:103-115
  - label: "Eq. (5)"
    kind: "definition"
    source: "own"
    statement: |2-
      \begin{subequations}
      \label{eq:general-matching-dual}
      \begin{align}
          \Phi_\tau(\bm{d},\bm{s})=&\;\min\sum_{i=1}^{n_d}a_id_i+\sum_{j=1}^{n_s}b_js_j+\sum_{(u,w)\in\mathcal{A}}\xi_{u,w}k_{u,w}\tau,\\
          &\;\text{s.t. }b_j + a_i + \xi_{u_j^s,u_i^d} \ge v_{u_j^s,u_i^d} & \forall (u_j^s,u_i^d)\in\mathcal{A}_{s\to d},\\
          &\;\phantom{\text{s.t. }}b_j-m_w + \xi_{u_j^s,w}\ge v_{u_j^s,w} & \forall (u_j^s,w)\in\mathcal{A}_{s\to *},\\
          &\;\phantom{\text{s.t. }}m_w+a_i + \xi_{w,u_i^d}\ge v_{w,u_i^d} & \forall (w, u_i^d)\in\mathcal{A}_{*\to d},\\
          &\;\phantom{\text{s.t. }}m_u - m_w + \xi_{u,w} \ge v_{u,w} & \forall (u,w)\in\mathcal{A}_{*},\\
          &\;\phantom{\text{s.t. }}a_i\ge 0 & \forall i\in[n_d],\\
          &\;\phantom{\text{s.t. }}b_j\ge 0 & \forall j\in[n_s],\\
          &\;\phantom{\text{s.t. }}\xi_{u,w}\ge 0 & \forall (u,w)\in\mathcal{A}.
      \end{align}
      \end{subequations}
    inherits: []
    depends_on: ["Eq. (2)"]
    readings: []
  # 3-model.tex:64-69
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    statement: |2-
      For a given scaling parameter $\tau$, the global treatment effect $\Delta^{\tau}$ is the difference between the expected platform value under global treatment and under global control, namely
      \begin{equation*}
      \Delta^{\tau} = \frac{1}{\tau}\mathbb{E}\left[\Phi_\tau(\bm{D}^{\tau, \bm{\lambda} + \bm{\beta}},\bm{S}^{\tau})-\Phi_\tau(\bm{D}^{\tau, \bm{\lambda}},\bm{S}^{\tau})\right].
      \end{equation*}
    inherits: []
    depends_on: ["Eq. (2)"]
    readings: []
  # 3-model.tex:122-127
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |2-
      The matching LP is blind to the treatment or control status of the demand units. Formally, the primal matching data verify:
      \[
      \mathbb{E}\left[Y_{i,j,p}^{\tau,\controlemph}|\bm{D}^{\tau,\controlemph}, \bm{D}^{\tau,\treatmentemph}, \bm S^\tau\right]=\frac{D_i^{\tau,\controlemph}}{D_i^{\tau,\experimentemph}}Y_{i,j,p}^{\tau,\experimentemph} \qquad \forall i\in[n_d], j\in[n_s], p\in[n_{i,j}].
      \]
    inherits: []
    depends_on: ["Eq. (2)"]
    readings: []
  # 4-rct-failure.tex:9-15
  - label: "Definition 2"
    kind: "definition"
    source: "own"
    statement: |2-
      \label{def:rct-estimator}
      The RCT estimator for the global treatment effect is given by:
      \begin{equation*}
          \hat{\Delta}^{\tau}_{\text{\emph{RCT}}}=\frac{1}{\tau}\left(\frac{1}{\rho}\sum_{(u,w)\in\mathcal{A}}v_{u,w}X_{u,w}^{\tau,\treatmentemph}-\frac{1}{1-\rho}\sum_{(u,w)\in \mathcal{A}}v_{u,w}X_{u,w}^{\tau,\controlemph}\right).
      \end{equation*}
    inherits: []
    depends_on: ["Eq. (2)"]
    readings: []
  # 4-rct-failure.tex:41-51
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |2-
      \label{thm:fluid-limit}For a given demand rate $\bm \lambda$, the fluid limit
      of the average total value is given by
      \begin{equation}
      \lim_{\tau\rightarrow\infty}\mathbb{E}\left[\frac{1}{\tau}\Phi_\tau\left(\mathbf{D}^{\tau, \bm \lambda},\mathbf{S}^{\tau}\right)\right]=\Phi\left(\boldsymbol{\lambda},\boldsymbol{\pi}\right)\label{eq:thm5}.
      \end{equation}
      Further, let $X^{\tau}_{u,w}$ and $(A^{\tau}_i, B^{\tau}_j, M^{\tau}_w,\Xi^\tau_{u,w})$ \revision{correspond}
      to the optimal primal and dual solutions of the matching LP $\Phi_\tau\left(\frac{1}{\tau}\mathbf{D}^{\tau,\bm \lambda},\frac{1}{\tau}\mathbf{S}^{\tau}\right)$. Then {$X^{\tau}_{u,w}$} converges almost surely to
      the optimal primal solution of $\Phi\left(\bm{\lambda},\bm{\pi}\right)$; and {$(A^{\tau}_i, B^{\tau}_j, M^{\tau}_w, \Xi^\tau_{u,w})$} converge almost surely to
      the optimal dual solution of $\Phi\left(\bm{\lambda},\bm{\pi}\right)$.
    inherits: []
    depends_on: ["Eq. (2)", "Eq. (5)"]
    readings:
      - choice: "what the hats in X^tau, A^tau, B^tau refer to and how they are scaled"
        reading: "they are the optimal solutions of the LP at the densities (1/tau) D and (1/tau) S, converging to the solution of Phi(lambda, pi); tau runs over the integers"
        evidence: "the statement names that LP; Section 4.2 says only integer densities are considered"
  # 4-rct-failure.tex:55-61
  - label: "Corollary 1"
    kind: "result"
    source: "own"
    statement: |2-
      \label{cor:gte-fluid-limit}
      The fluid limit of the global treatment effect satisfies:
      \begin{equation}
      \Delta {= \lim_{\tau\to \infty}\Delta^\tau}=\Phi\left(\boldsymbol{\lambda}+\boldsymbol{\beta},\boldsymbol{\pi}\right)-\Phi\left(\boldsymbol{\lambda},\boldsymbol{\pi}\right).
      \end{equation}
    inherits: []
    depends_on: ["Definition 1", "Theorem 1"]
    readings: []
  # 4-rct-failure.tex:65-67
  - label: "Definition 3"
    kind: "definition"
    source: "own"
    statement: |2-
          Given a matching experiment with supply arrival rate $\bm{\pi}$, demand arrival rate of $\bm{\lambda}$ under global control, and demand arrival rate $\bm{\lambda}+\bm{\beta}$ under global treatment, for $\eta\in[0,1]$, the partial-treatment value function is given by $\Psi(\eta)=\Phi(\bm{\lambda}+\eta\bm{\beta},\bm \pi)$.
    inherits: []
    depends_on: ["Eq. (2)"]
    readings: []
  # 4-rct-failure.tex:72-74
  - label: "Proposition 1"
    kind: "result"
    source: "own"
    statement: |2-
      Over the interval $[0,1]$, the partial-treatment value function $\Psi(\cdot)$ is a concave piece-wise linear function with finitely many pieces.
    inherits: []
    depends_on: ["Definition 3"]
    readings: []
  # 4-rct-failure.tex:78-81
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |2-
      \label{ass:unique}
      The optimal primal and dual solutions of $\Phi(\bm \lambda + \rho\bm \beta,\bm \pi)$ as defined in Eqs.~\eqref{eq:general-matching-formulation} and \eqref{eq:general-matching-dual} are both unique.
    inherits: []
    depends_on: ["Eq. (2)", "Eq. (5)"]
    readings: []
  # 4-rct-failure.tex:87-101
  - label: "Proposition 2"
    kind: "result"
    source: "own"
    statement: |2-
      \label{prop:infinite-horizon-limit-rct}
      In the fluid limit, the RCT estimator satisfies:
      \begin{equation}
          \label{eq:infinite-horizon-limit-rct}
          {\hat{\Delta}_{\text{\emph{RCT}}}
      =\lim_{\tau\to\infty}\hat{\Delta}^\tau_{\text{\emph{RCT}}}}
          =\bar{\bm{v}}^*\cdot \bm\beta,
      \end{equation}
      where
      \begin{equation}
      \bar{v}_i^*={\sum_{j=1}^{n_s}\sum_{p=1}^{n_{i,j}}\frac{y^*_{i,j,p}}{\lambda^{\experimentemph}_i}\nu_{i,j,p},}
      \end{equation}
      and $y^*_{i,j,p}$ is the number of demand units of type $i$ matched to supply units of type $j$ along path $p$ in the optimal solution of $\Phi(\bm\lambda^{\experimentemph}, \bm\pi)$.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Definition 2", "Theorem 1"]
    readings:
      - choice: "the value of v-bar_i when lambda^experiment_i = 0, which the display divides by"
        reading: "lambda_i + rho beta_i > 0 for every demand type i"
        evidence: "the formula for v-bar_i* is undefined otherwise"
  # 4-rct-failure.tex:107-110
  - label: "Assumption 3"
    kind: "assumption"
    source: "own"
    statement: |2-
      \label{ass:sign-consistent}
      The treatment effect is sign-consistent across types, i.e., either $\beta_i\ge 0$ for all $i$ or $\beta_i\le 0$ for all $i$.
    inherits: []
    depends_on: []
    readings: []
  # 4-rct-failure.tex:116-119
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |2-
      \label{thm:rct-overestimate}
      The RCT estimator always overestimates the global treatment effect (in amplitude), i.e., $\abs{\hat{\Delta}_{\text{\emph{RCT}}}}\ge \abs{\Delta}$.  In particular, if $\bm\beta\ge0$, the RCT estimator simultaneously overestimates the value of global treatment and underestimates the value of global control (and vice versa if $\bm\beta\le0$).
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Proposition 1", "Proposition 2"]
    readings:
      - choice: "what \"overestimates the value of global treatment and underestimates the value of global control\" says as a formula, for beta >= 0"
        reading: "v-bar* . (lambda + beta) >= Psi(1) and v-bar* . lambda <= Psi(0), with both inequalities reversed for beta <= 0"
        evidence: "the running example below the theorem displays these two inequalities"
  # 5-twolp.tex:9-15
  - label: "Definition 4"
    kind: "definition"
    source: "own"
    statement: |2-
      For a given scaling parameter $\tau$, we define the Two-LP estimator for the global treatment effect as
      \begin{multline*}
          \hat{\Delta}^\tau_{\text{2LP}} =\Phi\left(\hat{\bm{\lambda}}(\bm{D}^{\tau,\controlemph},\bm{D}^{\tau,\treatmentemph} )+\hat{\bm{\beta}}(\bm{D}^{\tau,\controlemph},\bm{D}^{\tau,\treatmentemph} ),\hat{\bm{\pi}}(\bm{S}^{\tau,\bm{\pi}})\right)-\\\Phi\left(\hat{\bm{\lambda}}(\bm{D}^{\tau,\controlemph},\bm{D}^{\tau,\treatmentemph} ),\hat{\bm{\pi}}(\bm{S}^{\tau,\bm{\pi}})\right),
      \end{multline*}
      where $\hat{\bm{\lambda}}(\cdot)$, $\hat{\bm{\beta}}(\cdot)$ and $\hat{\bm{\pi}}(\cdot)$ designate maximum-likelihood estimators for the arrival rates $\bm{\lambda}$, $\bm{\beta}$ and $\bm{\pi}$ obtained from the observed demand and supply counts.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Eq. (2)"]
    readings: []
  # 5-twolp.tex:26-32
  - label: "Proposition 3"
    kind: "result"
    source: "own"
    statement: |2-
      \label{prop:twolp-simplified}
      The Two-LP estimator can equivalently be written as
      \[
          \hat{\Delta}^\tau_{\text{2LP}} =\frac{1}{\tau}\left(\Phi_\tau\left(\frac{1}{\rho}\bm{D}^{\tau,\treatmentemph}, \bm{S}^{\tau,\bm{\pi}}\right)-\Phi_\tau\left(\frac{1}{1-\rho}\bm{D}^{\tau,\controlemph},\bm{S}^{\tau,\bm{\pi}}\right)\right).
      \]
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Definition 4"]
    readings: []
  # 5-twolp.tex:38-41
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |2-
          \label{thm:twolp-unbiased}
          In the fluid limit, the Two-LP estimator verifies: $\lim\limits_{\tau\to\infty}\hat{\Delta}^\tau_{\text{2LP}} = \Delta.$
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Definition 4", "Theorem 1", "Corollary 1"]
    readings: []
  # 5-twolp.tex:59-68
  - label: "Proposition 4"
    kind: "result"
    source: "own"
    statement: |2-
          \label{prop:twolp-worst-case}
          \revision{There exists a matching marketplace experiment where the bias of the Two-LP estimator, defined as $\text{\emph{Bias}}^\tau_{\text{\emph{2LP}}}=\abs{\hat{\Delta}^\tau_{\text{\emph{2LP}}} - \Delta^\tau}$, verifies:}
          \begin{align*}
              \revision{\rho \to 0} ~& \revision{\Rightarrow \text{\emph{Bias}}_{\text{\emph{2LP}}} \to 2\Delta^\tau},\\
              \revision{\rho = \frac{1}{2}} ~& \revision{\Rightarrow \text{\emph{Bias}}_{\text{\emph{2LP}}} = \frac{1}{2}\Delta^\tau},\\
              \revision{\rho \to 1} ~& \revision{\Rightarrow \text{\emph{Bias}}_{\text{\emph{2LP}}} \to \Delta^\tau}.
          \end{align*}
          \revision{In other words, the bias of the two-LP estimator is 50\% if the experiment is symmetric. If the experiment is maximally asymmetric, the bias can reach 100\% on one side and 200\% on the other.}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Definition 4", "Definition 1"]
    readings: []
  # 6-shadowprice.tex:12-18
  - label: "Definition 5"
    kind: "definition"
    source: "own"
    statement: |2-
      \label{def:mdv-definition}
      For a given scaling parameter $\tau$, the shadow price (SP) estimator for the global treatment effect is defined as:
      \[
          \hat{\Delta}^{\tau}_{\text{\emph{SP}}}=\frac{1}{\tau}\bm{A}^{\tau,\experimentemph}\cdot\left(\frac{1}{\rho}\bm{D}^{\tau,\treatmentemph}-\frac{1}{1-\rho}\bm{D}^{\tau,\controlemph}\right).
      \]
    inherits: []
    depends_on: ["Eq. (5)"]
    readings: []
  # 6-shadowprice.tex:26-26
  - label: "Notation a^eta"
    kind: "definition"
    source: "own"
    statement: |2-
      Let $\bm{a}^{\eta}$ denote the optimal {demand} dual variables associated with the partial-treatment matching problem {in the fluid limit} $\Phi(\bm{\lambda}+\eta\bm{\beta}, \bm{\pi})$. We \revision{first} derive \revision{the} fluid limit of the SP estimator.
    inherits: []
    depends_on: ["Eq. (5)", "Definition 3"]
    readings: []
  # 6-shadowprice.tex:28-35
  - label: "Proposition 5"
    kind: "result"
    source: "own"
    statement: |2-
          \label{prop:mdv-estimator-limit}
          {In the fluid limit,} the SP estimator satisfies:
          \begin{equation}
          \label{eq:mdv-estimator-limit}
          \hat{\Delta}_{\text{SP}}{=\lim_{\tau\to\infty}\hat{\Delta}^\tau_{\text{\emph{SP}}}}=\bm{a}^{\rho}\cdot\bm{\beta}.
          \end{equation}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Definition 5", "Theorem 1", "Notation a^eta"]
    readings: []
  # 6-shadowprice.tex:51-58
  - label: "Proposition 6"
    kind: "result"
    source: "own"
    statement: |2-
      \label{prop:fundamental-theorem-calculus}
      Let $\Psi'(\eta)=\bm{a}^\eta\cdot\bm{\beta}$ designate the derivative of the partial-treatment value function $\Psi(\eta)$, defined on all but finitely many points of $[0,1]$. Then we can write the global treatment effect $\Delta$ as
      \begin{equation}
          \label{eq:fundamental-theorem-calculus}
          \Delta=\Psi(1)-\Psi(0)=\int_0^1\bm{a}^\eta\cdot\bm{\beta}d\eta.
      \end{equation}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Definition 3", "Proposition 1", "Notation a^eta"]
    readings:
      - choice: "which dual a^eta is at an eta other than rho, where Assumption 2 gives no uniqueness"
        reading: "any optimal demand dual of Phi(lambda + eta beta, pi); the identity Psi'(eta) = a^eta . beta is claimed off a finite set"
        evidence: "the statement says the derivative is defined on all but finitely many points of [0,1]"
  # 6-shadowprice.tex:62-65
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |2-
      \label{thm:main}
       Let $\text{\emph{Bias}}_{\text{\emph{RCT}}}=|\hat{\Delta}_{\text{\emph{RCT}}}-\Delta|$ and $\text{\emph{Bias}}_{\text{\emph{SP}}}=|\hat{\Delta}_{\text{\emph{SP}}}-\Delta|$. If the experiment is symmetric, then $\text{\emph{Bias}}_{\text{\emph{SP}}} \leq \text{\emph{Bias}}_{\text{\emph{RCT}}}$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Proposition 2", "Proposition 5", "Proposition 6", "Theorem 2"]
    readings:
      - choice: "what a symmetric experiment is"
        reading: "rho = 0.5"
        evidence: "the paragraph after the theorem says \"Symmetric experiments ($\\rho=0.5$)\""
  # 6-shadowprice.tex:79-86
  - label: "Theorem 5"
    kind: "result"
    source: "own"
    statement: |2-
          \label{thm:mdv-variance}
          \revision{Under Assumptions~\ref{ass:blind} and \ref{ass:unique}}, the asymptotic variance of the SP estimator is no larger than the variance of the RCT estimator, i.e.,
          \begin{equation}
          \label{eq:mdv-estimator-variance}
           \lim_{\tau\to\infty}\Var{\sqrt{\tau}\hat{\Delta}_{\mathrm{SP}}^\tau} \le  \lim_{\tau\to\infty}\Var{\sqrt{\tau}\hat{\Delta}_{\mathrm{RCT}}^\tau}.
          \end{equation}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Definition 2", "Definition 5"]
    readings: []
  # 6-shadowprice.tex:99-101
  - label: "Definition 6"
    kind: "definition"
    source: "own"
    statement: |2-
          Given a matching experiment with supply arrival rate $\bm{\pi}$, demand arrival rate of $\bm{\lambda}$ under global control, and demand arrival rate $\bm{\lambda}+\bm{\beta}$ under global treatment, for $\eta\in[0,1]$, the finite-sample partial-treatment value function is given by $$\Psi_\tau(\eta)=\mathbb{E}\left[\revision{\frac{1}{\tau}}\Phi_\tau(\bm{D}^{\tau,\bm{\lambda}+\eta\bm{\beta}}, \bm{S}^{\tau,\bm{\pi}})\right].$$
    inherits: []
    depends_on: ["Eq. (2)"]
    readings: []
  # 6-shadowprice.tex:106-112
  - label: "Theorem 6"
    kind: "result"
    source: "own"
    statement: |2-
          \label{thm:shadow-price-derivative}
          For any $\tau>0$, we have that
          \begin{equation}
              \mathbb{E}\left[\hat{\Delta}^\tau_{\text{SP}}\right]=\frac{\partial}{\partial\eta}\mathbb{E}\left[\revision{\frac{1}{\tau}}\Phi_\tau(\bm{D}^{\tau,\bm{\lambda}+\eta\bm{\beta}}, \bm{S}^{\tau,\bm{\pi}})\right]\Bigg\rvert_{\eta=\rho}=\Psi'_{\tau}(\rho)
          \end{equation}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Definition 5", "Definition 6", "Theorem 7", "Lemma 4", "Lemma 5"]
    readings:
      - choice: "which optimal demand dual A is when the shadow prices are not unique at a realization"
        reading: "the downward marginal value a_i^- = Phi_tau(d, s) - Phi_tau(d - e_i, s)"
        evidence: "the text after Theorem 7 selects a_i = a_i^- and says this is needed for Theorem 6; the proof uses it"
  # 6-shadowprice.tex:119-125
  - label: "Corollary 2"
    kind: "result"
    source: "own"
    statement: |2-
      Assume that the partial-treatment value function is twice differentiable with its second derivative bounded by $M$ on $[0,1]$, i.e., $\abs{\Psi''_{\tau}(\eta)}\le M,~\forall\eta\in[0,1].$
      Then the expected bias of the shadow price estimator is bounded above by:
      \[
      \abs{\mathbb{E}\left[\hat{\Delta}^\tau_{\text{SP}}\right]-\Delta^\tau}\le \frac{M}{2}.
      \]
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Definition 1", "Definition 6", "Theorem 6"]
    readings:
      - choice: "the meaning of twice differentiable on the closed interval [0,1]"
        reading: "Psi_tau has a first and second derivative on [0,1], one-sided at the endpoints, with |Psi_tau''| <= M"
        evidence: "Psi_tau is defined for eta in [0,1] only (Definition 6)"
      - choice: "what Delta^tau is in terms of Psi_tau"
        reading: "Delta^tau = Psi_tau(1) - Psi_tau(0)"
        evidence: "stated in the paragraph after Definition 6"
  # 6-shadowprice.tex:129-137
  - label: "Theorem 7"
    kind: "result"
    source: "own"
    statement: |2-
      Consider the {generalized} marketplace matching problem for some $\tau$ with demand $\bm{d}\in\mathbb{Z}_+^{n_d}$ and supply $\bm{s}\in\mathbb{Z}_+^{n_s}$. {Further assume that all capacities are integer: $k_{u,w}\tau\in\mathbb{Z}$ for each edge $(u,w)$.} Consider a demand perturbation $\bm{\varepsilon}\in\mathbb{R}_+^{n_d}$ such that $\sum_{i=1}^{n_d}\varepsilon_i\le 1$, and let $\bm{e}_i\in\mathbb{R}^{n_d}$ designate the $i$-th unit vector. Then the following two linearity results hold for any $\tau$:
      \begin{equation}
          \Phi_\tau\left(\bm{d}+\bm{\varepsilon},\bm{s}\right)=\Phi_\tau\left(\bm{d},\bm{s}\right)+\sum_{i=1}^{n_d}\varepsilon_i\left[\Phi_\tau\left(\bm{d}+\bm{e}_i,\bm{s}\right) - \Phi_\tau\left(\bm{d},\bm{s}\right)\right].\label{eq:linear-positive}
      \end{equation}
      \begin{equation}
          \Phi_\tau\left(\bm{d}-\bm{\varepsilon},\bm{s}\right)=\Phi_\tau\left(\bm{d},\bm{s}\right)-\sum_{i=1}^{n_d}\varepsilon_i\left[\Phi_\tau\left(\bm{d},\bm{s}\right) - \Phi_\tau\left(\bm{d}-\bm{e}_i,\bm{s}\right)\right].\label{eq:linear-negative}
      \end{equation}
    inherits: []
    depends_on: ["Eq. (2)"]
    readings: []
  # 6-shadowprice.tex:153-156
  - label: "Proposition 7"
    kind: "result"
    source: "own"
    statement: |2-
          \label{prop:nonsymmetric-breaking}
          If the experiment is not symmetric ($\rho\neq0.5$), it is possible to construct an example where $\text{\emph{Bias}}_{\text{\emph{SP}}} > \text{\emph{Bias}}_{\text{\emph{RCT}}}$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Proposition 2", "Proposition 5", "Corollary 1"]
    readings:
      - choice: "whether the example exists for every rho other than 0.5 or for some such rho"
        reading: "for every rho in (0,1) with rho != 0.5 there is an instance with Bias_SP > Bias_RCT"
        evidence: "the sentence is conditional on rho != 0.5, and the text after the proof sketch says \"For a fixed treatment fraction $\\rho\\neq0.5$, we can construct examples\"; the printed construction only takes rho = 0.75"
  # 6-shadowprice.tex:172-175
  - label: "Theorem 8"
    kind: "result"
    source: "own"
    statement: |2-
          \label{thm:zero-bias-random}
          Consider an experiment where the treatment fraction \revision{$\rho$} is selected uniformly at random in $[0,1]$. Then the SP estimator is unbiased in expectation.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Proposition 5", "Proposition 6"]
    readings:
      - choice: "what is averaged over in \"unbiased in expectation\""
        reading: "the integral over rho in [0,1] of the fluid-limit a^rho . beta equals Delta"
        evidence: "the paragraph after the theorem describes this integral; it also asserts the finite-sample version through Theorem 6"
      - choice: "whether sign consistency (Assumption 3) is inherited"
        reading: "it is not"
        evidence: "the text says that, unlike Theorem 4, the result does not rely on sign-consistency"
  # 6-shadowprice.tex:185-190
  - label: "Definition 7"
    kind: "definition"
    source: "own"
    statement: |2-
          The shadow-price-plus (SP+) estimator is defined as
          \[
          \hat{\Delta}_{\text{\emph{SP+}}}=(1-2\rho)\,\hat{\Delta}_{\text{\emph{RCT}}}+2\rho\,\hat{\Delta}_{\text{\emph{SP}}}.
          \]
    inherits: []
    depends_on: ["Definition 2", "Definition 5"]
    readings: []
  # 6-shadowprice.tex:196-202
  - label: "Theorem 9"
    kind: "result"
    source: "own"
    statement: |2-
          \label{thm:shadow-price-plus}
          When $\rho < 0.5$ and $\bm{\beta}\le \bm{0}$, the SP+ estimator reduces bias from the RCT estimator:
          \[
          \abs{\hat{\Delta}_{\text{\emph{SP+}}}-\Delta}\le \abs{\hat{\Delta}_{\text{\emph{RCT}}}-\Delta}.
          \]
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Definition 7", "Theorem 2", "Proposition 6"]
    readings: []
  # 6-shadowprice.tex:213-225
  - label: "Theorem 10"
    kind: "result"
    source: "own"
    statement: |2-
          \label{thm:conditions-bias-reduction}
          For any treatment fraction $\rho$, we can guarantee that $\text{\emph{Bias}}_{\text{\emph{SP}}} \leq \text{\emph{Bias}}_{\text{\emph{RCT}}}$ as long as the following condition holds:
          \begin{equation}
              \label{eq:bias-reduction}
              (\bar{\bm{v}}^* - \bm{a}^0)\cdot \bm\beta \ge (\bm{a}^0 - \bm{a}^1)\cdot \bm\beta.
          \end{equation}
          Furthermore, $\text{\emph{Bias}}_{\text{\emph{SP}}} = 0$ as long as:
          \begin{equation}
              \label{eq:bias-elimination}
              (\bm{a}^0 - \bm{a}^1)\cdot \bm\beta = 0.
          \end{equation}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Proposition 2", "Proposition 5", "Proposition 6", "Theorem 2", "Notation a^eta"]
    readings:
      - choice: "the range of \"any treatment fraction rho\" and which duals a^0 and a^1 are"
        reading: "rho in (0,1); a^0 and a^1 are optimal demand duals of Phi(lambda, pi) and Phi(lambda + beta, pi)"
        evidence: "v-bar* needs an experiment with both arms; a^eta is defined in Section 6.2"
  # 7-secondary.tex:42-47
  - label: "Definition 8"
    kind: "definition"
    source: "own"
    statement: |2-
      Let $\Phi_\tau^{\bm{\tilde{v}}}(\bm d,\bm s)$ designate the value function for a secondary metric with edge weights $\tilde{v}_{i,j}$ for some demand vector $\bm d$ and supply vector $\bm s$. Then the secondary shadow price of demand type $i$ is given by
      \[
      a_i^{\bm{\tilde{v}}}=\Phi_\tau^{\bm{\tilde{v}}}\left(\mathbf{d},\mathbf{s}\right) - \Phi_\tau^{\bm{\tilde v}}\left(\mathbf{d}-\mathbf{e}_{i},\mathbf{s}\right).
      \]
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Eq. (2)"]
    readings: []
  # 7-secondary.tex:53-59
  - label: "Proposition 8"
    kind: "result"
    source: "own"
    statement: |2-
      \label{prop:secondary-cs}
      Assume that the optimal solution $\bm{x^*}$ to $\Phi_\tau(\bm{d},\bm{s})$ is unique and nondegenerate. Then there exists an invertible matrix $\bm{M}$ and a vector $\tilde{\bm{v}}'$ such that
      \[
      a_i^{\bm{\tilde{v}}} = \left(\bm{M}^{-1}\tilde{\bm{v}}'\right)_i.
      \]
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Definition 8"]
    readings: []
  # 98-appendix.tex:10-24
  - label: "Theorem 11"
    kind: "result"
    source: "own"
    statement: |2-
          \label{thm:undersupply-oversupply}
          {Consider the bipartite matching setting where $\Phi(\cdot)=\Phi^b(\cdot)$, and a}ssume $\bm{\beta}\ge 0$.
          \begin{enumerate}[(a)]
              \item In the oversupply limit, both the RCT and SP estimators are unbiased:
              \begin{equation}
                  \lim_{\bar{\lambda}/\bar{\pi}\to 0}\abs{\hat{\Delta}_{\text{\emph{SP}}}-\Delta}=0=\lim_{\bar{\lambda}/\bar{\pi}\to 0}\abs{\hat{\Delta}_{\text{\emph{RCT}}}-\Delta}.
              \end{equation}
              \item In the undersupply limit, only the SP estimator is unbiased:
              \begin{equation}
                  \lim_{\bar{\lambda}/\bar{\pi}\to \infty}\abs{\hat{\Delta}_{\text{\emph{SP}}}-\Delta}=0\neq\lim_{\bar{\lambda}/\bar{\pi}\to
                  \infty}\abs{\hat{\Delta}_{\text{\emph{RCT}}}-\Delta}.
              \end{equation}
          \end{enumerate}
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Proposition 2", "Proposition 5", "Proposition 6"]
    readings:
      - choice: "whether the inequality 0 != lim |Delta_RCT - Delta| in (b) holds for every instance with beta >= 0"
        reading: "it is a generic statement: the limit need not be zero"
        evidence: "beta = 0 satisfies the hypothesis and gives zero bias; the proof says the expression \"does not tend to 0 in general\""
  # 98-appendix.tex:34-42
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    statement: |2-
      \label{lem:scaled-problem}For any demand vector $\bm{d}\in \mathbb{Z}_+^{n_d}$, supply vector $\bm{s}\in \mathbb{Z}_+^{n_s}$, and density $\tau$, we can rewrite the total value as
      \begin{equation}
      \label{eq:lemma-scaled-problem}
      \frac{1}{\tau}\Phi_\tau\left(\boldsymbol{d},\boldsymbol{s}\right)=\Phi\left(\frac{1}{\tau}\boldsymbol{d},\frac{1}{\tau}\boldsymbol{s}\right).
      \end{equation}
      Moreover, if $x^*_{u,w}$ and $z^*_{u,w}$ are the respective optimal primal solutions of
      the right-hand and left-hand sides, then $z^*_{u,w}=\tau x^*_{u,w}$.
    inherits: []
    depends_on: ["Eq. (2)"]
    readings: []
  # 98-appendix.tex:73-76
  - label: "Lemma 2"
    kind: "result"
    source: "own"
    statement: |2-
      \label{lem:max-scaled-pois}For $n\in\mathbb{N}$, let $X_{n}\sim P\left(\lambda n\right)$,
      and $Y_{n}=\frac{1}{n}X_{n}$ then $Z=\max_{n=1}^{\infty}Y_{n}$ has a finite mean.
    inherits: []
    depends_on: []
    readings: []
  # 98-appendix.tex:560-566
  - label: "Lemma 3"
    kind: "result"
    source: "own"
    statement: |2-
          \label{lem:derivative-poisson-rate}
          Suppose $D\sim \text{Poisson}(\lambda)$, with $0 < \lambda < \infty$, and $\bm{x}\in\mathbb{R}^m$ be a constant vector. Let $g(\bm{x},d)$ be a continuous function satisfying $0\le g(\bm{x},d) \le M \left(\abs{d} + \norm{\bm{x}}_1\right)$. Then $\mathbb{E}\left[g(\bm{x}, D)\right]$ is differentiable with respect to $\lambda$, and in particular
          \[
          \frac{\partial}{\partial\lambda}\mathbb{E}\left[g(\bm{x}, D)\right]=\mathbb{E}\left[g(\bm{x}, D+1) - g(\bm{x}, D)\right].
          \]
    inherits: []
    depends_on: []
    readings: []
  # 98-appendix.tex:601-608
  - label: "Lemma 4"
    kind: "result"
    source: "own"
    statement: |2-
      \label{lem:intermediate-derivative}
          Suppose demand $D_i$ for type $i$ is Poisson-distributed with parameter $\lambda_i$ and supply $S_j$ for type $j$ is Poisson distributed with parameter $\pi_j$. If $\lambda_i > 0$, we can write
          \[
          \frac{\partial}{\partial\lambda_i}\mathbb{E}\left[\Phi(\bm{D},\bm{S})\right]=\mathbb{E}\left[A_i^+\right],
          \]
          where $A_i^+$ is the positive-demand dual or subgradient associated with the optimal solution $\Phi(\bm{D},\bm{S})$, as defined in Theorem~\ref{thm:directional-derivative}.
    inherits: []
    depends_on: ["Theorem 7", "Lemma 3"]
    readings: []
  # 98-appendix.tex:624-630
  - label: "Lemma 5"
    kind: "result"
    source: "own"
    statement: |2-
          \label{lem:poisson-multiply-rate}
          Let $D$ be a Poisson-distributed random variable with parameter $\lambda$, and let the function $f(\cdot)$ verify $\mathbb{E}[f(D)]<\infty$. Then we can write
          \[
          \mathbb{E}[Df(D)]=\lambda\mathbb{E}\left[f(D+1)\right].
          \]
    inherits: []
    depends_on: []
    readings:
      - choice: "which integrability E[f(D)] < infinity stands for"
        reading: "both sides converge absolutely (the expectation of D |f(D)| is finite), or f is nonnegative"
        evidence: "the proof rearranges the series term by term; E[f(D)] < infinity alone does not give E[D f(D)] a value for signed f"
symbols:
  - name: "rho"
    meaning: "the treatment fraction, in (0,1) for an experiment; uniform on [0,1] in Theorem 8"
  - name: "a_i"
    meaning: "optimal dual (shadow price) of the demand constraint; at finite tau the downward marginal value a_i^- when not unique"
  - name: "a^eta"
    meaning: "optimal demand duals of Phi(lambda + eta beta, pi); a superscript index, not a power"
  - name: "v-bar_i*"
    meaning: "average value per unit of demand of type i at the experiment state, total value of matched type-i demand divided by lambda_i + rho beta_i"
  - name: "Phi, Phi_tau"
    meaning: "value of the matching LP at density 1 and at density tau (capacities tau k)"
  - name: "Bias_SP, Bias_RCT"
    meaning: "absolute errors |Delta-hat - Delta| of the fluid-limit estimators (Theorem 4), not expectations of an error"
  - name: "lambda (Lemma 5)"
    meaning: "the rate of a single Poisson variable, not the demand-rate vector"
```

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Every market result | Path form of LP (2): finite types, paths, and resources, `A ≥ 0`, capacities `≥ 0` | The definition of `Φ` | Reading. Equivalent to the edge form by flow decomposition when no directed cycle has positive value; not proved. With such a cycle `Φ(0, s) > 0` in the edge form and path values miss the cycle (checked on a small LP). The paper's `Y_{i,j,p}` and `v̄` presuppose the path form |
| Theorems 2, 4, 9, and 10 | `λ ≥ 0`, `λ + β ≥ 0` (`hlam`, `hlamβ`) | Rates; `Φ` is concave only on nonnegative demand | Implied by the setting |
| Theorems 2, 4, and 9 | `λᵢ + ρβᵢ > 0` for every type (`hpos`) | `v̄ᵢ` divides by it | Presupposed by the paper's formula for `v̄ᵢ*` |
| Theorems 2, 4, and 9 | `ρ ∈ (0, 1)` | Both arms are needed | Implied by the setting |
| Theorems 2, 4, and 9 | `y` optimal at `λ + ρβ` (`hy`) | Gives `Ψ(ρ) = v̄ ⬝ (λ + ρβ)` | Existence of an optimum is LP attainment, not proved; Assumption 2 gives it |
| Theorems 4, 8, 9, and 10, Proposition 6 | `(a, b)` an optimal dual with dual value `Φ` (`hab`, `h0`, `h1`, `h`) | Makes `a ⬝ β` a supergradient | Existence is LP strong duality, not proved here (present upstream); witnesses apply each theorem |
| Theorems 2 and 4 | `β ≥ 0` or `β ≤ 0` (`hsign`) | The two cases of the proof | Stated (Assumption 3) |
| Theorem 5 (instance) | Selections of optimal solutions on the region (`IsPrimalSelection`, `IsDualSelection`) | The estimators are functions of the LP solutions | Existence and uniqueness proved for the instance (`isOptimal_iff`, `isOptimalDual_iff`, `witness_deltaVar`) |
| Corollary 2 | `spMean = Ψ'(ρ)` (`hSP`) | The link from the estimator to `Ψ_τ` | Theorem 6, which the paper proves and this formalization does not: hence `partialProof` |
| Corollary 2 | One-sided derivatives on `[0, 1]` | "Twice differentiable on `[0, 1]`" | Reading (outline) |

## What is formalized

The model is the path form of LP (2): demand types `I`, paths `P`, and resources `R`, finite;
`Φ(d)` is the supremum over feasible flows (`Market.phi`). Attainment and strong duality are not
proved: an optimal primal (`IsOptimal`) and an optimal dual (`IsOptimalDual`) are hypotheses, as
the platform reports both. `Ψ`, `Δ`, `Δ̂_RCT`, `Δ̂_SP`, and `Δ̂_SP+` are the fluid formulas
(Definition 3, Corollary 1, Propositions 2 and 5, Definition 7).

| Label | Lean | Verdict | Severity |
|---|---|---|---|
| Definitions 3 and 7 | `Market.psi`, `Market.spPlus` | asStated | none |
| Proposition 1 | `Market.phi_concaveOn`, `Market.psi_concaveOn`; beside it `Market.phi_mono` | partialProof (no piecewise linearity) | none |
| Proposition 2 | substitute `Market.psi_rho_eq`, an identity at the experiment state | notFormalized | remark |
| Theorem 2, first sentence | `Market.abs_delta_le_abs_rct`, `Market.delta_mem_of_nonneg`, `Market.delta_mem_of_nonpos` | asStated | none |
| Theorem 2, second sentence | `Market.psi_rho_sub_le_psi_zero`, `Market.psi_one_le_of_nonneg`, `Market.psi_rho_add_le_psi_one`, `Market.psi_zero_le_of_nonpos` | asStated | none |
| Proposition 6, Theorem 8 | `Market.delta_eq_integral_sp` | asStated | remark, nit |
| Theorem 4 | `Market.bias_sp_le_bias_rct` and the two one-sided forms | asStated | remark |
| Theorem 5 | substitutes `VarianceInstance.deltaVar_rct_lt_deltaVar_sp`, `VarianceInstance.experiment_state` | notFormalized | major |
| Proposition 7 | `Witness.exists_bias_sp_gt_bias_rct` (every `ρ ≠ 1/2`), `Witness.witness_bias_sp_gt_bias_rct` (the paper's example) | asStated | none |
| Theorem 9 | `Market.bias_spPlus_le_bias_rct`, `Market.bias_spPlus'_le_bias_rct` | asStated | remark |
| Theorem 10 | `Market.bias_sp_le_bias_rct_of_cond`, `Market.bias_sp_eq_zero_of_cond`, and three side results | asStated | remark |
| Lemma 5 | `ProbabilityTheory.integral_natCast_mul_poissonMeasure` | asStated | remark |
| Corollary 2 | `abs_spMean_sub_delta_le` and two forms of its analytic step | partialProof (Theorem 6 assumed) | minor |

**Corollary 2 (2026-12-13, JRN-689).** Statement (Section 6, "Finite-sample Performance",
after Theorem 6): if the finite-sample partial-treatment value function `Ψ_τ` is twice differentiable on `[0, 1]` with
`|Ψ''_τ(η)| ≤ M` for all `η ∈ [0, 1]`, then `|E[Δ̂^τ_SP] − Δ^τ| ≤ M/2`, where
`Δ^τ = Ψ_τ(1) − Ψ_τ(0)`. The paper gives no separate proof; it follows from Theorem 6,
`E[Δ̂^τ_SP] = Ψ'_τ(ρ)`.

*Before.* Tagged `paper_not_formalized`. The budget-splitting project had a derivative-form proof
(`PriorWork/BrightSmooth.lean`), but through that project's own sharper bound
`M (ρ² + (1 − ρ)²)/2` (`BudgetSplit/Corollary2.lean`), an unpublished result there, so it was not
moved. A Taylor bound from Mathlib (`taylor_mean_remainder_bound`) gives only `M`.

*Proof now* (`FiniteSample.lean`), via `Δ = ∫ Ψ'`, using nothing from budget-splitting:

1. `integral_deriv_eq_delta`: `∫₀¹ Ψ' = Ψ(1) − Ψ(0)`, from Mathlib's
   `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` (continuity on `[0, 1]` and a
   derivative on `(0, 1)`, both from `HasDerivWithinAt Ψ (Ψ' t) (Icc 0 1) t`, plus integrability
   of `Ψ'`).
2. `abs_deriv_sub_le_of_second`: `|Ψ'(t) − Ψ'(ρ)| ≤ M |t − ρ|` on `[0, 1]`, from Mathlib's
   mean value theorem `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`.
3. `integral_abs_sub_le_half`: `∫₀¹ |t − ρ| dt ≤ 1/2` for `ρ ∈ [0, 1]` (split at `ρ`; the integral
   is `(ρ² + (1 − ρ)²)/2`, used only inside the proof).
4. `abs_deriv_sub_delta_le` (Lipschitz form): `Ψ'(ρ) − Δ = ∫₀¹ (Ψ'(ρ) − Ψ'(t)) dt`, so
   `|Ψ'(ρ) − Δ| ≤ M ∫₀¹ |t − ρ| ≤ M/2`. `abs_deriv_sub_delta_le_of_second` is the paper's form
   (`|Ψ''| ≤ M`; `Ψ'` is continuous on `[0, 1]` hence integrable, and `M ≥ 0` follows from the
   bound). `abs_spMean_sub_delta_le` adds the hypothesis `hSP : spMean = Ψ' ρ`, Theorem 6's
   conclusion, and gives `|spMean − Δ| ≤ M/2`.

`delta_eq_integral_sp` (Proposition 6) was not usable: it is about the fluid-limit `Ψ`, which is
piecewise linear, whereas Corollary 2 is about the smooth finite-sample `Ψ_τ`, which the library
does not define (Definition 6 is not formalized). The same identity `Δ = ∫ Ψ'` is therefore
proved from Mathlib's fundamental theorem of calculus for an abstract `Ψ`.

*Hypotheses.* "Twice differentiable on `[0, 1]`" is read with one-sided derivatives at the
endpoints (`HasDerivWithinAt … (Icc 0 1)`), weaker than the budget-splitting form, which asked for
two-sided derivatives on the closed interval. `ρ ∈ [0, 1]` is allowed, including the endpoints.

*Tag.* `partialProof`, severity none, with aliases `cor_2` (`abs_spMean_sub_delta_le`), `cor_2_deriv`
(`abs_deriv_sub_delta_le_of_second`), and `cor_2_lipschitz` (`abs_deriv_sub_delta_le`). It was
`conditional` until 2026-12-21. The hypothesis `hSP` is Theorem 6, which the paper proves itself, so it
is an assumed step of the paper and not a cited result; only the step the corollary adds to Theorem 6
is proved. No finding: the `M/2` bound is right given Theorem 6, and `M (ρ² + (1 − ρ)²)/2` is
sharper.

## What is not formalized, and why

- The fluid limits: Theorems 1 and 3, Corollary 1, Propositions 2 and 5. They need the law of large
  numbers for the LP value and solutions. The formulas are definitions here.
- Theorem 5's limits: the delta method for variances at a Poisson mean, with uniform integrability of
  both estimators (finding 1 gives the argument).
- The Two-LP results, Propositions 3 and 4.
- Theorem 6 (Lemma 5 is its Poisson step), Definition 6, Theorem 7 (local linearity through
  integrality), and Appendix Lemmas 1 to 4.
- Proposition 8 and Theorem 11, and Assumption 1, which concerns the finite-density matching.
- The equivalence of the path and edge forms of (2) and (5), LP attainment, and strong duality.

## Upstream search

Logs in `~/data/experiment-lib/logs/upstream-search/`: `2026-12-21-bdl-rederiv.txt` (the
re-derivation reviewer) and `2026-12-21-bdl-thm5-limit.txt`. Statements named below were read, not
built against.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Concavity of the LP value; optimal duals are its supergradients | present | PaperLib `LinearProgramming.concaveOn_paramLPValue`, `mem_supergrad_paramLPValue_iff` (`Optimization/LinearProgramming/ParametricSubgradient.lean`). The local proofs (`phi_mix`, `phi_le_add_dual`) predate the search and are a few lines on the path form; using PaperLib's would need the market recast as a matrix LP |
| LP attainment and strong duality | present | PaperLib `LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible` (`Optimization/LinearProgramming/StrongDuality.lean`). It could discharge the existence of optimal solutions, after the same recasting; not done |
| Integral of a supergradient, `Ψ(1) − Ψ(0) = ∫ g` | not found in the files read | Terms `supergradient`, `superdifferential`; the top files were read by title only. Kept as `sub_eq_integral_of_supergradient` in `ForMathlib/Analysis/Convex/Supergradient.lean`; Mathlib's fundamental theorem needs a derivative |
| Poisson shift identity (Lemma 5) | present for `μ ≠ 0` | PaperLib `ProbabilityTheory.natSizeBias_poissonMeasure_of_ne_zero` and `integral_natSizeBias` (`Probability/Distributions/SizeBias.lean`), with TauCeti `weighted_poissonMeasure`. The local lemma states the identity directly, for every `g` and with `μ = 0` included |
| Local linearity from integrality (Theorem 7) | partial | PaperLib `Optimization/IntegerProgramming/TotalUnimodularity.lean` has integrality of the extreme points, not linearity of the value between them |
| Delta method (Theorem 5) | partial | PaperLib `tendstoInDistribution_smul_fderiv_of_hasFDerivAt` (`Statistics/Asymptotic/DeltaMethod.lean`) gives the limit in distribution; Theorem 5 is about limits of variances, which also needs uniform integrability |
| Path decomposition of flows | partial | cslib-frontier `Algorithms/Lean/MaxFlow/Decomposition.lean` (integral flows, by title), PaperLib `Combinatorics/Digraph/LayeredFlowDecomposition.lean` (layered digraphs, by title) |
| Mean value theorem and fundamental theorem of calculus (Corollary 2) | present, used | Mathlib `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`, `intervalIntegral.norm_integral_le_of_norm_le` |

## Statement grades

By the back-translation grader, who read the Lean before the paper; entries for the statements added
or changed on 2026-12-21 (`thm_2_control_*`, `thm_2_treatment_*`, `thm_5_*`, `prop_7`,
`thm_10_i_nonpos`) were written by the agent that applied the review. That agent also regraded
`cor_2` from "assumed crux" to "weaker", with the verdict lowered to `partialProof`. A second reader
then graded all of these from the Lean and agreed, and had Corollary 2's severity raised to `minor`
(`~/data/experiment-lib/logs/jrn-714/batch-2/new-statement-grades.md`).

```yaml
- alias: "def_3"
  label: "Definition 3"
  grade: "matched"
  back_translation: |
    Common objects. A market has finitely many paths p, demand types i, and resources r; each path
    has a type, resource use A(r,p) >= 0, and a value nu(p); each resource has capacity c(r) >= 0.
    Phi(d) is the supremum of sum_p nu(p) y(p) over y >= 0 with type-i flow at most d_i and load on r
    at most c(r). An optimal dual at d is (a,b) >= 0 with nu(p) <= a(type p) + sum_r A(r,p) b(r) and
    a.d + b.c = Phi(d). vbar_i(d,y) = (value of y on type i)/d_i; RCT(rho,y) = vbar(lambda + rho
    beta, y).beta; SP(a) = a.beta; Delta = Psi(1) - Psi(0).
    Definition. For a market M, vectors lambda, beta in R^I and any real eta,
    Psi(eta) = Phi(lambda + eta beta), where Phi is the supremum of the path-form matching LP.
- alias: "prop_1_phi"
  label: "Proposition 1"
  grade: "weaker"
  back_translation: |
    For every market, Phi is concave on the nonnegative orthant {d in R^I : d >= 0}.
- alias: "prop_1_psi"
  label: "Proposition 1"
  grade: "weaker"
  back_translation: |
    For every market and lambda >= 0, lambda + beta >= 0 (componentwise), Psi is concave on [0,1].
- alias: "prop_1_mono"
  label: "Proposition 1"
  grade: "side result"
  back_translation: |
    For every market and 0 <= d <= d' (componentwise), Phi(d) <= Phi(d').
- alias: "prop_2"
  label: "Proposition 2"
  grade: "substitute"
  back_translation: |
    Let lambda, beta be any vectors, rho any real, y optimal at lambda + rho beta, with positive
    demand at rho. Then Psi(rho) = vbar(lambda + rho beta, y) . lambda + rho RCT(rho, y).
    It is an identity at one demand vector; no limit and no estimator appear.
- alias: "thm_2"
  label: "Theorem 2"
  grade: "regularity"
  back_translation: |
    Let lambda >= 0, lambda + beta >= 0, and either beta >= 0 componentwise or beta <= 0
    componentwise. Let rho in (0,1), y optimal at lambda + rho beta, with positive demand at rho.
    Then |Delta| <= |RCT(rho, y)|.
- alias: "thm_2_nonneg"
  label: "Theorem 2"
  grade: "side result"
  back_translation: |
    Let lambda >= 0, beta >= 0, rho in (0,1), y optimal at lambda + rho beta, positive demand at
    rho. Then 0 <= Delta <= RCT(rho, y).
- alias: "thm_2_nonpos"
  label: "Theorem 2"
  grade: "side result"
  back_translation: |
    Let lambda >= 0, lambda + beta >= 0, beta <= 0, rho in (0,1), y optimal at lambda + rho beta,
    positive demand at rho. Then RCT(rho, y) <= Delta <= 0.
- alias: "thm_2_control_nonneg"
  label: "Theorem 2"
  grade: "regularity"
  back_translation: |
    Let lambda >= 0, beta >= 0, rho >= 0, y optimal at lambda + rho beta, positive demand at rho. Then
    Psi(rho) - rho RCT(rho,y) <= Psi(0). By prop_2 the left side is vbar(lambda + rho beta, y).lambda.
- alias: "thm_2_treatment_nonneg"
  label: "Theorem 2"
  grade: "regularity"
  back_translation: |
    Let lambda >= 0, beta >= 0, rho in (0,1), y optimal at lambda + rho beta, positive demand at rho.
    Then Psi(1) <= Psi(rho) + (1 - rho) RCT(rho,y). By prop_2 the right side is
    vbar(lambda + rho beta, y).(lambda + beta).
- alias: "thm_2_treatment_nonpos"
  label: "Theorem 2"
  grade: "regularity"
  back_translation: |
    Let lambda + beta >= 0, beta <= 0, rho <= 1, y optimal at lambda + rho beta, positive demand at
    rho. Then Psi(rho) + (1 - rho) RCT(rho,y) <= Psi(1). By prop_2 the left side is
    vbar(lambda + rho beta, y).(lambda + beta).
- alias: "thm_2_control_nonpos"
  label: "Theorem 2"
  grade: "regularity"
  back_translation: |
    Let lambda >= 0, lambda + beta >= 0, beta <= 0, rho in (0,1), y optimal at lambda + rho beta,
    positive demand at rho. Then Psi(0) <= Psi(rho) - rho RCT(rho,y). By prop_2 the right side is
    vbar(lambda + rho beta, y).lambda.
- alias: "prop_6"
  label: "Proposition 6"
  grade: "matched"
  back_translation: |
    Let lambda >= 0, lambda + beta >= 0, and suppose that for every eta in [0,1] the pair
    (a(eta), b(eta)) is an optimal dual at lambda + eta beta (any selection; no measurability or
    uniqueness). Then Delta = integral over [0,1] of a(eta) . beta d eta.
- alias: "thm_4"
  label: "Theorem 4"
  grade: "regularity"
  back_translation: |
    Let lambda >= 0, lambda + beta >= 0, beta sign-consistent (all >= 0 or all <= 0), y optimal at
    lambda + beta/2, positive demand at 1/2, and (a,b) any optimal dual at lambda + beta/2. Then
    |SP(a) - Delta| <= |RCT(1/2, y) - Delta|.
- alias: "thm_4_nonneg"
  label: "Theorem 4"
  grade: "regularity"
  back_translation: |
    As thm_4 with beta >= 0 and any rho in (0, 1/2], with y, (a,b) and positive demand at rho
    (lambda >= 0): |SP(a) - Delta| <= |RCT(rho, y) - Delta|.
- alias: "thm_4_nonpos"
  label: "Theorem 4"
  grade: "regularity"
  back_translation: |
    As thm_4 with lambda >= 0, lambda + beta >= 0, beta <= 0 and any rho in [1/2, 1), with y,
    (a,b) and positive demand at rho: |SP(a) - Delta| <= |RCT(rho, y) - Delta|.
- alias: "thm_5_instance"
  label: "Theorem 5"
  grade: "substitute"
  back_translation: |
    Fix the 3 x 3 bipartite market with values (1/2,0,0; 1/50,51/50,0; 0,51/50,1/100) and supply s. For
    f(t,c,s), let V(f) be the sum over the nine coordinates of (coordinate) x (partial derivative)^2 at
    tbar = (3/4, 1/200, 227/40400), cbar = (1/4, 1/200, 177/40400), s = (201/200, 1/100, 1). Let Y(d,s)
    be an optimal flow and A(d,s) the demand part of an optimal dual whenever (d,s) is in the open region
    where a stated flow is positive and the third supply is slack. With rho = 1/2 and w = 2t - 2c,
    V(vbar(t+c, Y).w) = 14508853/16160000, V(A.w) = 120051/125000, and the first is smaller. No random
    variable, variance, or limit appears.
- alias: "thm_5_instance_state"
  label: "Theorem 5"
  grade: "side result"
  back_translation: |
    For lambda = (1/2, 1/100, 177/20200), beta = (1, 0, 1/404), and supply (201/200, 1/100, 1): lambda > 0,
    beta >= 0, and (lambda + beta/2, supply) lies in the region above.
- alias: "prop_7"
  label: "Proposition 7"
  grade: "matched"
  back_translation: |
    For every rho in (0,1) with rho != 1/2 there are a capacity kappa >= 0 and rates lambda, beta for
    the market with one type, one path, one resource, A = 1, nu = 1, c = kappa, such that lambda >= 0,
    lambda + beta >= 0, beta >= 0 or beta <= 0, demand at rho is positive, there are an optimal y and
    an optimal dual (a,b) at lambda + rho beta, each the only one, and
    |RCT(rho,y) - Delta| < |SP(a) - Delta|.
- alias: "prop_7_example"
  label: "Proposition 7"
  grade: "side result"
  back_translation: |
    One specific market: one type, one path, one resource, A = 1, nu = 1, c = 5/8; lambda = 0,
    beta = 1, rho = 3/4 (experiment demand 3/4). Then y = 5/8 is optimal there, (a,b) = (0,1) is an
    optimal dual there, every optimal dual there has SP(a) = 0, Delta = 5/8, RCT(3/4, 5/8) = 5/6,
    |SP - Delta| = 5/8, |RCT - Delta| = 5/24, and hence |RCT - Delta| < |SP - Delta|.
- alias: "thm_8"
  label: "Theorem 8"
  grade: "matched"
  back_translation: |
    Identical statement to prop_6: for lambda >= 0, lambda + beta >= 0 and any selection of optimal
    duals (a(eta), b(eta)) on [0,1], Delta = integral over [0,1] of a(eta) . beta d eta.
- alias: "def_7"
  label: "Definition 7"
  grade: "matched"
  back_translation: |
    Definition. For reals rho, r, g: SPplus(rho, r, g) = (1 - 2 rho) r + 2 rho g.
- alias: "thm_9"
  label: "Theorem 9"
  grade: "regularity"
  back_translation: |
    Let lambda >= 0, lambda + beta >= 0, beta <= 0, rho in (0,1), y optimal at lambda + rho beta,
    positive demand at rho, (a,b) an optimal dual there. Then
    |(1 - 2 rho) RCT(rho,y) + 2 rho SP(a) - Delta| <= |RCT(rho,y) - Delta|.
- alias: "thm_9_mirror"
  label: "Theorem 9"
  grade: "side result"
  back_translation: |
    Let lambda >= 0, beta >= 0, rho in (0,1), y optimal at lambda + rho beta, positive demand at
    rho, (a,b) an optimal dual there. Then
    |(2 rho - 1) RCT(rho,y) + 2 (1 - rho) SP(a) - Delta| <= |RCT(rho,y) - Delta|.
- alias: "thm_10_i"
  label: "Theorem 10"
  grade: "matched"
  back_translation: |
    Let lambda >= 0, lambda + beta >= 0, rho in (0,1), and (a0,b0), (a1,b1), (a,b) optimal duals
    at lambda, lambda + beta and lambda + rho beta. Let y be ANY vector in R^P. If
    SP(a0) - SP(a1) <= RCT(rho,y) - SP(a0), then |SP(a) - Delta| <= |RCT(rho,y) - Delta|.
    No sign condition on beta.
- alias: "thm_10_i_mirror"
  label: "Theorem 10"
  grade: "side result"
  back_translation: |
    Same setting as thm_10_i (y any vector). If SP(a0) - SP(a1) <= SP(a1) - RCT(rho,y), then
    |SP(a) - Delta| <= |RCT(rho,y) - Delta|.
- alias: "thm_10_i_nonpos"
  label: "Theorem 10"
  grade: "side result"
  back_translation: |
    In the setting of thm_10_i, with also beta <= 0, y optimal at lambda + rho beta, and positive demand
    at rho: if SP(a0) - SP(a1) <= RCT(rho,y) - SP(a0), then RCT(rho,y) = Delta and SP(a0) - SP(a1) = 0.
- alias: "thm_10_ii"
  label: "Theorem 10"
  grade: "matched"
  back_translation: |
    Let lambda >= 0, lambda + beta >= 0, rho in (0,1), and (a0,b0), (a1,b1), (a,b) optimal duals
    at lambda, lambda + beta and lambda + rho beta. If SP(a0) - SP(a1) = 0 for these chosen duals,
    then |SP(a) - Delta| = 0.
- alias: "thm_10_bound"
  label: "Theorem 10"
  grade: "side result"
  back_translation: |
    Under the same hypotheses (without (19) or (20)): SP(a1) <= SP(a) <= SP(a0),
    SP(a1) <= Delta <= SP(a0), and |SP(a) - Delta| <= SP(a0) - SP(a1).
- alias: "lemma_5"
  label: "Lemma 5"
  grade: "matched"
  back_translation: |
    For every mu >= 0 and every g : N -> R, with D ~ Poisson(mu):
    E[D g(D)] = mu E[g(D + 1)], E being the Bochner integral.
- alias: "cor_2"
  label: "Corollary 2"
  grade: "weaker"
  back_translation: |
    Let Psi, Psi', Psi'' : R -> R be arbitrary functions with Psi' the derivative of Psi and Psi''
    the derivative of Psi' on [0,1] (one-sided at the ends), |Psi''| <= M on [0,1], rho in [0,1],
    and let s be a real number with s = Psi'(rho). Then |s - (Psi(1) - Psi(0))| <= M/2.
    Here s = Psi'(rho) is assumed: nothing ties s or Psi to a market or an estimator.
- alias: "cor_2_deriv"
  label: "Corollary 2"
  grade: "side result"
  back_translation: |
    For Psi, Psi', Psi'' as in cor_2 with |Psi''| <= M on [0,1] and rho in [0,1]:
    |Psi'(rho) - (Psi(1) - Psi(0))| <= M/2.
- alias: "cor_2_lipschitz"
  label: "Corollary 2"
  grade: "side result"
  back_translation: |
    Let Psi have derivative Psi' on [0,1], Psi' interval-integrable, rho in [0,1], M >= 0, and
    |Psi'(t) - Psi'(rho)| <= M |t - rho| for all t in [0,1]. Then
    |Psi'(rho) - (Psi(1) - Psi(0))| <= M/2.
```

## Proof sketches

```yaml
- label: "Definition 3"
  sketch: |
    A definition, `Market.psi`: `Ψ(η) = Φ(λ + ηβ)`, where `Φ(d)` is `Market.phi`, the supremum of
    the value over feasible flows of the path form of LP (2). The path form replaces the paper's
    network edge form; the equivalence (flow decomposition) is not proved.
- label: "Proposition 1"
  sketch: |
    A convex combination of flows feasible at `d₁` and `d₂` is feasible at the combined demand
    (`Feasible.mix`) and the value is linear, so the two suprema combine (`mul_csSup_add_le`,
    `phi_mix`). This gives `phi_concaveOn`, and `psi_concaveOn` by restricting to the segment
    `λ + ηβ`. Monotonicity (`phi_mono`) holds because a feasible flow stays feasible at larger
    demand. The paper cites LP sensitivity theory; piecewise linearity is not proved.
- label: "Proposition 2"
  sketch: |
    Not proved: the limit of the finite-density estimator. The tagged substitute `psi_rho_eq` is algebra
    at the experiment state. With positive demand, `v̄ᵢ dᵢ` is the value earned on type `i`, so `v̄ ⬝ d` is
    the value of the optimal flow (`vbar_dot_self`), which is `Φ(d)`; splitting `d = λ + ρβ` gives
    `Ψ(ρ) = v̄ ⬝ λ + ρ Δ̂_RCT`.
- label: "Theorem 2"
  sketch: |
    For `β ≥ 0`, scaling each type's optimal experiment flow by `λᵢ/(λᵢ + ρβᵢ)` is feasible under
    control, so `v̄ ⬝ λ ≤ Ψ(0)` (`vbar_dot_le_phi`). Concavity of `Ψ` between `0` and `1`
    (`psi_concave_at`, `le_line_one`) then gives `Ψ(1) ≤ v̄ ⬝ (λ + β)`, and monotonicity gives
    `0 ≤ Δ`, so `0 ≤ Δ ≤ Δ̂_RCT`. For `β ≤ 0` the flow is scaled down to the treatment demand
    instead and concavity bounds `Ψ(0)`, giving `Δ̂_RCT ≤ Δ ≤ 0`. The bounds on
    `v̄ ⬝ λ` and `v̄ ⬝ (λ + β)` are the theorem's second sentence, tagged in the form
    `Ψ(ρ) − ρ Δ̂_RCT` and `Ψ(ρ) + (1 − ρ) Δ̂_RCT`, equal to them by `psi_rho_eq`.
- label: "Proposition 6"
  sketch: |
    Weak duality makes an optimal demand dual at `λ + ηβ` a supergradient: `Ψ(η') ≤ Ψ(η) +
    (η' − η) a^η ⬝ β` (`psi_le_add_sp`). A supergradient on `[0, 1]` is antitone, and telescoping
    over `n` equal steps traps `Ψ(1) − Ψ(0)` within `(g(0) − g(1))/n` of its integral
    (`sub_eq_integral_of_supergradient`). Unlike the paper, no piecewise linearity or
    differentiability is used.
- label: "Theorem 4"
  sketch: |
    The experiment-state dual satisfies the supergradient inequalities toward `0` and `1`
    (`sp_supergradient`), and the RCT line through `(ρ, Ψ(ρ))` lies below `Ψ` at `0` and above it
    at `1` when `β ≥ 0` (the two steps of Theorem 2). A real-number argument then gives
    `|Δ̂_SP − Δ| ≤ |Δ̂_RCT − Δ|` for `ρ ≤ 1/2` (`abs_sub_le_of_le_half`). For `β ≤ 0` the mirrored
    inequalities give it for `ρ ≥ 1/2`, and `ρ = 1/2` covers both signs.
- label: "Theorem 5"
  sketch: |
    False by a bipartite instance; Lean proves only the comparison of the two limit values. Weak duality
    and complementary slackness show that near the experiment state the optimal flow is affine in the
    counts and the optimal dual is constant, both unique (`isOptimal_iff`, `isOptimalDual_iff`). So both
    estimators are explicit functions of the nine Poisson counts; their partial derivatives
    (`hasDerivAt_three`) give the delta-method variances `14508853/16160000` for RCT and `120051/125000`
    for SP (`deltaVar_rct_lt_deltaVar_sp`). The printed proof fails where it replaces the average value
    `V̄^τ` by its limit: the factor beside it tends to `β ≠ 0`, so the fluctuations of `V̄^τ` stay in the
    limit. That the values are the limits of the variances is argued by hand in finding 1.
- label: "Proposition 7"
  sketch: |
    One demand type and one supply node with capacity `1/2` and value `1`, so `Φ(d) = min(d, 1/2)`. For
    `ρ > 1/2` take `λ = 0` and `β = 1`; for `ρ < 1/2` take `λ = 1` and `β = −1`. Supply binds at the
    experiment state, so the optimal flow is `1/2` and the only optimal dual is `(0, 1)`
    (`toy_unique_of_lt`), and `Δ̂_SP = 0`. Then `Bias_SP = 1/2`, and `Bias_RCT` is `(1 − ρ)/(2ρ)` or
    `ρ/(2(1 − ρ))`, which is smaller (`exists_bias_sp_gt_bias_rct`). The paper's example has capacity
    `5/8` and `ρ = 3/4` only (`witness_bias_sp_gt_bias_rct`).
- label: "Theorem 8"
  sketch: |
    The same theorem as Proposition 6 (`delta_eq_integral_sp`): the average of the fluid SP
    estimate `a^ρ ⬝ β` over `ρ` in `[0, 1]` is `Δ`. It rests on the supergradient property of the
    dual and `sub_eq_integral_of_supergradient`. No probability space for `ρ` is built, and the
    finite-density version is not proved.
- label: "Definition 7"
  sketch: |
    A definition, `Market.spPlus`: `(1 − 2ρ) r + 2ρ g`, applied with `r` the RCT formula and `g`
    the SP formula. The mirrored estimator of the text after Theorem 9 is `spPlus'`.
- label: "Theorem 9"
  sketch: |
    For `β ≤ 0`, the experiment-state dual gives the two supergradient inequalities, and Theorem 2's
    steps place the RCT line above `Ψ` at `0` and below it at `1`. A real-number argument
    (`abs_spPlus_sub_le_of_lines`) then bounds the SP+ bias by the RCT bias for every `ρ` in
    `(0, 1)`, not only `ρ < 1/2`. The paper's per-type inequality `aᵢ ≤ v̄ᵢ` is replaced by the
    aggregate `Δ̂_RCT ≤ Δ̂_SP`. The mirrored case `β ≥ 0` uses `abs_spPlus'_sub_le_of_lines`.
- label: "Theorem 10"
  sketch: |
    Supergradient inequalities for the duals at `0`, `ρ` and `1` give `a¹ ⬝ β ≤ a^ρ ⬝ β ≤ a⁰ ⬝ β`
    and the same bounds for `Δ`, so `Bias_SP ≤ (a⁰ − a¹) ⬝ β` (`abs_sub_le_of_supergradients`).
    Condition (20) makes the bound zero. Condition (19) makes `Δ̂_RCT − Δ` at least the bound,
    since `Δ ≤ a⁰ ⬝ β`; the mirrored condition uses `Δ ≥ a¹ ⬝ β`. No sign condition on `β` is
    needed. For `β ≤ 0`, Theorem 2 gives `Δ̂_RCT ≤ Δ`, so condition (19) forces `Δ̂_RCT = Δ`
    (`rct_eq_delta_of_cond_of_nonpos`).
- label: "Lemma 5"
  sketch: |
    Both integrals are Poisson-weighted series (`integral_poissonMeasure`). The `n = 0` term on the
    left vanishes, so reindexing by the successor map and using `(n + 1)! = (n + 1) n!` turns the
    left series into `μ` times the right one (`integral_natCast_mul_poissonMeasure`). No
    integrability is assumed, since both sides are zero when the series diverges.
- label: "Corollary 2"
  sketch: |
    For an abstract `Ψ` with `|Ψ''| ≤ M` on `[0, 1]`, the fundamental theorem of calculus gives
    `Ψ'(ρ) − (Ψ(1) − Ψ(0)) = ∫₀¹ (Ψ'(ρ) − Ψ'(t)) dt`. The mean value theorem bounds the integrand
    by `M |t − ρ|`, and `∫₀¹ |t − ρ| dt ≤ 1/2` (`integral_abs_sub_le_half`). Theorem 6's identity
    `E[Δ̂_SP] = Ψ'(ρ)` enters as a hypothesis (`abs_spMean_sub_delta_le`). So Theorem 6
    is assumed, and only the corollary's own step is proved.
```

## Verification

- Lean: `scripts/lake-locked.sh build ExperimentLib.Papers.BrightDelarueLobel.Paper` and
  `scripts/axcheck.sh BrightDelarueLobel`, both clean on 2026-12-21.
- Mirror test: `tests/test_exact_bright_delarue_lobel.py`. The Theorem 5 instance (optimality,
  uniqueness, nondegeneracy, both limits) is exact; one test simulates the estimators at density
  `4 × 10⁸` and agrees with the limits to within five standard errors.
- Review (2026-12-21): a re-derivation from the LaTeX, a blind back-translation, and a grading pass.
  The Theorem 5 counterexample came from the re-derivation.
- Not checked: Section 8's simulations and figures, the sources of the results the paper cites, and
  the printed proofs of Theorem 7 and Proposition 8 line by line.
