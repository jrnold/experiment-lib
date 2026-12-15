# Lean formalization of the cluster-design results

**Date:** 2026-09-27
**Status:** Draft. Awaiting owner approval.
**Related:**

- `../specs/2026-09-26-cluster-selection-design.md`
- `../../notes/bias-aware-power.md`
- `../../notes/viviano-proof-check.md`
- Viviano, Lei, Imbens, Karrer, Schrijvers & Shi, "Causal clustering"
  (arXiv:2310.14983 v4)

## Goal

Machine-check the finite-sample results that `clustersel` relies on. These are:

- the paper's exact results: Lemma 3.1 and Theorem 3.4,
- the zero-interference core of Lemma 3.2,
- our own derivations, which so far are checked only by Monte Carlo.

Build on [Causalean](https://github.com/Jiyuan-Tan/CausalSmith), whose
design-based layer already provides the cluster-randomization primitives.

## Scope

**In scope:** exact identities and inequalities over a finite population with
a finite assignment space. Every result is a finite sum under
`FiniteDesign (C → Bool)`, so no measure theory is needed except for M6's
Gaussian facts.

**Out of scope:**

- the O(ε) asymptotics in Lemma 3.2 and Theorem 3.3,
- the SDP relaxation's approximation certificate (the trace identities behind
  it are in M7),
- the CLT-based inference theorems,
- the Hájek ratio-bias expansion.

These are either asymptotic (costly in Lean, and they wouldn't change any
decision) or already covered by simulation.

**Why bother:** the risky parts of this project are formulas I derived myself.
One error has already been caught: step 1 averaged `b_n` over the wrong set of
units. The paper also has at least one internal inconsistency (`ξ` vs `ξ⁻¹`
around §5.2). Lean catches both kinds of mistake. It does *not* check modeling
choices, such as whether linear exposure is realistic. The benchmarks do that.

## What Causalean provides

These were verified by reading the source at `Causalean/Experimentation/...`.

  | Need                                                 | Causalean                                                                                                          |
  | ---------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------ |
  | Finite design, expectation                           | `Causalean.Stat.FiniteDesign` (`p`, `p_nonneg`, `p_sum`, `.E`)                                                     |
  | Independent cluster assignment                       | `DesignBased.clusterDesign p hp0 hp1 : FiniteDesign (C → Bool)`                                                    |
  | Unit treatment indicator                             | `DesignBased.unitTreatInd clus i z`                                                                                |
  | First and second moments                             | `clusterDesign_E_unitTreatInd`, `clusterDesign_E_unitTreatInd_pair_same`, `clusterDesign_E_unitTreatInd_pair_diff` |
  | Cluster Horvitz–Thompson estimator (no interference) | `Experimentation.ClusterRandomizedHT` (Middleton–Aronow unbiasedness)                                              |
  | Interference primitives (for comparison only)        | `UnknownInterference` (Sävje–Aronow–Hudgens), `ExposureMappingInterference`                                        |
  | Gaussian CDF                                         | `DesignBased/GaussianCDF.lean`, plus Mathlib                                                                       |

**Missing, so we add it:** the neighborhood structure, `b_n`, spillover-bounded
outcome classes, and all the results below.

## Project layout

```
cluster-randomization/lean/
  lakefile.toml          # require Causalean from git, pinned to a commit; Mathlib last
  lean-toolchain         # leanprover/lean4:v4.33.0 (Causalean's pin)
  ClusterSel.lean
  ClusterSel/
    Graph.lean           # M1
    Estimator.lean       # M1
    WorstCaseBias.lean   # M2
    LinearExposure.lean  # M3
    Variance.lean        # M4
    RuleOfThumb.lean     # M5
    BiasAwarePower.lean  # M6
    SDPIdentities.lean   # M7
```

- Our files use plain `import`, not the `module` system, because of
  [CausalSmith#14](https://github.com/Jiyuan-Tan/CausalSmith/issues/14)
  (Causalean can't be imported from a downstream `module`).
- Causalean's `lakefile.toml` insists that Mathlib is the last `require`, so
  that `lake exe cache get` fetches the right build. Our lakefile follows the
  same rule.

## Milestones

Each milestone goes through three stages:

1. **Statements.** Write the Lean statements with `sorry` and send them to you
   for review. Following CausalSmith's practice, a human signs off on what is
   being claimed before any proofs are written.
2. **Proofs.** Prove them.
3. **Gate.** `lake build` passes with no `sorry`, and `#print axioms` shows only
   `propext`, `Classical.choice` and `Quot.sound`.

Each theorem also gets a Python test in `clustersel` that checks the same
statement numerically. The cross-reference table at the end tracks the pairs.

### M0: toolchain (setup only)

- Install `elan`. Create the project and run `lake exe cache get`.
- Build a smoke file that imports
  `Causalean.Experimentation.DesignBased.Designs.ClusterRandomization`.
- Risks: the Mathlib cache is several GB, and the first build is slow. If
  CausalSmith#14 also breaks plain imports, the fallback is to vendor the few
  files we need.

### M1: definitions

These are shared by every later milestone.

- Units `U` and clusters `C` are `Fintype`s. The cluster map is `clus : U → C`.
- Neighborhoods are `N : U → Finset U`, symmetric and irreflexive.
- `degC i := max 1 (N i).card`. This follows the paper's convention, so units
  with no neighbors are included and contribute 0.
- `cut clus i := ((N i).filter (fun j => clus j ≠ clus i)).card`
- `bn := (1/n) · ∑ i, cut i / degC i` (the paper's eq. `eq:bn`)
- **Outcomes.** `μ : U → (U → Bool) → ℝ` with first-order locality: `μ i d`
  depends only on `d` restricted to `{i} ∪ N i`.
- **Estimator.** `tauHat p y z := (1/n) · ∑ i, (D i / p − (1 − D i)/(1 − p)) · y i z`
  for a common probability `p`. At `p = ½` this is the paper's
  `(2/n) ∑ (2Dᵢ − 1) Yᵢ`.
- **Estimand.** `gate μ := (1/n) · ∑ i, (μ i 1 − μ i 0)`.
- **Sanity lemmas:**
  - `bn` of the all-singletons clustering equals the share of units that have
    neighbors;
  - `bn` of a single cluster is 0;
  - `bn` does not change when clusters are relabeled.

### M2: Lemma 3.1, worst-case bias

- **Class.** Outcomes lie in `[ψL, ψR]`, and the spillover bounds (ii) hold on
  both the treated and control sides with `φ̄ ≤ ψR − ψL`.
- **Theorem (upper bound).** For every `μ` in the class,
  `|E[tauHat] − gate μ| ≤ φ̄ · bn`.
- **Theorem (attained).** There is a `μ` in the class with equality. This is
  the paper's construction (eq. `worst_case`), split by whether
  `|ψR| ≥ |ψL|`.
- **Our generalization (E1):** the same bound holds for every common `p ∈ (0,1)`
  with HT weights. The treated side contributes `(1 − p)·cut/deg` and the
  control side `p·cut/deg`, which add up to the same total.
- **Proof route.** Avoid conditioning on `D_i`. Write
  `E[tauHat]` as `(1/n) ∑ (E[D_i μ_i]/p − E[(1−D_i) μ_i]/(1−p))` and use the
  pair lemmas for `E[D_i D_k]`. For the class-level bound, bound the integrand
  pointwise, then take expectations.

### M3: exact bias under linear exposure

This is our derivation, which the spec and the power note both use.

- **Model** (paper Example 1): with `s_i` the treated share of `i`'s neighbors,
  `μ i d = α_i + τ_d·D_i + φ₁·D_i·s_i + φ₀·(1 − D_i)·s_i`.
- **Theorem.** `E[tauHat] − gate = −(φ₁(1 − p) + φ₀ p) · bn`, exactly, for
  every `p`. At `p = ½` the coefficient is `(φ₀ + φ₁)/2`, the average
  spillover.
- **Corollary.** With `φ₀ = φ₁ = φ`, this is `−φ · bn`. That is the formula in
  `criteria.bias`, which must switch to the paper's `bn` convention (proposed
  fix #1 from the paper check).

### M4: exact variance under cluster randomization

- **Theorem (zero interference, fixed outcomes, `p = ½`).**
  `Var(tauHat) = (1/n²) ∑_k (T_k(1) + T_k(0))²`, where `T_k(d)` is cluster
  `k`'s total potential outcome.
  - Proof: the cluster sums are independent, and each is
    `2T_k(1)` or `−2T_k(0)` with probability ½ each.
- **Corollary (Lemma 3.2 with ε = 0).** If outcomes lie in `[ψL, ψR]`, the
  variance is at most `ψ̄ · ∑ n_k²/n²`, with equality when every outcome sits at
  the larger-magnitude bound.
- **Theorem (random effects, our design-effect formula).** Suppose
  `Y_i(d) = m_d + u_{c(i)} + e_i`, with independent mean-zero terms of variance
  `σ_u²` and `σ_e²`. Then the expectation over outcomes of `Var_D(tauHat)` is
  `(1/n²) ∑_k [ n_k² ((m₁ + m₀)² + 4σ_u²) + 4 n_k σ_e² ]`.
  - When `m₁ + m₀ = 0` (centered, or regression-adjusted), this is
    `4σ²[(1−ρ)/n + ρ ∑ n_k²/n²]`, which is `criteria.variance` at `p = ½`.
  - The `(m₁ + m₀)²` term is the formal version of the spec's warning that
    Horvitz–Thompson depends on raw second moments.
  - This is **not** a special case of the paper's Theorem B.1, which assumes
    weakly correlated noise (`‖C − I‖_op = o(1)`) and so rules out cluster
    random effects. It is new, and the most valuable theorem in this plan (see
    `notes/viviano-proof-check.md`).
  - This theorem needs outcome randomness. It uses a product `FiniteDesign`
    over assignments and a finite model of outcome noise, or else states the
    result directly for the second moments. The encoding is decided when the
    statements are written.

### M5: Theorem 3.4, rule of thumb

- **Theorem (the paper's, sufficient).** If every unit has a neighbor and
  `ξ ≤ K(1 − bn²)/γ`, then the worst-case MSE of the Bernoulli design is at
  least that of the cluster design. Here `γ = (1/K) ∑ γ_k²`.
- **Theorem (exact, ours).** The Bernoulli design's worst-case MSE is at least
  the cluster design's **if and only if**
  `(λφ̄²/ψ̄)(1 − bn²) ≥ γ/K − 1/n`. The paper drops the `−1/n`, which makes its
  version sufficient but not necessary.
- This is pure algebra over `ℝ`.

### M6: facts behind the bias-aware-power note

With `Φ` the standard normal CDF and `z = Φ⁻¹(1 − α/2)`:

- `cover r = Φ(z − r) − Φ(−z − r)` is even in `r`, strictly decreasing for
  `r ≥ 0`, equals `1 − α` at `r = 0`, and tends to 0.
- The rejection probability `Φ(δ/s − z) + Φ(−δ/s − z)` equals `α` at `δ = 0`,
  and is strictly greater than `α` whenever `δ ≠ 0`.
- Correct-sign power `Φ(δ/s − z)` is increasing in `δ/s`.
- With bias fixed and `s = c/√n`, `r` is unbounded in `n`, so coverage tends to
  0\. This is the note's "confidently wrong" result.

The real analysis is harder than in the other milestones. Check Mathlib's
`gaussianReal` CDF API and Causalean's `GaussianCDF.lean` before stating
anything.

### M7 (stretch): SDP identities

These are the exact identities behind Theorem 4.1, and they give the future SDP
code in `candidates.py` a verified objective. With `M` the 0/1 membership matrix
and `L = V⁻¹A`:

- `Tr(11ᵀ MMᵀ) = ∑ n_k²`
- `(1/n) Tr(Lᵀ(11ᵀ − MMᵀ)) = bn`
- the 2×2 PSD constraint holds iff `t ≥ z²`

## Cross-reference: Lean theorem ↔ Python test

  | Lean             | Python                                                                                                               |
  | ---------------- | -------------------------------------------------------------------------------------------------------------------- |
  | M1 sanity lemmas | `test_metrics.py` (singletons, one cluster, relabeling)                                                              |
  | M2 / M3          | `test_monte_carlo.py::test_bias_*` (after HT is added and `bn` fixed); add an exact-enumeration test on a tiny graph |
  | M4               | `test_criteria.py::test_rho_one_matches_viviano_worst_case`, `test_monte_carlo.py::test_noise_variance_*`            |
  | M5               | new `test_rule_of_thumb`, which also recomputes Table 1 (see the proof check)                                        |
  | M6               | `test_criteria.py` power tests, extended with the split-by-sign criteria                                             |

## Effort and order

M0 → M1 → M3 → M2 → M4 → M5 → M6 → M7.

- **M3 comes before M2.** It's exact and uses the same machinery, which makes it
  a good first proof.
- **Rough sizes:**
  - M0: half a day, mostly downloads.
  - M1–M3: one to two sessions.
  - M4: one to two sessions; the random-effects encoding is the unknown.
  - M5: under an hour.
  - M6: one to two sessions.
  - M7: one session.

## Decisions for the owner

1. **Location.** Put the Lean project inside `cluster-randomization/lean/`, or
   in a separate repo?
2. **Upstreaming.** Should general lemmas (e.g. `bn` and the worst-case bias for
   cluster designs) eventually go upstream to Causalean? If yes, we match its
   docstring conventions (`[text](hyp:x)` / `(goal)` links) from the start.
3. **M6 and M7.** Include M6 in the first pass, or stop after M5?
