# Lean formalization of Harshaw et al. (2021)

> Moved from `bipartite-experiments/docs/superpowers/plans/2026-09-29-lean-formalization.md` on 2026-12-09 with the Lean files it describes. The Lean is now in `ExperimentLib/Bipartite/` (namespace `Bipartite`). Paths to `tests/`, `experiments/` and the `bipex` package refer to `bipartite-experiments/`.

**Date:** 2026-09-29
**Status:** B0–B6 implemented 2026-09-29 (sorry-free, standard axioms only). See `README.md`.
**Paper:** Harshaw, Sävje, Eisenstat, Mirrokni & Pouget-Abadie, "Design and
Analysis of Bipartite Experiments under a Linear Exposure-Response Model"
(arXiv:2103.06392v3). Statements below were read from the LaTeX source on
2026-09-29.
**Related:** `../specs/2026-08-24-bipartite-erl-replication-design.md`;
`cluster-randomization/lean/` (same toolchain and Causalean pin).

## Goal

Machine-check the paper's finite-population results that `bipex` implements,
plus the finite-sample bounds that sit underneath its asymptotic theorems.
Every check is a finite sum over `FiniteDesign (D → Bool)`, so we need no
measure theory until the CLT, which is out of scope.

## Setup (mirrors `cluster-randomization/lean`)

```
bipartite-experiments/lean/
  lakefile.toml      # Causalean @ 1769741…, Mathlib db584cd… last
  lean-toolchain     # leanprover/lean4:v4.33.0
  Bipex.lean
  Bipex/
    Setting.lean       # B0
    Unbiased.lean      # B1
    VarianceEst.lean   # B2
    ClusterMoments.lean# B3
    ExposureDesign.lean# B4
    Conservative.lean  # B5
    Consistency.lean   # B6
```

Objects:
- diversion units `D`, outcome units `O` (both `Fintype`), and weights
  `w : O → D → ℝ` with `w ≥ 0` and rows summing to 1;
- exposure `x i z = ∑ j, w i j * z j`;
- a linear response `y i z = α i + β i * x i z`;
- the design is an arbitrary `FiniteDesign (D → Bool)`. For B3–B6 it is the
  independent cluster design, pulled back through `clus : D → C` from
  Causalean's `clusterDesign`.

## Milestones

| # | Result | Paper | Difficulty |
|---|---|---|---|
| B0 | ATTE = mean slope | Prop 3.1 | trivial |
| B1 | ERL is unbiased for any design with `Var xᵢ > 0`; without linearity, `E[τ̂] = (1/n)∑ Cov(xᵢ,yᵢ)/Var(xᵢ)` | Thm 4.1, Thm 6.1 | easy |
| B2 | `E[yᵢyⱼRᵢⱼ] = Cov(τ̂ᵢ,τ̂ⱼ)` for every pair; so the variance estimator is unbiased (Thm 5.1). Includes the Cramer's-rule closed forms (App. B.1) and **the corrected `b_ii` sign** | Thm 5.1, Prop B.x, App. B.1 | moderate (3×3 algebra) |
| B3 | Cluster-design moments: `E xᵢ = p`, `Cov(xᵢ,xₖ) = p(1−p) ∑_C sᵢC sₖC`, `Cov ≥ 0`, and `Var xᵢ ≥ p(1−p)/d_out` | §3.4, used in §7 and App. A | easy–moderate |
| B4 | Exposure-Design objective = `p(1−p) · ∑_C ∑_{j,j'∈C} ω_jj'` (Prop 7.1); Exposure-Spread equals Exposure-Design at φ = 1/(n−1), up to constants (Prop C.2); the Corr-Clust / CS reduction (Prop C.3, stated with the corrected sign); the A/A-test MSE formula (§7.1) | §7, App. C | moderate |
| B5 | The conservative estimator `V̂'` has `E[V̂'] ≥ Var(τ̂)`, plus an explicit finite bound on the excess | Prop 5.2 | moderate |
| B6 | Finite-sample MSE bound `E(τ̂−τ)² ≤ κ d_div d_out [M(2 + d_out/(p(1−p)))]² / n` (the finite step inside Thm 4.2), including the dependency-degree lemma | Thm 4.2, App. A lemmas | hardest in scope |

Every milestone gets exact-enumeration pytest mirrors in `tests/`, as in
`clustersel`. They check the Lean statements against `bipex` on small graphs.

## Out of scope

- Thm 4.3 (Stein's-method CLT), Thm 5.2 (variance-estimator consistency,
  fourth-moment bounds with 1/Δ²) and Cor 5.3 (CI validity). These are
  asymptotic and long. Each could be a later milestone B7–B9 once B6 shows what
  the dependency-neighborhood machinery costs. The Leung CLT work in
  cluster-randomization is the closest precedent.
- Algorithm 1: the local search is a heuristic with no guarantee.

## Results (2026-09-29)

Confirmed in Lean, with exact-enumeration mirrors in `tests/test_exact_lean.py`:

- **`b_ii` sign (App. B.1)**: `paper_diag_solves_iff`. The printed coefficient solves the
  system only if `Var x · Cov(x, x²) = 0`.
- **Zero-covariance rule (§5.1)**: `zero_cov_rule_fails`. A 3-unit design has
  `Cov(x₀, x₁) = 0` but `Cov(τ̂₀, τ̂₁) = 1`. The rule is valid under independent cluster
  designs (`Cov_tauI_zero`), which is what `bipex` uses.
- **Prop 7.1**: holds with the factor `p(1−p)` (`exposureDesign_eq_corrClust`). The ω sums run
  over outcome units.
- **Prop C.2**: exact, with no additive constant under a {0,1} cluster design (`E_spread_cluster`).
- **Prop C.3**: the printed `w_out = min{0, ω}` is false (`corrClust_cs_paper_false`). With
  `w_out = −min{0, ω}` it holds (`corrClust_cs`).
- **Prop 5.2, fallback**: the printed `R'ᵢⱼ = ½(R'ᵢᵢ + R'ⱼⱼ)`, multiplied by `yᵢ yⱼ`, is
  anti-conservative (`paper_fallback_anticonservative`). `bipex.erl_variance` implemented
  that form: with two identical rows, `y₀ = x` and `y₁ = −x`, it had `E[V̂] = −0.5` while
  `Var τ̂ = 0`. **Fixed 2026-09-29**: the degenerate-pair term is now `½(ĉᵢᵢ + ĉⱼⱼ)`, each unit's
  own diagonal estimator, which is conservative (`varHat'_conservative`). The exact excess
  (`E_varHat'_sub`) is checked by enumeration in `test_exact_lean.py`. Re-running the synthetic
  study left the point estimates unchanged and widened some CIs by 0–5%.
- **Prop 5.2, rate**: each bad pair adds up to `M²(d_out(i)+d_out(j))/(p(1−p))`
  (`excess_le_cluster`), and this is attained up to a constant (`excess_tight`: `2M² d/(p(1−p))`
  for equal weights). So the repaired fallback's bias is `O(|𝓔| d_out/n)`.
  **Corrected 2026-12-21:** the printed fallback does have bias `O(|𝓔|/n)` under cluster designs
  (`fallback_excess_le_cluster`), so the paper's rate is right.
- **Thm 4.2**: the finite bound sharpens to `κ d_D d_O · M² d_O/(p(1−p)) / n`, which is
  `O(d_div d_out²/n)` instead of `O(d_div d_out³/n)` (`mse_le`). It uses `E τ̂ᵢ² ≤ M²/Var xᵢ` in
  place of the sup-norm bound.
- Not checked: the Cor 5.3 vs Thm 4.3 exponent swap (neither is formalized).

## Paper errors to confirm in Lean (original list)

Found while reading the source. Each gets a numeric check before we claim it:

1. **App. B.1 `b_ii` sign.** Already known and handled in `bipex`. B2 proves the
   corrected formula.
2. **Prop 7.1 / (eq. corr-clustering-weights).** The main-text sums run
   `k = 1..m`; they should run over the n outcome units (the appendix has it
   right). The main-text objective reuses `i` as the inner index
   (`∑_i [Var xᵢ − φ ∑_{i≠j} …]`).
3. **Prop 7.1's proof.** It says `Cov(z)` has in-cluster entries `1/2`. They are
   `p(1−p)`, so the equivalence holds only up to the factor `p(1−p)`. That is
   harmless for the argmax, but the stated identity is off by that factor.
4. **Prop C.3 (Corr-Clust vs CS).** `w_out = min{0, ω}` is non-positive, yet the
   proof calls it non-negative, and `ω = ω⁺ + ω⁻` should be `ω⁺ − ω⁻`. The
   correct statement uses `w_out = −min{0, ω}`.
5. **Prop C.2.** It takes the expectation over `z ∈ {±1}^m`, while
   Exposure-Design uses `{0,1}` with probability p. It still holds, but only up
   to an affine change of variables. State it for the `{0,1}` design.
6. **§7.1 A/A MSE.** `∑_{i=1}^m` should run to n.
7. **Prop 5.2.** `𝓔` is defined with `det(Σ_ii)` where `Σ_ij` is meant, and
   `R'_jj(xᵢ, xⱼ)` should read `R'_jj(xⱼ, xⱼ)`. The claimed excess
   `O(|𝓔|/n)` looks like it drops a `d_out` factor: `E[τ̂ᵢ²] ≤ M²/Var xᵢ`,
   which can be as large as `M² d_out/(p(1−p))`. B5 proves the explicit bound
   and settles this. **Suspected, not confirmed.**
8. **Cor 5.3.** It uses `d_out⁴ d_div¹⁰`, while Thm 4.3 has `d_div⁴ d_out¹⁰`.
   Probably a transposition. Not formalized; I'll note it only.

## Order and checkpoints

B0–B2 first. They are the core claim (exact unbiasedness of both estimators)
and need no cluster structure. Then B3–B4, then B5–B6. After each milestone:
build sorry-free, run `#print axioms` (std only), add pytest mirrors, and do a
review pass on the diff against this plan.

## Decisions for the owner

- Scope: B0–B6 as above, or also B7–B9 (the asymptotic results)?
- Location: `bipartite-experiments/lean/` on a new `bipartite-experiments`
  branch/worktree (the project currently lives on `main`)?
