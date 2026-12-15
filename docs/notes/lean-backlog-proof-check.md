# Proof check: Lean backlog (M5–M7, M10, M11, asymmetric `u_n`)

**Date:** 2026-09-29
**Files:** `lean/ClusterSel/{SnipeVariance,AsymUncovered,CPM,RuleOfThumb,BiasAwarePower,SDPIdentities}.lean`.
All results are `sorry`-free and use only `propext`, `Classical.choice` and `Quot.sound`.
Every statement has an exact-enumeration (or, for M6, grid) mirror in `tests/test_exact_*.py`.

Nothing claimed in the notes turned out false. Four points are worth knowing.

## 1. M11 needs a hypothesis M4 didn't: uncorrelated cluster effects

`E_var_snipeHat_re` proves `clustersel.estimators.cluster_linear_variance_re` exactly:

```
σ²/(n p(1−p)) · [(1−ρ) M₁ + ρ M₂] + m² Σ_c |R_c|² / (n² p(1−p))
```

It holds under two conditions:

- **No treatment effect on the outcomes that enter the formula.** The design variance
  `(1/n²) Σ_c (Σ_{i∈R_c} yᵢ)² / (p(1−p))` (`var_snipeHat_noEffect`) is exact only when `y`
  doesn't depend on assignment. This is how `select` uses it (residualized validation
  outcomes, the sharp null).
- **Cluster effects uncorrelated across clusters** (`hu`), besides M4's moment conditions.
  M4 (Horvitz–Thompson) never needed this: each HT cluster term involves only its own
  cluster's effect. A SNIPE term for cluster `c` sums the outcomes of every unit that
  *sees* `c`, which mixes effects from several clusters.

`test_correlated_cluster_effects_break_snipe_but_not_ht` shows the second condition is
real: a common shock across clusters leaves the HT formula exact and breaks the SNIPE
one. In practice this means period-level shocks (a holiday, an outage) must be removed
before `variance="re"` is trusted for SNIPE rows. The docstring's "cluster random
effects" usually implies independence, but it is worth saying.

## 2. Asymmetric spillovers: one formula for M3, M8 and M9

`asym_uncovered_bias`: SNIPE analyzed on any graph `Ga`, under the linear model on `Gv`
with treated and control spillovers `φ₁, φ₀`, has bias

```
(φ₁ − φ₀)(2p − 1) · b_n(Gv)  −  (p φ₁ + (1 − p) φ₀) · u_n(Gv, Ga)
```

Per unit, a true neighbor in the unit's own cluster is fully credited; one in another
cluster the analysis sees contributes `2p` of the `φ₁ − φ₀` gap; one the analysis misses
contributes `p` of that gap and none of `φ₀`.

- `Ga = Gv` gives M8, `φ₁ = φ₀` gives M9, and the empty `Ga` gives M3's
  `−(φ₁(1−p) + φ₀p) b_n`.
- The `u_n` coefficient is `pφ₁ + (1−p)φ₀`, the *mirror* of HT's `φ₁(1−p) + φ₀p`.
  At `p = ½` both are the average spillover.
- At `p = ½` the `b_n` term vanishes, so `−φ̄ u_n` with `φ̄ = (φ₀ + φ₁)/2` is exact for
  every analysis graph. For `p ≠ ½`, `select` would need both `b_n` and `u_n`.
- The formula holds when `Ga` contains edges that aren't in `Gv` (tested with a spurious
  edge).

## 3. M10: the linearized objective is a CPM, but the linearization is a minorant

`linObjective_eq_cpm` and `linObjective_le_iff_cpmQ_le` confirm the brainstorm's
reduction exactly (unweighted graph, clamped degrees): minimizing
`F_lin = φ²(2b₀ b_n − b₀²) + variance` over clusterings is maximizing the CPM quality
`Σ_{i<j same}(a'_ij − γ*)` with `γ* = ρσ²/(n p(1−p) φ² b₀)`.

But `F = F_lin + φ²(b_n − b₀)²` (`designObjective_eq_lin_add`): the tangent is a lower
bound on `F`, not an upper one. So successive linearization is not a descent method.
`test_cpm_step_can_increase_the_design_objective` has a 6-unit graph where the exact CPM
optimum at `γ*(b₀)` overshoots to singletons and raises `F` by 0.07. `cpm_fixed_point`
already keeps the best iterate rather than the last one, which is the right response.

## 4. M5 and M7

- **M5.** `rule_of_thumb_iff` is the exact comparison
  `(λφ̄²/ψ̄)(1 − b_n²) ≥ Σ n_k²/n² − 1/n`. `rule_of_thumb_paper` proves the paper's
  Theorem 3.4 as a corollary. `rule_of_thumb_paper_iff` shows the paper's
  condition is exactly `Σ n_k²/n² ≤ (λφ̄²/ψ̄)(1 − b_n²)`, and `rule_of_thumb_band` that
  for any clustering on the band `Σ n_k²/n² − 1/n ≤ (λφ̄²/ψ̄)(1 − b_n²) < Σ n_k²/n²` the
  Bernoulli design is worse yet the paper's condition fails (tested with `0 < b_n < 1`).
  `rule_of_thumb_paper_not_necessary` is only a degenerate witness (Bernoulli compared
  with itself, where `1 − b_n² = 0`). Table 1 is reproduced in `test_exact_rule_of_thumb.py`.
- **M7.** Only the trace identities and the 2×2 PSD constraint are formalized, plus the
  fixed-clustering core of Theorem 4.1 (`sdp_program_value`). The SDP relaxation and its
  certificate stay out of scope.
- **M6** needed no corrections. `cover_strictAntiOn` compares the Gaussian density on
  `[z − r', z − r]` with its reflection `[−z − r', −z − r]`; the rest follows from
  `Φ(−t) = 1 − Φ(t)`.
