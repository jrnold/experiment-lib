# Proof check: Leung (2022), "Rate-optimal cluster-randomized designs for spatial interference"

**Date:** 2026-09-29
**Source:** *Annals of Statistics* 50(5):3064–3087, DOI 10.1214/22-AOS2224.

- The arXiv version is 2111.04219 v4. I read its LaTeX (main text and Appendix B).
- The supplement (proofs of Theorems 2 and 4) is appended to the arXiv PDF, and I
  read it there.
- Project Euclid's PDF isn't reachable by automated fetch; the arXiv v4 text matches
  the published theorem numbering.

**Method.**

- **Read by hand:** every proof.
- **Numerical checks:** in the scratchpad and in `tests/test_exact_leung.py` (exact
  enumeration).
- **Lean (M13):** `ExperimentLib/Papers/Leung2022/*.lean` and
  `ExperimentLib/Deps/*`. The
  dependency theorems were missing from Mathlib and Causalean, so they are
  formalized here:
  - a growing-degree Stein CLT;
  - the Harris inequality for Bernoulli(p) coins;
  - separated-point counting in ℝ² (Jenish–Prucha Lemma A.1);
  - Ibragimov's covariance inequality for α-mixing (Theorem SA).

## Summary

  | Result                                               | Verdict                                                                                            | Lean                                                                                                                                      |
  | ---------------------------------------------------- | -------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------- |
  | Proposition 1 (Cliff–Ord ⇒ Assumption 3)             | Correct                                                                                            | `interference_cliffOrd`, `summable_rate`                                                                                                  |
  | Remark 3 (at most 4 clusters, overlap)               | Correct                                                                                            | `card_cells_near_le_four`, `E_T1`, `E_T0`                                                                                                 |
  | Theorem 1, bias `≲ ψ(rₙ/2)`                          | Correct (constant 2)                                                                               | `abs_bias_expHat_le`; grid: `expHat_bias_var_le`                                                                                              |
  | Theorem 1, variance `≲ 1/mₙ`                         | Correct                                                                                            | `var_expHat_le`, `expHat_bias_var_le`, `rate_of_bound`                                                                                        |
  | Lemma B.1 (`[B] ≲ (n mₙ)^{-1/2}`)                    | Correct, with a minor slip in step 1 (finding 3)                                                   | `abs_termB_le_sqrt` (rate, explicit constant), `abs_termB_le_grid`; step 1 corrected: `abs_Cov_expZ_le_disjoint`; witness: `abs_termB_le_sqrt_witness` |
  | Section 3.2 (design examples)                        | Correct                                                                                            | `worstCase_mse_*`, `untrimmed_mse_*`                                                                                                      |
  | Theorem 2 (lower bound)                              | **The proof's construction violates Assumption 3**; the theorem holds with a repaired construction | `gate_interference_lower`; repaired: `ringOut_bias_var_ge`, `ringOut_bias_var_ge_powerLaw`                                                          |
  | Theorem 3 (CLT)                                      | Correct                                                                                            | `expHat_clt`, `var_sum_remZ_grid_le`, `var_sum_remZ_bound_le`; satisfiable: `expHat_clt_witness` (statement repaired 2026-10-01, see finding 6) |
  | Ross (2011) Thm 3.6 as quoted                        | Typo: `W = ∑Xᵢ/σ²` should be `/σ`                                                                  | growing-degree version: `Core/Probability/GrowingDegreeCLT.lean`                                                                                      |
  | Section 7, eq. (A.1) kernel bounds                   | **Upper bandwidth `2rₙ + κₙ` is wrong**; it should be `3rₙ`                                        | `dep_dist_counterexample`, `dist_lt_of_dep`                                                                                               |
  | Theorem 4 (variance estimator)                       | Correct                                                                                            | `sigmaHat_consistent`, `sigmaHat_bound`, `var_G_le`; satisfiable: `sigmaHat_consistent_witness` (statement repaired 2026-10-01, see finding 6)      |
  | Theorem SA (Section 7, `Rₙ = o_p(1)` under α-mixing) | Correct conclusion, under weaker conditions; a harmless centering slip and two typos               | `tendsto_prob_biasR_of_mixing`, `tendsto_prob_biasR_of_separated`, `integral_hac_eq_of_cover`, `var_hac_le`; Ibragimov: PaperLib, via `abs_cov_comp_le_of_mixing`                 |
  | Theorem SA(a) (`E σ̃̂² → σ̃²`)                          | **Omitted hypothesis; false as printed**: needs `κₙ → ∞` (`mₙ = o(n)`), not just `mₙ → ∞` (finding 7)                    | counterexample: `hac_unbiased_fails_of_fixed_kappa`; repaired, under α-mixing: `tendsto_integral_hac_of_mixing`; witness: `tendsto_integral_hac_of_mixing_witness` |
  | Eq. (nointer) (`Rₙ = (1/n)∑(τᵢ − τ̄)²` without interference) | Correct                                                                                     | `leung_nointer`                                                                                                                           |
  | Remark "Necessity of rate condition" (`8s` lattice points) | Correct                                                                                       | `card_sphere`, `card_box`, `card_sphere_inter_le`                                                                                         |

## Findings

### 1. The Theorem 2 construction violates Assumption 3

**The supplement's construction** is
`Yᵢ(d) = (∏_{j∈Q(i, rₙ/2)} dⱼ) · ∑ₛ |ψ'(s)| · (treated share at distance s)`.

**The flawed step.** To verify Assumption 3 the supplement writes: "If it is not the
case that dⱼ = 1 for all j ∈ Q(i, rₙ/2), then |Yᵢ(d) − Yᵢ(d′)| = 0." That holds only
when `s ≥ rₙ/2`.

- For `s < rₙ/2`, `d` and `d′` can agree on `N(i, s)` and still differ at a unit
  inside the gate `Q(i, rₙ/2)`.
- Then `|Yᵢ(d) − Yᵢ(d′)| = Yᵢ(1) = ∑ₜ |ψ'(t)|`, a constant that doesn't depend on `n`.

**Numerically** (`γ = 3`, `rₙ = 8`), flipping one unit at distance `s + 1` moves
`Yᵢ` by 0.247, against `ψ(2) = 0.125` and `ψ(3) = 0.037`.

**Why no ψ can work.** `rₙ → ∞` whenever `mₙ = o(n)`, so Assumption 3 would need
`ψ(s) ≥ 0.247` for every `s`, which contradicts `∑ s ψ(s) < ∞`. Lean has both halves:
`gate_interference_lower` and `not_summable_of_const_le`.

**The repair.**

- Drop the gate. Use the linear outcome `linB` with
  `B_ij = w_{ρ(i,j)} / |ring|` and `w_t = ψ(t) − ψ(t+1)`, which satisfies Assumption 3
  with ψ itself (`interference_linB`: the tail mass telescopes).
- For the variance lower bound, add a constant outcome.

With the repair:

- **Bias.** The exact bias is `−(1/n) ∑ᵢ ∑_{j: C(j) ∉ Γᵢ} Bᵢⱼ` (`bias_expHat_linB`,
  checked to 12 digits by enumeration), which is `≳ ψ(1.5 rₙ)` from interior units.
- **Variance.** For `1 + ε·linB`, Harris gives nonnegative covariances, so the
  variance is `≳ 1/m`.

The Lean proof of the repaired theorem is in `LeungLowerBound.lean`.

- **`ringOut_bias_var_ge`.** On the lattice `{0,…,L−1}²` with `L = 2rk` (so `m = k²` clusters),
  with `ψ ≥ 0` antitone and `∑ (s+1)ψ(s/6) ≤ Sψ`, the outcome
  `Yᵢ(d) = 1 + ε ∑ⱼ Bᵢⱼ dⱼ` has these properties, for an explicit `ε ∈ (0, 1]`
  depending only on `p, ψ(0), Sψ`:
  - it satisfies Assumption 1 (`|Y| ≤ 1 + ψ(0)`) and Assumption 3 with `ψ`;
  - `|bias| ≥ (ε/4)(ψ(⌈3r/2⌉) − ψ(rk + 1))`;
  - `Var θ̂ ≥ 1/(64 p(1−p) k²)`.
- **How the variance bound is proved.** Harris applied to the constant part, plus a
  subtraction bound `Var(X + εL) ≥ Var X/2 − ε² Var L`, with `Var L` bounded by
  `expHat_bias_var_le`.
- **`ringOut_bias_var_ge_powerLaw`.** For Leung's `ψ(s) = min(s^{−γ}, 1/2)`, `γ > 2`, `r ≥ 4`,
  `k ≥ 2`, the bias bound becomes a positive constant times `ψ(1.5 r)`, which is exactly
  the paper's `≳ ψ(1.5 rₙ)`.

### 2. Eq. (A.1)'s upper bandwidth

Section 7 sandwiches the dependency kernel as
`1{ρ ≤ κₙ} ≤ Aᵢⱼ ≤ 1{ρ ≤ 2rₙ + κₙ}`.

- **The lower bound is right.**
- **The upper bound is not.** Unit `i` can be `κ` outside one side of a cluster and
  `j` `κ` outside the other. Then `ρ(i,j)` approaches `2κ + 2r = 3r`. With `r = 4`:
  `ρ = 11 > 10 = 2r + κ`. Enumeration on `r = 6` finds 17 > 15.
- The proof of Theorem 3 uses the correct `3rₙ`.
- **Only a constant changes:** the bandwidth stays of order `rₙ`, which is all Theorem
  SA uses.

### 3. Lemma B.1, step 1

**The slip.** The covariance bound is stated as `c ψ(max{t, κₙ})` with `t` the
distance from `i` to its cluster boundary. But the `Cov(Xᵢ, Rⱼ)` term is controlled by
`ψ(max{tⱼ, κₙ})`, not `tᵢ`.

**Why it's harmless.** The subsequent double sum is symmetric in `i, j`, so the bound
holds with `tᵢ` and `tⱼ` summed.

**What the formal proof does.** It avoids contour sums altogether:

- **Near pairs** (`ρ < 2κ + D`) get the crude bound `2(W·Y)²`.
- **Far pairs** use `L^∞` approximations `E[Zᵢ | Fᵢ(a)]` with `a = (ρ − D)/2`
  (`abs_Cov_le_of_approx`).
- That gives `Var(θ̂) ≲ r²/n + 1/n ≍ 1/m`, which is Theorem 1.

**What is lost.** Leung's sharper `[B] ≲ (n m)^{-1/2}` isn't needed for Theorem 1. Nor
is it needed for Theorem 3's step 1, where the crude bounds already give
`e_n ≤ C ψ(rₙ/2)² + C′ mₙ/n → 0` (`var_sum_remZ_bound_le`).

**Lemma B.1 in full (2026-12-09, `LeungLemmaB1.lean`).** The sharper bound is now proved,
with the step-1 slip corrected.

- `var_expHat_eq_termA_add_termB` splits `Var(θ̂)` as in eq. (AB): `[A]` sums over pairs whose
  watched clusters meet (`j ∈ Λᵢ`, `Aᵢⱼ = 1`), and `[B]` over pairs whose watched clusters are
  disjoint (`j ∉ Λᵢ`, `Aᵢⱼ = 0`). Lemma B.1 bounds `[B]` (Lean's `termB`).
- **Step 1, corrected (`abs_Cov_expZ_le_disjoint`).** For a pair with disjoint watched
  clusters, `|Cov(Zᵢ, Zⱼ)| ≤ K (ψ(max{κ, tᵢ}) + ψ(max{κ, tⱼ}))` with
  `K = 2W₄²(2Y + Ψ₀)`, `W₄ = 1/p⁴ + 1/(1−p)⁴` and `tᵢ` the depth of `i` inside its cell. Both
  depths appear, as finding 3 says. Far pairs get `K ψ((ρ − D)/2)` (`abs_Cov_expZ_le_far`).
- **Step 2, the contour sum (`sum_psi_depth_le`).** `∑ᵢ ψ(depth(i)) ≤ |cells| · c(r + 1)(2Ψ₀ + Sψ)`
  with `c = 4(1/ρ₀ + 1)(2/ρ₀ + 1)` and `Sψ ≥ ∑ₛ (s + 1) ψ(s/6)`. Units at depth in
  `[s, s+1)` lie in an annulus about the cell centre, which holds `≤ c(s+1)` separated points.
- **Rate (`abs_termB_le_sqrt`).** If `m ≤ n`, `1 ≤ r`, `r² ≤ c₀ n/m` and the grid has at most `m`
  cells, then
  `|[B]| ≤ (2 · 2Kc(2Ψ₀ + Sψ)(6/ρ₀ + 1)² c₀^{3/2} + K c Sψ) / √(n m)`.
  The factor `(6/ρ₀ + 1)²` counts the units within `3r` of a unit (`card_near_le`).
- **Witness (`abs_termB_le_sqrt_witness`).** On the `(16 · 2^q)²` lattice with `r = 2`,
  `m = (4 · 2^q)²` and `c₀ = 1/4`, every hypothesis holds for the spillover outcomes
  `Yᵢ(d) = d_{partner(i)}`. Partners are 8 apart, beyond the exposure radius `κ = 1`. The
  interference bound is `ψ(s) = 1[s < 8]`, so `ψ(0) = 1 > 0` as Assumption 3 requires,
  `Ψ₀ = 1` and `Sψ = 1176`. `μD_interferes` shows that fixing every treatment within 7 of `i`
  does not fix `Yᵢ`.
  - An earlier witness (`Yᵢ(d) = dᵢ`, `ψ(s) = 1[s < 0]`) was vacuous. It had `ψ(0) = 0`, against
    Assumption 3. Each `Zᵢ` then depended only on `i`'s watched clusters, so `[B] = 0`
    identically. The test also summed the meeting pairs, which is `[A]`.
  - `test_lemmaB1_witness_grid` enumerates all `2^16` cluster assignments at `q = 0` with
    `p = 1/2`. It checks that `[A] + [B] = Var(θ̂)` and that `[B]`, the sum over pairs with
    `Aᵢⱼ = 0`, is `70/1024 ≈ 0.068 > 0`. It also checks that `[B]` is within the Lean bound.
    The bound's constant is loose: about `6.9 × 10⁷`.
  - `[B] ≠ 0` is checked in Python only. The Lean witness proves the hypotheses and the bound.

### 4. Smaller points

- **Ross (2011) Thm 3.6 is quoted with `W = ∑Xᵢ/σ²`.** It should be `∑Xᵢ/σ`.
- **Theorem 3's CLT uses a dependency graph of degree `≍ n/mₙ`.** The CLT in
  Causalean assumed bounded degree. `Core/Probability/GrowingDegreeCLT.lean` proves the Ross-type
  bound `Var(∑ XᵢTᵢ) ≤ 8Ψ³NB⁴`. With Leung's scaling (`Ψ ≍ n/m`, `B ≍ √m/n`) this is
  `≍ 1/m`, so the CLT holds for every `mₙ → ∞`, including `n^{2/3}`. Causalean's
  cruder `Ψ⁵` bound would have required `mₙ ≫ n^{2/3}`.
- **Non-degeneracy form.** `expHat_clt` and `sigmaHat_consistent` assume
  non-degeneracy as `sd(√m (1/n) ∑ Xᵢ) ≥ σmin` for all large `n`
  (`∀ᶠ n in atTop`), for the conditional-expectation part. Leung assumes
  `liminf σₙ > 0`. The two are equivalent up to finitely many `n`, since
  `|σₙ − σ̃ₙ| ≤ √eₙ → 0`, which the formal proof establishes. Until 2026-10-01 the
  hypothesis read "for every `n`", which made both theorems vacuous (finding 6).
- **Supplement Theorem 2, check of Assumption 3.** The sum starts at `t = max{s, rₙ/2}`
  but should start at `t > s`. This is secondary to finding 1.

### 6. Our own error: `expHat_clt` and `sigmaHat_consistent` were vacuous

**The bug.** This was an error in the formal statements, not in the paper.

- The statements had `hcard : ∀ n, card (U n) = n` together with
  `hσ : ∀ n, σmin ≤ sd(kₙ ∑ Xᵢ)` and `0 < σmin`.
- At `n = 0` there are no units. The sum is empty, its variance is 0, and `hσ 0` says
  `σmin ≤ 0`. So the hypotheses were inconsistent, and both theorems held vacuously.
- The dependency `Deps.stein_cdf_clt_of_depGraph_leung` had the same flaw. With `n`
  summands at stage `n`, `hvar : ∀ n, E[(∑ Xᵢ)²] = 1` fails at `n = 0`.
- fix-jw-upper found it. The inconsistency is confirmed by a Lean proof of `False` from
  the old hypotheses (scratch file).

**The fix** (authorized change of statement).

- The non-degeneracy hypotheses `hσ` (both theorems) and `hvar` (Stein lemma) now hold
  eventually (`∀ᶠ n in atTop`). That is Leung's own `liminf σₙ > 0`.
- The Stein lemma applies the growing-degree CLT to the shifted stages `n + N`.
- `expHat_clt` standardizes by `max(σ'ₙ, σmin)`, which equals `σ'ₙ` eventually.
- The helper `cdf_tendsto_of_decomp` now takes an eventual hypothesis too.
- No other hypothesis or conclusion changed.

**Satisfiability is now checked in Lean** (`LeungWitness.lean`).

- **The model.** Units `Fin n`, each its own cluster with `Γᵢ = {i}`, `Mₙ = n + 1`, and
  no interference: `Yᵢ(d) = 1[dᵢ]`.
- **What holds.** The remainder is zero, and `Var(kₙ ∑ Xᵢ) = ((n+1)/n)(1−p)/p`.
- **Result.** `expHat_clt_witness` and `sigmaHat_consistent_witness` apply the theorems
  to this model with every hypothesis discharged. For Theorem 4 that means `εₙ = 0` and
  `V = 2(1−p)/p`.

**Audit of the other M13 statements.**

- **Not sequence-indexed:** `ringOut_bias_var_ge` and `ringOut_bias_var_ge_powerLaw` (concrete
  constructions; for example `ψ ≡ 0`, or `r = 4, k = 2`), `rate_of_bound`,
  `var_sum_remZ_bound_le`, `var_sum_remZ_grid_le` and `expHat_bias_var_le`. Each has fixed parameters
  with satisfiable hypotheses.
- **Theorem SA (`tendsto_prob_biasR_of_separated*`):** `hcard` is harmless here, since every
  `n`-indexed hypothesis is universally quantified over units, or is a bound that holds
  at `n = 0`. Constant potential outcomes satisfy them all, including independence and
  mixing.

### 5. Theorem SA: the bias term vanishes

**The claim.** Section 7 makes the potential outcomes random and writes
`Z̃ᵢ = E[Zᵢ | potential outcomes]`. Under Assumptions SA.1 (α-mixing of `Z̃`, with
`ᾱ(u,v,r) ≤ (u+v)^ς α̂(r)` and `∑ r^{2ς+1} α̂(r) < ∞`) and SA.2 (a common mean, and a
limit for `Var(n^{-1/2} ∑ Z̃ᵢ)`), with `mₙ → ∞`, it claims:

- (a) `E σ̃̂² → σ̃²`;
- (b) `Var σ̃̂² = O(n²/m³)`;
- hence `Rₙ = (m/n) σ̃̂² = o_p(1)`.

The proof applies Jenish's (2016) spatial-HAC Theorem 4 wholesale.

**What the formal proof does instead.** It skips HAC theory and bounds `E[Rₙ²]` directly.

- **Exact algebra (`sum_centered_eq`).** Theorem 4's `Rₙ` centers at the sample mean
  `Z̃̄`. It is exactly the quadratic form `(m/n²) ∑ᵢⱼ wᵢⱼ XᵢXⱼ` in `Xᵢ = Z̃ᵢ − ν`, with
  centered weights `wᵢⱼ = Aᵢⱼ − rᵢ/n − cⱼ/n + T/n²`. So `|wᵢⱼ| ≤ Aᵢⱼ + 3Δ_A/n`.
- **Second moment (`integral_quadForm_sq_le`).** `E[(∑ wXX)²] ≤ ∑ |w||w| β + (∑ |w| γ)²`,
  where `β` bounds the fourth-order covariances `Cov(XᵢXⱼ, XₖXₗ)` and `γ` bounds `E[XᵢXⱼ]`.
- **Mixing gives `β` and `γ`.** By Ibragimov's inequality,
  `|Cov(XᵢXⱼ, XₖXₗ)| ≤ 4 α({i,j},{k,l}) B⁴` (`abs_cov4_le_of_mixing`). Mathlib has no
  mixing theory; PaperLib's `abs_covariance_le_four_mul_alphaMixing` proves `|Cov(f, g)| ≤ 4αFG`
  for bounded `f, g` measurable for σ-algebras with α-mixing coefficient `α`, and
  `abs_cov_comp_le_of_mixing` applies it to the σ-algebras generated by `(Zᵢ, Zⱼ)` and
  `(Zₖ, Zₗ)`. (An earlier in-repo proof, `Core/Probability/Ibragimov.lean`, used a discrete
  layer-cake argument; it was removed 2026-12-09.) Equality holds for a fair sign, `f = g = ±1`.
- **Counting.** `sum_quad_decay_le` gives `≤ 4 n a² Λ`, where `Λ = supₓ ∑ₖ α̃(ρ(x, k))`.
  On a `ρ₀`-separated set, `Λ ≤ 4(1/ρ₀ + 1)(2/ρ₀ + 1) ∑ₛ (s+1) α̃(s)` (`decay_sum_le`,
  annulus counts).
- **Result (`integral_biasR_sq_le_of_mixing`).**
  `E[Rₙ²] ≤ (2W₄Y)⁴ (256 c² Λ/n + 256 ((m + 3c) Λ/n)²)` when the rows of `A` sum to at
  most `c n/m`. Chebyshev then gives `tendsto_prob_biasR_of_mixing`: `Rₙ → 0` in probability
  whenever `mₙ/n → 0`.
- **Finite-range dependence (`tendsto_prob_biasR_of_separated`, `tendsto_prob_biasR_of_depGraph`).** Pairs are
  independent once all cross distances exceed `h`. This is proved separately via
  `IndepFun`, with constants `128, 1` and `Δ ≤ (2h/ρ₀ + 1)²`.

**Hypotheses compared with the paper's.**

  | Paper                                                     | Formal version                                                                                                                                                                        |
  | --------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
  | SA.1: mixing over sets of any size, `∑ r^{2ς+1} α̂(r) < ∞` | Mixing over pairs only, with `α̃(r) ≥ ᾱ(2,2,r)` nonincreasing and `∑ (s+1) α̃(s) < ∞`. SA.1 implies this, taking `α̃(r) = ᾱ(2,2,r) ≤ 4^ς α̂(r)`, since `s ≤ s^{2ς+1}`. `ς` plays no role. |
  | SA.2(a): common mean                                      | Same (`hν`). It is necessary: with a deterministic smooth `τᵢ` and `m = 64`, `Rₙ ≈ 1.4` on grids of both 1,024 and 4,096 units (`test_superpop_bias_term_vanishes_monte_carlo`).      |
  | SA.2(b): `Var(n^{-1/2}∑Z̃) → σ̃²`                           | Not needed for `Rₙ → 0`.                                                                                                                                                              |
  | `mₙ → ∞`                                                  | Not needed. `mₙ/n → 0` is needed, and Theorem 4 already assumes it.                                                                                                                   |
  | Assumptions 1–2, Remark 3                                 | Bounded outcomes `\|μ\| ≤ Y`, `ρ₀`-separated units, `\|Γᵢ\| ≤ 4`, and rows of `A` summing to at most `c n/m`, as in `sigmaHat_consistent`.                                                 |
  | Near-epoch dependence (mentioned)                         | Not covered.                                                                                                                                                                          |

**Parts (a) and (b), for the `ν`-centered statistic.** These are proved under
finite-range dependence.

- **(a) (`integral_hac_eq_of_cover`).** Once `A` covers every dependent pair, `E σ̃̂²` equals
  `Var(n^{-1/2} ∑ Z̃ᵢ)` exactly, not just in the limit. That holds once `κₙ ≥ h`, by the
  lower sandwich in (A.1).
- **(b) (`var_hac_le`).** `Var σ̃̂² ≤ 8 (2W₄Y)⁴ c² Δ n/m²`, which is `O(n/m²)`. This
  is sharper than the paper's `O(n²/m³)` because `m ≤ n`. The paper's bound comes from
  Jenish's generic `β^{3d}/n` and is conservative, not wrong.
- **Under mixing,** the same calculation gives `Var σ̃̂² ≤ 16 B⁴ c² Λ n/m² = O(n/m²)`.
  That bound is not formalized separately.

**Findings in Section 7.**

- **Centering slip (harmless).**
  - Theorem 4 defines `Rₙ` with `E[Zᵢ] − E[Z̄]`. Given the outcomes, that is
    `Z̃ᵢ − Z̃̄`, centered at the sample mean.
  - Section 7 rewrites it as `(m/n) σ̃̂²` with `σ̃̂²` centered at `E[Z̃̄]`, the population
    mean. That is not an identity. For symmetric `A`, with `Xᵢ = Z̃ᵢ − ν`, row sums `sᵢ`
    and `T = ∑ sᵢ`, the two differ by `(m/n²)(−2 X̄ ∑ᵢ sᵢXᵢ + X̄² T)`.
  - The formal proof handles the sample-centered `Rₙ` directly through the `centW`
    weights, so the conclusion stands.
- **Typos.**
  - The display defining `σ̃̂²` has `(Z̃ᵢ − ·)(Z̃ᵢ − ·)`. The second factor should be `Z̃ⱼ`.
  - Part (b) is stated for `var(σ̃̂)`. It should be `var(σ̃̂²)`.
- **Bandwidth.** The proof takes `βₙ = 2rₙ + κₙ` from the wrong upper bound in (A.1)
  (finding 2). Only constants change.
- **Missing hypothesis in (a).** Part (a) needs the kernel bandwidth `κₙ` to diverge, that
  is `mₙ = o(n)`, not just `mₙ → ∞`. With bounded clusters (`mₙ = n/4`), `A` has bounded
  reach. Under general mixing, `E σ̃̂²` then misses the long-range covariances. Finding 7
  proves a counterexample and the repaired limit statement.

**Python checks** (`tests/test_exact_leung.py`):

- `test_superpop_centering_identity`;
- `test_superpop_second_moment_finite_range`, by exact enumeration of a finite-range
  process on a line: the covariances vanish off near quadruples, and the
  `E[Rₙ²]` bound holds with Lean's constants;
- `test_superpop_parts_a_b`;
- `test_ibragimov_covariance_inequality`, on random laws, including the equality case;
- `test_superpop_conditional_mean_is_local_effect`, which checks `Z̃ᵢ = τᵢ` by enumerating
  all 2¹⁶ assignments;
- `test_superpop_bias_term_vanishes_monte_carlo`: `E[Rₙ²]` falls by 16 when `m/n` falls
  by 4, and `Rₙ` stays of order one without mean homogeneity.

### 7. Theorem SA(a) omits the hypothesis `κₙ → ∞` (2026-12-09)

**The statement.** Theorem SA assumes Assumptions 1, 2, SA.1, SA.2 and `mₙ → ∞`, and part
(a) concludes `E σ̃̂² → σ̃²`. I re-read the LaTeX (Section 7, `\begin{theorem}[SA]` and its
proof). The proof cites Step 2 of Jenish's (2016) Theorem 4, which needs the HAC bandwidth to
diverge. The theorem doesn't assume that: on the grid the kernel's reach is `κₙ = rₙ/2`,
and `mₙ → ∞` allows `rₙ` to stay bounded.

**Where the proof needs it.** The proof says Jenish's `a_{r,n} = max_{ρ(i,j) ∈ [r, r+1]} |Aᵢⱼ − 1|`
"is in fact exactly zero for `n` sufficiently large due to (Asw)". The lower bound in (Asw) is
`1{ρ(i,j) ≤ κₙ}`, so that claim needs `κₙ → ∞`.

**Rating: an omitted hypothesis.** The theorem as printed is false, because it allows
bounded `rₙ` and so `mₙ ≍ n`. But the paper evidently intends `mₙ = o(n)`: Theorem 4
assumes it, and the surrounding discussion uses `mₙ = n^{2/3}`. Adding that one hypothesis
repairs the result.

**Counterexample (`hac_unbiased_fails_of_fixed_kappa`, `LeungSuperpopReach.lean`).**

- Units are the lattice points `(x + ½, y + ½)`, `0 ≤ x, y < 16 · 2^q`, so `n = (16 · 2^q)²`
  and `ρ₀ = 1`. They lie in a sup-ball of radius `Rₙ` with `Rₙ/√n = 1/2`
  (`pos_mem_region`, `region_ratio`).
- The grid radius is `r = 2` (cells of side 4, `κ = 1`), giving `m = (4 · 2^q)² → ∞` clusters
  (`card_cells_two`).
- Outcomes are random: one fair coin per unit, and `Yᵢ(d) = dᵢ · 1[ω(rep i)]`, where `rep`
  pairs columns `x` and `x + 8` within each block of 16 columns. The conditional means are
  `Z̃ᵢ = 1[ω(rep i)]` (`condMean_R`), with common mean `1/2` (SA.2(a)).
- Units at cross distance `> 8` depend on disjoint coins and are independent
  (`indep_sets`). So SA.1 holds with `α̂(s) = 0` for `s > 8`, for sets of any size.
- `Var(n^{-1/2} ∑ Z̃ᵢ) = 1/2` at every stage (SA.2(b), `σ̃² = 1/2`).
- Partners are `8 ≥ 3r = 6` apart, so `A` never links them (`depA_partner`, via
  `dist_lt_of_dep`). Hence `E σ̃̂² = 1/4` at every stage, and `E σ̃̂² ↛ σ̃²`.

`test_reach_counterexample_moments` checks the two moments, the dependence range and
`A = 0` on partners at `q = 0`.

**Repair (`tendsto_integral_hac_of_mixing`, `LeungSuperpopMixing.lean`).** Replace `mₙ → ∞` with
`κₙ → ∞`; on the grid that is `mₙ = o(n)`, which Theorem 4 already assumes. Then
`E σ̃̂² → σ̃²` under:

- bounded outcomes, `|Γᵢ| ≤ 4`, `ρ₀`-separated units, and SA.2(a) and (b);
- α-mixing between **single** units, `|P(Z̃ᵢ ∈ S, Z̃ₖ ∈ T) − P(Z̃ᵢ ∈ S) P(Z̃ₖ ∈ T)| ≤ α̃(ρᵢₖ)`,
  with `α̃` nonincreasing and `∑ₛ (s + 1) α̃(s) < ∞` (implied by SA.1);
- the lower sandwich of (A.1): `Aᵢⱼ = 1` when `ρᵢⱼ ≤ κₙ` (`depA_gridΓ_of_dist_le` on the grid).

The proof is a finite-sample bound (`abs_sigmaTilde_sub_le`):
`|E σ̃̂² − Var(n^{-1/2} ∑ Z̃ᵢ)| ≤ 4B² c Tₙ`, with `B = 2W₄Y` and `Tₙ = ∑_{s ≥ ⌊κₙ⌋} (s + 1) α̃(s)`
the tail of the decay sum (`decay_tail_sum_le`). Each covariance comes from PaperLib's
Ibragimov inequality through `abs_cov_comp_le_of_mixing`, applied to `(Z̃ᵢ, Z̃ᵢ)` and
`(Z̃ₖ, Z̃ₖ)`. `Tₙ → 0` when `κₙ → ∞` (`tendsto_sum_nat_add`).

**Witness (`tendsto_integral_hac_of_mixing_witness`, `WitnessSuperpopMixing.lean`).** The same
paired-coin model with `r_q = q + 1` meets every hypothesis, with `α̃(s) = 1[s ≤ 8]` and
`∑ (s + 1) α̃(s) = 45`; the theorem gives `E σ̃̂² → 1/2`. `test_reach_repair_covers_partners`
checks that `E σ̃̂² = 1/2` exactly once `r ≥ 16`.

**Near-epoch dependence.** Not formalized. The paper itself only states the mixing case
(Section 7: "we only focus on mixing"; the proof sets Jenish's NED terms `H₂ₙ, H₃ₙ, H₄ₙ` to
zero). A clean NED statement would need Jenish's `L²`-NED definition on an α-mixing input
field, plus the covariance bound it implies, `|Cov(Z̃ᵢ, Z̃ₖ)| ≲ α(ρ/3) + ν(ρ/3)`. Neither is in
Mathlib or PaperLib. The finite-sample bound above uses mixing only through a summable
covariance bound, so an NED version of part (a) would follow once that covariance
inequality is proved; part (b) and `Rₙ = o_p(1)` would also need fourth-order covariance
bounds under NED.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Theorem 2 | corrected | moderate | The supplement's construction violates Assumption 3 and no `ψ` can repair it (finding 1), but the theorem holds with the repaired linear construction (`ringOut_bias_var_ge`), so the main conclusion survives: a wrong proof step. |
| Theorem SA(a) | corrected | moderate | False as printed (omitted `κₙ → ∞`, finding 7); the extension is secondary and the repair is one hypothesis the paper already assumes in Theorem 4. |
| Lemma B.1 | asStated | minor | Step 1 carries the depth of the wrong unit in one covariance term; harmless by symmetry (finding 3). |
| Eq. (A.1) | corrected | minor | The upper bandwidth `2rₙ + κₙ` should be `3rₙ`; only a constant changes (finding 2). |
| Theorem SA(b) | partialProof | nit | Typo `var(σ̃̂)` for `var(σ̃̂²)`; proved only under finite-range dependence, with a sharper rate. |
| Theorem SA | asStated | nit | Centering slip, a typo in the `σ̃̂²` display and the bandwidth carried over from (A.1); the conclusion `Rₙ = o_p(1)` stands (finding 5). |
| Theorem 3 | asStated | nit | Quotes Ross (2011) Theorem 3.6 with `∑Xᵢ/σ²` for `∑Xᵢ/σ`. |

## Relation to Viviano et al. (causal clustering, arXiv 2310.14983)

**Two ways to fight the same trade-off.** Both papers choose a clustering to trade bias
against variance under interference, but they fight bias differently.

  |              | Viviano et al.                                                  | Leung (2022)                                                                                                        |
  | ------------ | --------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------- |
  | Interference | Local, through a known graph `A`; spillover size bounded by `φ̄` | Any, decaying with distance: `ψ(s)`, with `∑ s ψ(s) < ∞`                                                            |
  | Estimator    | Horvitz–Thompson or difference in means on `Dᵢ` (no trimming)   | Horvitz–Thompson on neighborhood exposure `T_{1i}, T_{0i}` with radius `κ ≍ r` (trims to homogeneous neighborhoods) |
  | Bias         | `≤ φ̄ · bₙ` (cut share; Lemma 3.1, attained)                     | `≤ 2ψ(rₙ/2)` (Theorem 1)                                                                                            |
  | Variance     | `≈ (ξ/n²) ∑ nₖ²`                                                | `≲ 1/mₙ` (`= ∑ nₖ²/n²` for equal clusters)                                                                          |
  | Output       | A finite-sample optimal clustering of the given graph           | Rates for `mₙ` on a spatial grid                                                                                    |

**The link, formally.**

- **Both estimators are special cases of one exact bias formula.** Under the linear
  model, the exposure estimator has bias `−(1/n) ∑ᵢ ∑_{C(j) ∉ Γᵢ} Bᵢⱼ`
  (`bias_expHat_linB`).
- **Viviano's estimator is the case `Γᵢ = {C(i)}`** (`expHat_singleton`). Its bias is
  the cut mass of `B`, which is `−φ bₙ` for Viviano's linear exposure model (M12
  `bias_linB`, M3).
- **Leung widens `Γᵢ` to every cluster touching `i`'s `κ`-ball.** The remaining bias
  comes only from interference beyond `κ`. This is the same "uncovered interference"
  logic as our SNIPE result M9, where the bias is `−φ·uₙ` for the share of true
  neighbors outside the analysis graph.

**What this means for rates on a grid.**

- **Without trimming** (Viviano's estimator), bias scales like the cut share
  `bₙ ≍ 1/r`. On a 64×64 grid with the repaired decaying spillovers:
  - `r·bₙ ≈ 0.6` and `r·bias_HT ≈ −0.3`, constant across `r ∈ {2, …, 16}`;
  - Leung's `bias × r³` is roughly constant, i.e. `≍ ψ(r/2)` with `ψ ∝ s⁻³`.
  - The MSE proxy `a·m/n + b/m` is minimized at `m ≍ √n`, with RMSE `≍ n^{−1/4}`
    (`untrimmed_mse_*`).
- **With trimming** (Leung), bias is `ψ(r/2)`. Under the worst-case decay
  `ψ ≍ s^{−2}`, the proxy `(m/n)² + 1/m` is minimized at `m = (n²/2)^{1/3}`, with
  RMSE `≍ n^{−1/3}` (`worstCase_mse_*`). With exponential decay, rates approach
  `n^{−1/2}`.
- **So Leung's design is asymptotically better** than any untrimmed design, provided
  the geometry keeps the overlap penalty bounded.

**Why Viviano et al. don't use Leung's estimator.**

- Trimming costs overlap: weights `p^{−|Γᵢ|}`.
- In the plane, `|Γᵢ| ≤ 4` (Remark 3, `card_cells_near_le_four`). On social networks a
  one-hop neighborhood can touch many clusters, so `p^{−|Γᵢ|}` explodes.
- Viviano et al. say they choose difference in means "for robustness to poor overlap"
  and list non-local interference (Leung 2022a) as future work.
- Leung's recommendation of low-conductance (spectral) clusters is exactly the property
  that keeps `|Γᵢ|` small.

**Where each result sits.**

- Viviano's Lemma 3.1 worst case (bias `φ̄ bₙ`, attained) plays the same role for the
  untrimmed estimator as Leung's Theorem 2 lower bound (bias `≳ ψ(1.5 rₙ)`) does for
  the trimmed one. Both show that with bounded clusters the bias doesn't vanish. They
  are separate theorems, not one an instance of the other.
- Leung's Theorem 1 upper bound, specialized to a `K`-local model (`ψ = φ̄·1{s ≤ K}`),
  gives zero bias once `κₙ ≥ K`. That is a regime Viviano's objective can't reach with
  an untrimmed estimator.

**For clustersel.**

- **The exposure estimator belongs in the menu.** It is the analysis-side counterpart of
  choosing clusters, just as SNIPE is; its exact bias formula is `bias_expHat_linB`.
- **The selection criterion should price overlap.** Replace the variance term with
  `∑ nₖ²/n²` scaled by the exposure weights `p^{−|Γᵢ|}` computed on the validation
  graph, which is what `clusters_touching` measures.
- **Held-out scoring is well posed for the trimmed estimator.** Its bias is the
  interference mass from unwatched clusters, estimable from a validation graph exactly
  as `uₙ` is.

## Status of the formalization

- **Proved (standard axioms only):**
  - Proposition 1; Remark 3; Theorem 1, in finite-sample form and as a rate;
  - the Section 3.2 optima; Lemma B.1 step 1;
  - Theorem 3, with step 1 discharged on the grid; Theorem 4;
  - the finite-sample identity behind Theorem 4;
  - the counterexamples to eq. (A.1) and to the Theorem 2 construction;
  - dependency theorems: Stein CLT with growing degree, Harris inequality, packing
    counts.
- **Repaired Theorem 2:** `LeungLowerBound.lean` (`ringOut_bias_var_ge`,
  `ringOut_bias_var_ge_powerLaw`), standard axioms only.
- **Theorem SA:** `LeungSuperpop.lean`, with PaperLib's α-mixing covariance inequality, standard axioms only.
  - `Rₙ = o_p(1)` under α-mixing of pairs: `tendsto_prob_biasR_of_mixing`.
  - The same under finite-range dependence: `tendsto_prob_biasR_of_separated`.
  - Parts (a) and (b) for the `ν`-centered statistic: `integral_hac_eq_of_cover`,
    `var_hac_le`, proved under finite-range dependence.
  - Part (a) as a limit under α-mixing of single units, with `κₙ → ∞`:
    `tendsto_integral_hac_of_mixing` (`LeungSuperpopMixing.lean`). The paper's version, with
    only `mₙ → ∞`, is false (an omitted hypothesis): `hac_unbiased_fails_of_fixed_kappa`
    (`LeungSuperpopReach.lean`). Witnesses: `WitnessSuperpopMixing.lean`.
  - Not covered: near-epoch dependence (finding 7 explains why).
- **Lemma B.1 in full:** `abs_termB_le_sqrt`, `abs_termB_le_grid` (`LeungLemmaB1.lean`).
- **Main-text remarks:** eq. (nointer) (`leung_nointer`) and the `8s` count of Remark
  "Necessity of rate condition" (`card_sphere`), in `LeungRemarks.lean`.
- **Not formalized from the main text:** the variance identity in Remark "Necessity of rate
  condition" (a regrouping of a double sum), Remark "Confidence interval" (an informal
  consequence of Theorems 1, 3 and 4), and the design discussion of Section 3.2 beyond the
  `worstCase_mse_*` optima.

## Review 2026-10-04

An independent review of the work committed in 3b40cd0 (Theorem SA, the `∀ᶠ` repair of
Theorems 3 and 4, the Stein lemma, the witnesses). Statements were compared with the arXiv
v4 LaTeX (Sections 4 and 7), not with memory. Full `lake build` passes (8825 jobs); no
`sorry`, `admit` or added `axiom` in the six files; `#print axioms` on every theorem below
gives `[propext, Classical.choice, Quot.sound]`.

  | Theorem                                  | Verdict                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 |
  | ---------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
  | `tendsto_prob_biasR_of_mixing`                 | Disclosed difference. Pair-only mixing with `α̃` nonincreasing and `∑ (s+1) α̃(s) < ∞`; implied by SA.1 (`(u+v)^ς` with `u = v = 2` gives `4^ς`; the paper sums from `r = 1`, and `α̃(0)` is a finite constant). `mₙ → ∞` and SA.2(b) are dropped, `mₙ/n → 0` and bounded `Y > 0`, `\|Γᵢ\| ≤ 4`, bounded row sums are added (they are Theorem 4's). The conclusion `Rₙ → 0` in probability is what Section 7 derives from (a) and (b).                                                                                                     |
  | `integral_biasR_sq_le_of_mixing`           | OK. Finite-sample bound with Lean's constants; now mirrored in Python (below).                                                                                                                                                                                                                                                                                                                                                                                                                                                          |
  | `tendsto_prob_biasR_of_separated`, `_depGraph`, `_fixed` | Disclosed difference: finite-range dependence is a special case of mixing, not in the paper.                                                                                                                                                                                                                                                                                                                                                                                                                                            |
  | `integral_hac_eq_of_cover`                      | Disclosed difference. Proves exact unbiasedness for the `ν`-centered statistic when `A` covers all dependent pairs, not `E σ̃̂² → σ̃²` for the sample-centered statistic under general mixing. Not a faithful formalization of the paper's (a); the note says so.                                                                                                                                                                                                                                                                          |
  | `var_hac_le`                      | Disclosed difference: `O(n/m²)` for `var(σ̃̂²)`, finite range only (the paper's `O(n²/m³)` is for `var(σ̃̂)`, a typo).                                                                                                                                                                                                                                                                                                                                                                                                                      |
  | `abs_cov_comp_le_of_mixing`              | OK. Ibragimov's inequality `\|Cov\| ≤ 4αFG` (the standard constant with `α = sup \|P(AB) − P(A)P(B)\|`), from PaperLib's `abs_covariance_le_four_mul_alphaMixing` with the σ-algebras generated by the pairs; replaces the removed `abs_cov_le_four_alpha_mul`. Equality case checked in Python.                                                                                                                                                                                                                                        |
  | `expHat_clt`, `sigmaHat_consistent`       | Disclosed difference (finding 6, finding 4). `hσ` eventual is Leung's `liminf σₙ > 0` (Assumption `anondeg`), stated for the conditional-expectation part; the paper's version for `Var(√m θ̂)` implies it with `σmin/2` because `\|σₙ − σ̃ₙ\| ≤ √eₙ → 0`. Step 1 (`hstep1`), a dependency-graph degree bound, and `Γ` bounded by 4 are hypotheses rather than consequences of Assumptions 1-3, as before. The statement does not assume `mₙ = o(n)` (the paper does); the conclusions hold under the more general degree bound `c n/Mₙ`. |
  | `stein_cdf_clt_of_depGraph_leung`        | OK. `hvar` eventual is needed (stage 0 has no summands); the proof shifts to stages `n + N`.                                                                                                                                                                                                                                                                                                                                                                                                                                            |

**Vacuity.**

- No other hypothesis fails at a degenerate `n`. At `n = 0` the `∀ n` conditions `hdeg`,
  `hV`, `hY`, `hM` and the Stein `hm`, `hBle` hold (empty sums, division by zero gives 0),
  and `hMpos`, `hε0` are satisfiable.
- `LeungWitness.lean` applies the main theorems `expHat_clt` and `sigmaHat_consistent`
  themselves (not copies) and discharges every hypothesis, including `hdeg` and `hV` at all
  `n`. Limits of the witness: it has `Mₙ = n + 1`, so `mₙ/n ↛ 0`, and the remainder is
  identically zero, so `hstep1` and `hR` are tested only trivially. It shows consistency of
  the hypotheses, not that the regime `mₙ = o(n)` with a nonzero remainder is inhabited.
- The Theorem SA hypotheses are satisfiable by constant outcomes, and they do not force
  `Rₙ = 0`: with deterministic heterogeneous `τᵢ` (violating `hν`) `Rₙ ≈ 1.4`, so `hν`
  and the mixing condition carry the conclusion.
- The Python mirrors can fail. Mutating `centW` (`T/n²` to `T/n³`), the Ibragimov constant
  (4 to 3), the part (b) constant, or the Monte Carlo scaling each fails a test. Mutating the
  finite-range constants `128` or `3c` in `test_superpop_second_moment_finite_range` does
  not: that bound is slack on the test process, so the test checks the inequality, not that
  the constant is tight.

**Added.** `test_superpop_mixing_second_moment` mirrors `integral_biasR_sq_le_of_mixing` by
exact enumeration of a stationary three-state Markov chain (mixing, not finite range). It
checks `|Cov(XᵢXⱼ, XₖXₗ)| ≤ 4 a B⁴` with `a` the total-variation dependence of the two pairs
(which dominates the α-mixing coefficient), `a ≤ ∑ α(cross distance)`, and the
`256`-constant bound on `E[Rₙ²]`. It fails when the constant, the factor 4 or the
dependence measure is weakened.

**Not checked.** The arXiv text of Jenish (2016) Theorem 4 (only quoted through Leung's
proof), and the supplement's proof of Theorem 4, which is not in the LaTeX main file.
