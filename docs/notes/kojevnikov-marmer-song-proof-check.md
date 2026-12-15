# Kojevnikov, Marmer & Song (2021): proof check

Kojevnikov, Marmer & Song, "Limit theorems for network dependent random variables",
arXiv:1903.01059v6 (2021-02-26, the latest version), J. Econometrics 222(2), 882–908. Linear
JRN-602 (Lean M42). Source and PDF: `~/data/experiment-lib/papers/1903.01059/`.
Lean: `ExperimentLib/Papers/KojevnikovMarmerSong/` (namespace `ExperimentLib.KMS`).

## Summary

The law of large numbers (Theorem 3.1), Proposition 3.1 and the central limit theorem
(Theorem 3.2) are proved for ψ-dependent triangular arrays on growing networks, in the
unconditional, scalar case. The printed proof of the CLT needs one hypothesis that the paper's
Assumption 3.4 does not supply (no counterexample to the theorem itself is known): `n² θ_{n,mₙ}^{1−2/p} / σₙ² → 0`. The paper's own proof needs it (Lemma A.3 contains the
term), and the step from Lemma A.3 to Theorem 3.2 does not justify dropping it. Under Condition
ND (where `σₙ ≳ √n`) it follows from the stated condition, so the paper's applications are fine.
The Berry–Esseen lemma is proved with a weaker rate (every term under a square root), which is
enough for the CLT. Several small slips in the CLT proof are repaired: a missing factor 2 in the
triple count and three typos.

Everything is in the form the downstream papers need: triangular arrays with a separate
probability space and node set for each `n`, a distance `dₙ` on the nodes, coefficients
`θ_{n,s}`, the moment condition `sup E|Y|^p ≤ M`, and the shell-growth quantities
`δ^∂_n(s; k)`, `Δ_n(s, m; k)` and `c_n(s, m; k)` of eqs. (3.4)–(3.6).

## Per-result table

| Paper label | What Lean proves | Verdict | Declaration |
|---|---|---|---|
| Definition 2.2, Assumption 2.1 | ψ-dependence with `ψ_{a,b}(f,g) ≤ C ab (‖f‖∞ + Lip f)(‖g‖∞ + Lip g)`, unconditional, scalar, Lipschitz in ℓ¹ | partialProof (remark) | `IsPsiDependent` |
| Lemma 2.1 | `cᵢ Yᵢ` with deterministic `|cᵢ| ≤ 1` is ψ-dependent with the same `θ` | partialProof (remark) | `Witness.isPsiDependent_smul` |
| Theorem 3.1 | `E|n⁻¹ ∑ (Yᵢ − E Yᵢ)| → 0`; finite bound for every censoring level `K ≥ 1` | partialProof (remark) | `lln`, `lln_bound` |
| Proposition 3.1 | `Var(n⁻¹ ∑ g(Yᵢ)) → 0` for bounded Lipschitz `g`; the variance display | partialProof (remark) | `lln_lipschitz`, `variance_sum_comp_le` |
| Theorem 3.2 | uniform Kolmogorov convergence, with the added hypothesis | conditional (moderate) | `clt`, `clt_of_raw` |
| Condition ND | the statistic `c_n(s, m; k)` and the Hölder step `∑ᵢ ∑_{k∈N^∂(i;s)} |N(i;m)∖N(k;s−1)|^q ≤ n c_n(s,m;q)` | partialProof (remark) | `cn`, `shellCount_le_cn` |
| Corollary A.1 | `|Cov(Yᵢ, Yⱼ)|` and `|Cov(Yᵢ, g(Y_B))|` bounds (single coordinates) | partialProof (remark) | `abs_pcov_pair_le`, `abs_pcov_far_le` |
| Corollary A.2 | product covariances for `a = 2, b = 1` and `a = b = 2` | partialProof (remark) | `abs_pcov_triple_le`, `abs_pcov_quad_le` |
| Lemma A.2 | the four-term `W₁` bound; triple count with factor 2; eq. (A.4) | partialProof (nit) | `wasserstein_le`, `wasserstein_le_of_approxLocalDep`, `sumTriple_le`, `sumQuad_le` |
| Lemma A.3 | `sup_t |P(S/σ ≤ t) − Φ(t)| ≤ 2√B` with `B` the Lemma A.2 bound | partialProof (remark) | `kolmogorov_le` |
| Definition 2.1, Propositions 2.1–2.5, Corollary 2.1 | — | notFormalized | — |
| Condition NF, Lemma 3.1, Lemmas B.1–B.2 | — | notFormalized | — |
| Assumptions 3.1–3.4 | hypotheses of `lln` and `clt` | notFormalized | — |
| Section 4 (Assumptions 4.1–4.2, Propositions 4.1–4.3) | — | notFormalized | — |
| Definition A.1, Lemma A.1, Assumption A.1, Theorems A.1–A.2 | — (only the product cases above) | notFormalized | — |

Witnesses: `Witness.isPsiDependent_of_iIndepFun` (independent variables are ψ-dependent with
`θ ≡ 0`) and `Witness.rademacher_clt` (an i.i.d. Rademacher array on nodes pairwise at distance 2 satisfies all
the hypotheses of `clt_of_raw` jointly).

## Findings

### 1. Theorem 3.2 needs `n² θ_{n,m}^{1−2/p} / σ² → 0` (conditional, moderate)

Lemma A.3 bounds the Kolmogorov distance by three groups of terms. The third group is
`C n² θ̄ (μ²/σ²) θ_{m}^{1−2/p} + C n² θ̄ (μ/σ)(1 + 1/σ) θ_{m}^{1−1/p}`. The first of these comes from
`R_{n,2}` (the pairs at distance more than `m` in `1 − ∑ E ξ η`). Assumption 3.4 controls only
`n² θ_m^{1−1/p}/σ → 0`, and the proof of Theorem 3.2 says the result "follows from Lemma A.3". It
does not when `σ` grows slowly. Writing `θ_m = n^{−a}`, `σ = n^{b}`, `p = 5`:
`a = 43/20`, `b = 17/50` makes the controlled term vanish (exponent −0.06) while the `R_{n,2}` term
diverges (exponent +0.03). The test `test_added_clt_hypothesis_exponents` checks this exactly. For
power rates the stated condition implies the missing one whenever `σ ≳ n^{2/p}`, in particular
when `σ ≥ c√n` (Condition ND(a)) and `p > 4`: with `e₁ = 2 − a(1 − 1/p) − b < 0`, the missing
exponent `2 − a(1 − 2/p) − 2b` is negative as soon as `bp ≥ 2`. The same test checks a grid. No counterexample to the theorem itself is known; the finding is
that the proof needs an extra hypothesis, which `clt` adds (`h2`).

### 2. The triple count in Lemma A.2 misses a factor 2 (nit)

In the `A_{n,2}` bound the triples `(i, j, k)` with `j, k ∈ N(i; m)` and `d(k, {i, j}) = s` are
counted by `∑ᵢ ∑_{k∈N^∂(i;s)} |N(i;m) ∖ N(k;s−1)|`. That counts only triples where the distance is
attained at `i`; those attained at `j` need a second, symmetric term. The 3-node path with
`m = 2, s = 1` has 10 triples against a printed count of 8 (`test_triple_count_needs_factor_two`).
`sumTriple_le` proves the bound with the factor 2; it is absorbed by the constant `C`.

### 3. Typos in the proof of Lemma A.2 (nit)

* The `R_{n,1}` bound uses `θ_{n,m}` where `θ_{n,s}` is meant.
* The `A_{n,2}` bound carries `|N^∂(i;s)|^{1−3/p}`; the exponent belongs on `θ`.
* The `|H_n(s,m)|` display has `δ^∂(s; α/(1−α))` for `α/(α−1)`.
* The `|H_n(s,m)|` count really gives `aᵢₖ aₖᵢ` (with `aᵢₖ = |N(i;m) ∖ N(k;s−1)|`) rather than
  `aᵢₖ²`; the printed bound still holds by `ab ≤ (a² + b²)/2` and symmetry (`sumQuad_le`).

### 4. Remarks

* `θ̄_n` is bounded by Assumption 2.1(b), so it is a constant in the rates (`hΘ`).
* `σₙ → ∞` is not assumed; it is not needed in the Lean proof.
* The Lean Kolmogorov bound is `2√W₁` (PaperLib's smoothing inequality), so each term of
  Lemma A.3 appears under a square root. The rate is worse than the paper's; the CLT is not
  affected.
* Stein's method is applied through the Stein solutions of 1-Lipschitz test functions
  (`wasserstein_le_of_approxLocalDep`), not the paper's `C²` functions `g` and ramp functions
  `h_±`.
* The LLN proof bounds the diagonal by `4nk²`; Lean keeps the pairs at distance 0 explicit as
  `δ^∂(0)`, which is 1 for a metric (`deltaShell_zero_le_one`).

## Hypotheses added and why

* `clt`, `h2`: `n² θ_{n,mₙ}^{1−2/p}/σₙ² → 0` (finding 1).
* `clt`: `dₙ` symmetric and bounded by some `Dₙ`. The sums `∑_{s≥0}` become finite sums over
  `s ≤ Dₙ`; on a finite network this is no restriction (take `Dₙ` the diameter, or a cap for
  unreachable pairs).
* `lln`, `lln_lipschitz`: `dₙ i j = 0 → i = j`, `dₙ ≤ Dₙ`, and `n → ∞`. The paper indexes by `n`
  itself, so `n → ∞` is implicit.
* The moment bounds are uniform constants (`MomentBound P Y p M` with one `M` for all `n`), as in
  Assumptions 3.1 and 3.3; `μ_{n,p}` is then bounded.
* `θ'_{n,0} = 1` (`thetaPrime`), the paper's convention for the `s = 0` terms.

## What is not formalized, and what is missing

* Conditioning on `𝒞ₙ` and vector-valued `Y` (`v > 1`). Everything is unconditional and scalar.
  A conditional version would rerun the same arguments under a regular conditional distribution.
* The general covariance inequalities (Theorems A.1–A.2, Corollary A.1 for general `f, g`). Only
  the cases used by the CLT are proved: single coordinates and products `|Yᵢ|Yⱼ`, `YᵢYⱼ`.
* Condition ND as a pair of rate conditions, and Condition NF with Lemma 3.1 (random graphs).
  `clt` is stated with Assumption 3.4 in its `c_n` form.
* Section 4 (HAC). Not attempted.
* The Section 2 examples (embeddings, mixing, functional-causal models, association).

## PaperLib and Ross's bound

PaperLib's `PaperLib/Probability/SteinMethod/LocalDependence.lean` has the local-dependence
Wasserstein bound:

* `ProbabilityTheory.IsLocalDependencyNeighborhood`, `localDepNeighborhoodSum`;
* `wassersteinEDist_one_localDependence_variance_le`: for centered `L⁴` summands with
  `E(∑ξ)² = 1`, `W₁ ≤ √(2/π) √Var(∑ ξᵢηᵢ) + ∑ E|ξᵢηᵢ²|` (Ross 2011, Theorem 3.5, in the
  Chen–Goldstein–Shao form, with constant `√(2/π)` in place of Ross's `√28/√π`);
* `wassersteinEDist_one_localDependence_l1_le` and the `_of_bdd` variants;
* the smoothing inequalities `kolmogorovSmirnovDist_gaussianReal_zero_one_le`, `_le_of_le`,
  `abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein`.

So `docs/notes/faridani-leung-proof-check.md` is out of date when it says only Ross's Theorem 3.6
is available. Whether this is strong enough for Faridani & Leung Theorem 1 and Lemma B.5 was not
checked here. This formalization uses a variant, `wasserstein_le_of_approxLocalDep`
(`SteinBound.lean`), which drops exact local dependence and the normalization: it adds a term
`∑ᵢ Rᵢ` bounding `E[ξᵢ g(W − ηᵢ)]` over bounded 1-Lipschitz `g`, and a term `|1 − ∑ E ξᵢηᵢ|`.
That is the form ψ-dependence needs. No KMS-type CLT existed in PaperLib, Core or Causalean.

## Modules

| Module | Contents |
|---|---|
| `Truncation` | censoring `φ_K`, tail bounds, weighted AM–GM, the optimization over `K` (`le_of_forall_trunc`) |
| `Setting` | `pcov`, `LipOn`, `IsPsiDependent`, `MomentBound` |
| `Moments` | moment and tail-moment bounds for products of up to four coordinates |
| `Covariance` | Corollaries A.1–A.2 in the cases used (`abs_pcov_pair_le`, `_triple_le`, `_quad_le`, `_far_le`) |
| `SteinBound` | `wasserstein_le_of_approxLocalDep` |
| `BerryEsseen` | Lemma A.2–A.3: `wasserstein_le`, `kolmogorov_le` |
| `Network` | `shell`, `outer`, `deltaShell`, `bigDelta`, `cn`; `shellCount_le_cn`, `sumTriple_le`, `sumQuad_le` |
| `CLT` | Theorem 3.2: `clt_of_keyBound_le`, `clt_of_raw`, `clt`; the constants `K3`, `K4` of `rho3_le_thetaPrime`, `rho4_le_thetaPrime` |
| `LLN` | Theorem 3.1 and Proposition 3.1: `variance_sum_comp_le`, `lln_bound`, `lln`, `lln_lipschitz` |
| `Witness` | `isPsiDependent_of_iIndepFun`, `isPsiDependent_smul` (Lemma 2.1), `rademacher_clt` |
| `Paper` | results index |

Exact checks: `tests/test_exact_kojevnikov_marmer_song.py` (network counts on small graphs, the
star and ring shell sizes of Section 3.1, and the exponents of finding 1).

Verification (2026-12-12): `lake build ExperimentLib.Papers.KojevnikovMarmerSong.Paper`
succeeds with no warnings and no `sorry`. `#print axioms` on `clt`, `clt_of_raw`, `lln`,
`lln_bound`, `lln_lipschitz`, `variance_sum_comp_le`, `wasserstein_le`, `kolmogorov_le`,
`sumTriple_le`, `sumQuad_le`, `shellCount_le_cn`, the three `abs_pcov_*_le` lemmas and the three
witnesses shows only `propext`, `Classical.choice` and `Quot.sound`. The exact tests: 53 pass.
