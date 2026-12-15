# Proof check: Lindon, Ham, Tingley & Bojinov, "Anytime-Valid Inference in Linear Models and Regression-Adjusted Causal Inference" (arXiv:2210.08589)

Lean: `ExperimentLib/Papers/LindonHamTingley/` (namespace `ExperimentLib.LindonHamTingley`).
Sorry-free; `#print axioms` on all 35 aliases in `Paper.lean` shows only `propext`,
`Classical.choice`, and `Quot.sound`. Built by the `ExperimentLib.Papers.LindonHamTingley.+`
glob in `lakefile.toml`. `Paper.lean` indexes the numbered results by the paper's numbering. Python
mirror: `tests/test_exact_lindon_ham_tingley.py` (25 tests pass; exact `Fraction` arithmetic for
the linear algebra of Corollary 4.4, Proposition 4.7, Lemma 6.1, Lemma B.1, and Theorem A.1; mpmath
at 50 digits for the integrals of Theorem 4.1, the expansion of Theorem 4.6, and the grids of
Theorem 5.5 and Lemma C.3; one Monte Carlo for Corollary 4.4). Ville's inequality (`ville_prob`)
and the normal-mixture martingale (`normalMixLR_martingale`) are reused from the Johari, Koomen,
Pekelis & Walsh formalization. The block inverse of Lemma B.2, the Neumann series of Lemma B.4, the
logarithm series, Bernoulli's inequality, and the Gaussian and Gamma integrals come from Mathlib.

Source: arXiv v5 (7 July 2025), LaTeX source in `~/data/experiment-lib/papers/2210.08589/src/main.tex`
(line numbers below refer to it), with the PDF beside it. The v5 document is titled as above and
has four authors; the arXiv listing still carries the title "Anytime-Valid Linear Models and
Regression Adjusted Causal Inference in Randomized Experiments". Licence: arXiv non-exclusive
distribution licence 1.0 (so `formalPapers := .ineligible`). Results share one counter per
section: Lemma 3.1 to Theorem 3.4, Theorem 4.1 to Proposition 4.7, Lemma 5.1 to Theorem 5.5, and
Lemmas 6.1 and 6.2 in the main text; Theorem A.1, Corollary A.2, Lemmas B.1 to B.5, and Lemmas
C.1 to C.3 in the supplement. Equations run (1) to (52).

## Summary

The anytime-valid F-test at the center of the paper is correct. For one tested coefficient and any
number of nuisance coefficients, Lean derives the closed form (9) of the Bayes factor from the
Gaussian likelihood with a flat prior on `β`, the prior `N(0, σ²/φ)` on `δ`, and the right-Haar
prior `1/σ²` (Theorem 4.1), and shows that it is a ratio of Student-t densities (eq. (10)). Lean
also proves that any likelihood ratio of invariant statistics is a test martingale under every
null distribution (Lemma 3.1), so its reciprocal is an anytime-valid p-value and inverting it gives
a confidence sequence (Corollary 4.3, closed form included). The g-prior statistic `G_n` of eq. (17)
is exactly this Bayes factor with the data-dependent prior `Φ_n = (g/n)Z̃'Z̃`, and eq. (18) with its
delayed start (247 observations for `g = 10⁴` and 27 for `g = 10²`) holds. One link is not proved:
Wijsman's representation (Lemma 3.3), which identifies the marginal-likelihood ratio with the
likelihood ratio of the maximal invariant, enters Lean as the hypothesis `IsLRProcess`.

I found one major error, one moderate error, one moderate gap, two minor errors, one minor gap,
and some nits:

1. **Corollary 4.4 is false as printed (major).** The test of a contrast `Eδ = 0` keeps the design
   `Z̃† = Z̃E'`, the residual on `C(X)` alone. It should be the residual on `C([X, ZN])`, which
   differs unless `E Z̃'Z̃ N = 0`. The printed statistic is not the classical F numerator, the
   printed `δ̂†` has a nonzero mean under the null, and the resulting process is not an e-process:
   in a simulation under the null it exceeds `1/α = 20` in more than half of the runs. Lean
   counterexample and a proved repair for `k = 1`, `d = 2`.
2. **The error term of Theorem 4.6 is wrong (moderate).** The proof drops the second-order
   log-determinant term `¼ Tr((Ω⁻¹R_n)²)`, which is of order `‖R_n‖²`, not `O(R_n/n)`. The leading
   terms are right and `log E_n − log G_n → 0` survives. Lean proves the exact error at `ξ̂ = 0`;
   high-precision numerics confirm the second-order remainder for `ξ̂ ≠ 0`.
3. **The proof of Theorem 5.5 asserts its key step (moderate).** The proof reduces `R > R^G` to
   `F(1) ≥ 0` and then states it with no argument; the line before divides by `ν_n + r` where it
   should multiply. The inequality holds at 60-digit precision on a grid, with values of order
   `(log v)⁴` near `v = 1`, so the theorem looks true but is unproved.
4. **Theorem A.1 drops an exponent (minor).** The likelihood ratio is `(1 + (d/ν)f)^{n/2}`, not
   `1 + (d/ν)f`. Lean counterexample (`Λ = 4` against `2`) and the corrected formula. The test is
   unchanged because both are increasing in `f`.
5. **The proof of Lemma C.3 swaps convex and concave (minor).** For `λ < 1/2`, the case
   Theorem 5.5 uses, the function is concave, and concavity with the endpoint values does not give
   the bound. The lemma is true; Lean proves it from Bernoulli's inequality.
6. **The proof of Theorem 4.5 maximizes an approximation (minor).** It maximizes the leading-order
   expansion of `E[log E_n]` and does not show that the maximizer of the exact objective follows.
   A standard argmax argument closes the gap, and the limit `Φ* → ξ*⁻²` checks by hand.
7. **Nits** in Corollaries 4.3 and 4.4, Theorems 4.1, 4.2, and 4.6, Proposition 4.7, Lemma 5.1,
   Propositions 5.2 and 5.3, Theorem 5.4, Lemmas 6.1, B.2, and C.2, and Theorem A.1 (details
   below).

## Setting as formalized

- **Lemma 3.1.** A filtration `𝒢` stands for the σ-algebras of the invariant statistics
  `m_1(Y_1), …, m_n(Y_n)`. `IsLRProcess 𝒢 P₀ Q E` says that `E` is adapted, nonnegative, and
  integrable and that `∫_s E_n dP₀ = Q(s)` for `s ∈ 𝒢_n`: `E_n` is `dQ/dP₀` on `𝒢_n`, the paper's
  `q(m_1, …, m_n)/p(m_1, …, m_n)`. The null family `P ρ` enters through `hinv`: every `P ρ` agrees
  with `P₀` on each `𝒢_n`, which is the paper's "the distribution of `m_n(Y_n)` is unaffected by
  `ρ`". Both hypotheses restate the lemma's setting and are no stronger than it.
  `isLRProcess_one` (the constant process `1`, with `Q = P₀`) shows they are satisfiable.
- **Cited results as hypotheses.** Wijsman's representation (Lemma 3.3, cited from Andersson 1982),
  Stein's theorem (Theorem 3.4, cited from Hall, Wijsman & Ghosh 1965), and the GROW/REGROW
  optimality of Pérez-Ortiz et al. 2022 are not proved. The only property the paper draws from
  them for validity, that the Bayes factor is the likelihood ratio of the invariant statistics, is
  exactly the hypothesis `IsLRProcess`. Lean does not connect the closed form of Theorem 4.1 to
  `IsLRProcess`; that connection is Wijsman's theorem.
- **Theorem 4.1.** `V` is any real inner product space (the paper's `ℝⁿ`), the design
  `X : ℝ^p →ₗ V` is injective, and `Y, Z ∈ V`. Residuals are characterized without projections:
  `IsResidual K z r` says `z − r ∈ K` and `r ⊥ K`. The marginal likelihoods `margAlt` and
  `margNull` are iterated Bochner integrals in the paper's order (`β`, then `δ`, then `σ² = t`). A
  Bochner integral of a non-integrable function is `0` in Lean, so the proof evaluates every
  integral to a positive value (`gaussConst_pos`, `sigmaInt_one`). `bayesFactor φ m ν ξ` is eq. (9)
  for `d = 1` with `m = ‖Z̃‖²`, `ν = n − p − 1`, and `ξ = δ̂/s`.
- **Corollary 4.4 and Proposition 4.7.** Two columns in `Z` with Gram `Z̃'Z̃ = [[a, b], [b, c]]`
  positive definite, one contrast `e ∈ ℝ²`, and `N = (−e₂, e₁)` spanning its null space.
- **Theorem A.1.** `supLikelihood` takes the supremum of the Gaussian likelihood over mean vectors in
  a subspace and variances `t > 0`; `K₀ = C(X)` and `K₁ = C(W)`.
- **Lemma 5.1.** Johari et al.'s `IsIIDNormal` and `dataFiltration`, with `k = 1`.
- **Lemmas 6.1 and 6.2.** One covariate; a unit drawn with weights `p` (`Σ p = 1`) and a treatment
  `T ~ Bernoulli(ρ)` drawn independently of the unit (`popEx`). Any finitely supported population
  distribution fits; general distributions need the same algebra with integrals.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Lemma 3.1, eqs. (1)–(2) | likelihood ratio of invariant statistics is a test martingale | correct | `martingale_lr_of_invariant`, `IsLRProcess.martingale`, `IsLRProcess.ville`, `IsLRProcess.of_agree`; witness `isLRProcess_one` |
| Definition 3.2, eqs. (3)–(4) | GROW/REGROW e-variables (cited) | not formalized | |
| Lemma 3.3, eq. (5) | Wijsman's representation (cited) | not formalized; enters as `IsLRProcess` | |
| Theorem 3.4, eq. (6) | Stein's theorem (cited) | not formalized | |
| Theorem 4.1, eqs. (9)–(10) | closed form, t-density ratio, test martingale, GROW | partial, `d = 1`: closed form from the likelihood and eq. (10); nits | `margAlt_div_margNull_eq_bayesFactor`, `bf_closedForm`, `bayesFactor_eq_tDens_ratio`, `integral_beta`, `gaussConst_pos` |
| Theorem 4.2 | growth rate `½ log(1 + ξ'Ωξ)` | not formalized (asymptotic); checked by hand; nit | |
| Corollary 4.3 | p-value, confidence sequence, closed form | partial, `d = 1`; nits | `bayesFactor_le_inv_iff`, `bayesFactor_le_iff`, `IsLRProcess.pValue_typeI`, `confSet_coverage` |
| Corollary 4.4 | contrasts `Eδ = 0` | corrected, `k = 1`, `d = 2` (finding 1) | `printed_not_residual`, `printedQuad_counterexample`, `sq_mul_correctedGram_eq_classicalQuad`, `correctedGram_eq_residual` |
| Theorem 4.5 | `Φ*_n → ξ*⁻²` | not formalized (finding 6) | |
| Theorem 4.6, eq. (17) | `G_n` and its approximation error | partial, `d = 1`: `G_n` is the g-prior Bayes factor, exact error at `ξ̂ = 0` (finding 2) | `gPriorBF_eq_bayesFactor`, `log_bayesFactor_sub_gPriorBF_zero` |
| Eq. (18) | confidence set `F_n ≤ R(g, n, α)` and delayed start | partial, `d = 1` | `gPrior_cs_iff`, `gPrior_cs_all` |
| Proposition 4.7 | marginalization consistency | partial, `d₁ = d₂ = 1`; nits | `gram_inv_zero_zero_eq_inv_norm_sq`, `fwl_residual` |
| Lemma 5.1, eq. (20) | Gaussian mixture is a nonnegative supermartingale | partial, `k = 1`, proved a martingale; nits | `martingale_gaussMixE`, `gaussMixE_eq_normalMixLR` |
| Proposition 5.2, eq. (21) | strong approximation (Einmahl 1989) | not formalized; nits | |
| Proposition 5.3 | strong consistency of `γ̂_n`, `Σ̂_n`, `Σ̂_E` | correct, i.i.d. `(wᵢ, yᵢ)`, any number of regressors; nits | `prop_5_3_ols`, `prop_5_3_meat`, `prop_5_3_sandwich` (`StrongConsistency.lean`) |
| Theorem 5.4, eq. (22) | robust asymptotic e-process | not formalized (asymptotic); nit | |
| Theorem 5.5, eq. (23) | `R > R^G` and `R/R^G → 1` | not formalized; inequality checked numerically (finding 3) | |
| Lemma 6.1, eq. (24) | population least squares | partial: one covariate, finitely supported population; nit | `popEx_lsResStar_sq_le`, `popEx_lsRes_sq_eq` |
| Lemma 6.2 | `E[wε] = 0` | partial, same setting | `lsResStar_orthogonal` |
| Theorem A.1, eqs. (27)–(28) | `Λ = 1 + (d/ν) f` | corrected (finding 4) | `printed_lrStat_counterexample`, `lrStat_eq_one_add_fStat_pow`, `lrStat_eq` |
| Corollary A.2 | classical confidence set | not formalized (F distribution) | |
| Lemma B.1 | residual sum of squares in three squares | partial, `d = 1` | `norm_sub_sub_smul_sq_eq` |
| Lemma B.2 | block inverse | specialization of Mathlib's `Matrix.invOf_fromBlocks₁₁_eq`; nit | |
| Lemma B.3 | strong consistency of OLS | not formalized (asymptotic) | |
| Lemma B.4 | Neumann series | specialization of Mathlib's `NormedRing.inverse_one_sub` | `inverse_one_sub_eq_tsum` |
| Lemma B.5 | `log det(I − T) = −Σ Tr(T^k)/k` | partial, `d = 1` | `hasSum_neg_log_one_sub` |
| Lemma C.1 | Einmahl 1989 (cited) | not formalized | |
| Lemma C.2 | asymptotic e-process | not formalized (asymptotic); nits | |
| Lemma C.3 | `v^λ − v^{1−λ} ≤ (1 − λ)(1 − v)` | correct; the printed proof fails for `λ < 1/2` (finding 5) | `rpow_sub_rpow_one_sub_le` |

## Findings

### 1. Corollary 4.4 is false as printed (major)

Corollary 4.4 (lines 452–459) tests `H₀: Eδ = 0` with Theorem 4.1's statistic, using
`Z̃† = Z̃E' = (I − P_X)ZE'` and `δ̂† = (Z̃†'Z̃†)⁻¹Z̃†'Y`. The proof (lines 1214–1262) rewrites the
model with `X† = [X, ZN]`, where `N` spans the null space of `E`, and then claims
`(I − P_{X†})ZE' = (I − P_X)ZE'` "as the components `ZE'` … and `ZN` … are orthogonal". `E'` and
`N` are orthogonal in `ℝ^d`, but the columns `Z̃E'` and `Z̃N` are orthogonal in `ℝⁿ` only when
`E Z̃'Z̃ N = 0`. Otherwise `Z̃E'` is not the residual of `ZE'` on `C(X†)` (`printed_not_residual`).
The final identity of the proof, `δ̂'ME'(EME')⁻¹EMδ̂ = δ̂'E'(EM⁻¹E')⁻¹Eδ̂` with `M = Z̃'Z̃`, is
false for the same reason.

Lean counterexample (`printedQuad_counterexample`): `M = [[2, 1], [1, 1]]`, `E = (1, 0)`, and
`δ̂ = (0, 1)`, so `Eδ̂ = 0`. The classical F numerator is `0`, but the printed statistic is `1/2`.
The printed `δ̂† = (EME')⁻¹EMδ̂` is linear in `δ̂`, so under the null value `δ = (0, 1)`, which
satisfies `Eδ = 0`, its mean is `1/2`, not `0`. Python simulation
(`test_cor_4_4_printed_test_over_rejects`): with `n = 40`, `corr(z₁, z₂) ≈ 0.8`, `δ = (0, 3)`,
`E = (1, 0)`, `φ = 1`, and `α = 0.05`, the printed statistic at the single time `n = 40` reaches
`1/α` in more than half of 200 runs. Markov's inequality would bound this by `α` for any e-value,
so the printed process is not an e-process.

Repair (`sq_mul_correctedGram_eq_classicalQuad`, `correctedGram_eq_residual`): use the true residual
`(I − P_{[X, ZN]})ZE'` and `δ̂† = (EE')⁻¹Eδ̂`. Its squared norm is
`e'Me − (e'MN)²/(N'MN)`, and the statistic `δ̂†² ‖(I − P_{X†})ZE'‖²` equals the classical
numerator `(Eδ̂)²/(EM⁻¹E')`. The repaired process is Theorem 4.1 applied to the reparameterized
model, so it is valid whenever Theorem 4.1 is. Lean proves the repair for one contrast of two coefficients (`k = 1`,
`d = 2`); the general case is the same algebra with matrices. Two nits in the printed statement:
the numerator of the display uses `ξ̂_n` where it means `ξ̂†_n`, and `Φ` is `d × d` where the
reparameterized model needs a `k × k` prior precision (the proof computes `Φ†` and then does not
use it).

Severity: a reader who implements the corollary gets a statistic with no type I error control.

### 2. The error term of Theorem 4.6 is wrong (moderate)

Theorem 4.6 (lines 554–563) states
`|log E_n − log G_n| = ½ Tr(Ω⁻¹R_n) − (g/2) ξ_n'R_nξ_n + O_{a.s.}(R_n/n)` with
`R_n = Ω − Z̃'Z̃/n`. The proof (lines 1324–1384) expands
`−½ log det(I − (n/(g+n))Ω⁻¹R_n)` by Lemma B.5 and keeps only the `k = 1` term. The `k = 2` term
is `¼ Tr(((n/(g+n))Ω⁻¹R_n)²)`, of order `‖R_n‖²`. With i.i.d. rows, `R_n` is of order
`√(log log n / n)` by the law of the iterated logarithm, so `‖R_n‖²` is much larger than `R_n/n`;
the theorem itself assumes only `R_n → 0`.

Lean (`log_bayesFactor_sub_gPriorBF_zero`, `d = 1`): at `ξ̂ = 0`, with `Φ = gω` and `Z̃'Z̃ = n(ω − R)`,
`log E_n − log G_n = −½ log(1 − x)` exactly, with `x = nR/((g+n)ω)`, and this is at least
`½x + x²/4`. Python (`test_thm_4_6_remainder_is_second_order`): for `ξ̂ = 0.3`, `g = 5`,
`ω = 1/4`, `n ∈ {10⁵, 10⁷}`, and `R ∈ {10⁻², 10⁻³}`, the difference minus the printed leading
terms is within 25% of `(R/ω)²/4` and more than `100 R/n`. The same computation confirms that the
two printed leading terms, including the sign of `−(g/2)ξ'Rξ`, are right. Since `R_n → 0`
almost surely, the conclusion that `G_n` approximates `E_n` survives.

Nits: the left side carries an absolute value but the right side is signed; `ξ_n` is undefined
(it is `ξ̂_n`); the theorem says "for any `g ∈ ℕ`" for `g > 0`. The proof's log-determinant line
writes `−½ Σ_k` for `+½ Σ_k` (the final display has the right sign), the series in `b_n` enters
with `+` instead of `−` (cancelled by a dropped sign in the `k = 1` term of `T_n`), and it writes
`I_n` for `I_d`.

### 3. The proof of Theorem 5.5 asserts its key step (moderate)

Theorem 5.5 (lines 675–678) claims `R(g, n, α) > R^G(g, n, α)` for all `n` and
`R/R^G → 1`. The proof (lines 1675–1729) reduces the inequality to `F(b) > 0` for
`b ∈ (v^{ν/(ν+r)}, 1)`, shows correctly that `F` is convex and decreasing there (with Lemma C.3),
and so needs `F(1) ≥ 0`. It then computes `F(1)` in three lines and writes "`≥ 0`" with no
argument. With `λ = r/(ν + r)`, `F(1)/(ν + r) = (1−λ)(1−v)(1−v^λ) + λ(v^λ − v) log v`; the second
term is negative, so the sign is not obvious. The third line also divides by `ν + r` where it
should multiply (harmless for the sign). The proof writes the interval as `(v^{(ν+r)/r}, 1)` in two
places.

Checked numerically, not proved: `F(1) ≥ 0` holds on a 99 × 99 grid of `(v, λ)` in the Python
mirror and at 60-digit precision for `log v` down to `−30` and `λ` from `0.001` to `0.999`. Near
`v = 1` the value is of order `(log v)⁴`, so the inequality is tight there. The theorem's
inequality `R > R^G` itself holds on a grid of `r`, `k`, `α`, `g`, and `n`
(`test_thm_5_5_radius_dominates_gaussian_radius`). "For all `n ∈ ℕ`" should read `n > k`, since
`ν_n = n − k` must be positive.

### 4. Theorem A.1 drops an exponent (minor)

Theorem A.1 (lines 896–915) states `Λ(Y) = 1 + (d/(n−p−d)) f(Y)`. Profiling out the variance
gives `sup_t (2πt)^{−n/2} exp(−‖r‖²/(2t)) = (n/(2πe‖r‖²))^{n/2}`, so
`Λ = (‖(I − P_X)Y‖²/‖(I − P_W)Y‖²)^{n/2} = (1 + (d/ν) f)^{n/2}` (`lrStat_eq`,
`lrStat_eq_one_add_fStat_pow`). Lean counterexample (`printed_lrStat_counterexample`): in `ℝ⁴` with
`C(X) = span{e₀}`, `C(W) = span{e₀, e₁}`, and `Y = e₁ + e₂`, `Λ = 4` while `1 + (d/ν)f = 2`. Both
are increasing in `f`, so "`Λ > c_α` iff `f > f_α`" and the test are unaffected. The proof also
writes `β̂ = (X'X)X'Y` without the inverse. The distributional claims (central and noncentral F)
are not formalized.

### 5. The proof of Lemma C.3 swaps convex and concave (minor)

Lemma C.3 (lines 1653–1676) claims `v^λ − v^{1−λ} ≤ (1−λ)(1−v)` on `(0, 1)²`. The proof studies
`f(v) = v^λ − v^{1−λ} − (1−λ)(1−v)` with `f(0) < 0 = f(1)` and
`f''(v) = λ(1−λ) v^{−(λ+1)}(1 − v^{2λ−1})`. For `λ > 1/2` it calls `f` "strictly concave" although
`f'' > 0`; the argument that follows (down, then up to `0`) is the convex one and is right. For
`λ < 1/2` it writes "`2λ − 1 > 0`" and calls `f` "strictly convex", but `f'' < 0`: `f` is concave,
and a concave function with `f(0) < 0 = f(1)` can be positive in between. That is the case
Theorem 5.5 uses, since `λ = r/(ν + r)` is small. The lemma is true. Lean (`rpow_sub_rpow_one_sub_le`) proves it
for `v ∈ (0, 1]` and `λ ∈ [0, 1]` from Bernoulli's inequality `v^λ ≤ 1 + λ(v − 1)` and
`v ≤ v^{1−λ}`. A concavity repair also works: `f(v) ≤ f(1) + f'(1)(v − 1) = −λ(1 − v)`. The Python
mirror checks the sign of `f''` on both sides of `1/2` (`test_lemma_C_3_printed_curvature_is_swapped`).

### 6. The proof of Theorem 4.5 maximizes an approximation (minor)

Theorem 4.5 (lines 529–533) says the maximizer `Φ*_n` of `E[log E_n]` under the noncentral t
alternative tends to `ξ*⁻²`. The proof (lines 1274–1322) expands `E[log E_n]` with an
`O(n⁻²)` remainder, maximizes the leading term in closed form,
`φ*_n = 1/(((ν_n+1)/(ν_n−2))(1/‖Z̃_n‖² + ξ*²) − 1/‖Z̃_n‖²)`, and takes the limit. It does not show
that the exact maximizer tracks the approximate one. Checked by hand: the `φ`-dependent part of
`E[log E_n]` converges uniformly on compact sets to `½ log φ − ½ ξ*² φ`, which is strictly concave
with maximizer `ξ*⁻²`, so the standard argmax argument gives the theorem, and the closed-form
`φ*_n` does tend to `ξ*⁻²`.

### 7. Nits

- Theorem 4.1 (Appendix B): the maximal-invariance counterexample (lines 1092–1100) needs the
  orthogonal matrix `R` to map `C(W)^⊥` to itself, or `δ̂` changes; the group needs `c > 0`, or
  `ξ̂` changes sign; the summary space includes `s² = 0`, where `ξ̂` is undefined. The first display
  of the direct calculation (line 1012) integrates `q` in the denominator where it means `p`, and
  the `β`-integral (line 1028) drops the square on the norm.
- Theorem 4.2 (proof, lines 1186–1212): `ξ_n` for `ξ̂_n`.
- Corollary 4.3 (lines 433–449): the text before it writes `(δ̂_n − δ₀)/s²_n` for `/s_n` and
  `H₀: δ₀ ≠ 0` for a nonzero point null; the corollary writes `p_n ≤ α^{−1}` for `p_n ≤ α`; and
  `{E ≤ 1/α}` and `{p > α}` differ on the boundary `E = 1/α`.
- Proposition 4.7 (lines 592–596): `Z̃₁* = (I − P_{X*})Z` should be `(I − P_{X*})Z₁`, and the next
  sentence writes `Φ = (g/n)(Z̃'Z̃)⁻¹` for the precision `(g/n)Z̃'Z̃`.
- Lemma 5.1 (lines 620–627): `Q_n` lacks a transpose; it claims a supermartingale where the process
  is a martingale (`martingale_gaussMixE`, `k = 1`). Its proof drops a `½` and mixes `E`/`M` and `d`/`k`.
- Proposition 5.2 (lines 631–640): the moment condition reads `≤ ∞` for `< ∞`. The opening of §5
  (line 604), the proof (line 1513), and the text after Lemma 6.2 write `Σ = E[εᵢwᵢwᵢ']` for
  `E[εᵢ²wᵢwᵢ']`.
- Proposition 5.3 (proof, lines 1516–1534): the inverse sample Gram converges to `Ω_W⁻¹`, not
  `Ω_W`, and `Σ̂_n` is normalized by `1/n` in the proof but `1/(n − p − d)` in the statement.
- Theorem 5.4 (lines 651–660): `Q_n` omits `− γ` in its first factor.
- Lemma 6.1 (lines 699–720): `Ω_W = E[wᵢwᵢ]'` for `E[wᵢwᵢ']`, and `γ{⋆}` for `γ⋆`.
- Lemma B.2 (lines 1122–1135): `Z̃'Z̃⁻¹` for `(Z̃'Z̃)⁻¹`.
- Lemma C.2 (lines 1552–1574): the proof divides by `E^G_n` where it means `log E^G_n` and writes
  `d/2` for `r/2`; the statement's "`E_n`" is `E^G_n`.

### Proposition 5.3 in Lean (JRN-689)

Proposition 5.3 is now proved (`StrongConsistency.lean`), with the paper's proof. The setting is
Section 5's: observations `Zᵢ = (wᵢ, yᵢ)` with `wᵢ : ι → ℝ` for any finite index type (so any
number `k = p + d` of regressors, not only `d = 1`), pairwise independent and identically
distributed, `Ω_W = E[ww']` invertible (the paper assumes positive definite), and a coefficient
`γ` with `E[w(y − w'γ)] = 0`.

- `ae_tendsto_olsHat`: `γ̂_n = Ω̂_n⁻¹ (1/n)∑ wᵢyᵢ → γ` almost surely. Mathlib's
  `strong_law_ae_real` (Etemadi: pairwise independence, identical distribution, integrability)
  gives each entry of `Ω̂_n` and of `(1/n)∑ wᵢyᵢ`; Mathlib's `continuousAt_matrix_inv` gives
  `Ω̂_n⁻¹ → Ω_W⁻¹`; the normal equations `E[wy] = Ω_W γ` identify the limit. Hypotheses: `w_j w_l`
  and `w_j y` integrable. The second follows from the first and the integrability of `wε` that
  `E[wε] = 0` presupposes, so nothing is added to the printed statement; the paper's separate
  assumption `Ω̂_n → Ω_W` is a consequence here.
- `ae_tendsto_meatHat`: `Σ̂_n = (n − c)⁻¹ ∑ (yᵢ − wᵢ'γ̂_n)² wᵢwᵢ' → Σ = E[ε²ww']` almost surely
  for every constant `c`, so for both the statement's `n − p − d` and the proof's `n`. The squared
  residual expands exactly (`resid_add_sq_mul`, `meatHat_eq`) into sample means of `ε²w_jw_l`,
  `εw_mw_jw_l` and `w_mw_{m'}w_jw_l` times polynomials in `γ̂_n − γ`, and each mean converges by
  the strong law. The moment hypotheses are entrywise integrability of those products, which
  follows from the printed `E‖w‖⁴ < ∞`, `E[|ε| ‖w‖³] < ∞` and the finiteness of `Σ`; the paper
  bounds the cross terms by norms instead, which needs the same moments.
- `ae_tendsto_sandwich`: `Σ̂_E = E Ω̂_n⁻¹ Σ̂_n Ω̂_n⁻¹ E' → E Ω_W⁻¹ Σ Ω_W⁻¹ E'` almost surely, by
  continuity of matrix multiplication.

Verdict `asStated` (it was `notFormalized`), severity `nit` unchanged: the nits listed above (the
inverse Gram limit written `Ω_W`, the two normalizers) do not affect the result. Upstream used:
Mathlib `ProbabilityTheory.strong_law_ae_real`, `continuousAt_matrix_inv`,
`NormedRing.inverse_continuousAt`. PaperLib's martingale strong laws (Chow, `MartingaleLil`) are
not needed, since the data are i.i.d.

## Remarks

- Lemma 3.1 holds under every null distribution at once (`martingale_lr_of_invariant`): from one likelihood-ratio
  process and the invariance of the law of the invariant statistics, `E` is a martingale with mean
  one under each `P ρ`, and Ville's inequality bounds its crossing probability.
- Lemma 5.1 proves more than it states: for `k = 1` the process is the normal mixture likelihood
  ratio with mixing distribution `N(μ, σ²/g)`, hence a martingale (`gaussMixE_eq_normalMixLR`).
- Theorem 4.1 in Lean is the closed form for any injective design: the `β`-integral is
  `t^{p/2} C_X` with `C_X = ∫ exp(−‖Xu‖²/2) du > 0` (`integral_beta`, `gaussConst_pos`), which
  cancels in the ratio, so the paper's `det(X'X)^{−1/2}` never needs computing.
- Lemma 6.1 needs the treatment to be independent of `(m, y(0), y(1))`, which randomization
  supplies; `popEx` builds it in. The risk decomposition `popEx_lsRes_sq_eq` also gives uniqueness
  of `γ*` when `Ω_W` is positive definite.
- Theorem 4.2 checks by hand: the `(1/n) log det` terms vanish, `b_n = ξ'Φξ/ν_n + O(n⁻²)`, and
  `a_n → ξ'Ωξ`, as printed.

## Not formalized

- The cited results: Definition 3.2 and the GROW/REGROW optimality in Theorem 4.1 (Grünwald, de
  Heide & Koolen 2021; Pérez-Ortiz et al. 2022), Wijsman's representation (Lemma 3.3), Stein's
  theorem (Theorem 3.4), and Einmahl's strong approximation (Proposition 5.2, Lemma C.1). Proving
  Lemma 3.3 would mean building the Haar measure of the scale-location group of Theorem 4.1 and
  the quotient-measure argument of Andersson 1982, which is out of scope here.
- The invariant sufficiency of `ξ̂_n` in Theorem 4.1, and every distributional claim: the noncentral
  t law of `ξ̂_n`, the F laws of Theorem A.1, and the coverage of Corollary A.2. The library has no
  t or F distributions.
- The asymptotic results: Theorems 4.2, 4.5, and 5.4, Lemmas B.3 and C.2, and the limit in
  Theorem 5.5. Theorem 5.4 and Lemma C.2 need Einmahl's strong approximation, which neither
  Mathlib nor PaperLib has (PaperLib's KMT coupling rests on an axiom). Theorem 4.2 and Lemma B.3
  are strong-law arguments like Proposition 5.3, but in Section 4's Gaussian model the design
  enters only through the assumption `(1/n)W'W → Ω_W`, not as an i.i.d. sample, and the step
  `(1/n)W'ε → 0` that Lemma B.3 credits to "the strong law" needs more than that assumption
  (for example i.i.d. rows, or a martingale strong law for a fixed design), so I left both
  unformalized rather than add a hypothesis the paper does not state. In the i.i.d. case the
  first claim of Lemma B.3 is `ae_tendsto_olsHat`. Theorem 4.2 also needs the matrix `log det`
  asymptotics, which I did not formalize. Theorem 4.6's leading terms are asymptotic too; only
  its exact parts are formalized.
- The inequality of Theorem 5.5. Lemma C.3 and the convexity steps are routine, but `F(1) ≥ 0` is
  tight to fourth order at `v = 1` (finding 3).
- The `d > 1` forms of Theorem 4.1, Corollary 4.3, eq. (18), Lemma B.1, and Lemma B.5, the general
  `k` and `d` of Corollary 4.4 and Proposition 4.7, and vector covariates in Lemma 6.1. They are the
  same algebra with matrices; the Python mirror checks Proposition 4.7 with general blocks.
- The examples of §7, the comparisons with fixed-`n` procedures and with AIPW and empirical
  Bernstein confidence sequences in the supplement, and the figures.
