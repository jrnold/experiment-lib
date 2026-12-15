# Proof check: Deng, Hagar, Stevens, Xifara, Yuan & Gandhi, "From Augmentation to Decomposition: A New Look at CUPED in 2023" (arXiv:2312.02935)

Lean: `ExperimentLib/Papers/DengHagarStevens/` (namespace
`ExperimentLib.DengHagarStevens`): `Augmentation.lean`, `ANA.lean`, `Paper.lean`. Sorry-free;
`#print axioms` on all 23 aliases in `Paper.lean` shows only `propext`, `Classical.choice` and
`Quot.sound`. Built by the `ExperimentLib.Papers.DengHagarStevens.+` glob in `lakefile.toml`.
It imports the CUPED formalization (`Papers/DengXuKohaviWalker/Sampling.lean`) for the
control-variate algebra and the two-arm sampling design. Python mirror:
`tests/test_exact_deng_hagar_stevens.py` (exact `Fraction` arithmetic; 37 tests pass).

Source: arXiv v1 (the only version on 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/2312.02935/src/main.tex`, licence CC BY 4.0 (so
`formalPapers := .eligible`). Zotero `9IX8GAUB`. Numbered displays are equations (1)–(5); the two
regression displays are tagged ANCOVA1 and ANCOVA2. There is one Theorem, with two parts,
eqs. (4) and (5). The paper prints no proofs: the Theorem is stated without one, and the §4.1
inequality comes with "The proof is omitted here". Unnumbered claims are labelled
by section.

## Summary

The augmentation view of CUPED (§2.1, first and second insights), the weights of the optimal `θ`
in §2.2, the posterior-mean coefficients (3) and the minimum-error `θ` of the Theorem (4) are
correct. Three claims are false as printed, each in a way that is easy to repair, and each is
verified by a Lean counterexample:

1. **Eq. (5) maximizes the correlation only when the posterior weight on `Δ₂` is positive
   (minor).** When it is negative, the printed `θ` is the minimizer and no maximizer exists.
2. **The strict inequality of §4.1 is only weak (minor).** `1ᵀ(I − S)Λ1 ≤ Aσ²`, with equality
   exactly when `Σ1` is parallel to `Λ1`, for example `Λ = Σ = I`.
3. **The third insight holds exactly only for linear metrics or equal arm sizes (minor).** For a
   percentile or ratio metric with unequal arms, `Δ_pre(M)` is not mean zero at a finite sample
   size.

One nit: §2.2's limit of `θ*` drops the division by `var X`, and the statement is exact, not
asymptotic.

## Setting as formalized

- §2 uses the CUPED folder's model: users are independent draws from a finite superpopulation
  (`FiniteDesign`), `iidDesign D n` for one sample and `expDesign D nt nc` for two arms. The third
  insight uses `armDesign D nt nc`, two independent arms as a product of two `iidDesign`s, so that
  a metric `M` can be any function of an arm's sample.
- §4.2 (the Theorem) is stated for random variables `δ₁, δ₂, ε₁, ε₂` on any finite probability
  space with the moment conditions `Moments`: `cov δ = Λ`, `cov ε = Σ`, `δ` and `ε` uncorrelated,
  and `E δ = E ε = 0`. Normality is not used; the Theorem is a second-moment statement. Index `0`
  in Lean is the paper's component 1 (the ANA component), index `1` is component 2.
- §4.1 is matrix algebra on the normal–normal posterior formulas `E[δ | Δ] = SΔ` and
  `var[δ | Δ] = (I − S)Λ` with `S = Λ(Λ + Σ)⁻¹`. These are taken as the definitions of the
  posterior mean and variance. The Gaussian conditioning that produces them is standard and is
  not formalized.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (1), first insight | a mean-zero augmentation keeps the mean | correct | `aug_unbiased` |
| Second insight | `var(δ̂ + θδ̂₀)`, optimal `θ`, minimum `var δ̂ (1 − corr²)` | correct | `aug_var`, `aug_opt`, `aug_min` |
| Third insight | `Δ_pre(M)` is mean zero for any metric `M` | exact only for means or equal arms (finding 3) | `deltaPre_max_counterexample`; `E_deltaPre`, `E_deltaPre_equal`, `E_deltaPre_mean` |
| §2.2, ANCOVA1 | pooled covariance `p cov_T + (1 − p) cov_C` | correct for a pre-experiment covariate | `Cov_mix`, `Cov_mix_pre` |
| §2.2, ANCOVA2 | weights `(1 − p) cov_T + p cov_C` | correct | `ancova2_identity` |
| Eq. (2) | optimal common `θ` | correct | `thetaStar_delta_eq` (CUPED folder) |
| §2.2 | `θ*` "converges to `(1 − p) cov_T + p cov_C`" | exact, and missing `/var X` (nit) | `thetaStar_p` |
| §2.2 | ANCOVA2 is better than ANCOVA1 | correct | `deltaCV_opt` (CUPED folder) |
| §2.2 | asymptotic equivalence with ANCOVA1, ANCOVA2 (Tsiatis et al.) | not formalized | none |
| Eq. (3) | coefficients of `E[δ \| Δ₁, Δ₂]` | correct | `bivmean` |
| §4.1 | `1ᵀ(I − S)Λ1 < Aσ²` | weak inequality only (finding 2) | `bayes_strict_fails`; `bayes_le`, `bayes_gap` |
| Theorem, eq. (4) | `θ = (Λ₁₁ − Σ₁₂)/(Λ₁₁ + Σ₁₁)` minimizes `E(δ − Δ*)²` | correct | `mse_eq`, `thetaErr_optimal`, `thetaErr_cuped` |
| Theorem, eq. (5) | printed `θ` maximizes `corr(δ, Δ*)` | needs `k > 0` (finding 1) | `thetaCorr_counterexample`; `thetaCorr_optimal` |
| §3, §5 | advantages; empirical results | not formalized | none |

## Findings

### 1. Eq. (5) maximizes the correlation only when `k > 0` (minor)

Write `a = Λ₁₁ + Λ₁₂`, `b = Λ₁₂ + Λ₂₂`, `B = Λ + Σ`, and
`k = b B₁₁ − a B₁₂ = (Λ₁₂ + Λ₂₂)(Λ₁₁ + Σ₁₁) − (Λ₁₁ + Λ₁₂)(Λ₁₂ + Σ₁₂)`. Then
`cov(δ, Δ*) = b + θa` and `var Δ* = B₂₂ + 2θB₁₂ + θ²B₁₁`, so

`corr(δ, Δ*) = (b + θa)/√(var δ · (B₂₂ + 2θB₁₂ + θ²B₁₁))`.

This function of `θ` has one critical point, `θ* = (aB₂₂ − bB₁₂)/k`, which is eq. (5). At `θ*`
the numerator is `b + θ*a = M/k` with `M = a²B₂₂ − 2abB₁₂ + b²B₁₁ ≥ 0`, so the correlation at the
critical point has the sign of `k`. When `k > 0` it is the maximum (`thetaCorr_optimal`, through
the real-variable lemma `corr_quad_bound`). When `k < 0` it is the minimum, the correlation there
is negative, and the supremum is approached as `θ` goes to `+∞` or `−∞` without being attained.
When `k = 0` eq. (5) divides by zero. Lean proves the `k > 0` case and the counterexample below;
the description of the `k < 0` case in general is by hand. Eq. (5) still finds the critical point of `corr²` correctly when `k < 0`. What fails is the sign of the correlation at that point.

`k/det(Λ + Σ)` is the coefficient of `Δ₂` in the posterior mean (3). So the paper's reading of
eq. (5), "a rescaled Bayesian posterior mean estimator such that `Δ₂` receives no shrinkage", is
right, but the rescaling divides by a negative number when the posterior weight on `Δ₂` is
negative, which flips the sign of the correlation.

Counterexample (`thetaCorr_counterexample`, and `test_theta_corr_counterexample`): three
independent fair signs `s, t, u` with `δ₁ = s`, `δ₂ = 0`, `ε₁ = t + u`, `ε₂ = t`. Then
`Λ = [[1, 0], [0, 0]]`, `Σ = [[2, 1], [1, 1]]`, `k = −1`, eq. (5) gives `θ = −1`, and
`corr(δ, Δ*(−1)) < 0 < corr(δ, Δ*(1))`. The example is a signal component that carries no
effect, which is the opposite of the paper's intended use. This `Λ` is singular (`Λ₂₂ = 0`), so `(δ₁, δ₂)` is a degenerate bivariate normal. The conclusion does not depend on that: `k` and both correlations are continuous in `Λ`, so a small `Λ₂₂ > 0` still gives `k < 0` and the same sign reversal. With the paper's §5 estimates `k > 0`
(`test_paper_estimates`), so the empirical section is unaffected. The finding is minor: the
formula is right on the region the paper has in mind and the statement is missing the condition.

### 2. The §4.1 inequality is weak, with equality when `Σ1 ∥ Λ1` (minor)

The paper states `1ᵀ(I − S)Λ1 < Aσ²` and omits the proof. The exact gap is

`Aσ² − 1ᵀ(I − S)Λ1 = g²/((λ² + σ²) det(Λ + Σ))`,
`g = Λ₁₁Σ₁₂ + Λ₁₁Σ₂₂ − Λ₁₂Σ₁₁ + Λ₁₂Σ₂₂ − Λ₂₂Σ₁₁ − Λ₂₂Σ₁₂`

(`bayes_gap`), so the weak inequality holds whenever `Λ + Σ` is positive definite and
`λ² + σ² > 0` (`bayes_le`). `g` is the cross product of the row sums `Λ1` and `Σ1`, so the gap is
zero exactly when the two vectors are parallel. `Λ = Σ = I` gives `1 = 1`
(`bayes_strict_fails`); any `Σ` proportional to `Λ` does too (`test_bayes_strict_fails`). In
words: decomposing the metric helps the Bayesian posterior only when the two components have
different signal-to-noise profiles. The finding is minor because equality is a measure-zero case.

### 3. The third insight is exact only for linear metrics or equal arms (minor)

The paper says that for "any metric" `M` computed on pre-experiment data, "e.g., `f(X)`-bar or a
percentile", `Δ_pre(M) = M(X_pre)_t − M(X_pre)_c` "is a mean-zero augmentation". The exact
statement is `E Δ_pre(M) = E M_{nt} − E M_{nc}` (`E_deltaPre`), the difference of the metric's
expectations at the two sample sizes. This is zero for a sample mean at any arm sizes
(`E_deltaPre_mean`) and for any metric when `nt = nc` (`E_deltaPre_equal`). For a non-linear
metric with unequal arms it is the difference of two finite-sample biases and is not zero.

Counterexample (`deltaPre_max_counterexample`, and `test_third_insight`): a fair `0/1` signal,
the sample maximum (the 100th percentile), arms of sizes 2 and 1: `E Δ_pre = 3/4 − 1/2 = 1/4`.
The Python test also shows a nonzero mean for a sample median of a skewed signal and for a ratio
metric. For metrics that are smooth functions of means the bias is `O(1/n)`, below the `O(1/√n)`
standard error, so the claim holds to first order and the practical advice stands. The finding
is minor: the paper's later sections lean on this insight for ratio and percentile metrics and
should say "asymptotically".

### 4. §2.2: the limit of `θ*` is missing `/var X`, and it is exact (nit)

After eq. (2) the paper says "This `θ` asymptotically converges to
`(1 − p) Cov_T[X, Y] + p Cov_C[X, Y]`". For a pre-experiment covariate eq. (2) equals
`((1 − p) cov_T + p cov_C)/var X` exactly at every sample size, with `p = nt/(nt + nc)`
(`thetaStar_p`): no limit is needed, and the division by `var X` is missing. The preceding
sentences work with covariances because the regression coefficient is `Cov/Var` with a common
denominator, so the meaning is clear.

## Checked and correct, with no finding

- The second insight's "variance reduction ... is equal to the correlation" means the squared
  correlation, as the display shows (`aug_min`).
- ANCOVA1's pooled covariance is `p cov_T + (1 − p) cov_C` only when the covariate has the same
  mean in both arms. The general mixture formula has a between-arm term
  `p(1 − p)(μ_{Y,T} − μ_{Y,C})(μ_{X,T} − μ_{X,C})` (`Cov_mix`), which vanishes for a
  pre-experiment covariate (`Cov_mix_pre`) and which the regression's treatment indicator absorbs
  in any case.
- The ANCOVA2 weights follow from an algebraic identity: with arm slopes `β_T, β_C` and the
  covariate centred at its pooled mean, the interacted-regression estimate is
  `Δ(Y) − ((1 − p)β_T + pβ_C)Δ(X)` (`ancova2_identity`). At `p = 1/2` the two weightings agree.
- Eq. (4): `E(δ − Δ*)² = (1 − θ)²Λ₁₁ + Σ₂₂ + θ²Σ₁₁ + 2θΣ₁₂` (`mse_eq`). It does not involve
  `Λ₁₂` or `Λ₂₂`. The minimizer reduces to CUPED's `−Σ₁₂/Σ₁₁` when `Λ₁₁ = 0`
  (`thetaErr_cuped`), as the paper says.
- §5's numbers are consistent with the formulas: the noise variance of `Δ₁` is about five times
  that of `Δ₂` (`4.020/0.811`), the effect variance ratio is below `1/7` (`0.576/4.329`), and the
  sampling variances order as `Δ₂ < ANA_corr < ANA_err`, as Figure 3 reports
  (`test_paper_estimates`).

## Not formalized

- The asymptotic equivalence of ANCOVA1 and ANCOVA2 with CUPED (cited from Tsiatis et al.). Only
  the exact weights and the ANCOVA2 algebra are proved; the library has no regression-asymptotics
  layer for this.
- The Gaussian conditioning behind `E[δ | Δ] = SΔ` and `var[δ | Δ] = (I − S)Λ`.
- §3 (flexible metric and augmentation forms), which makes no precise claim beyond the third
  insight, and §5 (empirical results on 25 experiments).
