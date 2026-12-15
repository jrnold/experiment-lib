# Proof check: Deng, Xu, Kohavi & Walker, "Improving the sensitivity of online controlled experiments by utilizing pre-experiment data" (WSDM 2013)

Lean: `ExperimentLib/Papers/DengXuKohaviWalker/` (namespace
`ExperimentLib.DengXuKohaviWalker`): `ControlVariate.lean`, `Sampling.lean`,
`Stratification.lean`, `Paper.lean`. Sorry-free; `#print axioms` on all 28 aliases in `Paper.lean`
shows only `propext`, `Classical.choice` and `Quot.sound`. Built by the
`ExperimentLib.Papers.DengXuKohaviWalker.+` glob in `lakefile.toml`. Python mirror:
`tests/test_exact_deng_xu_kohavi_walker.py` (exact `Fraction` enumeration of independent samples
from small populations; 61 tests pass).

Source: the WSDM 2013 paper (DOI 10.1145/2433396.2433413), read from the PDF in Zotero
(`4R65GSPX`); a copy, page images and extracted text are in
`~/data/experiment-lib/papers/cuped-2013/`. There is no arXiv version. The paper is under
ACM copyright, so `formalPapers := .ineligible`, and the metadata has `arxiv := ""`,
`arxivVersion := 0`. Numbered displays are equations (1)–(8); there are no numbered theorems, so
unnumbered claims are labelled by section.

## Summary

The mathematics of CUPED is correct and elementary. For any fixed `θ`, the control-variate mean
(3) and the CUPED delta (7) are unbiased when the covariate is unaffected by treatment; with a
covariate that treatment moves, the bias is exactly `−θ(E X₁ − E X₀)`, which is the paper's §5.3
warning. The optimal `θ = cov(Y, X)/var X` (4), the factor `1 − ρ²` for one sample (5), the
optimality of `E(Y | X)` among nonlinear adjustments (6), the between/within decomposition of
§3.1.1, the variance of the stratified mean (2), and the Appendix A identity between indicator
control variates and post-stratification all hold exactly.

I found one minor error and three remarks:

1. **The two-sample factor `1 − ρ²` of §3.2.2 is exact only when treatment leaves `var Y` and
   `cov(Y, X)` unchanged (minor).** Verified by a Lean counterexample.
2. **Post-stratification (§3.1.2) matches eq. (2) only asymptotically (remark).** Verified by exact
   enumeration in Python.
3. **Appendix A's identity needs per-arm coefficients, but §3.2.2 asks for a pooled `θ` (remark).**
   Verified in Python.
4. **Appendix B's linearization is asymptotic (remark).** Only its exact final step is formalized.

## Setting as formalized

- A superpopulation is a `FiniteDesign Ω`: a finite set of user types with probabilities. Each type
  carries potential outcomes `Y₁, Y₀` and covariate values `X₁, X₀` (`X₁ = X₀` for a
  pre-experiment covariate). Distributions with infinite support are not covered. Every identity
  used is a moment identity, so nothing in the paper depends on finite support, but the Lean
  statements are only for that case.
- One sample of `n` independent draws is `iidDesign D n`, a product design. Two arms are
  `expDesign D nt nc` on `Fin nt ⊕ Fin nc`: the first `nt` draws record `(Y₁, X₁)` and the last
  `nc` record `(Y₀, X₀)`. This is the paper's model: independent realizations in each arm.
- `θ` is fixed (not estimated) in every unbiasedness and variance statement, as in the paper.
  An estimated `θ̂` makes `Δcv` a ratio estimator with `O(1/n)` bias; the paper does not claim
  otherwise.
- Stratified sampling (eq. (2)) is `stratDesign`: `nₖ` independent draws from the conditional
  distribution of each stratum.
- Appendix A is stated for an arbitrary finite distribution `D`; sample moments are the special
  case where `D` is the uniform design on the sample (`Statistics.DesignBased.uniformDesign`).
- `ExperimentLib/Results/Bipartite/CupedVar.lean` does not fit this paper: it concerns
  variance estimators for the bipartite ERL estimator. Its one-draw algebra uses `Var_cv`
  from `Statistics/Regression/ControlVariate.lean`, as this paper does.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (1), §2.1 | `Δ` unbiased; `var Δ = var Ȳ⁽ᵗ⁾ + var Ȳ⁽ᶜ⁾` | correct | `E_deltaCV`, `Var_deltaCV` at `θ = 0` |
| §3.1.1 display | `var Ȳ = ∑(wₖ/n)σₖ² + ∑(wₖ/n)(μₖ − μ)² ≥ var Ŷstrat` | correct | `Var_total`, `strat_display` |
| Eq. (2) | stratified mean unbiased, variance `∑wₖσₖ²/n` | correct (proportional allocation) | `E_yStrat`, `Var_yStrat`, `Var_yStrat_prop` |
| §3.1.2 | post-stratification "enjoys the same variance reduction" | asymptotic only (finding 2) | Python only |
| Eq. (3), §3.2.1 | `Ŷcv` unbiased; `var = var(Y − θX)/n` | correct | `E_yCV`, `Var_yCV`, `Var_cv`, `Var_cv_lt_iff` |
| Eq. (4) | `θ* = cov(Y,X)/var X` minimizes | correct; unique when `var X > 0` | `thetaStar_optimal`, `thetaStar_unique` |
| Eq. (5) | `var Ŷcv = var Ȳ (1 − ρ²)` | correct; the printed form drops the `1/n` (writes var(Y)), and the Lean reads it as var(Ȳ), as the display before it does | `Var_yCV_opt`, `Var_thetaStar_corr` |
| §3.2.1, `1 − R²` | several control variates | not formalized | none |
| Eq. (6) | `E(Y \| X)` is the optimal `f` | correct | `condMean_optimal`, `Var_sub_fun` |
| Eq. (7) | `Δcv` unbiased | correct for every fixed `θ` | `deltaCV_unbiased`, `E_deltaCV`, `Var_deltaCV` |
| §3.2.2 | `var Δcv = var Δ (1 − ρ²)` | needs equal second moments (finding 1) | `common_theta_counterexample`; repairs `deltaCV_opt`, `thetaStar_delta_eq`, `deltaCV_opt_equal` |
| §3.3, App. A | indicator control variates reproduce `Ŷstrat` | correct per sample (finding 3) | `appA_cv_eq_strat`, `appA_normal_eqs`, `appA_binary_theta` |
| §4.2 | missing pre-period data | no precise claim | none |
| §4.3, §5.3 | covariate must be unaffected by treatment | correct; bias `−θ(E X₁ − E X₀)` | `E_deltaCV` |
| Eq. (8), App. B | `θ = β₁ᵀΣβ₂/β₂ᵀΣβ₂` | exact step only (finding 4) | `appB_theta` |
| §5 | empirical results | not formalized | none |

## Findings

### 1. The two-sample factor `1 − ρ²` needs equal second moments (minor)

§3.2.2 (p. 5) says that "with the optimal choice of θ from Eq (4), we have that ∆cv reduces
variance by a factor of ρ² compared to ∆, i.e. var(∆cv) = var(∆)(1 − ρ²)", and then that the same
`θ` must be used in both arms, estimated from the pooled data, with an impact on variance
reduction that "will likely be negligible".

With a common `θ` and independent arms,
`var Δcv = var(Y₁ − θX₁)/nt + var(Y₀ − θX₀)/nc` (`Var_deltaCV`). Its minimizer is
`θ* = (cov(Y₁,X₁)/nt + cov(Y₀,X₀)/nc)/(var X₁/nt + var X₀/nc)` (`thetaStar_delta_eq`), and the
minimum is `var Δ (1 − ρ_Δ²)`, where `ρ_Δ = cor(Δ, Δ_X)` is the correlation of the outcome delta
with the covariate delta (`deltaCV_opt`). This equals `var Δ (1 − ρ²)` with the per-user
`ρ = cor(Y, X)` when treatment leaves `var Y` and `cov(Y, X)` unchanged (`deltaCV_opt_equal`), for
example under an additive effect. It can fail otherwise, even when both arms have the same `ρ`.

Counterexample (`common_theta_counterexample`, and `test_common_theta_counterexample` in Python):
`X = ±1` with probability `1/2` each, `Y₀ = X`, `Y₁ = 2X` (a multiplicative effect), one user per
arm. Both arms have `ρ² = 1`, so the printed formula gives `var Δcv = 0`. But the per-arm optima
are `θ = 2` and `θ = 1`, and `var Δcv = (2 − θ)² + (1 − θ)² ≥ 1/2` for every common `θ`, against
`var Δ = 5`. The example is extreme on purpose; in practice the shortfall is small when the
effect barely changes second moments, which is the paper's "likely negligible". The finding is
minor because the paper flags the issue in words and the conclusion (a large reduction when
`ρ` is large) survives.

### 2. Post-stratification is unbiased and as efficient as eq. (2) only asymptotically (remark)

§3.1.2 builds the strata after the data arrive, so the counts `nₖ` are random, and says the
resulting delta "enjoys the same variance reduction as the stratified average in Eq. (2)". It
cites Asmussen and Glynn (2008, p. 153) for the justification, which is asymptotic. At a finite
`n` the post-stratified mean is undefined when a stratum is empty, which happens with positive
probability; conditional on every stratum being non-empty it is unbiased, but its variance
`∑ₖ wₖ²σₖ² E[1/nₖ | ·]` exceeds `∑ₖ wₖσₖ²/n` once the counts can differ from `n wₖ`.

Verified by exact enumeration (`test_post_stratification_is_only_asymptotic`): two strata of
weight `1/2`, `n = 2, 3, 4, 6`. Every `n` has positive probability of an empty stratum; the
conditional mean equals `E Y`; the conditional variance equals `∑wₖσₖ²/n` at `n = 2` (counts
forced to `1, 1`) and is strictly larger at `n = 3, 4, 6`. I did not formalize this in Lean: it
needs the conditional law of the counts given non-emptiness, and the paper makes no exact claim.

### 3. Appendix A's identity is per sample; a delta needs per-arm coefficients (remark)

Appendix A shows that with stratum indicators as control variates, `θ̂ = ĉov(Y, X)/v̂ar(X)`, and
the known weight `w = E X`, the control-variate mean equals the post-stratified mean. This is
exact (`appA_cv_eq_strat`, `appA_binary_theta`); the coefficients `θₖ = Ȳₖ − Ȳ₀` solve the
normal equations (`appA_normal_eqs`); and the identity holds for any weights summing to one, with
no condition on the stratum counts (`Ȳₖ` is taken as `0` for an empty stratum on both sides).

For a delta, the identity gives `Δcv = Δstrat` only if `θ̂` is computed separately in each arm.
§3.2.2 tells the reader to use the same `θ` in both arms, estimated from pooled data, and with a
pooled `θ̂` the two estimators differ. `test_appendix_a_pooled_theta_differs` gives a six-user
example where they differ and where per-arm coefficients reproduce `Δstrat`. §3.3's statement
that the two approaches "produce identical estimates" is about one sample, so this is a caveat,
not an error.

### 4. Appendix B is asymptotic (remark)

Appendix B linearizes the ratio metrics `∑Y/∑N` and `∑X/∑M` by a first-order Taylor expansion and
then applies the scalar result to the linear combinations `β₁ᵀZ` and `β₂ᵀZ` of the user-level means
`Z = (Ȳ, N̄, X̄, M̄)`. Only the last step, `θ* = β₁ᵀΣβ₂/β₂ᵀΣβ₂` for exact linear combinations, is
formalized (`appB_theta`); the `≐` step is asymptotic. Two small points about the display: the
first line's `θE(X_{i,k})` is not the mean of the ratio `∑X/∑M` at finite `n` (it cancels in the
delta), and the `β` vectors are correct (`β₁ = (1/μ_N, −μ_Y/μ_N², 0, 0)`).

## Checked and correct, with no finding

- The §3.1.1 display, read as `var(Ȳ)` for `n` independent draws, is the law of total variance
  divided by `n` (`Var_total`, `strat_display`). The inequality is strict exactly when the stratum
  means differ, as the paper says; Lean proves the weak inequality.
- Eq. (2) under proportional allocation `nₖ = n wₖ` has variance `∑ₖ wₖσₖ²/n`
  (`Var_yStrat_prop`); for a general fixed allocation it is `∑ₖ wₖ²σₖ²/nₖ` (`Var_yStrat`).
- The variance display after eq. (3) is correct; the adjustment helps exactly when `θ` lies
  strictly between `0` and `2θ*` (`Var_cv_lt_iff`), a fact the paper does not state.
- Eq. (6): `var(Y − f(X)) = var(Y − E(Y|X)) + var(E(Y|X) − f(X))` for every `f`
  (`Var_sub_fun`), so `E(Y | X)` is optimal, and optimal up to an additive constant only.

## Not formalized

- The `1 − R²` display for several control variates (a matrix inverse statement; the library has no
  finite-design OLS layer to reuse).
- §3.1.2 post-stratification with random counts (finding 2; Python only).
- §4.2, which describes a construction (presence indicator plus a constant fill-in) without a
  precise claim; it reduces to stratification on presence plus control variates within the
  present stratum, both of which are covered.
- Appendix B's Taylor step and the CLT it relies on, and §5's empirical results.
