# Proof check: Dimmery, Bakshy & Sekhon, "Shrinkage Estimators in Online Experiments" (arXiv:1904.12918)

Lean: `ExperimentLib/Papers/DimmeryBakshySekhon/` (namespace
`ExperimentLib.DimmeryBakshySekhon`; the index is
`ExperimentLib.DimmeryBakshySekhon.Paper`). It has no `sorry`. `#print axioms` on every
`Paper.lean` alias shows only `propext`, `Classical.choice` and `Quot.sound`. The glob
`ExperimentLib.Papers.DimmeryBakshySekhon.+` in `lakefile.toml` builds it. Python mirror:
`tests/test_exact_dimmery_bakshy_sekhon.py` (exact `Fraction` checks of the algebra, the
counterexample's arithmetic and pointwise bound, plus seeded Monte Carlo sanity checks of the
risk statements). Linear: JRN-681.

Source: arXiv v1 (2019-04-29, the only version; KDD 2019), LaTeX source, arXiv non-exclusive
distribution licence 1.0, so the paper is ineligible for formal-papers. A copy and `SOURCE.md` are
in `~/data/experiment-lib/papers/1904.12918/`. Zotero `I77MMC3Z`. The paper has no
numbered theorems. Its displays are numbered consecutively in the PDF: (1) the estimator, (2) and
(3) variance estimators, then Appendix A's (4) posterior, (5) marginal, (6) empirical Bayes
estimator and (7) naive variance, and Appendix B's (8) hyperparameter posterior, (9) posterior
variance, (10) and (11) its two terms.

## Summary

The paper's headline guarantee is right only for the case it says it assumes. §2 motivates
Eq. (1) under a common standard error and calls it "guaranteed to be both consistent and more
accurate than the naïve estimator". With a common `σ` and `K ≥ 4`, Lean proves this: the
positive-part estimator shrinking to the grand mean has strictly smaller compound MSE than the
sample means for every `μ` (`js_risk_lt`). But Eq. (1) as printed uses an arm-specific `σₖ`, the
Facebook experiments it is applied to have arms of different sizes, and with unequal `σₖ`
the guarantee fails (major). Lean has a 20-arm instance where Eq. (1)'s compound MSE exceeds
`8/5` while the sample means' is `1 + 19·10⁻⁶` (`cx_not_dominate`).

The second finding is a formula slip with practical weight (moderate). Eq. (3), the variance
estimator the paper recommends for intervals, prints `ξₖ s²/K` as its middle term; the appendix
derivation it cites gives `ξₖ σₖ²/K` (Eq. (9)). As printed, the middle term is `σ²(K − 3)/K`,
which does not fall as the shrinkage grows, and Eq. (3) is then at least the unshrunk variance
`σ²` whenever `s² ≥ Kσ²`. With Eq. (9) the derivation holds, and exactly (not approximately)
under the untruncated Gamma posterior the appendix uses.

Smaller findings. At `K = 3` Eq. (1) is the sample mean (`K − 3 = 0`), so §3.1's "so long as there
are three arms empirical Bayes provides greater accuracy than the MLEs" is off by one: the gain
starts at four arms, as the paper's own Figure 4 shows (minor). §2's consistency argument assumes
`(K − 3)/s²` converges to a constant, which fails when all true means are equal; consistency still
holds, by a bound that needs no such step (minor). §2 cites Stein (1956) for `K > 3`, the right
threshold for the grand-mean target, though Stein's fixed-target result is `K ≥ 3` (nit).
Appendix A prints `ȳ` for `m̄` (nit).

The sequential results (§3.2, Thompson sampling) are simulations with no theorem, and the bandit
uses a beta prior fitted to the arm means, not Eq. (1). Nothing there to formalize.

## Setting as formalized

- **Data.** `K` arms indexed by a `Fintype ι`; observed means `m : ι → ℝ` (or
  `y : EuclideanSpace ℝ ι`). Squared standard errors `σ2 : ι → ℝ`, known.
- **Estimator.** `mbar`, `s2 = ∑ₖ (mₖ − m̄)²`, `xi σ2 m k = min (σ2 k (K − 3)/s2 m) 1`, and
  `js σ2 m k = m̄ + (1 − ξₖ)(mₖ − m̄)`, exactly Eq. (1). Lean's `x / 0 = 0` makes `ξ = 0` when
  `s² = 0`, where every arm equals `m̄` and `ξ` is irrelevant.
- **Model.** `m ~ multivariateGaussian μ (σ² • 1)` for the dominance theorem and
  `multivariateGaussian μ (diagonal σ2)` for the counterexample. Loss is compound squared error
  `∑ₖ (m̂ₖ − μₖ)²`, the paper's "compound mean squared error".

## Findings

### 1. The dominance guarantee fails with unequal standard errors (major)

§2: "we motivate an improved estimator which is guaranteed to be both consistent and more
accurate than the naïve estimator. In particular, the estimator we will focus our attention on is
... [Eq. (1)]", with `ξₖ = min(σₖ²(K − 3)/s², 1)` and `σₖ` "the standard error of the means". The
paper says it assumes homoskedasticity and that "similar derivations are straightforward in the
case of variances that differ", but it states Eq. (1) with `σₖ` and applies it to experiments in
which, as §3.1 notes, "the sample sizes vary by arm".

*Verified in Lean* (`Heteroscedastic.lean`, `cx_not_dominate`). Take `K = 20`, arm 0 with
`σ₀² = 1` and `μ₀ = 2`, arms 1–19 with `σₖ² = 10⁻⁶` and `μₖ = 0`. On the event
`G = {(m₀ − 2)² < 9/4, mₖ² < 1/100 for k ≥ 1}`, `s² ≤ ∑ mₖ² < 12.44 < 17 = σ₀²(K − 3)`, so
`ξ₀ = 1` and `m₀ᴶˢ = m̄ < 0.27`, an error above `1.73` (`cx_pointwise`). Chebyshev on each
coordinate gives `P(Gᶜ) ≤ 4/9 + 19·10⁻⁴` (`cx_good_prob`). So Eq. (1)'s compound MSE is at least
`2.9 · 0.5536 > 8/5` (`cx_js_risk_gt`), against `1 + 19·10⁻⁶` for the sample means
(`cx_mle_risk`).

The mechanism is general: `ξₖ` compares one arm's noise with a spread `s²` that precise arms keep
small, so a noisy arm is pulled most or all of the way to `m̄` even when its mean is far from the
rest. The failure does not need an extreme ratio of standard errors. In the seeded simulations of
the Python mirror (not Lean), Eq. (1) has about 3 times the sample means' compound MSE at a 10:1
ratio (the same 20 arms with `σₖ = 0.1` for `k ≥ 1`), and about 1.7 times at a 2:1 ratio (ten
arms, one with twice the standard error of the rest and a mean three of its standard errors away:
5.6 against 3.25).

A Stein's-unbiased-risk calculation (by hand, not in Lean; the mirror checks it against a
simulation) gives the excess risk of Eq. (1) without the clip, under unequal `σₖ`, as
`E[(c² + 4c)∑σₖ⁴dₖ²/s⁴ − 2c((K − 1)/K)∑σₖ⁴/s²]` with `c = K − 3` and `dₖ = mₖ − m̄`. The integrand
is positive when one arm's `σₖ` dominates and its deviation carries more than
`2(K − 1)/(K(K + 1))` of `s²`. With equal `σₖ` it reduces to the classical `−(K − 3)²σ⁴E[1/s²]`.

*Repair, verified in Lean* (`GrandMean.lean`, `js_risk_lt`): with a common `σ ≠ 0` and `K ≥ 4`,
`E∑ₖ(mₖᴶˢ − μₖ)² < E∑ₖ(mₖ − μₖ)² = Kσ²` for every `μ`. The proof projects onto the contrast space
`(span 1)ᗮ`, where `mₖ − m̄` lives and `s² = ‖Pm‖²`; the projection of a standard Gaussian is
standard Gaussian there (TauCeti), and an orthonormal basis turns the problem into positive-part
James–Stein toward zero in dimension `K − 1 ≥ 3`. That canonical result (`PositivePart.lean`,
`jsPlus_risk_lt`) combines PaperLib's Stein risk identity for the ordinary James–Stein estimator
(`jamesStein_mse_lt_ml`, proved with PaperLib's coordinatewise Gaussian integration by parts) with
a new proof that the positive part lowers the risk (Baranchik 1964): pointwise
`‖δ⁺ − θ‖² = ‖δᴶˢ − θ‖² − a²‖y‖² − 2a⟪θ, y⟫` with `a = ((d − 2)/‖y‖² − 1)⁺`, and
`E[a(y)⟪θ, y⟫] ≥ 0` because pairing `y` with `−y` compares the `N(θ, I)` and `N(−θ, I)` densities,
whose difference has the sign of `⟪θ, y⟫` (`integral_mul_inner_nonneg`). Mathlib has no Gaussian
integration by parts for this; PaperLib and TauCeti supply it.

Severity: major, because the guarantee is the paper's main selling point for using Eq. (1) as a
default, and the estimator as printed and applied is the heteroscedastic one.

### 2. Eq. (3) has `s²` where its derivation has `σ²` (moderate)

Eq. (3): `V(mₖᴶˢ) ≈ (1 − ξₖ)σₖ² + ξₖ s²/K + 2ξₖ²(mₖ − m̄)²/(K − 3)`. Appendix B, Eq. (9), which
the text says it derives: `(1 − ξ)σ² + ξσ²/K + 2ξ²(mₖ − m̄)²/(K − 3)`. Eq. (11)'s derivation gives
`σ⁴ E[τ⁻²]/K = σ²ξ/K`, so Eq. (9) is the right one.

*Verified in Lean* (`Variance.lean`). The two differ by `ξ(s² − σ²)/K` (`varMain_sub_varApp`).
With the unclipped `ξ = σ²(K − 3)/s²`, the printed middle term is `σ²(K − 3)/K`
(`varMain_middle`), and Eq. (3) is at least `σ²` whenever `s² ≥ Kσ²` (`varMain_ge`): the interval
for the shrunk estimate is no narrower than for the sample mean. Example (`var_example`): `K = 10`,
`σ² = 1`, `s² = 70`, `mₖ − m̄ = 1` gives `1.603` from Eq. (3) and `0.913` from Eq. (9).

*Eq. (9) verified in Lean* (`posterior_var_eq`): with `τ⁻² | m ~ Gamma((K − 3)/2, s²/2)` (the
untruncated posterior), Eq. (10) `E[(1 − σ²τ⁻²)σ²] = (1 − ξ)σ²` and Eq. (11)
`σ⁴(E[τ⁻²]/K + (mₖ − m̄)² Var τ⁻²) = σ²ξ/K + 2ξ²(mₖ − m̄)²/(K − 3)` hold exactly, using TauCeti's
Gamma mean and variance. The paper's `≈` covers only the truncation of `τ² ≥ σ²` and the
positive-part clipping of `ξ`. The step that the conditional posterior of `μ` is `N(m̄, τ²/K)`
and the law of total variance are checked by hand.

I cannot tell which formula the paper's simulations used. If Eq. (3) was implemented as printed,
it would push coverage up, which fits the report that 60% of arms have above-nominal coverage;
this is a suspicion, not a finding. Severity: moderate, since a reader implementing §2 would
compute the wrong interval.

### 3. At `K = 3` Eq. (1) is the sample mean (minor)

§3.1: "so long as there are three arms empirical Bayes provides greater accuracy than the MLEs".
With `K = 3`, `ξₖ = min(0/s², 1) = 0` and `mₖᴶˢ = mₖ` for every data vector and every `σₖ`
(`js_eq_self_of_card_three`, verified in Lean), so the two estimators have the same MSE. The
sentence is off by one, and the paper's own Figure 4 (change in compound MSE against the number
of arms) agrees with Lean: every experiment's line starts at 0% at three arms and falls from four
arms on. I read that off the figure file in the arXiv source (`images/mse_by_num_arms.pdf`). The
repair is the threshold of `js_risk_lt`: a strict gain for `K ≥ 4` with a common `σ`. For `K ≤ 2`,
`ξₖ < 0` and Eq. (1) expands arms away from `m̄` (`xi_neg_of_card_lt_three`); the paper does not
use `K < 3`, so this is a remark.

Not resolved: §3 says the seventeen experiments have "a minimum of 3 treatment groups". A
three-arm experiment would show a change of exactly zero in Figure 3, and no point there sits at
zero without an error bar. I cannot tell from the figures whether a three-arm experiment is among
those plotted.

Severity: minor, a slip in one sentence that the paper's own figure corrects.

### 4. The consistency argument has a gap at equal means (minor)

§2: "`(K − 3)/s²` will converge to a constant, while each `σₖ²` will asymptotically approach zero.
Thus, `ξₖ` ... will approach zero by Slutsky's theorem." When all `μₖ` are equal, `s² → 0` too.
With a common `σ`, `ξₖ` is then the same for every `σ` (`xi_scale_free`, verified in Lean), so it
does not tend to zero. The conclusion survives: `|mₖᴶˢ − mₖ| ≤ √(σₖ²(K − 3))` for every data
vector (`abs_js_sub_le`), because `ξₖ|mₖ − m̄| ≤ min(σₖ²(K − 3)/s, s)`. Hence if `mₖ → μₖ` in
probability and `σₖ → 0`, then `mₖᴶˢ → μₖ` in probability (`tendstoInMeasure_js`, verified in
Lean), for any configuration of means and without the other arms' errors shrinking.

### 5. Nits

- §2 cites Stein (1956) for inadmissibility "for `K > 3`". That is the threshold for shrinking to
  the estimated grand mean (dimension `K − 1 ≥ 3`, as proved here); Stein's result for a fixed
  target is `K ≥ 3`.
- Appendix A, Eq. (6), prints `ȳ` for `m̄` in arXiv v1 (the KDD proceedings PDF has `m̄` there).
  The sentence after Eq. (7) and the alternative-prior display print `ȳ` in both versions.
- Appendix B's summary says "For full details on this derivation, see Appendix B", inside
  Appendix B.

## Checked and correct

- Appendix A: `E[(K − 3)/s²] = 1/τ²` for `mₖ ~ N(μ, τ²)` i.i.d., `K ≥ 4`
  (`integral_K3_div_s2`, verified in Lean via the projection to `K − 1` dimensions and PaperLib's
  `E‖z‖⁻² = 1/(d − 2)`).
- Appendix A, positive part: restricting `ξ ≤ 1` lowers the risk (`jsPlus_risk_le`).
- Appendix A, the description of `ξ` as the noise-to-sample-variance ratio "smaller by a factor of
  `(K − 3)/(K − 1)`": checked by hand.
- Appendix B, Eq. (8): the flat-prior posterior `τ² | m ~ Inverse-Gamma((K − 3)/2, s²/2)` and
  `μ | τ², m ~ N(m̄, τ²/K)`: integrating `(τ²)^{−K/2} exp(−K(m̄ − μ)²/(2τ²) − s²/(2τ²))` over `μ`
  gives `(τ²)^{−(K−1)/2} exp(−s²/(2τ²))`. Checked by hand.
- Appendix B, mixture view: mean `m̄ + (1 − ξ)(mₖ − m̄)` and variance
  `(1 − ξ)σ² + σ²ξ/K + ξ(1 − ξ)(mₖ − m̄)²` (`mixture_mean`, `mixture_var`, verified in Lean as
  moment algebra).
- Appendix B, alternative prior `p(τ²) ∝ 1/τ²`: the posterior of `τ⁻²` becomes
  `Gamma((K − 1)/2, s²/2)`, which replaces `K − 3` by `K − 1`. Checked by hand.

## Formalized and not formalized

Formalized: Eq. (1) and its deterministic properties (`Estimator.lean`); positive-part
James–Stein dominance in the canonical problem (`PositivePart.lean`); dominance of Eq. (1) with a
common standard error and `E[(K − 3)/s²] = 1/τ²` (`GrandMean.lean`); the heteroscedastic
counterexample (`Heteroscedastic.lean`); Eqs. (3), (9)–(11) and the mixture view
(`Variance.lean`).

Not formalized:
- Eqs. (2), (4), (5), (7): the Normal–Normal conjugate posterior with known hyperparameters,
  standard.
- Eq. (8) and the law-of-total-variance step of Appendix B (improper-prior posteriors); checked by
  hand. Lean takes the Gamma posterior as given.
- §3 simulations, including the sequential Thompson-sampling results of §3.2. They have no
  theorem to check, and they use a beta prior rather than Eq. (1).
- §3.1's cited fact that the expected maximum of two identical normals exceeds either mean.
- A dominance statement for unequal `σₖ` under extra conditions (minimax conditions of the Bock
  type). The counterexample shows some condition is needed; I did not formalize which suffices.
