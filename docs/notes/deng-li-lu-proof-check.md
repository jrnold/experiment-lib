# Proof check: Deng, Li & Lu, "On Post-Selection Inference in A/B Tests" (arXiv:1910.03788)

Lean: `ExperimentLib/Papers/DengLiLu/` (namespace `ExperimentLib.DengLiLu`).
Sorry-free; `#print axioms` on every alias in `Paper.lean` shows only `propext`,
`Classical.choice` and `Quot.sound`. Built by the `ExperimentLib.Papers.DengLiLu.+` glob
in `lakefile.toml`. Python mirror: `tests/test_exact_deng_li_lu.py` (exact `Fraction` arithmetic
for the conjugate-Gaussian quantities and the counterexamples, quadrature for everything with a
Gaussian tail integral; 53 tests pass). Linear: JRN-681. Zotero: `R4SAFACD`.

Source: arXiv v2 (30 May 2021, the latest on 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/1910.03788/src/preprint.tex`, licence arXiv
non-exclusive distribution 1.0 (so `formalPapers := .ineligible`). I also read three files of the
authors' released R code (`github.com/lycbest1-yicheng/ghidorah`, commit `851227c`, MIT licence;
copies in `~/data/experiment-lib/papers/1910.03788/code/`): `methods/BFBound/bfbound.R`,
`methods/EBmle/ebmle.R` and `methods/MixturePrior/mixture.R`.

The paper has no numbered theorems and no proofs. Its mathematical content is the numbered
displays, eqs. (1)–(14), Remark 1, and unnumbered claims in Sections 1.2, 2.2, 3.2 and 4.1–4.3:
(1) the conditional-MLE equation, (2) Tweedie's formula, (3) the James–Stein posterior mean,
(4)–(8) the Laplace-prior posterior mean and variance, (9)–(10) the Ghidorah mixture posterior,
(11) the adjusted p-value, (12)–(13) the cold-start bounds on the posterior mean and variance, and
(14) the bound on the posterior odds. So the check is of formulas, not of proofs.

## Summary

The formulas behind the methods the paper recommends are right. Tweedie's formula (2) holds for
every finite prior, and I prove it in that generality. The James–Stein mean (3), the Laplace
posterior mean and variance (4)–(5), the Ghidorah mixture rule (9)–(10), the two
experiment-splitting identities (Sections 2.2 and 4.1), the selection-bias formula behind eq. (1)
and Remark 1, and the variance-reduction claim of Section 4.2 all check out.

The errors are all in Section 4.3, the cold-start method. I found four, each minor, and the
authors' R code has the first two right:

1. **Eq. (14) is upside down (minor).** As printed, the posterior odds of `H₁` are at most the
   prior odds times `−e z log z`. That factor is at most one for every `z`, so no data could raise
   the odds of an effect, and a more significant result would lower them. The bound of Sellke,
   Bayarri & Berger (2001) goes the other way: the posterior odds of `H₁` are at most the prior
   odds divided by `−e z log z`. Lean counterexample (`postOdds_gt_printed_sbb_bound`); the R code divides.
2. **Eq. (13)'s bound has `P(H₁ | Δ)³` where `P(H₁ | Δ)` belongs (minor).** The printed
   expression is not an upper bound. Lean counterexample and repair (`printedVarBound_counterexample`,
   `postVar_null_mixture_le`); the R code computes the repaired bound.
3. **"Because of log-concavity, `E(μ | Δ, H₁) ≤ Δ`" needs more than log-concavity (minor).** The
   exact condition is that the marginal density is non-increasing at `Δ`
   (`postMean_le_iff_deriv_nonpos`). A log-concave alternative centred away from zero violates the
   claim (`postMean_gt_of_shifted`).
4. **Plugging the bound on `P(H₁ | Δ)` into eq. (13) does not bound the variance (minor).** The
   right side of eq. (13), even repaired, is not monotone in `P(H₁ | Δ)`. Lean counterexample for
   the trivial bound `w̄ = 1` (`varBound_not_mono`); a numerical one with the Sellke–Bayarri–Berger
   bound itself. The R code shares this one.

Two remarks and three nits, none of them an error in a result the paper relies on:

5. **The adjusted p-value (11) can exceed one (remark).** Under a prior with a point mass at
   zero, which Ghidorah and the cold-start prior both have, the mass at zero is counted in both
   `P(μ ≥ 0 | Δ)` and `P(μ ≤ 0 | Δ)`. Proved in Lean (`adjP_ge`, `adjP_gt_one`).
6. **Eq. (14), right way up, is not a bound over every log-concave alternative (remark).** A
   uniform alternative beats it by 2% at `z = 0.01`. Numerical check only.
7. **Eq. (1) writes `σ` for the standard deviation of `Δ`, which is `σ/√N` everywhere else
   (nit).**
8. **The Bernstein–von Mises justification for the interval `E(μ | Δ) ± 1.96 √Var(μ | Δ)` does not
   apply to a prior with a point mass at zero (nit).** Argued by hand, not formalized.
9. **Section 4.2 writes `Var(μ | X)` for `Var(μ | Δ)`, and Section 1.2's "5%" is 4.95% (nit).**

What I verified and how: findings 1 to 5 have Lean proofs (finding 4 in a weaker form than the
numerical example). Eqs. (4), (5) and (8) are not proved in Lean as statements about the Laplace
posterior; I derived them by hand and checked them by quadrature at 18 parameter points. Finding 6
and the `Δ ∓ b` asymptote of Section 3.2 are numerical only. Finding 8 is a hand argument. I did
not read Sellke, Bayarri & Berger (2001), which is not in the Zotero library: the direction of
their bound in finding 1 rests on the Lean counterexample to the printed direction, on the
authors' code, and on numerical Bayes factors for normal, Laplace and uniform alternatives.

## Setting as formalized

- `v : ℝ≥0` is the noise variance `σ²/N`, and `like v μ Δ = φ(Δ; μ, v)` is Mathlib's
  `gaussianPDFReal μ v Δ`. The prior `P` is any finite non-zero measure on `ℝ`
  (`[IsFiniteMeasure P] [NeZero P]`); the paper's priors are probability measures, with or without
  a density.
- The posterior is defined by Bayes' rule: `marg P v Δ = ∫ φ(Δ; μ, v) dP(μ)`,
  `postE P v h Δ = ∫ h(μ) φ(Δ; μ, v) dP(μ) / marg P v Δ`, and `postMean`, `postVar` from it. I did
  not derive these from a joint law of `(μ, Δ)` with Mathlib's conditional expectation. The two
  splitting identities are the exception: they are stated on an abstract probability space with
  `condExp`.
- `τ : ℝ≥0` is the prior variance, the paper's `τ²`. `postMeanG m₀ τ v Δ = (τΔ + v m₀)/(τ + v)` and
  `postVarG τ v = τv/(τ + v)`.
- A zero-inflated prior is `a • δ₀ + b • P₁` with `a, b : ℝ≥0` and `a + b > 0`; the weights need
  not sum to one, since the posterior does not change when the prior is rescaled.
  `postWeight a b δ₀ P₁ v Δ` is `P(H₁ | Δ)`.
- Selection: `selProb v μ S = ∫_S φ`, `selBiasMarg v μ S = ∫_S (Δ − μ) φ` and
  `selBias = selBiasMarg/selProb`, Lebesgue integrals over the selection set `S`.
- Laplace prior: `lapW`, `lapMean` and `lapF` are the printed formulas (6), (4) and (7), with `Φ`
  replaced by an arbitrary positive function. Lean does not connect them to `postMean` of a
  Laplace prior measure; see "What is not formalized".
- The adjusted p-value is `adjP P v Δ = 2 min{postE 1_{[0, ∞)}, postE 1_{(−∞, 0]}}`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §1.2 | reporting only `Δ > μ + 1.65σ/√N` overestimates `μ` | correct; general threshold and the maximum beside it | `selBias_illustration`, `selBias_Ioi`, `integral_sup'_ge` |
| Eq. (1) | right side is `E(Δ − μ ∣ ∣Δ∣ > K)` | correct, with `σ` read as the standard deviation of `Δ` (finding 7) | `selBias_abs_gt_eq`, `selBias_abs_gt_pos_iff` |
| Eq. (1) | the CMLE solves it | correct; by hand and numerically | not formalized |
| Remark 1 | marginal bias `E[(Δ − μ) 1{∣Δ∣ > K}]` | correct | `selBiasMarg_abs_gt_eq` |
| §2.2 | `E(Δ_B ∣ Δ_A) = E(μ ∣ Δ_A)` | correct | `split_mean` |
| Eq. (2) | Tweedie's formula, mean and variance | correct, for every finite prior | `tweedie_mean`, `tweedie_var` |
| Eq. (3) | James–Stein posterior mean | correct; the full conjugate posterior beside it | `postMean_gaussianReal`, `postMean_gauss`, `postVar_gauss`, `marg_gauss` |
| Eq. (4) | Laplace posterior mean | correct by hand and quadrature; Lean proves the cancellation behind it and that it is odd | `lap_cancel`, `lapMean_odd` |
| Eq. (5), (8) | Laplace posterior variance | correct by hand and quadrature | not formalized |
| Eqs. (6)–(7) | `b`, `w(Δ)`, `F(Δ)` | definitions | `lapW`, `lapF` |
| §3.2 | bounded bias correction | `∣E(μ ∣ Δ) − Δ∣ ≤ b` proved for the printed formula; the limit `Δ ∓ b` numerical only; the Gaussian contrast proved | `lapMean_bounded`, `gauss_correction_unbounded` |
| Eqs. (9)–(10) | Ghidorah posterior mean and variance | correct, for any two non-zero heads | `postMean_and_postVar_ghidorah` |
| §4.1 | `E(Δ_B² ∣ Δ_A) = E(μ² ∣ Δ_A) + σ²/N_B` | correct | `split_second_moment` |
| Eq. (11) | adjusted p-value | a definition; exceeds one under a zero-inflated prior (finding 5) | `adjP`, `adjP_ge`, `adjP_gt_one` |
| §4.2 | log-concave prior gives `Var(μ ∣ Δ) ≤ σ²/N` | correct; Prékopa's step proved from TauCeti's Prékopa–Leindler inequality (JRN-689) | `postVar_le_of_logConcave`, `logConcave_marg`, `postVar_le_of_logConcavePrior`, `postVar_le_of_isLogConcaveMeasure` |
| §4.3 | `E(μ ∣ Δ, H₁) ≤ Δ` by log-concavity | false as stated; exact condition proved (finding 3) | `postMean_gt_of_shifted`, `postMean_le_iff_deriv_nonpos`, `postMean_le_of_centred` |
| Eq. (12) | `E(μ ∣ Δ) = P(H₁ ∣ Δ) E(μ ∣ Δ, H₁) ≤ P(H₁ ∣ Δ) Δ` | correct, given `E(μ ∣ Δ, H₁) ≤ Δ` | `postMean_null_mixture`, `postMean_null_mixture_le` |
| Eq. (13) | variance identity and bound | identity correct; bound wrong, repaired (finding 2) | `postVar_null_mixture`, `postVar_null_mixture_le`, `printedVarBound_counterexample` |
| Eq. (14) | bound on the posterior odds | inverted (finding 1); not a bound for uniform alternatives even when turned over (finding 6) | `postOdds_gt_printed_sbb_bound`, `neg_e_mul_log_le_one` |
| §4.3 | (14) into (12) and (13) bounds mean and variance | mean yes, variance no (finding 4) | `varBound_not_mono` |

## Findings

### 1. Eq. (14) is inverted (minor)

The paper prints

`P(H₁ | Δ)/P(H₀ | Δ) ≤ p/(1 − p) × (−e z log z)`,

with `z` the two-sided p-value. Since `−e z log z ≤ 1` for every `z ≥ 0`
(`neg_e_mul_log_le_one`, with equality at `z = 1/e`), this says the data can never raise the odds
of `H₁` above the prior odds, and that the odds fall as `z → 0`. Lean counterexample
(`postOdds_gt_printed_sbb_bound`): with equal prior odds, the alternative `Normal(0, 3)`, `v = 1` and `Δ = 4`,
the posterior odds of `H₁` are `e⁶/2 ≈ 202`, above the printed bound for every `z ≥ 0`.

The display is right if its left side is turned over and the inequality reversed. Section 4.3
defines the prior as "a mixture of 0 with probability `p`", so `p = P(H₀)` and `p/(1 − p)` is the
prior odds of `H₀`. Then `P(H₀ | Δ)/P(H₁ | Δ) ≥ p/(1 − p) × (−e z log z)` is the usual reading of
the Sellke–Bayarri–Berger calibration, a lower bound on the Bayes factor of `H₀` against `H₁`. The
sentence after the display calls `p/(1 − p)` "prior odds" of the alternative, so the text mixes
the two readings.

The authors' code has the right direction: `pvalBFBound` returns `1/(−e p log p)`, called `BF1v0`,
and `postOdds = BF1v0 * priorOdds` with `priorOdds = ph1/ph0`. In the example above the right
direction gives odds of at most 602, which `e⁶/2` satisfies
(`test_eq_14_inverted`, `test_r_code_uses_corrected_displays`). I rate the error minor: it is an
inverted ratio in one display, nobody could implement it without noticing, and the released code
is right. Lean does not prove the bound in its right direction.

### 2. Eq. (13): `P(H₁ | Δ)³` should be `P(H₁ | Δ)` (minor)

Write `w = P(H₁ | Δ)`, `m₁ = E(μ | Δ, H₁)` and `V₁ = Var(μ | Δ, H₁)`. The first line of eq. (13),
`Var(μ | Δ) = w V₁ + w(1 − w) m₁²`, is the law of total variance with a null component at zero and
is correct for every alternative (`postVar_null_mixture`). The second line bounds it by
`w σ²/N + w³(1 − w) Δ²`. From `V₁ ≤ σ²/N` and `m₁² ≤ Δ²` the bound is `w σ²/N + w(1 − w) Δ²`
(`postVar_null_mixture_le`). The extra `w²` is what one gets by substituting the bound `wΔ` on the overall
mean `E(μ | Δ)` from eq. (12) for the conditional mean `m₁`.

Lean counterexample (`printedVarBound_counterexample`): alternative `Normal(0, 3)`, `v = 1`, `Δ = 4`, and
prior weights chosen so that `w = 1/2`. Then `m₁ = 3 ≤ Δ` and `V₁ = 3/4 ≤ v`, so the hypotheses
hold, and `Var(μ | Δ) = 21/8`. The printed bound is `3/2`; the repaired bound is `9/2`. The Python
mirror also finds violations of the printed bound at the paper's own prior odds of 1:7
(`test_eq_13_printed_bound_fails_at_paper_prior_odds`).

The R code computes `pMove/n + pMove y² − pMove² y²`, which is the repaired bound, then caps it at
`1/n`. So the paper's empirical results do not depend on the printed exponent.

### 3. The mean bound needs the marginal to be non-increasing (minor)

Section 4.3 takes the alternative to be "a log-concave distribution" and says "because of
log-concavity, for positive `Δ`, `E(μ | Δ, H₁) ≤ Δ`, `Var(μ | Δ, H₁) ≤ σ²/N`". The variance half
does follow from log-concavity (Section 4.2). The mean half does not. By Tweedie's formula
`E(μ | Δ) = Δ + v l′(Δ)`, so `E(μ | Δ) ≤ Δ` holds exactly when `l′(Δ) ≤ 0`
(`postMean_le_iff_deriv_nonpos`). The log-concave prior `Normal(2, 1)` with `v = 1` and `Δ = 1`
has `E(μ | Δ) = 3/2 > Δ` (`postMean_gt_of_shifted`); a Laplace prior centred at 2 does the same
(`test_mean_bound_needs_centring`).

The claim is true for an alternative that is symmetric and log-concave: the marginal is then
symmetric and log-concave, so it is non-increasing on `Δ > 0`. That argument is by hand; Lean
proves the centred Gaussian case (`postMean_le_of_centred`, which also gives `0 ≤ E(μ | Δ, H₁)`)
and the general statement with `l′(Δ) ≤ 0` as its hypothesis. Two sentences later the paper
restricts to alternatives "centered at 0" for eq. (14), so this is a hypothesis stated late, not a
flaw in the method. Eq. (13)'s bound also needs `m₁ ≥ 0`, to pass from `m₁ ≤ Δ` to `m₁² ≤ Δ²`;
that too holds in the symmetric case. `postVar_null_mixture_le` takes `m₁² ≤ Δ²` as its hypothesis.

### 4. The plug-in variance is not a bound (minor)

After eq. (14) the paper says that it bounds the posterior odds "and hence the posterior
`P(H₁ | Δ)`. We then use this to bound both posterior mean and variance in (12) and (13)". For
the mean this is fine: `wΔ` is increasing in `w` when `Δ > 0`. For the variance it fails: the
repaired right side `g(w) = w v + w(1 − w) Δ²` increases up to `w = 1/2 + v/(2Δ²)` and decreases
after it, so `w ≤ w̄` does not give `g(w) ≤ g(w̄)`. (The printed right side is not monotone
either.)

Lean (`varBound_not_mono`): in the example of finding 2, `w = 1/2` and `Var(μ | Δ) = 21/8`. The
trivial upper bound `w̄ = 1` gives `g(1) = v = 1`.

Numerical example with the Sellke–Bayarri–Berger value of `w̄`
(`test_plug_in_variance_is_not_a_bound`): alternative `Normal(0, 10⁶)`, `v = 1`, `Δ = 4`, prior
odds 1. The Bayes factor for `H₁` is 2.98, so `w = 0.749` and `Var(μ | Δ) = 3.76`. The bound on
the Bayes factor is 602, so `w̄ = 0.998` and `g(w̄) = 1.02`. The bound on the odds holds here; the
"bound" on the variance is a quarter of the variance.

The paper goes on to say "we use these bounds as if they are the posterior mean and variance
themselves", and the code caps the variance at `σ²/N`, so the method is a heuristic and the paper
says so. The finding is that the variance it reports is not an upper bound on the posterior
variance under the model, and can be well below it when the evidence is moderate. I did not check
whether this explains any of the coverage numbers in the empirical tables.

### 5. The adjusted p-value can exceed one (remark)

Eq. (11) defines the adjusted p-value as `2 min{P(μ ≥ 0 | Δ), P(μ ≤ 0 | Δ)}`. If the posterior has
mass `P(H₀ | Δ)` at zero, both probabilities include it, so the adjusted p-value is at least
`2 P(H₀ | Δ)` (`adjP_ge`) and exceeds one whenever `P(H₀ | Δ) > 1/2`. Example (`adjP_gt_one`):
prior `½ δ₀ + ½ Normal(0, 3)`, `v = 1`, `Δ = 0`; then `P(H₁ | Δ) = 1/3` and the adjusted p-value
is at least `4/3`. Its exact value is `5/3`, checked in the Python mirror by `Fraction` arithmetic
and quadrature. This matches the definition in words ("the smallest `α` such that the two sided
`1 − α` symmetric confidence interval excludes 0"): when more than half the posterior mass sits at
zero, no such interval excludes zero. Capping at one repairs it. The paper's Ghidorah and
cold-start priors both have the point mass. I found no adjusted p-value in the three R files I
read.

### 6. Eq. (14), turned over, is not a bound for every log-concave alternative (remark)

The paper describes the alternatives eq. (14) covers as "uni-modal ... centered at 0 with both
decaying tails" and defers to Sellke, Bayarri & Berger (2001) "for the exact technical
assumption"; Section 4.3's own prior is "a log-concave distribution". For a `Uniform(−K, K)`
alternative, which is symmetric, unimodal and log-concave, the smallest Bayes factor of `H₀`
against `H₁` at `z = 0.01` is 0.1229 (at `K ≈ 3.6`), below `−e z log z = 0.1252`
(`test_sbb_calibration_is_not_a_bound_for_uniform_alternatives`). The gap grows slowly: 4% at
`z = 0.001`, 5% at `z = 10⁻⁴`. Normal and Laplace alternatives respect the bound at every `z` I
tried. So the bound on `P(H₁ | Δ)` holds for the alternatives the method has in mind and fails,
by a few percent, at the edge of the class the text names. This is a numerical check; I have not
compared it with the assumptions in Sellke, Bayarri & Berger (2001). The paper's footnote
disclaims the exact assumptions, which is why I record this as a remark.

### 7–9. Nits

- Eq. (1) is written for "a Gaussian mean `μ` with known variance `σ²`", so its `σ` is the
  standard deviation of `Δ`. Everywhere else in the paper that standard deviation is `σ/√N`.
  `selBias_abs_gt_eq` uses `√v`. Eq. (1) is the score equation of the likelihood of `Δ` given `|Δ| > K`
  (checked by hand, and numerically in `test_eq_1_is_the_conditional_score_equation`), and its
  right side is `E(Δ − μ | |Δ| > K)`, positive exactly when `μ > 0` (`selBias_abs_gt_pos_iff`).
- Section 4.1 justifies the interval `E(μ | Δ) ± 1.96 √Var(μ | Δ)` by saying the posterior is
  asymptotically normal by the Bernstein–von Mises theorem. That theorem needs a prior with a
  continuous positive density at the true value. Under a prior with a point mass at zero and
  true `μ = 0`, the null marginal `φ(Δ; 0, v)` is of order `1/√v` while the alternative marginal
  stays bounded, so `P(H₀ | Δ) → 1` and the posterior concentrates on the atom. More to the point,
  the correction matters when `N` is not large, and there the posterior can be a half-and-half
  mixture of an atom and a normal (finding 2's example). The paper says it judges the interval by
  its empirical coverage, so nothing downstream depends on this.
- Section 4.2's display has `Var(μ | X)` for `Var(μ | Δ)`. Section 1.2's "5% of the cases" is
  `P(Z > 1.65) = 4.95%`. The label of eq. (11) sits after `\end{equation}` in the source.

## What is formalized

- **Selection bias (Sections 1.2 and 2.1).** The truncated first moment
  `∫_{Δ > c} (Δ − μ) φ = v φ(c; μ, v)` (`integral_Ioi_sub_mul_like`) and its lower-tail twin give
  `E(Δ − μ | Δ > c) = v φ(c)/P(Δ > c) > 0` for every threshold (`selBias_Ioi`), Remark 1 and the
  right side of eq. (1). `integral_sup'_ge` is the winner's curse for a maximum,
  `E[maxⱼ Δⱼ] ≥ maxⱼ E Δⱼ`, for any integrable estimates. The paper does not state the maximum
  version; the triage note listed it, so it is included.
- **Tweedie's formula (Section 2.3).** For any finite prior, `marg` is twice differentiable with
  derivatives given by differentiating under the integral (`hasDerivAt_marg`,
  `hasDerivAt_margD1`), because `φ(Δ; μ, v)` and its first two `Δ`-derivatives are bounded
  uniformly in `μ` and `Δ`. Then `tweedie_mean` and `tweedie_var`. Corollaries:
  `postVar_le_of_logConcave` (Section 4.2) and `postMean_le_iff_deriv_nonpos` (Section 4.3).
- **Prékopa's step (Section 4.2, `Prekopa.lean`).** A log-concave prior density gives a
  log-concave marginal, so `l″ ≤ 0` everywhere and `Var(μ | Δ) ≤ σ²/N` with no hypothesis on the
  marginal. See "Upstream: Prékopa's theorem (JRN-689)" below.
- **Gaussian prior.** The joint density factors (`gauss_factor`), so every posterior expectation
  is a Gaussian integral (`postE_gauss`); marginal, mean and variance follow, and eq. (3). The
  correction `Δ − E(μ | Δ) = v/(τ + v) Δ` is unbounded (`gauss_correction_unbounded`).
- **Laplace prior.** For the printed eq. (4) with any positive `F`: `|E(μ | Δ) − Δ| ≤ b`
  (`lapMean_bounded`), oddness and `E(μ | 0) = 0`. `lap_cancel` is the identity
  `e^{λΔ} φ((Δ + b)/s) = e^{−λΔ} φ((Δ − b)/s)` that removes the Mills-ratio terms from the
  posterior mean.
- **Mixture priors (Sections 3.3 and 4.3).** The mixture rule `postE_mix`, then eqs. (9)–(10)
  (`postMean_and_postVar_ghidorah`, by applying the rule twice), eq. (12), eq. (13) with its repair and counterexample,
  the eq. (14) counterexample, the non-monotone plug-in, and the adjusted p-value.
- **Experiment splitting (Sections 2.2 and 4.1).** `split_mean` needs only that the split-B noise
  is independent of `Δ_A` with mean zero. `split_second_moment` needs independence of
  `(μ, Δ_A)`, for the cross term, as the paper assumes.

## What is not formalized, and why

- **Eqs. (4), (5) and (8) as the posterior mean and variance of a Laplace prior.** A Lean proof
  needs the exponentially tilted, truncated Gaussian integrals in closed form, with `Φ` as
  Mathlib's Gaussian CDF; that is a long calculation with little reuse. By hand: completing the
  square on each side of zero gives the posterior as a mixture of `Normal(Δ + b, v)` truncated to
  `μ < 0`, with weight `w(Δ)`, and `Normal(Δ − b, v)` truncated to `μ > 0`; the marginal is
  proportional to `G(Δ) = F(Δ) + F(−Δ)`; `lap_cancel` gives `G′ = λ(F(Δ) − F(−Δ))`, so
  `l′ = λ(2w − 1)` and Tweedie's formula gives eq. (4); differentiating once more gives
  `l″ = −2λ²(G f − 2F(Δ)F(−Δ))/G²`, which is eq. (5) with `λ² = 2/ν²`. Quadrature agrees to
  `10⁻⁸` at 18 parameter points (`test_eq_4_5`), and `ebmle.R` computes the same expressions.
- **The asymptotes `Δ ∓ b` of Section 3.2.** `w(Δ) → 0` as `Δ → ∞` needs a Gaussian tail bound.
  Checked numerically at `Δ = 8`.
- **The Sellke–Bayarri–Berger bound** in its right direction, cited; see findings 1 and 6.
- **That the CMLE solves eq. (1)**: a derivative of a log-likelihood, checked by hand and
  numerically. Existence and uniqueness of the root are not examined; the paper cites Reid, Taylor
  & Tibshirani (2017).
- **Finding 8** (Bernstein–von Mises): a hand argument about a claim the paper does not rely on.
- **The definitions `N = (1/N_T + 1/N_C)⁻¹` and `σ² = N(σ_T²/N_T + σ_C²/N_C)`** of Section 1.2:
  `σ²/N = σ_T²/N_T + σ_C²/N_C` is immediate.
- **TARwES, TARwES+, fitting Ghidorah by SURE and EM, the comparison with NEST, and Sections 5
  and 6** (simulations and data): procedures and empirical results, not mathematical claims.

## Upstream: Prékopa's theorem (JRN-689)

Before JRN-689, "Section 4.2, variance reduction" was `partialProof`: `postVar_le_of_logConcave`
proves `Var(μ | Δ) ≤ v` from `l″(Δ) ≤ 0`, and the paper's step "a log-concave prior gives a
log-concave marginal" (line 509 of the LaTeX: the marginal is the convolution of the prior density
with a Gaussian, and a convolution of log-concave densities is log-concave) was cited.

The upstream map pointed to PaperLib's `IsLogConcaveMeasure.conv`
(`PaperLib/InformationTheory/Renyi/LogConcave.lean`). It concerns the convolution of two
log-concave *measures*, while Tweedie's formula needs log-concavity of the marginal *density*
`marg P v`, so using it would need a density bridge for the convolution. I used the inequality
behind it instead, which avoids the bridge. TauCeti's `Measure.HasPrekopaLeindler θ`
(`TauCeti/MeasureTheory/Integral/PrekopaLeindler/Basic.lean`) says that for measurable
`f, g, h : E → ℝ≥0∞` with `f(x)^{1−θ} g(y)^θ ≤ h((1−θ)x + θy)` for all `x, y`,
`(∫⁻ f)^{1−θ} (∫⁻ g)^θ ≤ ∫⁻ h`. Lebesgue measure on `ℝ` has it at every `θ ∈ [0, 1]`
(`TauCeti.Real.hasPrekopaLeindler_volume`), and `HasPrekopaLeindler.withDensity` carries it to
`volume.withDensity p` for measurable log-concave `p`.

The proof (`Prekopa.lean`):

1. `logConcave_like`: `(μ, Δ) ↦ φ(Δ; μ, v)` is log-concave on `ℝ × ℝ`, as `c₀` times
   `exp(−‖L(μ, Δ)‖²/(2v))` with `L(μ, Δ) = Δ − μ` linear (TauCeti's
   `logConcave_ofReal_exp_neg_mul_sq_norm`, `LogConcave.comp_linearMap`, `LogConcave.mul`).
2. `logConcave_marg`: for `x, y` and weights `1 − θ, θ`, apply the prior's Prékopa–Leindler
   property to `f = φ(x; ·, v)`, `g = φ(y; ·, v)`, `h = φ((1−θ)x + θy; ·, v)`. Step 1 gives the
   pointwise hypothesis. `ofReal_integral_eq_lintegral_ofReal` turns `∫⁻` into `marg`, since `φ`
   is bounded and the prior finite.
3. `concaveOn_log_marg`: `marg > 0` for a nonzero prior, so `log ∘ marg` is concave
   (`TauCeti.logConcave_ofReal_exp_iff`).
4. `deriv2_log_marg_nonpos`: `log ∘ marg` is differentiable (`hasDerivAt_marg`), so its derivative
   is antitone (`ConcaveOn.antitoneOn_deriv`) and `l″(Δ) ≤ 0` (`Antitone.deriv_nonpos`).
5. `postVar_le_of_prekopa`, then the two instances `postVar_le_of_logConcavePrior` (prior
   `p(μ) dμ`, `p` measurable and log-concave, the measure finite and nonzero) and
   `postVar_le_of_isLogConcaveMeasure` (PaperLib's `IsLogConcaveMeasure`, a probability measure
   `volume.withDensity p` with `p` measurable and log-concave; bridge
   `hasPrekopaLeindler_of_isLogConcaveMeasure`).

How the hypotheses match. The paper's "log-concave prior" means a log-concave density, which is
`TauCeti.LogConcave p` for `p : ℝ → ℝ≥0∞`. Dimension one: the prior is on `ℝ`, and Lebesgue
measure there has the property. Measurability: `p` measurable, the kernel continuous. Finiteness:
the existing `IsFiniteMeasure` and `NeZero` instances of `Tweedie.lean`. No step uses the convolution
or a density of the marginal measure, so the measure-versus-density gap of the upstream map does
not arise. The general form `postVar_le_of_prekopa` also covers priors without a density that have
the property, such as a point mass (`hasPrekopaLeindler_dirac`). It does not cover Ghidorah's
mixture prior, which the paper says need not be log-concave (line 511).

Tag changes in `Paper.lean`: "Section 4.2, variance reduction" goes from `partialProof` to
`asStated` (severity unchanged, `none`) for the existing alias `sec_4_2` and three new ones,
`sec_4_2_prekopa := logConcave_marg`, `sec_4_2_logConcavePrior := postVar_le_of_logConcavePrior`
and `sec_4_2_isLogConcaveMeasure := postVar_le_of_isLogConcaveMeasure`. No alias was removed or
renamed. Section 4.3's "`Var(μ | Δ, H₁) ≤ σ²/N`" for a log-concave alternative also follows from
`postVar_le_of_logConcavePrior`; its tags are about the mean bound and were not changed.
