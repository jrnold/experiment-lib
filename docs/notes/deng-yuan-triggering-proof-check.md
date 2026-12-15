# Proof check: Deng, Yuan, Kanai & Salama-Manteau, "Zero to Hero: Exploiting Null Effects to Achieve Variance Reduction in Experiments with One-sided Triggering" (arXiv:2112.13299)

Lean: `ExperimentLib/Papers/DengYuanTriggering/` (namespace
`ExperimentLib.DengYuanTriggering`): `Trigger.lean`, `Paper.lean`. Sorry-free;
`#print axioms` on all 24 aliases in `Paper.lean` shows only `propext`, `Classical.choice` and
`Quot.sound`. Built by the `ExperimentLib.Papers.DengYuanTriggering.+` glob in
`lakefile.toml`. It imports the CUPED formalization (`Papers/DengXuKohaviWalker/Sampling.lean`) for
the control-variate algebra, the conditional mean on a finite distribution, and the two-arm
sampling design. Python mirror: `tests/test_exact_deng_yuan_triggering.py` (exact `Fraction`
enumeration of small populations and samples; 52 tests pass).

Source: arXiv v3 (latest on 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/2112.13299/src/arxiv.tex`, licence CC BY 4.0 (so
`formalPapers := .eligible`). Published at WSDM 2023 (DOI 10.1145/3539597.3570413). Zotero
`J9F7RXEB`. Numbered displays are equations (1)–(5), Assumption 1 and Theorem 1. The proof of
Theorem 1 is in an online appendix on OSF, not in the arXiv source. I did not read that appendix;
the proof here is my own.

## Summary

The paper is a method paper with one theorem. Its mathematics is correct. Theorem 1 says the
augmentation (3) has mean zero asymptotically under weak principal ignorability. I prove the
population identity behind it, `E[1{S = 0}Y₀] = E[w(X)Y₀]` with `w(x) = P(S = 0 | X = x)`, and an
exact finite-sample analogue. I do not formalize the convergence of the two sample ratios. There
are no errors. The remarks are:

1. **Theorem 1 also needs the exclusion restriction (remark).** The section assumes it; the
   theorem statement does not repeat it. Without it the limit of (3) is the average effect on the
   trigger-complement. Verified in Lean.
2. **"Asymptotically" cannot be dropped for eq. (3) as printed, but an unnormalized form is
   exactly mean zero (remark).** Verified in Lean (exact form) and by exact enumeration in Python
   (finite-sample bias of the printed form).
3. **The prediction and balancing weights are proportional (remark).** The propensity odds are
   `π/(1 − π)` times the prediction weight, and (3) is scale invariant. Verified in Lean.
4. **Eq. (5) reads `0/0` in the point-mass case of §3 (nit).** The conclusion is right.
5. **The §3.1 optimality claim is unproved (remark).** I give a first-order argument under strong
   principal ignorability and check it on an example. I only suspect the claim in general.

## Setting as formalized

- A superpopulation is a `FiniteDesign Ω`. A user type carries the triggering status
  `S : Ω → Bool` (`true` means the user triggers if assigned to treatment; `D(0) = 0` by design),
  potential outcomes `Y₁, Y₀`, and a covariate `X : Ω → V`. `comp S` is `1{S = 0}` and `trig S` is
  `1{S = 1}`.
- The exclusion restriction `Excl S Y₁ Y₀` is `Y₁ = Y₀` whenever `S = 0`: the paper's "key
  assertion that there is no treatment effect for the trigger-complement group".
- Assumption 1 is `WeakPI`: on every cell `{S = 0, X = v}` of positive probability,
  `E(Y₀ | S = 0, X = v) = E(Y₀ | X = v)`. This is half of the paper's assumption. The `S = 1`
  half follows from it wherever both cells have positive probability, and the proof does not use
  it. Conditional means are `condMean` from the CUPED folder (a ratio of sums, `0` on null cells),
  so the positivity guard is needed.
- `Excl` and `WeakPI` can hold together, so the theorems that assume them are not vacuous:
  `excl_weakPI_const` shows constant potential outcomes satisfy both for any `S` and `X`. The
  Python tests also use non-constant populations that satisfy both.
- `wPred D S X v = E(1{S = 0} | X = v)` is the paper's `w = 1 − P(S = 1 | X)` (`wPred_eq`).
- The population value of (3), `augPop`, replaces the four sample sums by expectations:
  `E[1{S = 0}Y₁]/P(S = 0) − E[wY₀]/E[w]`. This is the limit of (3) by the law of large numbers
  and the continuous mapping theorem; that step is not formalized.
- Finite samples use `expDesign D nt nc` from the CUPED folder: `nt` treatment and `nc` control
  users, all independent draws. `θ` is fixed, as in the CUPED formalization.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §1 | ITT is the triggering rate times the triggered effect | correct under exclusion | `itt_eq_trig`, `itt_eq_dilute` |
| §1 | variance falls by the inverse triggering rate | a stated heuristic | none |
| Eq. (1), §2 | `τ̂ − τ̂₀` unbiased; variance display and the condition for a reduction | correct | `cupedBasic_unbiased`, `cupedBasic_var`, `cupedBasic_lt_iff` |
| Eq. (2) | `θ = cov/var` is optimal, reduction `corr²` | correct | `cuped_unbiased`; `thetaStar_optimal`, `Var_thetaStar_corr` (CUPED folder) |
| Eq. (3), footnote | soft weights on both arms are not mean zero | correct | `soft_both` |
| Theorem 1 | `E τ̂₀` is asymptotically zero under Assumption 1 | population identity and exact analogue proved; convergence not formalized (findings 1, 2) | `augPop_wPred_eq_zero`, `augPop_pred`, `E_comp_mul`, `E_wPred`, `E_augHT` |
| §2.1.1 | balancing weights `e/(1 − e)` also give mean zero | correct; proportional to the prediction weights (finding 3) | `propensity_odds`, `augPop_scale`, `augPop_const_mul_wPred_eq_zero` |
| Eq. (4) | `τ̂_trg1 = Δ(Y) − θτ̂₀` unbiased for ITT | exact for fixed `θ` and the unnormalized form (finding 2) | `trgHT_unbiased`, `trgHT_E` |
| Eq. (5) | `var τ̂_trg1 = var Δ(Y) − cov²/var τ̂₀` | correct at the population `θ` | `trg_var` |
| §3 | unbiased when `E τ̂₀ = 0`; bias otherwise | correct; bias `−θ E τ̂₀`, MSE `var + (θ E τ̂₀)²` | `cuped_E`, `cuped_mse` |
| §3 | point mass at zero gives no reduction | correct (finding 4) | `cuped_var_pointMass` |
| §3.1 | law of total variance | correct | `total_variance` |
| §3.1 | true triggering probabilities give the largest reduction | not formalized (finding 5) | Python only |
| §§4–5 | real experiment, simulations | not formalized | none |

## Findings

### 1. Theorem 1 uses the exclusion restriction as well as Assumption 1 (remark)

The proof has two steps. First, the treated trigger-complement mean `Ȳ_{T0}` converges to
`E[1{S = 0}Y₁]/P(S = 0)`, and the exclusion restriction turns `Y₁` into `Y₀` there
(`comp_mul_excl`). Second, the weighted control mean converges to `E[w(X)Y₀]/E[w(X)]`, and

- `E[w(X)] = P(S = 0)` (`E_wPred`), with no assumption;
- `E[w(X)Y₀] = E[1{S = 0}Y₀]` under weak principal ignorability (`E_comp_mul`).

The second identity splits `1{S = 0}Y₀ − w(X)Y₀` into three terms, with `m(X) = E(Y₀ | X)`:
`1{S = 0}(Y₀ − m(X))`, which has mean zero by Assumption 1 (`E_comp_resid`);
`(1{S = 0} − w(X))m(X)` and `(Y₀ − m(X))w(X)`, which have mean zero because a
conditional-mean residual is orthogonal to functions of `X`.

So the population value of (3) is zero (`augPop_wPred_eq_zero`). Without the exclusion restriction it is
`E[1{S = 0}(Y₁ − Y₀)]/P(S = 0)`, the average effect on the trigger-complement (`augPop_pred`).
Theorem 1 as printed lists only Assumption 1. The exclusion restriction is the premise of the
whole section, so this is a remark about the statement, not an error. Python checks both
directions: the identity holds on populations that are weakly but not strongly ignorable, and it
fails when either the exclusion restriction or Assumption 1 is dropped
(`test_theorem_1_population`, `test_theorem_1_needs_exclusion`,
`test_theorem_1_needs_ignorability`).

### 2. Eq. (3) is mean zero only asymptotically; an unnormalized form is exactly mean zero (remark)

Eq. (3) is a difference of two ratios. At a finite sample size the treatment ratio is undefined
when no treated user is in the trigger-complement, and the control ratio `∑wY/∑w` is a biased
ratio estimator. `test_self_normalized_augmentation_is_only_asymptotically_mean_zero` enumerates a
four-type population exactly for `n = 1, …, 5`: conditional on being defined the treatment ratio
has mean exactly `E(Y₀ | S = 0)`, the control ratio's mean differs from it at every `n`, and the
gap shrinks as `n` grows. So Theorem 1's "asymptotically" is needed, and the paper is careful to
say it. The contribution list says "unbiased ITT estimator" without the
qualifier; with an estimated `θ` and estimated weights the estimator is asymptotically unbiased.

The unnormalized augmentation `nt⁻¹∑_{T}(1 − Dᵢ)Yᵢ − nc⁻¹∑_{C} wᵢYᵢ` (`augHT`) has mean exactly
zero at every sample size (`E_augHT`), and `Δ(Y) − θ ·` (that augmentation) is exactly unbiased
for the ITT effect for every fixed `θ` (`trgHT_unbiased`). Dividing by the known `P(S = 0)` gives
the analogue of (3) with population normalizers; the constant is absorbed by `θ`. These are the
exact statements closest to Theorem 1 and eq. (4). They are sharper than the paper's in one way
(no limit) and weaker in another (a different normalization, and the true weights).

### 3. The balancing weights are a constant multiple of the prediction weights (remark)

§2.1.1 offers `w = 1 − P(S = 1 | X)` (prediction) or `w = e(X)/(1 − e(X))` with
`e(X) = P(T0 | X, T0 ∪ C)` (balancing), and refers to the propensity-score literature for the
second. With assignment probability `π` independent of the user, Bayes' rule gives
`e = πa/(πa + (1 − π)b)` for `a = P(S = 0, X = v)` and `b = P(X = v)`, so
`e/(1 − e) = (π/(1 − π)) · a/b = (π/(1 − π)) · w(v)` (`propensity_odds`; the Bayes step is
checked by enumeration in `test_balancing_weights_are_proportional`). Eq. (3) is self-normalized,
so a constant factor cancels (`augPop_scale`), and the two approaches have the same population
value (`augPop_const_mul_wPred_eq_zero`). This confirms §3.1's "or equivalently, the propensity score of a data
point from `T0 ∪ C` belonging to `T0`". The approaches differ only in how the weights are
estimated.

### 4. Eq. (5) in the point-mass case (nit)

§3 says that if `τ̂₀` is a point mass at zero then, "following Eq (5)",
`var(τ̂_trg1) = var(Δ(Y)) − 0`. Eq. (5)'s second term is then `0²/0`, and `θ = 0/0`. The
conclusion is right for every `θ` (`cuped_var_pointMass`).

### 5. The claim that the true triggering probabilities are optimal is unproved (remark)

§3.1 says that using the true triggering probabilities "will lead to the largest variance
reduction while keeping `τ̂_trg1` unbiased", that "any additional covariate balancing would lessen
the amount of variance reduced", and that this "follows from the propensity score ... being the
coarsest balancing score". No proof is given, and Study 2 supports it by simulation.

A first-order argument, by hand. Linearize both ratios of (3) around `μ₀ = E(Y₀ | S = 0)`. The
variance reduction of eq. (5) is `(a + A(w)/nc)²/(b + V(w)/nc)` up to a common factor, where `a`
and `b` come from the treatment arm and do not depend on `w`,
`A(w) = E[w(Y₀ − μ₀)²]` and `V(w) = E[w²(Y₀ − μ₀)²]`. Suppose strong principal ignorability
(`Y₀ ⊥ S | X`) holds for `X` and for a finer `X′`. Then `A` is `E[1{S = 0}(Y₀ − μ₀)²]` for both
scores, and `E[w′ | X, Y₀] = w`, so `V(w′) − V(w) = E[(Y₀ − μ₀)² var(w′ | X, Y₀)] ≥ 0`. The finer
score has the same covariance and a larger variance, hence a smaller reduction.
`test_true_score_beats_finer_score_to_first_order` checks `A(w) = A(w′)`, `V(w) < V(w′)` and the
ordering of the reductions on one population by exact arithmetic. This supports the claim to
first order under strong ignorability. I have not checked it under weak ignorability alone (where
`A` can differ between scores), nor beyond first order, and it is not in Lean.

## Checked and correct, with no finding

- The display after eq. (1) and the condition `var τ̂₀ < 2cov(τ̂, τ̂₀)` for the basic estimator
  (`cupedBasic_var`, `cupedBasic_lt_iff`).
- §1's remark that the standard IV estimator times the triggering rate is `Δ(Y)` again is the
  identity `(Δ(Y)/p̂)p̂ = Δ(Y)`. The population version of trigger-dilute analysis is
  `E[Y₁ − Y₀] = P(S = 1) · E[Y₁ − Y₀ | S = 1]` (`itt_eq_dilute`), which needs the exclusion
  restriction (`test_itt_trigger_dilute` shows it failing without).
- The footnote to eq. (3): with the same soft weight in both arms the difference of weighted
  means is `E[w 1{S = 1}(Y₁ − Y₀)]` (`soft_both`), which carries the triggered users' effect.
- §3's bias-variance tradeoff: for a fixed `θ` the bias is `−θ E τ̂₀` and the mean squared error
  is `var + (θ E τ̂₀)²` (`cuped_E`, `cuped_mse`).
- The law of total variance in §3.1 (`total_variance`).

## Not formalized

- The convergence step of Theorem 1 and the asymptotic unbiasedness of eq. (4) with estimated
  `θ` and weights. They need a law of large numbers and a continuous mapping argument for ratio
  estimators under `expDesign`, which the folder does not set up. Each ratio's limit is the
  population value proved here.
- The §3.1 optimality claim (finding 5).
- §1's variance heuristic (a factor of the inverse triggering rate), which the paper calls
  rough. It needs equal outcome variances in the triggered and full populations.
- The estimation procedures (principal-score models, entropy balancing, the bootstrap for `θ`
  and the variance), §4's real experiment, and §5's simulation studies.
