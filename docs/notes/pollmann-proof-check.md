# Proof check: Pollmann, "Causal inference for spatial treatments"

**Date:** 2026-12-06
**Source:** arXiv 2011.00373 v3. The brief says the July 2026 PDF on the author's site has the
same theorems; I read only the arXiv LaTeX.

**Method.**

- **Read by hand:** Section 2 (setup), Section 3 (Assumptions 1 to 4, Theorems 1 and 2,
  the remarks), Section 4.1 (Assumptions 5 and 6, Theorems 3 to 5), Appendix 7.1 and 7.2
  (proofs of Theorems 1 and 2), Online Appendix 5 (the variance derivation) and Online
  Appendix 6 (the nearest-location estimator).
- **Lean (M37):** `ExperimentLib/Papers/Pollmann/SpatialTreatment.lean` (paper-independent setup),
  `Pollmann.lean` (finite results), `PollmannVariance.lean` (Theorem 1(iv)),
  `PollmannCLT.lean` (Theorem 1(i), Theorem 1(v) under Assumption 3(a), Theorem 4) and
  `Papers/Pollmann/Witness.lean` (models of the asymptotic hypotheses).
- **Checks:** every file builds, no file contains `sorry`, `admit` or `axiom`, and
  `#print axioms` on all 116 theorems and lemmas in the five files reports only `propext`,
  `Classical.choice` and `Quot.sound`.

The provers that wrote the first versions of the three original files were stopped before
review. This pass re-read every definition and statement against the paper. The definitions
matched. `PollmannVariance.lean` held only the abstract quadratic-form split, so its header
promised theorems that did not exist; they are now proved.

## Summary

| Paper result | Verdict | Lean |
|---|---|---|
| Eqs. (1), (2), (3) and `τ̃` | Correct; `τ̃` prints `1{s ∋ S}` for `1{S ∋ s}` | `tauATT`, `tauMarg`, `tauHat`, `tauTilde`, `muT`, `muC` |
| Online Appendix 5, `τ_marg = μ_t − μ_c` | Correct | `tauMarg_eq_muT_sub_muC` |
| Theorem 1(i), `τ̂ − τ̃ →p 0` | Correct as stated; the statement is too weak for what the paper uses it for (finding 3) | `tauHat_sub_tauTilde`, `abs_tauHat_sub_tauTilde_le`, `tendstoInProb_tauHat_sub_tauTilde`; model: `tauHat_sub_tauTilde_witness` |
| Theorem 1(ii), `E τ̃ = τ(d)` | Correct | `E_tauTilde_eq_tauATT_of_additiveSep`, `tauMarg_eq_tauATT` |
| Theorem 1(iii), `E τ̃ = τ_marg(d)` | Correct; needs only `π_s < 1` | `E_tauTilde_eq_tauMarg`, `E_controlSum`, `bernoulli_remove_swap` |
| Theorem 1(iv), exact variance | Correct, with notational slips (finding 2); Assumption 1 is not needed | `var_tauTilde_eq_of_noEffectBeyond`, `var_tauTilde_exposure`, `quad_split` |
| Remark after Theorem 1, conservative variance | Correct (uses `w ≥ 0`) | `var_tauTilde_le`, `VAA_nonneg`, `VCT_nonneg` |
| Theorem 1(v), CLT | Proved under Assumption 3(a) with explicit rate and variance conditions; the 3(b) version is not formalized | `tauTilde_clt`; model: `tauTilde_clt_witness` |
| Assumption 4 as printed | **Wrong**: it forces `Yᵢ(S) = Yᵢ(∅)` (finding 1) | `onlyNearestPrinted_const`, `tauATT_eq_zero_of_printed` |
| Theorem 2, identification | Correct with Assumption 4 read as `s' ≠ s`; in a finite population it holds without Assumptions 3(a) and 4 | `tauATT_eq_of_onlyNearest`, `tauATT_identified_full_support` |
| Online Appendix 6, `Nᵢ(0)` with `d < d₀` | **Wrong**: a location at exactly `d₀` breaks identification (finding 4) | `noneNearStrict_counterexample`; correct event: `NoneNear`, `Pr_noneNear_eq` |
| Online Appendix 6, the two conditional probabilities | Typos (finding 4) | `Pr_isNearest_eq`, `Pr_noneNear_eq` |
| Definition of `π̂` before Theorem 4 | Typo: `1{S ∋ s}` for `1{S ∋ s'}` makes `π̂_s = 1{S ∋ s}` | `typeMeanPrinted_eq`, `typeMean` |
| Theorem 4, rate of `π̂` | Correct; exact finite bound | `E_sum_sq_typeMean_le`, `tendstoInProb_typeMean_sq_err`; model: `typeMean_sq_err_witness` |
| Assumption 6(iii) for the `π̂` of Theorem 4 | **Gap**: that `π̂` never satisfies 6(iii) (finding 5) | `not_propBound_typeMean`, `typeMean_eq_one` |
| Theorem 3 (cross-fitted estimator) | Not formalized; it also assumes the CLT it needs (finding 6) | none |
| Theorem 5 (LASSO rate) | Not formalized | none |

An extra example shows that Theorem 1(ii) and (iii) cannot be read for the feasible `τ̂`: with
two locations, additive effects and `π = 1/2`, `τ(d) = E τ̃ = 2` while `E τ̂ = 5/4`
(`tauHat_biased_example`). The paper never claims otherwise.

## Findings

### 1. Assumption 4 as printed is degenerate

Assumption 4 says: for all `S`, `s ∈ S` and `s' ∈ 𝕊` with `d(s, rᵢ) ≤ d(s', rᵢ)`,
`Yᵢ(S) = Yᵢ(S ∪ {s'}) = Yᵢ(S ∖ {s'})`. Nothing excludes `s' = s`. With `s' = s` it says that
removing any realized location leaves `Yᵢ` unchanged, so every outcome equals `Yᵢ(∅)` and
`τ(d) = 0` (`onlyNearestPrinted_const`, `tauATT_eq_zero_of_printed`). The intended assumption
has `s' ≠ s` (`OnlyNearest`), and Theorem 2 is proved under that reading.

### 2. Theorem 1(iv): the variance is right, the notation slips

The formula `Var τ̃ = (Ṽ_t + Ṽ_c + Ṽ_× − Ṽ_tt − Ṽ_cc − Ṽ_ct)/|𝕊|` holds for any design and any
properly specified exposure mapping (`var_tauTilde_exposure`), and so under Assumption 3(a) with
the paper's `Mᵢ` (`var_tauTilde_eq_of_noEffectBeyond`). Independence (Assumption 1) is never used: the theorem
lists it, but the derivation in Online Appendix 5 only needs the inclusion probabilities.

The slips:

- The display of `Ṽ_aa` carries its own `∑_{a ∈ {c, t}}`. Read literally, `Ṽ_tt` and `Ṽ_cc`
  are then the same two-arm sum and the formula subtracts it twice. The Lean `VAA a` is the
  one-arm term; `VAA_add` shows the two arms add to the paper's two-arm sum.
- Every inner sum over `m'` is written `∑_{m' ∈ 𝕄_i}`; it should be `∑_{m' ∈ 𝕄_{i'}}`.
- In Online Appendix 5, the first line of eq. (single-region-observable-within-i) has
  `var(Mᵢᵐ Tₛᵃ) Ỹ` where the square `Ỹ²` is meant.

The algebra itself, splitting compatible from incompatible exposure pairs and applying the two
binomial formulas, checks out (`quad_split`).

### 3. Theorem 1(i) states less than the paper needs

Theorem 1(i) says only `τ̂ − τ̃ →p 0`. Since `σ` is of order `|𝕊|^{-1/2}`, carrying the CLT of
part (v) over to `τ̂` needs `τ̂ − τ̃ = o_p(σ)`. The proof's argument (each factor of the four
products is `√|𝕊|`-asymptotically normal) gives `O_p(1/|𝕊|)`, which is enough, but the
statement does not record it.

The mean-value expansion in the proof is not needed. The exact identity
`τ̂ − τ̃ = (T/W_t − μ_t)(1 − W_t/W̄) − (C/W_c − μ_c)(1 − W_c/W̄)` holds whenever `W̄ ≠ 0` and
weights are nonnegative (`tauHat_sub_tauTilde`). The formalized Theorem 1(i) bounds the first
factors by `2B` and applies Chebyshev to `W_t/W̄` and `W_c/W̄`, which gives `o_p(1)` at rate
`|𝕊|^{-1/2}`. The `O_p(1/|𝕊|)` rate would also need `T/W_t − μ_t →p 0` at rate `|𝕊|^{-1/2}`, a
ratio estimator, and is not formalized.

### 4. Online Appendix 6 uses the wrong inequality for `Nᵢ(0)`

`Nᵢ(0)` is defined as `∏_s (1 − 1{S ∋ s})^{1{d(s, rᵢ) < d₀}}`, with a strict inequality.
Assumption 3(a) only rules out effects from locations with `d(s, rᵢ) > d₀`, so a realized
location at exactly `d₀` can move `Yᵢ` while `Nᵢ(0) = 1`. One location at distance `d₀ = 1`
with effect 1 has `Pr(Nᵢ(0) = 1) = 1` and `E[Yᵢ ∣ Nᵢ(0) = 1] = 1/2 ≠ 0 = Yᵢ(∅)`
(`noneNearStrict_counterexample`). The event needs `d(s, rᵢ) ≤ d₀`. (Section 4.1 makes the
same choice in `𝕊_I`, where it affects only which observations enter the cross-fitting
samples.)

The two probabilities below it have typos. `Pr(Nᵢ(s) = 1 ∣ S ∋ s)` prints `(1 − π_s)` inside
the product over `s'`, where `(1 − π_{s'})` is meant. `Pr(Nᵢ(0) = 1 ∣ S ∌ s)` puts the
exponent on `d(s, rᵢ)` instead of `d(s', rᵢ)`, and the factor `1/(1 − π_s)` is right only when
`s` itself is within `d₀` of `i`. The Lean file proves the unconditional forms
`Pr(Nᵢ(0) = 1) = ∏_{s': d(s', rᵢ) ≤ d₀} (1 − π_{s'})` (`Pr_noneNear_eq`) and
`Pr(Nᵢ(s) = 1) = π_s ∏_{s': d(s', rᵢ) < d(s, rᵢ)} (1 − π_{s'})` (`Pr_isNearest_eq`).

### 5. The example propensity estimator violates Assumption 6(iii)

Assumption 6(iii) requires `π̂_s ∈ [0, 1 − c]` with probability one. The type-mean estimator
offered as the example for Theorem 4 equals 1 whenever every location of a type is realized,
which has positive probability under independent assignment; a singleton type gives `π̂_s = 1`
whenever `s` is treated. So no `c > 0` works (`not_propBound_typeMean`), and Theorem 3 cannot
be applied to this `π̂` without trimming. Theorem 4 itself, a rate for `π̂`, is correct
(`tendstoInProb_typeMean_sq_err`).

### 6. Theorem 3 assumes its own CLT

Theorem 3 assumes that `(τ̂(d, π, μ) − τ_marg(d))/σ ⇒ N(0, 1)` for the infeasible estimator and
concludes the same for the cross-fitted one. The following remark says the assumption
"typically holds based on an analog of Theorem 1", but no such analog is proved for the demeaned
estimator. This is a gap in what the theorem delivers, not an error in it.

## What is formalized and how

- **Theorem 1(iv)** goes through an abstract quadratic form over the index `k = (i, m, s, a)`
  (`quad_split`), then identifies each paper term with a piece of it (`VA_add`, `VX_eq`,
  `VAA_add`, `VCT_eq`). Exposures that never occur are allowed in the index set; they carry
  zero probability and drop out.
- **Theorem 1(v)** is proved under Assumption 3(a) by writing `τ̃ − τ_marg` as
  `(1/|𝕊|) ∑ᵢ Zᵢ`, where `Zᵢ` reads only the locations with `wᵢ(s) ≠ 0` or within `d₀`. Two
  individuals with disjoint read sets are independent under Assumption 1, which gives a
  dependency graph, and the growing-degree dependency-graph CLT
  (`Core/Probability/GrowingDegreeCLT.lean`, after Ross 2011, Theorem 3.6) applies. The hypotheses are
  explicit: bounded outcomes and per-individual weight sums, `n̄ ≥ n_min > 0`,
  `π_s ∈ (0, 1 − c]`, dependency degree `mₙ` with `mₙ⁴/|𝕊| → 0`, `|𝕀| ≤ ρ|𝕊|`, and
  `√|𝕊| σ ≥ σ_min > 0`. The paper's regularity conditions (bounded outcomes and weights, minimum
  spacing) imply a bounded `mₙ`. The last condition is the paper's `1/σ = O(√|𝕊|)` from
  Theorem 3; the paper's own proof of (v) needs a comparable non-degeneracy condition for
  Jenish and Prucha's Theorem 1 but does not state it.
- **Models.** `Papers/Pollmann/Witness.lean` gives a sequence satisfying all hypotheses of Theorem 1(i),
  Theorem 1(v) and Theorem 4: `2(n + 1)` locations with one individual each, fair coins, no
  treatment effect and baselines `±1`, where `Var τ̃ = 4/|𝕊|` and `m = 1`. The hypotheses of the
  finite results (Assumptions 1, 2, 3(a) and 4 with `s' ≠ s`) are satisfied by the examples in
  `Pollmann.lean` (`tauHat_biased_example`) and by constant outcomes.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Online Appendix 6, event `Nᵢ(0)` | corrected | moderate | The strict inequality breaks identification of the nearest-location estimator (`noneNearStrict_counterexample`); a secondary result, and one inequality repairs it. |
| Assumption 4 | corrected | minor | As printed it forces `Yᵢ = Yᵢ(∅)`, but the intended `s' ≠ s` is obvious and Theorem 2 holds under it (finding 1). |
| Theorem 1(v) | partialProof | minor | Proved under Assumption 3(a) only; the paper's proof also needs a non-degeneracy condition it omits (a missing hypothesis). |
| Assumption 6(iii) | falseCounterexample | minor | The example `π̂` never satisfies it; trimming repairs it and Theorem 4 is unaffected (finding 5). |
| Theorem 1(iv) | asStated | nit | Notational slips in the variance display; the formula is right (finding 2). |
| Estimator `τ̃` | asStated | nit | Prints `1{s ∋ S}` for `1{S ∋ s}`. |
| Online Appendix 6, conditional probabilities | corrected | nit | Typos in the products and exponents (finding 4). |
| Definition of `π̂` | corrected | nit | `1{S ∋ s}` for `1{S ∋ s'}` (finding 5). |
| Theorem 1(i), Theorem 2 | asStated | remark | Not errors: the statement is weaker than what the paper uses it for (finding 3); Theorem 2 holds in a finite population without Assumptions 3(a) and 4. |
| Theorem 3 (not formalized) | none | remark | It assumes the CLT it needs (finding 6). |

## Not formalized, and why

- **Theorem 1(v) under Assumption 3(b).** Assumption 3(b) is stated with
  `Yᵢ(m) = E(Yᵢ ∣ Mᵢ = m)`, a conditional expectation over assignments, and asks
  `ε/σ = o_p(1)`. The proof would be the 3(a) CLT applied to `∑ᵢ Zᵢ` built from `Yᵢ(Mᵢ)`
  plus Slutsky. That needs the conditional-expectation exposure outcomes, a variance identity
  for the new summands, and a Slutsky step in CDF form; feasible, but not done.
- **Theorem 1(i) at rate `o_p(σ)`.** See finding 3.
- **Theorem 3.** The estimator uses cross-fitting over spatial folds with inclusion-probability
  reweighting, and the result is a product-rate argument for nuisance errors under
  design-based dependence. It is a large formalization, and the theorem assumes the CLT it
  would most need (finding 6).
- **Theorem 5 (LASSO).** It needs the LASSO basic inequality and restricted-eigenvalue theory,
  which neither Mathlib nor Causalean has.
- **`τ̂_nearest`.** Online Appendix 6 only claims `E τ̂_nearest ≈ τ(d)` with no statement to
  check.
