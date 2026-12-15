# Proof check: Lindon, Sanden & Shirikian, "Rapid Regression Detection in Software Deployments through Sequential Testing" (arXiv:2205.14762)

Lean: `ExperimentLib/Papers/LindonSandenShirikian/` (namespace
`ExperimentLib.LindonSandenShirikian`; the index is
`ExperimentLib.LindonSandenShirikian.Paper`). It has no `sorry`. `#print axioms` on all 80
`Paper.lean` aliases shows only `propext`, `Classical.choice` and `Quot.sound`. The glob
`ExperimentLib.Papers.LindonSandenShirikian.+` is in `lakefile.toml`. Python mirror:
`tests/test_exact_lindon_sanden_shirikian.py` (35 tests: exact `Fraction` checks of the band
algebra, Corollary 3.3, the §3.2.6 equivalences including the quantile-band bullet, the order
statistics after eq. (7) and eq. (23); floating-point checks of the closed forms (6), (12), (13),
(15), (18) and §3.3.1 against bisection for the root, the Howard–Ramdas level range, and the exact
size of the printed eq. (12) rule from the Gnedenko–Korolyuk law). Linear: JRN-686.

Source. arXiv:2205.14762v2 (22 June 2022), published at KDD '22, DOI 10.1145/3534678.3539099
(Zotero `P77CJNPZ`). The LaTeX, PDF and a text extraction are in
`~/data/experiment-lib/papers/2205.14762/`. The licence is the arXiv non-exclusive
distribution licence 1.0, so the paper is ineligible for formal-papers. Equation numbers follow the
PDF: (1)–(22) in Section 3, (23) in Appendix A, (24)–(25) in Appendix B (the proof of Theorem 3.4)
and (26)–(28) in Appendix D. For finding 4 I read the statement of Howard & Ramdas's (2022)
Theorem 2 in arXiv:1906.09712v5, not its proof. I did not read Massart (1990), Darling & Robbins
(1968), Szörényi et al. (2015) or Hadar & Russell (1969).

## Summary

The paper builds every test from confidence bands on the two distribution functions: the DKW band
for fixed `n`, and a time-uniform band (Szörényi et al. 2015; Howard & Ramdas 2022) for continuous
monitoring. There are no martingales, mixtures or Bayes factors. Each guarantee is one event of
probability at least `1 − α` (both bands hold, at one `n` or at every `n`) followed by
deterministic band algebra, and the formalization has the same shape: `Bands.lean` is the algebra,
`Probability.lean` and `Sequential.lean` add the DKW and time-uniform hypotheses, `IID.lean` proves
the DKW hypothesis for i.i.d. data from PaperLib's proof of Massart's inequality, and the running
minimum (21) is shown anytime valid in the sense of Johari et al. (2022) by reusing
`JohariKoomenPekelisWalsh/AlwaysValid.lean`.

The tests are right. Proposition 3.1, Corollary 3.2, Theorem 3.4, Corollary 3.5, the two-sided test
of §3.2.6 (which needs no Bonferroni correction), the sandwich (13), the sample size (15),
Szörényi et al.'s radius (18), the sequential p-values (20) and (21) (below the level cap of
finding 4), the one-sided rows of Table 1, the band (23) on `|d|` and the confidence sequences
(26)–(27) all hold.

The lower confidence bound for `‖F_b − F_a‖∞` is wrong (moderate). Corollary 3.3 prints
`l = max(|inf d^u|, |sup d^l|)`; the correct bound is `max(0, sup d^l, −inf d^u)`. For fixed
sample sizes the printed `l` is positive for every sample at all but finitely many `α`, so the
interval never covers `‖d‖∞ = 0`, and Table 1's rule "reject `A =ᵈ B` if `l > 0`" rejects every
A/A test. The text describes the correct rule twice, so this looks like a slip in the formula, but
it propagates to §3.2.6, Table 1 and eq. (28). Three slips are minor: the closed-form p-value (12)
is half the root of (11); the sequential closed form in §3.3.1 has `3624` where the root has
`3224 = 2 · 1612`; and Howard & Ramdas's radius (19) is used at levels above the
`α ≤ 1612e^{−35/4} ≈ 0.2554` their theorem allows, so the sequential p-values are proved valid
only below about `0.51`. The rest are nits: Appendix B claims a nonempty set that can be empty (the
p-value is `min(1, root)`), §3.2.7 needs `r < τ/2` where it says `r ≤ τ/2`, and eq. (22) has an
index typo.

## Setting as formalized

- **Bands** (`Bands.lean`). Functions `X → ℝ` on any type `X`. `bandU G ε = min(1, G + ε)` and
  `bandL G ε = max(0, G − ε)`; `Within G F ε` is `|G x − F x| ≤ ε` for all `x`, which for a
  `[0, 1]`-valued `F` is the band of (5) (`mem_band`). With `d = F_b − F_a`,
  `d^u = bandU G_b ε_b − bandL G_a ε_a` and `d^l = bandL G_b ε_b − bandU G_a ε_a` (Proposition 3.1).
  `normLow` is the corrected `l`, `normLowPrinted` the printed one, `normUp` is `u`, and
  `supNorm f = ⨆ x, |f x|`.
- **Randomness** (`Probability.lean`). The empirical distribution functions are any random
  functions `Fn n ω : X → ℝ`. The DKW inequality (4) is the hypothesis `DKW μ Fn F`: for `n ≥ 1`
  and `ε > 0`, `μ{‖Fn n − F‖∞ > ε} ≤ 2 exp(−2nε²)`. Two arms use radius `ε_{n}(α/2)` each, as in
  (8).
- **i.i.d. data** (`IID.lean`). For real observations `X : ℕ → Ω → ℝ` that are measurable,
  mutually independent (`iIndepFun X μ`) and each of law `ν` (`μ.map (X i) = ν`, `ν` a Borel
  probability measure), `Fn n ω` is `ecdf (X · ω) n`, the empirical distribution function of the
  first `n` observations, and `F = cdf ν`. Then `DKW μ Fn F` holds (`dkw_iid`).
- **Time-uniform bands** (`Sequential.lean`). `TimeUniform μ Fn F eps αmax` says that for every
  `α < αmax`, the band of radius `eps n α` holds at every `n ≥ 1` at once, except with probability
  `α`: eq. (16) with a level cap. Szörényi et al.'s radius is derived from `DKW` with `αmax = 1`
  (`szorenyi_timeUniform`). Howard & Ramdas's radius (19) is not derived: their Theorem 2 supplies
  `TimeUniform` with `αmax = 1612e^{−35/4}`.
- **p-values** (`PValue.lean`). `pValueOf rej = inf ({1} ∪ {α ∈ (0, 1) : rej α})`, which is (24)
  with `inf ∅ := 1`. `pValueOf_valid` proves `μ{p ≤ s} ≤ s` for `s` below a level cap from
  "each level-`α` test has size at most `α`" and monotonicity in `α`; it needs no probability
  measure.
- **Quantiles** (`Quantile.lean`). Extended-real `Q_n(p) = sup {x : F_n(x) ≤ p}` and
  `Q_n^→(p) = sup {x : F_n(x) < p}` (`−∞` for `p ≤ 0`), as printed after (7). The true quantile is
  either `inf {x : p ≤ F(x)}` (which needs `F` nondecreasing) or `sup {x : F(x) ≤ p}` (which does
  not).
- **Sequential p-values.** `pSeq` is `pValueOf` of the rejection rule at `(n_a, n_b)`; `runMin`
  is the running minimum along a path `t ↦ (n_a(t), n_b(t))` through `ℕ × ℕ` that may depend on
  `ω`.

## Findings

### 1. Corollary 3.3: the printed lower bound `l` is wrong (moderate)

Printed: `l = max(|inf_x d^u(α, x)|, |sup_x d^l(α, x)|)`. On the event that both bands hold,
`d^l ≤ d ≤ d^u`, so `sup d ≥ sup d^l` and `−inf d ≥ −inf d^u`, and the valid bound is
`max(0, sup d^l, −inf d^u)` (`normLow_le_supNorm`). The absolute values break this: when
`sup d^l < 0` the printed bound uses `−sup d^l > 0`, which says nothing about `‖d‖∞`. The upper
bound `u` is right (`supNorm_le_normUp`).

1. **Lean counterexample.** If the two empirical distribution functions coincide,
   `d^l(x) ≤ −min(1, ε_a, ε_b)` everywhere, so the printed `l` is at least `min(1, ε_a, ε_b) > 0`
   while `‖d‖∞ = 0` (`diffL_le_neg_min_of_eq`, `min_le_normLowPrinted`, `supNorm_lt_normLowPrinted`).
   In the point-mass model (both arms constant at `c`, `F_a = F_b = 1{c ≤ x}`, which satisfies
   the DKW hypothesis) the printed interval misses `‖d‖∞ = 0` with probability one, for every
   `n_a, n_b ≥ 1` and `α ∈ (0, 1)` (`normLowPrinted_never_covers`).
2. **By hand, for any data.** The printed `l` is `0` only if `sup d^l = 0` and `inf d^u = 0`.
   Clipping cannot produce either (where a band is clipped, `d^l ≤ −min(1, ε_a, ε_b)` and
   `d^u ≥ min(1, ε_a, ε_b)`), so they need `G_b(x) − G_a(x) = ε_a + ε_b` at some `x` and
   `G_a(x′) − G_b(x′) = ε_a + ε_b` at another. For fixed `n_a, n_b` the differences
   `G_b − G_a` take finitely many values and `ε_{n_a}(α/2) + ε_{n_b}(α/2)` is strictly monotone in
   `α`, so at all but finitely many `α` neither equation holds for any sample. Then the printed
   interval never contains `0`: its coverage under `F_a = F_b` is zero, not `1 − α`.
   Python: with 300 pairs of uniform samples of size 30 at `α = 0.05`, the printed `l` is positive
   in all 300 and the corrected `l` is `0` in all 300
   (`test_cor33_printed_misses_null_for_continuous_data`).
3. **Where it propagates.** Table 1 rejects `A =ᵈ B` when `l > 0`; with the printed `l` this
   rejects a true null at every `(n_a, n_b)` (`normLowPrinted_const_rejects`, point-mass model, for any
   positive radius). The first bullet of §3.2.6 ("`l > 0`") is then not equivalent to the second
   (`normLowPrinted_pos_not_reject`). Eq. (28) intersects the printed intervals over time and
   inherits the error; Figure 7 plots (28) for the SPS case study, and the paper does not say which
   `l` the authors' code used.
4. **Repair.** With `l = max(0, sup d^l, −inf d^u)`: Corollary 3.3 (`measure_supNorm_band_fail_le`, `supNorm_mem`),
   the equivalence of the first two bullets (`normLow_pos_iff`), Table 1 (`measure_seqError_EQ_le`) and
   eq. (28) (`runningIntersection_cs`). This `l` is positive exactly when `sup d^l > 0` or
   `inf d^u < 0`, which is how §3.2.6 and §3.3.3 describe the rule in words ("`l > 0` is simply
   the logical OR of the rejection criteria of tests `A ≼ B` and `A ≽ B`").

Moderate rather than major because the interval for `‖d‖∞` is a secondary output, the one-sided
tests and all p-values avoid `l`, and the text states the correct rejection rule. A reader who
implements Table 1's third row from Corollary 3.3's formula, however, gets a test that always
rejects.

### 2. Equation (12): the closed-form p-value is half the root of (11) (minor)

With `n_a = n_b = n`, the root of (11) solves `2ε_n(α/2) = D` with `D = ‖d^+‖∞`, that is
`√(2 log(4/α)/n) = D`, so `α = 4 exp(−nD²/2)`, and the p-value is `min(1, 4 exp(−nD²/2))`
(`pValueOf_dkw_eq`). The paper prints `2 exp(−nD²/2)` (`printedPValue_mul_two`), which is what
`ε_n(α)` per arm gives, that is, without the union bound of (8). The paper's own (13) and §3.2.6
use `4 exp`; at `n_a = n_b` the sandwich (13) pins the p-value to `4 exp(−nD²/2)`.

At the level equal to the printed value, the test of Theorem 3.4 does not reject, for every `n` and
`D` (`not_reject_at_printedPValue`). Example: two samples of 8 with every B value below every A value,
so `D = 1`. The printed p-value is `2e^{−4} ≈ 0.037 < 0.05`, but `2ε_8(0.025) ≈ 1.047 > 1`, so the
level-0.05 test does not reject; the root is `4e^{−4} ≈ 0.073` (`test_eq12_example_n8`).

Rejecting when the printed value is at most `α` is the level-`2α` test, so the proved guarantee
doubles. The actual error rate stays far below `α` because the DKW union-bound test is very
conservative: for continuous data with `n_a = n_b = n ≤ 1000`, the exact null size of the printed
rule, from the Gnedenko–Korolyuk law of the one-sided two-sample Kolmogorov–Smirnov statistic, is
below `(α/2)²`, at most `6.2 × 10⁻⁴` at `α = 0.05` (`test_eq12_printed_rule_size`, with the law
checked by enumeration for `n ≤ 6`). Hence minor.

### 3. Section 3.3.1: the sequential closed form has `3624` where the root has `3224` (minor)

With (19) and `n_a = n_b = n`, `2ε_n(α/2) = D` gives
`0.8 log(3224/α) = n((D/2)/0.85)² − log log(en)`, so the sequential p-value is
`min(1, 3224 exp(−X))` with `X = (n((D/2)/0.85)² − log log(en))/0.8` (`pValueOf_howard_eq`). The
constant is `2 · 1612 = 3224`; the paper prints `3624` in both closed forms of §3.3.1. The printed
value is `3624/3224 ≈ 1.124` times the root (`printedSeq_eq`, `howardRoot_lt_printedSeq`), so it is
conservative and still valid, but it is not the root. The printed bracket
`[p_{max(n_a,n_b)}, p_{min(n_a,n_b)}]` for `n_a ≠ n_b` need not contain the root: with
`(n_a, n_b) = (1000, 1010)` and `D = 0.2` its lower end is `0.00124` and the root is `0.00120`, so a
bracketing root finder seeded with it can fail. With `3224` the bracket holds
(`pValueOf_sandwich_howard`, which uses that (19) is nonincreasing in `n`, `howardEps_anti`). Python: `test_sec331_root_3224`, `test_sec331_printed_bracket_fails`,
`test_sec331_sandwich`. The single changed digit suggests a typo.

### 4. Equation (19) is used at levels Howard & Ramdas's theorem does not cover (minor)

Howard & Ramdas (2022, Theorem 2) bound
`P(∃ t ≥ m : ‖F̂_t − F‖∞ > 0.85 √((log log(et/m) + C)/t)) ≤ 1612 e^{−1.25C}` for `C ≥ 7`. Setting
the bound to `α` gives `C = 0.8 log(1612/α)`, which is (19) with `m = 1`, and `C ≥ 7` holds iff
`α ≤ 1612e^{−35/4} ≈ 0.2554` (`howard_range_iff`). Their introduction states the closed form for
`α ∈ (0, 0.25)`.

The paper uses (19) at level `α/2` per arm for every `α`, including inside the root equation that
defines the sequential p-value. The guarantee (20), `P(p ≤ s for some (n_a, n_b)) ≤ s`, is then
proved for `s < 2 · 0.2554 ≈ 0.51`, not for every `s ≤ 1`. Lean proves (20) and (21) for any radius
that is time-uniform below a level cap `αmax`, for `s < min(1, 2αmax)` (`measure_pSeq_le`,
`measure_runMin_le`). With Szörényi et al.'s radius (18) the cap is `1`, the p-values are valid at every
level, and the running minimum is anytime valid in Johari et al.'s sense (`runMin_anytimeValid`,
`runMin_at_randomTime`). With (19) the cap is about `0.51`. No test at a conventional level is
affected; only p-values above `0.51` lack a guarantee. Minor: a missing hypothesis.

### 5. Theorem 3.4 and Appendix B: some level rejects only if `4 exp(−nD²/2) < 1` (nit)

Appendix B defines `p = inf {α ∈ [0, 1] : sup_x d^l(α, x) > 0}` (24) and says "If there exists an
`x` such that `d(x) > 0`, this set is not empty". That is false. With `n_a = n_b = n`, some level
below `1` rejects iff `4 exp(−nD²/2) < 1` (`exists_reject_dkw_iff`); with one observation per arm
no level rejects even at `D = 1`, since `2ε_1(1/2) = √(2 log 4) ≈ 1.665` (`never_rejects_one`).
When the set is empty the root of (11) and (25) is at least `1` (it is `4` at `D = 0`). With
`inf ∅ := 1` the p-value is `min(1, root)` (`pValueOf_root`), and the same cap applies to (12),
(13), (14), the `4 exp` of §3.2.6 and §3.3.1. Reporting the uncapped root is harmless, since a root
of at least `1` rejects at no level, and Theorem 3.4 holds with the root as its p-value
(`measure_pValue_le`, `pValueOf_root`). A nit in the proof, so Theorem 3.4 is `asStated` with
severity nit.

### 6. Section 3.2.7: `r ≤ τ/2` gives diameter at most `τ`, not less than `τ` (nit)

The band on `d` has diameter at most `2(ε_a + ε_b) = 2r` (`diffU_sub_diffL_le`), so `r ≤ τ/2` gives
diameter at most `τ`, and `r = τ/2` can give exactly `τ`. §3.2.7's conclusion, `u ≤ τ` when the
band contains `0`, needs only diameter at most `τ` and holds (`normUp_le_of_width`). The maximum
sample size of §3.3.3 reuses this radius with Table 1's strict rule `u < τ`. At `r = τ/2` a band can
be `[0, τ]` at some `x`, so `u = τ` and the test neither rejects nor accepts
(`test_sec327_boundary`). The test is sure to stop once `r < τ/2` (`stops_of_band_lt`).

### 7. Notational slips (nit)

- Eq. (22): the product runs to `n − 1` where `n_a − 1` is meant, and the factor
  `(1 − G_a(𝒯 − t_{an_a})` lacks its closing parenthesis.
- §3.3.1: "Let `t = 1, 2, …` be an enumeration of `ℕ × ℕ` in the order in which they occur." The
  observed `(n_a, n_b)` form a path through `ℕ × ℕ` that increases one coordinate at a time, not an
  enumeration of `ℕ × ℕ`. Lean allows any path, which may depend on the data (`measure_runMin_le`).
- (11), (12), (14) and (25) omit `min(1, ·)` (finding 5).

### Verified as stated

- **Proposition 3.1, Corollary 3.2** (`diffL_le_diff_le_diffU`, `measure_diff_band_fail_le`, `ciSup_diff_mem`,
  `ciInf_diff_mem`, `measure_sup_inf_band_fail_le`).
- **Theorem 3.4, Corollary 3.5.** The rejection rules have level `α` under `F_a ≥ F_b` and
  `F_a ≤ F_b` (`measure_diffL_pos_le`, `measure_diffU_neg_le`), the rules are `D > ε_{n_a}(α/2) + ε_{n_b}(α/2)`
  (`exists_diffL_pos_iff`, `exists_diffU_neg_iff`), and the p-value is valid
  (`measure_pValue_le`).
- **§3.2.6, test of `A = B`.** Both one-sided tests reject only off the same two-band event, so
  rejecting when either does has level `α` with no Bonferroni correction (`twoSided_typeI`), its
  p-value is `min(p^≼, p^≽)` (`pValueOf_or`), and with `n_a = n_b` it is
  `min(1, 4 exp(−n‖d‖∞²/2))` (`pValueOf_two_dkw`). Bullets 2, 3 and 4 are equivalent
  (`sup_inf_iff_exists`, `reject_iff_bands_disjoint`).
- **(13), (15), (18).** The sandwich (`pValueOf_sandwich_dkw`); `n = 2 log(4/α)/r²` gives radius
  exactly `r` (`dkw_radius_eq`, `dkw_radius_le`); Szörényi et al.'s radius is
  `ε_n(6α/(π²n²))`, and the union bound over `n` with `Σ 1/n² = π²/6` makes it time-uniform
  (`szEps_eq`, `szorenyi_timeUniform`).
- **(7).** On the DKW event `Q_n^→(p − ε) ≤ Q(p) ≤ Q_n(p + ε)` for every `p`, for both versions of
  the true quantile (`quantile_band`, `quantileR_band`, `measure_quantile_band_fail_le`).
- **§3.3.2, Table 1 one-sided rows, (23), (26), (27)** (`lt_of_accept`, `neg_lt_of_accept`,
  `abs_lt_of_accept`, `measure_seqError_LE_le`, `measure_seqError_GE_le`, `absLow_le_abs_le`, `measure_abs_band_fail_le`,
  `runningIntersection_cs`), and the recursion `q_t = min(q_{t−1}, p_t)` of (21) (`runMin_succ`).
- **By hand and in Python only.** The order statistics after (7): `Q_n(p)` is the
  `(⌊np⌋ + 1)`-th order statistic for `p ∈ [0, 1)` and `Q_n^→(p)` the `⌈np⌉`-th for `p ∈ (0, 1]`,
  for distinct values (`test_order_statistics`). Bullet 5 of §3.2.6, that the quantile bands are
  disjoint at some `p` iff the distribution-function bands are disjoint at some `x`, checked by
  brute force on 400 random pairs of samples with distinct values and rational radii
  (`test_sec326_bullet_5_quantile_bands`).

## Results

| Result | Verdict | Lean |
|---|---|---|
| Equations (2), (3) | as stated | `measure_diffU_neg_le`, `twoSided_typeI` |
| Equation (4) | as stated (i.i.d. real data) | `dkw_iid` |
| Equations (5), (6), (8) | as stated | `band_fail_le`, `band_fail_le_iid`, `two_mul_exp_dkwEps`, `two_band_fail_le` |
| Equation (7) | as stated, both quantile versions | `quantile_band`, `quantileR_band`, `measure_quantile_band_fail_le` |
| Proposition 3.1, Equation (9) | as stated | `measure_diff_band_fail_le`, `diffL_le_diff_le_diffU` |
| Corollary 3.2 | as stated | `measure_sup_inf_band_fail_le`, `ciSup_diff_mem`, `ciInf_diff_mem` |
| Corollary 3.3, Equation (10) | corrected (moderate) | `measure_supNorm_band_fail_le`, `supNorm_mem`, `normLowPrinted_never_covers`, `supNorm_lt_normLowPrinted` |
| Theorem 3.4 | as stated (nit) | `measure_diffL_pos_le`, `measure_diffL_pos_le_of_iid`, `exists_diffL_pos_iff`, `measure_pValue_le`, `pValueOf_root`, `exists_reject_dkw_iff`, `never_rejects_one` |
| Equations (11), (14) | as stated | `pValueOf_root` |
| Equation (12) | corrected (minor) | `pValueOf_dkw_eq`, `printedPValue_mul_two`, `not_reject_at_printedPValue` |
| Equation (13) | as stated | `pValueOf_sandwich_dkw` |
| Corollary 3.5 | as stated (nit) | `measure_diffU_neg_le`, `exists_diffU_neg_iff` |
| Section 3.2.6, test of A = B | as stated | `twoSided_typeI`, `pValueOf_or`, `pValueOf_two_dkw` |
| Section 3.2.6, equivalent statements | corrected (moderate) | `normLow_pos_iff`, `sup_inf_iff_exists`, `reject_iff_bands_disjoint`, `normLowPrinted_pos_not_reject` |
| Equation (15) | as stated | `dkw_radius_eq`, `dkw_radius_le` |
| Section 3.2.7, tolerance | as stated (nit) | `normUp_le_of_width`, `diffU_sub_diffL_le` |
| Equation (16) | as stated (definition) | `TimeUniform`, `allWithin_fail_le` |
| Equation (18) | as stated | `szEps_eq`, `szorenyi_timeUniform`, `szorenyi_timeUniform_iid` |
| Equation (19) | conditional (minor) | `howard_range_iff`, `howardEps_anti` |
| Section 3.3.1, closed form | corrected (minor) | `pValueOf_howard_eq`, `printedSeq_eq`, `howardRoot_lt_printedSeq`, `pValueOf_sandwich_howard` |
| Equations (20), (21) | conditional (minor): `s < min(1, 2αmax)` | `measure_pSeq_le`, `runMin_succ`, `measure_runMin_le`, `runMin_anytimeValid`, `runMin_at_randomTime` |
| Section 3.3.2, approximate null | as stated | `lt_of_accept`, `neg_lt_of_accept`, `abs_lt_of_accept` |
| Table 1 | corrected (moderate) | `measure_seqError_LE_le`, `measure_seqError_GE_le`, `measure_seqError_EQ_le`, `normLowPrinted_const_rejects` |
| Section 3.3.3, maximum sample size | corrected (nit) | `stops_of_band_lt` |
| Equation (23) | as stated | `measure_abs_band_fail_le`, `absLow_le_abs_le` |
| Equation (24) | as stated with `inf ∅ := 1` (nit) | `pValueOf_le_one`, `never_rejects_one` |
| Equation (25) | as stated | `pValueOf_root` |
| Equations (26), (27) | as stated | `runningIntersection_cs` |
| Equation (28) | corrected (moderate) | `runningIntersection_cs`, `normLowPrinted_never_covers` |
| Equations (1), (17), (22); §3.2.2 order statistics; §4; Appendix E | not formalized | |

## Non-vacuity

The hypotheses are satisfiable. In the point-mass model every arm's data are constant at `c`, so
the empirical distribution function is `1{c ≤ x}` for every `n` (`ecdf_const`) and every band
holds: `DKW` and `TimeUniform` hold for any radius (`dkw_const`, `timeUniform_const`). There the
corrected interval covers `‖d‖∞ = 0` (`normLow_const_covers`) and the corrected rule never rejects
(`const_not_rejected`), while the printed `l` rejects (`normLowPrinted_const_rejects`). With
Szörényi et al.'s radius the time-uniform hypothesis follows from the DKW hypothesis
(`szorenyi_timeUniform`), so it adds no assumption. Since JRN-689 the DKW hypothesis also holds for
every i.i.d. real sample (`dkw_iid`), so the fixed-`n` results and the Szörényi sequential band are
not vacuous for any law.

## Not formalized, and why

- **Eq. (17)** (Darling & Robbins 1968): cited, not checked, and not used later.
- **Howard & Ramdas's Theorem 2** behind (19): cited; it enters as `TimeUniform` with
  `αmax = 1612e^{−35/4}`.
- **Eq. (1) and §3.1**: the risk difference is a definition, and the characterization of stochastic
  order by nondecreasing losses is classical (Hadar & Russell 1969).
- **The order statistics after (7) and bullet 5 of §3.2.6**: by hand and in Python. A Lean proof
  needs order statistics of finite samples and the extended-real quantile algebra in both
  directions, for a statement the tests never use.
- **Eq. (22) and §3.4**: the renewal likelihood is a model; the proposed test feeds waiting times
  into §3.3, whose guarantees then need the waiting times to be i.i.d., which is the renewal
  assumption.
- **§3.3.2's power-one claim** (citing Howard & Ramdas), **§4** (case studies) and **Appendix E**
  (simulations): data and cited asymptotics.

## Upstream: the DKW inequality (JRN-689)

Before JRN-689, eq. (4) was recorded with `paper_not_formalized` and entered every probability
result as the hypothesis `DKW`. PaperLib now proves Massart's inequality:
`ProbabilityTheory.dvoretzkyKieferWolfowitz_massart`
(`PaperLib/Statistics/Nonparametric/DvoretzkyKieferWolfowitz.lean`). For a Borel probability
measure `ν` on `ℝ`, a nonempty finite index type `κ` and `X : κ → Ω → ℝ` measurable, independent
and each of law `ν`, it bounds `P{ε ≤ D_KS(P̂_X, ν)}` by `2 exp(−2|κ|ε²)` for every `ε ≥ 0`, where
`D_KS` is the Kolmogorov–Smirnov distance between the empirical and true distribution functions.
I chose it over `empiricalSupDiscrepancy_real_Iic_dkw_massart`
(`PaperLib/Probability/EmpiricalProcess/DvoretzkyKieferWolfowitz.lean`), which is the same bound
for a sup over the class of indicators of `(−∞, y]` and is itself derived from the first.

How the hypotheses are met (`IID.lean`, `dkw_iid`):

- *i.i.d.* The paper samples each arm i.i.d. from its law; `dkw_iid` assumes `iIndepFun X μ` and
  `μ.map (X i) = ν` for the sequence `X : ℕ → Ω → ℝ`, and restricts to `κ = Fin n` with
  `iIndepFun.precomp Fin.val_injective`. `IsProbabilityMeasure` is assumed for `μ` and `ν`.
- *Measurability.* Each `X i` is assumed measurable. The event `{¬ Within …}` needs no
  measurability: it is contained in the KS event and `μ` is monotone.
- *Continuity.* None. Massart's bound holds for every `ν`, atoms included (PaperLib transfers to
  the uniform case by the quantile coupling), so `F = cdf ν` may jump.
- *Real line.* The upstream theorem is for real-valued data; the paper's metrics are real, and
  `Bands.lean` works on any `X`, so this specializes `X := ℝ`.
- *Event.* `DKW` bounds `μ{∃ t, |F_n(t) − F(t)| > ε}`; that event lies inside the upstream
  `{ε ≤ D_KS}` since each `|F_n(t) − F(t)| ≤ D_KS` (`abs_cdf_sub_le_kolmogorovSmirnovDist`). The
  local `ecdf xs n t = #{i < n : xs i ≤ t}/n` equals PaperLib's `empiricalCdfOfFintype` of
  `(xs 0, …, xs (n − 1))` (`ecdf_eq_empiricalCdfOfFintype`).
- *Sample size and level.* `DKW` asks `n ≥ 1` and `ε > 0`; upstream allows `ε ≥ 0` and needs
  `κ` nonempty, which `n ≥ 1` gives.

New declarations in `IID.lean`: `ecdf_eq_empiricalCdfOfFintype`, `cdf_unitValued`, `dkw_iid`,
`band_fail_le_iid` (eq. (5)), `measure_diffL_pos_le_of_iid` (Theorem 3.4, two i.i.d. arms that need not be
independent of each other), `szorenyi_timeUniform_iid` (eq. (18)). Tag changes in `Paper.lean`:
"Equation (4)" moves from `paper_not_formalized` to `paper_result` with verdict `asStated`
(`eq_4 := dkw_iid`); new aliases `eq_5_iid`, `thm_3_4_iid` and `eq_18_valid_iid` keep their
labels' existing verdicts (`asStated`; Theorem 3.4 keeps severity `nit`). No alias was removed or
renamed. The other results keep the `DKW` hypothesis, which is weaker than i.i.d. sampling, so the
existing statements still apply to any data that satisfy it. The time-uniform band of Howard &
Ramdas (eq. (19)) is still a hypothesis: PaperLib has no time-uniform DKW band.

## Connection to Johari, Koomen, Pekelis & Walsh

Johari et al. (2022; `ExperimentLib/Papers/JohariKoomenPekelisWalsh/`) build always-valid
p-values from mixture likelihood ratios. Lindon, Sanden & Shirikian use no likelihood ratio, so the
overlap is the definition of anytime validity: `Sequential.lean` imports `AlwaysValid.lean`, proves
that the running minimum (21) is `IsAnytimeValid` when the radius is time-uniform at every level,
and gets validity at data-dependent stopping times from `IsAnytimeValid.at_randomTime`. Johari et
al.'s `seqPValue` construction assumes a level-`α` test at every `α ∈ (0, 1)`; with (19) only
levels below about `0.51` are available, so (20) and (21) are proved from `pValueOf_valid`, which
allows a level cap.
