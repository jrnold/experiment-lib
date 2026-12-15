# Proof check: Berger & Hsu, "Bioequivalence trials, intersection–union tests and equivalence confidence sets" (Statistical Science 1996), with Berger, "Multiparameter hypothesis testing and acceptance sampling" (Technometrics 1982)

Lean: `ExperimentLib/Papers/BergerHsu/` (namespace `ExperimentLib.BergerHsu`; the index
is `ExperimentLib.BergerHsu.Paper`). It has no `sorry`. `#print axioms` on all 37
`Paper.lean` aliases shows only `propext`, `Classical.choice` and `Quot.sound`. The glob
`ExperimentLib.Papers.BergerHsu.+` is in `lakefile.toml`. Python mirror:
`tests/test_exact_berger_hsu.py` (exact `Fraction` checks of Theorems 1, 2, 4 and 5, the TOST in
the pivotal model and the intervals (8), (16), (18)–(19) on random finite spaces; floating-point
checks of Tables 1 and 2, the closed form of `F(b)`, `α*`, Chow and Shao's `α₀` and the Section 6.2
sizes). Linear: JRN-685.

Sources. Berger & Hsu (1996), Statistical Science 11(4), 283–319, DOI 10.1214/ss/1032280304
(Zotero `SAYZL62Q`), downloaded from Project Euclid, where it is free to read under the Institute of
Mathematical Statistics' copyright with no open licence; so the paper is ineligible for
formal-papers. The PDF, a text extraction and a `SOURCE.txt` are in
`~/data/experiment-lib/papers/berger-hsu-1996/`. The article is pages 283–303; the
discussion and rejoinder (303–319) are not checked. Berger (1982), Technometrics 24(4), 295–300,
DOI 10.2307/1267823 (Zotero `F6H226E4`), is paywalled on JSTOR and Taylor & Francis and was not
read. Its Theorems 1 and 2 are checked as Berger & Hsu restate them in Section 3; Berger & Hsu's
Theorem 2 is their generalization of Berger's Theorem 2, so anything Berger (1982) states
differently is unchecked. The results index has one `paper_metadata` per module, so `Paper.lean`
carries Berger & Hsu's metadata and records Berger (1982) in its header.

## Summary

The intersection–union theory is right, and Lean proves it in more generality than printed.
Theorem 1 (an IUT of level-`α` tests is level `α`) holds for any index set, any joint law and
non-measurable rejection regions. Theorem 2 (size exactly `α` when one test's rejection probability
tends to `α` along a sequence on which the others tend to `1`) holds as printed for finitely many
measurable tests; its hypothesis that the distinguished test has size `α` follows from the others.
The TOST is size exactly `α` for any pivotal location–scale family, not only the normal-theory `t`,
and so are the multiparameter TOSTs of Section 6.1 and the unequal-tailed test of interval (21)
(size `max(α₁, α₂)`). The `100(1 − α)%` interval (16) has exact coverage `1 − α` away from `0` and
`1` at `0` in the same generality, and it is the inversion of (18)–(19) except for the open
endpoint the paper mentions.

One claim is false. Section 6.2 says the IUT of the size-`α` TOST and Liu and Chow's size-`α`
variance-ratio test "is a size-α test". It is level `α` but its size is strictly below `α` at any
fixed sample size, because the variance-ratio tests are scale invariant: no parameter sequence
drives their power to `1`, so Theorem 2 does not apply (moderate). The same argument shows Liu and
Chow's variance test, described as an IUT of two size-`α` one-sided tests, is not size `α` either.
One citation is off by one: the new test of Section 4.2 needs `α > α* = 1 − F(3π/4)`, and the paper
says `α = 0.05 > α*` for `r ≥ 4`, but `α*(4) = 1/2 − 5√2/16 ≈ 0.058` (minor). The rest are a typo,
an inequality written strictly in one place and weakly in another, and one suspected slip in Chow
and Shao's `α₀` that I could not settle without Chow and Shao's paper. Tables 1 (TOST rows) and 2
reproduce to all printed digits.

## Setting as formalized

- **Tests.** A model is a family `P θ` of probability measures on a sample space `Ω`; a test is its
  rejection region `R ⊆ Ω`. `IsLevel P H₀ R α` means `P θ (R) ≤ α` on `H₀`. `IsSize P H₀ R α` means
  `α` is the least upper bound of `{P θ (R) : θ ∈ H₀}`, Lehmann's `size = sup_{H₀} P(reject)`;
  `isSize_iff_sSup` gives the `sSup` form for a nonempty null. The supremum need not be attained,
  which matters for the TOST.
- **IUT.** Nulls `Θᵢ` and regions `Rᵢ` indexed by a type `ι`; the IUT tests `⋃ᵢ Θᵢ` with region
  `⋂ᵢ Rᵢ`. Theorem 2 needs `ι` finite and the `Rᵢ` measurable (for `P(Rᶜ) = 1 − P(R)`).
- **Pivotal TOST model** (`TOST.lean`). On a probability space `(Ω₀, μ)` there are pivots `Zⱼ` and
  `Wⱼ > 0` for each coordinate `j : ι`, with any joint law. The parameter is `θ = (δ, σ)` with all
  `σⱼ > 0`; the data are `Dⱼ = δⱼ + σⱼ Zⱼ` and `SEⱼ = σⱼ Wⱼ`, and `P θ` is the law of the data. In
  the paper `Zⱼ` is standard normal and `r Wⱼ²` an independent `χ²_r`, so `Zⱼ/Wⱼ` is `t_r`. The
  lower test rejects when `(Dⱼ − θLⱼ)/SEⱼ > cLⱼ` and the upper test when
  `(Dⱼ − θUⱼ)/SEⱼ < −cUⱼ`; their levels are `P(Zⱼ/Wⱼ > cLⱼ)` and `P(Zⱼ/Wⱼ < −cUⱼ)`. Requiring
  `W > 0` everywhere rather than almost surely is harmless (redefine `W` on a null set).
- **Intervals** (`Intervals.lean`). (8), (16) and the inverted set of (18)–(19) are sets of reals
  computed from `(D, SE)`; their coverage is computed in the one-coordinate pivotal model.

## Findings

### Section 6.2: the combined test is level `α`, not size `α` (moderate)

Printed: "The test that rejects `H₀ᵐ` only if the size-α Liu and Chow test rejects `H₀^σ` and the
size-α TOST rejects `H₀^η` is a size-α test of `H₀ᵐ` versus `Hₐᵐ`." The paper describes the Liu and
Chow test as an IUT of two size-`α` one-sided tests of `σT²/σR²`, and notes (citing Liu and Chow)
that its statistics are independent of the TOST's.

1. **Why Theorem 2 fails.** Theorem 2 needs a parameter sequence on the boundary of one null along
   which every other test's power tends to `1`. For the TOST that sequence is `σ_D → 0`. The
   variance-ratio tests are `F` tests whose law depends on the parameter only through
   `κ = σT²/σR²`, at fixed degrees of freedom. At `κ = κL` the lower `F` test rejects with
   probability `α` and the upper one with a fixed probability below `1`, and shrinking the scale
   changes neither. So the variance IUT has size `α − P(F > f_up, κL F ≥ κU f_low) < α`. Inside
   `(κL, κU)` its power is bounded below `1`, so at the TOST boundary the combined test rejects with
   probability tending to `α · power < α`. The combined size is the larger of these two numbers,
   both below `α`.
2. **Verified numerically** (Python, `test_section_6_2_size_below_alpha`). With `50` and `50`
   degrees of freedom, `κ ∈ (0.6, 1/0.6)` and `α = 0.05`, the variance IUT has size `0.0232`, its
   largest power inside is `0.115`, and the combined size is `max(0.0232, 0.05 × 0.115) = 0.0232`.
   With wide limits and many degrees of freedom the shortfall is tiny (`0.04999987` for `100`
   degrees of freedom and `κ ∈ (0.5, 2)`), which may be why it went unnoticed. I did not read Liu
   and Chow (1992a); the check is for the test as Berger and Hsu describe it.
3. **Lean.** `iut_size_counterexample` is the abstract form: two tests on a fair coin, each of size
   `1/2` for its own null, whose IUT has size `0`. The law does not depend on the parameter, as for
   a scale-invariant statistic, so the limit condition of Theorem 2 cannot be met. It illustrates the mechanism and does not prove the §6.2 size claim, which rests on the Python computation. The repair is
   Theorem 1: the combined test is level `α`. The paper's own suggestion of Wang's (1994) unbiased
   size-`α` variance test does give size `α`, because an unbiased test has power `α` on the boundary
   `κ = κL`, where the TOST, with `δ` inside its interval and `σ → 0`, has power tending to `1`.

### Section 4.2: `α* < 0.05` needs `r ≥ 5`, not `r ≥ 4` (minor)

The new test is built for `1/2 > α > α* ≡ 1 − F(3π/4)`, where `F` is the distribution function of
the angle `B`, with density `∝ sin(b)^(r−1)` on `(0, π)`. The paper says, citing Brown, Hwang and
Munk (1995, Table 1), that `α = 0.05 > α*` when `r ≥ 4`. With `r − 1 = 3`,
`α*(4) = ∫_{3π/4}^π sin³ / ∫_0^π sin³ = (2/3 − 5√2/12)/(4/3) = 1/2 − 5√2/16 ≈ 0.0581 > 0.05`.
Lean proves the value and the inequality from Mathlib's `∫ sin³` (`alphaStar_four`,
`alphaStar_four_gt`), and `α*(5) = 1/4 − 2/(3π) ≈ 0.0378 < 0.05` (`alphaStar_five`,
`alphaStar_five_lt`). Python checks that `α*(r)` decreases in `r` up to `r = 60`, so the condition
holds exactly for `r ≥ 5`. I did not read Brown, Hwang and Munk's table; their `r` may count
differently. The consequence is small: for `r = 4` and `α = 0.05` the paper's Appendix A.2
construction (for `α ≤ α*`) applies instead.

### Theorem 2: a redundant hypothesis (remark)

Theorem 2 assumes `Rᵢ` is size `α` and that `P_{θₗ}(Rᵢ) → α` along `θₗ ∈ Θᵢ`. Level `α` plus the
limit already gives size `α` (`IsLevel.isSize_of_tendsto` in `Statistics/Testing/IntersectionUnion.lean`). Lean proves the theorem with every test
level `αⱼ` and `i` a maximizing index (`iut_isSize_max`), which is the "size equal to `maxᵢ αᵢ`"
remark after the theorem, and as printed (`isSize_iut_of_tendsto`). It needs finitely many tests: the proof
uses `P(⋂ⱼ Rⱼ) ≥ P(Rᵢ) − Σ_{j≠i}(1 − P(Rⱼ))` (`real_iInter_ge`). The paper's statement has `k`
tests, so this is not a gap.

### Theorem 1: correct in more generality (no finding)

Lean proves Theorem 1 for any index type, without measurability, and with levels `αᵢ ≤ a`
(`iut_isLevel_max`, `isLevel_iut`). The proof is one line: a null point lies in some `Θᵢ`, and
`⋂ⱼ Rⱼ ⊆ Rᵢ`.

### Theorem 4: the disjointness hypothesis is unused (remark)

Theorem 4 assumes `Θ₀ ∩ Θ₁ = ∅`. The proof never uses it (`isLevel_of_coverage`). It needs the coverage events
`{x : θ ∈ C(x)}` to be measurable, which the paper takes for granted.

### Equation (16): `θL < 0 < θU` is implicit (remark)

"The 5% TOST is equivalent to asserting bioequivalence ... if and only if the 95% confidence
interval `(D₁⁻, D₁⁺) ⊂ (θL, θU)`." Since (16) always contains `0`, this needs `θL < 0 < θU`, which
holds for the regulatory limits (`θU = log 1.25 = −θL`) but is not stated. Lean, `tost_iff_ciWithZero_subset`.
The coverage claims hold exactly for any pivot (`coverage_ciWithZero_pos`, `coverage_ciWithZero_neg`,
`coverage_ciWithZero_zero`), and the inverted set of (18)–(19) has coverage `1 − α` at `0` as well
(`invSet_coverage_zero`), as the paper says.

### Equation (7) and Section 4.1: strict versus weak inequalities (nit)

Equation (7) rejects when `TU < −t` and `TL > t`; Section 4.1 uses `TL ≥ t` and `TU ≤ −t`. For a
continuous pivot the two rules differ on a null set. Lean uses the strict form of (7).

### Section 4.3: "δL = 1.25" (nit)

"the FDA Division of Bioequivalence now uses `δL = 0.80` and `δL = 1.25`": the second is `δU`.
Table 2 is reproduced with `δU = 1.25` (it is not with `1.20`).

### Equation (22): Chow and Shao's `α₀` (suspected, not verified; remark)

The paper computes the size of Chow and Shao's test as `α₀ = P(T > √(2F_{α,2,n*−2}))` with `T` a
`t_{n*−1}` variable, and its printed values (`0.017` for `m = n = 5, 10, 15`, `0.016` for `20, 30,
∞`) follow from that formula (Python). But the ellipse constant `n*(n* − 2)/2` with an
`F(2, n* − 2)` quantile is the one-sample Hotelling form with `S` on `n* − 1` degrees of freedom,
and then `TL = l′X̄/√(l′Sl/(n*(n* − 2)))` is `√((n* − 2)/(n* − 1))` times a `t_{n*−1}` variable,
not a `t_{n*−1}` variable. On that reading `α₀ = P(T > √(2F(n* − 1)/(n* − 2)))`, which is `0.013`
at `m = n = 5` and `0.016` in the limit. Either way the test is very conservative, which is the
paper's point. I did not read Chow and Shao (1990), so I cannot tell which definition of `S` they
use; recorded as a suspicion only.

## Results

| Result | Verdict | Lean |
|---|---|---|
| Theorem 1 (Berger 1982, Theorem 1) | as stated, more general | `isLevel_iut`, `iut_isLevel_max` |
| Theorem 2 | as stated (remark) | `isSize_iut_of_tendsto`, `iut_isSize_max`, `IsLevel.isSize_of_tendsto` (both in `Statistics/Testing`) |
| Equation (7) | as stated (nit) | `tostTests` |
| Section 2.1, TOST size | partial: size `α` proved; "`P(reject) < α` at every null point" not | `tost_size` |
| Section 4.1 | as stated, any pivot | `tost_size`, `tost_isSize` |
| Equation (8) | as stated | `tost_iff_lt_lt` |
| Theorem 3 | as stated | `coverage_ge_of_acceptance` |
| Theorem 4 | as stated (remark) | `isLevel_of_coverage` |
| Equation (16) | as stated (remark) | `tost_iff_ciWithZero_subset`, `ci16_coverage_*`, `ciWithZero_eq_Icc`, `ciWithZero_eq_of_pos` |
| Equations (18)–(19) | as stated | `mem_invSet_iff`, `zero_mem_invSet_iff`, `invSet_coverage_zero` |
| Theorem 5 | as stated | `coverage_interval_ge` |
| Equation (21) | as stated | `unequal_tails_size`, `equal_tailed_unique`, `unequal_tails_size_eq` |
| Equations (20), (24) | instances of Theorem 3 | `coverage_ge_of_acceptance` |
| Section 4.2, `α*` | false at `r = 4` (minor) | `alphaStar_four_gt`, `alphaStar_four`, `alphaStar_five_lt` |
| Section 4.2, `F(b)` | not formalized; checked in Python | |
| Table 1 | not formalized; TOST rows reproduced | |
| Section 4.3, `T₁*/T₂*` | partial: the algebra; sizes need the `t` law | `t1star_eq`, `t1star_gt_iff`, `t1star_scale_gt_one`, `t1star_scale_lt_one` |
| Section 4.3, FDA limits | typo (nit) | |
| Table 2 | not formalized; reproduced | |
| Equation (22) | not formalized; suspected slip in `α₀` (remark) | |
| Section 6.1 | as stated, any pivot law | `simultaneous_tost_size` |
| Section 6.2 | false; level `α` (moderate) | `iut_size_counterexample`, `isLevel_iut` |
| Equation (26) | as stated | `liuChow_alpha_ge_max` |

## Verified by hand or numerically

- The crossover estimator `D` is unbiased for `FT − FR` with variance
  `(σR² + σT²)(1/m + 1/n)/4` (by hand; Python checks the arithmetic).
- `T₁* = T₁ √((n + mδL²)/(n + m))` and the size `α₂ = P(T < −√(2/(1 + δU²)) t_{α,r})` when
  `m = n` (Lean for the identity; Python for Table 2).
- The density of `B` is `Γ((r+1)/2)/(Γ(r/2)√π) sin(b)^(r−1)`: polar coordinates of `(Z, χ_r)`
  factor the joint density. The closed forms of `F(b)` for odd and even `r` match numerical
  integration (Python).
- Table 1, TOST rows: all twelve printed values reproduce to three decimals by integrating the
  normal probability over the `χ²_30` law of `SE` (Python). The Brown–Hwang–Munk and new-test rows
  need the Section 4.2 construction and were not checked.

## Not formalized, and why

- The construction of the new test (Section 4.2, Appendix A): numerical, defined arc by arc.
- The sizes of the `T₁/T₂` and `T₁*/T₂*` tests, Chow and Shao's test, and the strict inequality
  `P(reject) < α` at null points of the TOST: these need the normal and `t` laws, which the pivotal
  model abstracts away. In the pivotal model the strict inequality needs `P(R_U ∖ R_L) > 0`, a
  full-support condition on the pivot.
- Pratt's (1961) expected-length optimality of (16) and the geometry of the Brown–Casella–Hwang
  regions (20) and (24): cited results.
- The discussion and rejoinder.

## Connection to Schultzberg, Ankargren & Frånberg

Schultzberg, Ankargren & Frånberg (2024; `ExperimentLib/Papers/SchultzbergAnkargrenFranberg/`)
use the IUT for guardrail metrics: their Lemma 3.2, type I part (`measure_allRej_le`) is Theorem 1 here
in the one-null form, and their Decision Rule 1 is an IUT of a union–intersection test and the
guardrail tests. They bound only levels and powers, so they need Theorem 1 and Bonferroni, not
Theorem 2. This folder does not import theirs; the overlap is a few lines of measure-theoretic
bookkeeping (`real_iInter_ge` here versus their `real_allRej_ge`).
