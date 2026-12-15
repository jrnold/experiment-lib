# Proof check: Tang, Lin & Sahni, "Business Policy Experiments using Fractional Factorial Designs: Consumer Retention on DoorDash" (arXiv:2311.14698)

Lean: `ExperimentLib/Papers/TangLinSahni/` (namespace `ExperimentLib.TangLinSahni`).
Built by the `ExperimentLib.Papers.TangLinSahni.+` glob in `lakefile.toml`. Python mirror:
`tests/test_exact_tang_lin_sahni.py` (exact `Fraction` checks of the counting claims, the
eight-arm design, the contrast variances and the rank computations; float checks of the printed
tables).

Source: arXiv v2 (29 November 2023, the latest version, checked 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/2311.14698/src/crm.tex` and the PDF beside it, licence
CC BY-NC-ND 4.0 (so `formalPapers := .ineligible`). The paper has no theorems. Its mathematical
content is seventeen numbered equations (the numbering below is the PDF's), the variance and
sensitivity claims of Section 2.3.1, the eight-arm design of Figure 2, and five tables.

## Summary

The method is sound and the design is a good one. The eight arms of Figure 2 are an orthogonal
main-effect plan for the `2 × 3 × 2 × 2` policy space: every pair of factors has proportional
frequencies, so with equal arms each factor's difference in means is unbiased under the additive
model and the four contrasts are uncorrelated. The design is resolution III, as the paper says:
Discount Level 2 is exactly the Spread × Messaging interaction, so an interaction of size `γ`
between those two factors is counted in full as a Discount effect.

The sensitivity arithmetic of Section 2.3.1 has four errors, and two other formulas are wrong as
printed. None changes the paper's qualitative message that the factorial design is more
sensitive than a 24-arm test.

1. **"38% of the MDE" is the variance ratio (minor).** `9/24 = 0.375` is the ratio of variances.
   The MDE ratio is its square root, `0.61`.
2. **The variance formula assumes balanced levels, and the paper's design is not balanced
   (minor).** `2σ²L_f/I` needs `I/L_f` units per level. The design has Discount Levels 1, 2, 3 in
   `2, 4, 2` of its eight arms, so Level 3 against Level 1 has variance `8σ²/I`, not `6σ²/I`.
   Table 1's own standard errors show the `√8 : √6 : 2` pattern.
3. **"The ratio is less than 1 when a factor has at least 2 different levels" is false
   (minor).** One two-level factor, or two of them, give ratio one. The correct condition is
   three or more factors of at least two levels (or two factors, not both with two levels).
4. **The sample-size formula (17) lacks a factor of 2 (minor).** For two levels with `n` units
   each, `n = 2((z_α + z_β)σ/d)²`. The printed `n` has power about 0.55 at `d`, not 0.80.
5. **Adjusted ERUPT is not "the same" as the mean of the matched units (minor).** They differ by
   the factor `m/(eN)`, which is one only when exactly a share `e` of the units match.
6. **Nits:** "267% increase in the speed" is `2.67` times the speed, a 167% increase; the full
   model (3) has 107 coefficients as printed, not `n = 24`; Table 1's "Std err" column is `3.14`
   times its "Coef" column; the text's "1%" gain over the best in-sample arm is 0.15% in Table 5;
   a dangling reference to "(7)"; an index typo in (1).

## Setting as formalized

- Arms `a : A` carry `n a` units (a real weight) and a level `lev f a : K` of each factor `f`.
  `lvlN n φ l` is the number of units at level `l` of the factor `φ`, and `lvlMean n φ l y` the
  mean of the arm means `y` over those units. `Orth n φ ψ` says `N_{lm} N = N_l N_m` for all
  levels (proportional frequencies).
- `unitCoef n φ l l' a = 1{φ a = l}/N_l − 1{φ a = l'}/N_{l'}` is the weight the difference in
  means puts on each unit of arm `a`. With uncorrelated unit outcomes of common variance `σ²`,
  the covariance of two such estimators is `σ² ∑ a, n a · c a · d a`. The Lean statements are
  about this sum; `σ²` and the probability space are not modelled. Unbiasedness is stated for
  the arm means: the difference in means of the arm means equals the coefficient difference.
- `design : Fin 8 → Fin 4 → Fin 3` is Figure 2: rows T1 to T8, columns Promo Spread (`0` Spread,
  `1` Upfront), Discount (`0, 1, 2` for Levels 1 to 3), Trigger Timing (`0` Ongoing, `1` Weekday),
  and Messaging (`0` Generic, `1` Merchant Recommendation). I read it off the figure; Table 5's
  "In sample" column marks the same eight policies (`test_design_matches_table_5_in_sample_column`).
  The design results take `k` units in every arm. The paper does not report arm sizes; the
  standard errors in Table 1 fit equal arms to within 1% (finding 2).

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (1) | `n = ∏ L_f` | correct; index typo (nit) | `card_policies` |
| Eq. (3) | full model has `n` unknowns | 107 coefficients as printed (nit) | `full_param_count`, `full_param_count_usecase` |
| Eq. (4) | additive model | definition; 9 coefficients, 6 identified (remark) | `additive_shift`; Python rank |
| §2.2 | resolution III aliases main effects with two-factor interactions | correct; the bias is `γ` times the difference of the interaction's level means (remark) | `aliasing_bias` |
| §2.3.1 | factorial estimator has variance `(2σ²/I)∑L_f` | true under proportional frequencies and balanced levels, neither stated (finding 2) | `contrast_unbiased`, `cov_zero`, `var_contrast`, `var_policy_contrast`, `var_policy_balanced`, `design_var_discount_13`, `design_var_policy_13` |
| Eq. (5) | variance ratio `n/∑L_f` | correct | `variance_ratio` |
| §2.3.1 | ratio below one "when a factor has at least 2 different levels" | false as printed (finding 3) | `sum_le_prod`, `sum_lt_prod`, `two_factor_lt`, `ratio_one_factor`, `ratio_two_by_two`, `ratio_above_one` |
| §2.3.1 | MDE is 38% of the A/B MDE | 61% (finding 1) | `mde_ratio_usecase` |
| §2.3.1, §7 | 267% increase in speed | 167% increase (nit) | `speed_usecase` |
| Eqs. (6)–(10) | heterogeneous-effect model, loss, predicted effects | definitions; two nits | none |
| Eq. (11) | transformed outcome | correct for two arms (remark) | `transformed_outcome`, `transformed_outcome_three_arms` |
| Eqs. (12)–(13) | best predicted policy and its average | definitions | none |
| Eq. (14) | adjusted ERUPT | unbiased; not equal to the matched mean (finding 5) | `erupt_unbiased`, `erupt_eq`, `erupt_ne_matched_mean` |
| Eqs. (15)–(16) | best level of each factor | correct under additivity | `argmax_additive` |
| Figure 2 | the eight-arm design | orthogonal main-effect plan, resolution III | `design_injective`, `design_orth`, `design_contrast_unbiased`, `design_count`, `alias_spread_messaging`, `alias_timing_messaging`, `aliased_interaction`, `design_interaction_mean`, `design_alias_bias_level_2`, `design_alias_bias_level_3`, `design_alias_bias_spread` |
| Eq. (17) | sample size per level | factor 2 missing (finding 4) | `sample_size`, `sample_size_printed` |
| §5.3, §6.1 | validation with a ninth arm | tests 3 of 18 interaction dimensions (remark) | Python |
| Tables 1–5 | regressions and predictions | internally consistent except as noted (nits) | Python |

Non-vacuity: `design_var_two_level`, `design_var_discount_12` and `design_var_discount_23`
instantiate the variance results on the paper's design (`4σ²/I`, `6σ²/I`, `6σ²/I`).

## Findings

### 1. "38% of the MDE" is the variance ratio (minor)

Section 2.3.1 derives the variance ratio `∑L_f/∏L_f` and the MDE ratio `√(∑L_f/∏L_f)`, then
says "in our use case where we break policies into 4 factors with 2, 3, 2, 2 levels,
respectively, we are able to detect an MDE which is 38% of the MDE" of the A/B test. `9/24` is
`0.375`; its square root is `0.612` (`mde_ratio_usecase`). The detectable effect is 61% of the
A/B test's, not 38%. The next paragraph's sample-size ratio `9/24` is right. Severity minor: an
arithmetic slip against the paper's own formula, in a headline number. Verified in Lean.

### 2. The variance formula needs a balanced, orthogonal design (minor)

"For the `f`th factor, the variance of the difference-in-means estimator between two different
levels is `2σ²/(I/L_f)`. Hence, the variance of the sum of these difference-in-means estimators
is equal to `(2σ²/I)(∑ L_f)`." Two conditions are used and not stated.

- **Uncorrelated contrasts.** "Hence" needs zero covariance between the factors' estimators. That
  holds when every pair of factors has proportional frequencies (`cov_zero`), and the same
  condition makes each difference in means unbiased under the additive model
  (`contrast_unbiased`). Without it the estimator is biased: dropping arm T8 from the design
  gives a Promo Spread contrast that picks up the Discount effect
  (`test_contrast_biased_without_orthogonality`).
- **Balanced levels.** A contrast has variance `σ²(1/N_l + 1/N_{l'})` (`var_contrast`), which is
  `2σ²L_f/I` only when both levels have `I/L_f` units (`var_policy_balanced`).

The paper's own design meets the first condition (`design_orth`) and not the second. Eight equal
arms cannot split three ways, and Figure 2 puts Discount Levels 1, 2, 3 in `2, 4, 2` arms
(`design_count`). So with equal arms the Discount contrasts have variance `6σ²/I` for Level 2
against Level 1 or Level 3, and `8σ²/I` for Level 3 against Level 1 (`design_var_discount_13`). A
policy contrast through Levels 1 and 3 that changes every factor has variance `20σ²/I`, not
`18σ²/I` (`design_var_policy_13`); against the A/B test's `48σ²/I` that is a ratio of `5/12`, not
`3/8`.

Table 1 confirms the reading. The standard errors implied by `Coef/t` are `0.0913`, `0.1117`,
`0.1290`, `0.0918`, `0.0917` for Upfront, Level 2, Level 3, Weekday, and Merchant
Recommendation. Their ratios to the first are `1.224` and `1.413` for the Discount levels, and
OLS on the design with equal arms gives `√6/2 = 1.225` and `√8/2 = 1.414`; the intercept's
`1.320` matches `√7/2 = 1.323` (`test_ols_variances_match_contrasts_and_table_1`). Severity
minor: unstated hypotheses, and the formula overstates the precision of one contrast by a third
in variance. The general statements and the design's variances are verified in Lean; the
equal-arms assumption is inferred from Table 1, not stated in the paper. A footnote also mentions a no-promo control group, which would change the arm sizes if it were counted.

### 3. When the ratio is below one (minor)

"The ratio is less than 1 when a factor has at least 2 different levels." With one two-level
factor `∑L_f = ∏L_f = 2` (`ratio_one_factor`); with two, both are `4` (`ratio_two_by_two`); with
levels `(2, 1)` a factor has two levels and the ratio is `3/2` (`ratio_above_one`). What is true:
if every factor has at least two levels then `∑L_f ≤ ∏L_f` (`sum_le_prod`), strictly when there
are at least three factors (`sum_lt_prod`) or two factors that are not both two-level
(`two_factor_lt`). So equality holds only for a single factor and for `2 × 2`. Verified in Lean;
Python also enumerates up to four factors and five levels.

### 4. The sample-size formula (17) lacks a factor of 2 (minor)

Section 5.4.2 computes "the sample size needed for each level" of a two-level factor as
`n = ((z_{1−α} + z_{1−β})σ/d)²`. By Section 2.3.1 the difference in means of two levels with `n`
units each has variance `2σ²/n`, so the effect detected is `d = (z_α + z_β)σ√(2/n)` and
`n = 2((z_α + z_β)σ/d)²` (`sample_size`). The printed `n` detects `√2 d`
(`sample_size_printed`); at `d` its power is 0.545 for a one-sided 5% test and 0.508 for a
two-sided one, against the intended 0.80 (`test_sample_size`). The formula as printed is the
one-sample formula. I do not know which formula the experiment used. Verified in Lean and
Python.

### 5. Adjusted ERUPT and the matched mean (minor)

After (14): "When the observational data comes from a uniformly randomized experiment, the
targeting probability becomes a constant `e`. In this case the adjusted ERUPT gives the same
evaluation as the simple average across users whose observed policy is the same as the model
suggested policy." With `m` matched units of `N`, (14) is the matched mean times `m/(eN)`
(`erupt_eq`). The two agree only if `m = eN`. With two units, both matched, `e = 1/2`, and
`Y = 1`, (14) is `2` and the matched mean is `1` (`erupt_ne_matched_mean`). Each term of (14) is
unbiased for the outcome under the recommended policy (`erupt_unbiased`), and `m/(eN) → 1`, so the
two agree in the limit; the matched mean is the self-normalized version. Verified in Lean.

### 6. Remarks

- **Eq. (11) is a two-arm formula.** With `e = P(W = W^A | X)` the transformed outcome has mean
  `y_A − y_B` when `A` and `B` are the only arms (`transformed_outcome`). In the eight-arm
  experiment the units not in `A` are in seven other arms, and the same formula estimates `A`
  against the pooled rest (`transformed_outcome_three_arms`). It must be applied to the units of
  `A` and `B` only, with `e = P(A | A or B, X)`. The paper does not say which is meant.
- **What the ninth arm can test.** The additive model has 6 parameters, the policy means have 24,
  so interactions span 18 dimensions. The eight arms leave 2 lack-of-fit contrasts, and a ninth
  arm adds one. The "eight differences" of Section 6.1.1 (predicted against observed change from
  each arm to the ninth) span exactly 3 dimensions for every choice of ninth arm
  (`test_validation_ranks`), so a joint test of them has 3 degrees of freedom, and the
  validation covers 3 of the 18 interaction directions. The paper does not say which arm was
  held out or how the joint test was computed, so I cannot check the reported `p = 0.80`.
- **Resolution III in the concrete design.** Discount is at Level 2 exactly when Promo Spread and
  Messaging differ (`alias_spread_messaging`), and among the other arms it is at Level 3 exactly
  when Trigger Timing and Messaging differ (`alias_timing_messaging`). A Discount main effect and
  a Spread × Messaging interaction give the same eight arm means and differ at (Upfront, Level 1,
  Ongoing, Generic) (`aliased_interaction`). Discount is the factor the paper finds most
  important, so its estimate rests fully on the no-interaction assumption.
- **The size of the aliasing bias.** If the arm means are additive plus `γ x_a`, a factor's
  difference in means between levels `l` and `l'` is `β_{fl} − β_{fl'}` plus `γ` times the
  difference between the means of `x` at the two levels (`aliasing_bias`, under pairwise
  proportional frequencies). This is the `τ + Δπ · ḡ` formula of
  `experiment-design/lean/HashBias/Aliasing.lean` carried over to factorial arms; the proof is
  new and nothing is imported. On the design, the Spread × Messaging indicator has mean `0, 1, 0`
  at Discount Levels 1, 2, 3 (`design_interaction_mean`), so the Level 2 against Level 1 contrast
  is `β₂ − β₁ + γ` (`design_alias_bias_level_2`), while Level 3 against Level 1 and the Promo
  Spread contrast are unbiased (`design_alias_bias_level_3`, `design_alias_bias_spread`).
- **Eq. (4) is over-parametrized.** Its `∑L_f = 9` indicator coefficients have rank 6 on the
  policy space (`test_additive_model_rank`): a constant can move between factors
  (`additive_shift`). Table 1 uses the six-parameter baseline coding.

### 7. Nits

- Section 2.3.1 and the Conclusion: `24/9 = 2.67`, so the design is 2.67 times as fast, "a 167%
  increase", not "a 267% increase" (`speed_usecase`). The "67% lower setup cost" (`1 − 8/24`) is
  right.
- Eq. (3): "the number of unknowns (`β`s) here will be the same as ... `n`". The display has a
  coefficient for every level combination of every set of factors, `∏(1 + L_f) − 1 = 107` in the
  paper's case (`full_param_count`), and its sums over ordered pairs count each interaction
  twice. The products of indicators span the `n`-dimensional space of policy means
  (`test_full_model_dimension_is_n`), which is what the sentence means.
- Eq. (1) has the product over `l = 1, …, F` of `L_f`. The third line of the full model carries a
  stray equation number (2).
- Eq. (9): `τ̂(X_i, W^A, W^B)` is `A` minus `B`, the effect of switching from `B` to `A`; the text
  says "from policy `A` to `B`".
- Eq. (10): "the estimator becomes equivalent to the estimator given by (7)". Equation (7) is the
  null hypothesis of no heterogeneity; the difference in means is meant. The claim that the
  nearest-neighbour estimator "is unbiased" holds for the average effect over the neighbours, not
  for the effect at `X_i`.
- Table 1: the "Std err" column is `3.14` times the "Coef" column to the last digit, including two
  negative entries (`test_table_1_std_err_column_is_scaled_coef`). The `t` column is unaffected.
- Table 2: every standard error is a whole multiple of `0.00314` (as are all but the smallest in
  Table 4), so they were rounded to three decimals before scaling and do not reproduce the `t`
  column (for avg-order-spend, `0.23864/0.00628 = 38.0` against `t = 33.1`;
  `test_table_2_std_errs_are_multiples_of_0_00314`).
- Section 6.2: the best policy's "predicted profit is greater than the highest among the eight
  experimental arms by 1%". In Table 5 it is `7.90091` against `7.88897`, a gain of 0.15%. The 1%
  may be against the best observed arm mean, which the paper does not report.

### Checked and correct

Eq. (1); Eq. (5); the per-factor argmax of (15) and (16) under additivity (`argmax_additive`);
the 67% set-up saving; the orthogonality of Figure 2. Table 5 equals Table 1's fitted values to
rounding and its "In sample" column equals Figure 2 (`test_table_5_matches_table_1_and_design`).
Table 3's intercepts and slopes follow from Table 2 to rounding, and the Weekday effect changes
sign at an average order spend of 24.6, "about $25" as the text says
(`test_table_3_matches_table_2`).

## Not formalized

- Eqs. (6)–(10), (12), (13) and (16): model definitions and estimators with no exact claim beyond
  those above.
- The rank statements (additive model rank 6, the three testable interaction directions): exact
  `Fraction` rank computations in Python, not Lean.
- The regression tables, the validation figures and the reported p-values: the data are not
  public.
