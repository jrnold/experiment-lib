/-
Index of Lindon, Sanden & Shirikian, "Rapid Regression Detection in Software Deployments through
Sequential Testing" (arXiv:2205.14762v2; KDD '22), by the paper's numbering: Proposition 3.1,
Corollaries 3.2, 3.3 and 3.5, Theorem 3.4, Table 1, and equations (1)–(28), with (23)–(28) in the
appendices. Each numbered result with mathematical content has an alias pointing to the Lean
result that formalizes it; where the printed statement is wrong, the alias names the
counterexample and the repair. `docs/notes/lindon-sanden-shirikian-proof-check.md` gives the
verdicts.

The paper's sequential tests use no martingale or mixture: they replace the DKW radius by a
time-uniform one (eqs. (16)–(19)), so every sequential claim follows from one event of
probability at least `1 − α` by the deterministic results of `Bands.lean`.

Eq. (4), the DKW inequality with Massart's constant, is proved for i.i.d. data (`dkw_iid`, from
PaperLib's `dvoretzkyKieferWolfowitz_massart`). The other results take it as the hypothesis
`DKW`, so they apply to any data that satisfy it; the `_iid` aliases state them without it.

Howard & Ramdas's (2022) Theorem 2, the bound behind eq. (19), is cited by the paper and enters as
the hypothesis `HowardRamdasBound`; the sequential results take the band (16) it gives as the
hypothesis `TimeUniform`, up to a level cap.

Not formalized:
* Eq. (22) and §3.4 (renewal likelihood), §4 (case studies), Appendix E (simulations).
-/
module

public import ExperimentLib.Papers.LindonSandenShirikian.DarlingRobbins
public import ExperimentLib.Papers.LindonSandenShirikian.HowardRamdas
public import ExperimentLib.Papers.LindonSandenShirikian.IID
public import ExperimentLib.Papers.LindonSandenShirikian.OrderStatistics
public import ExperimentLib.Papers.LindonSandenShirikian.Quantile
public import ExperimentLib.Papers.LindonSandenShirikian.QuantileDisjoint
public import ExperimentLib.Papers.LindonSandenShirikian.StochasticOrder
public import ExperimentLib.Papers.LindonSandenShirikian.TestPValues
public import ExperimentLib.Papers.LindonSandenShirikian.Witness
public import ExperimentLib.Papers.LindonSandenShirikian.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace LindonSandenShirikian
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Rapid Regression Detection in Software Deployments through Sequential Testing"
  authors := ["Michael Lindon", "Chris Sanden", "Vaché Shirikian"]
  arxiv := "2205.14762"
  arxivVersion := 2
  venue := some "KDD '22"
  doi := some "10.1145/3534678.3539099"
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-686"]
  source := .latex
  review := .rederivation
  note := "docs/notes/lindon-sanden-shirikian-proof-check.md"
  folders := ["ExperimentLib/Papers/LindonSandenShirikian"]

/-! ### §3.1: stochastic order and the hypotheses -/

/-- §3.1: `B ≼ A` (`F_b ≥ F_a`) iff `E L(B) ≤ E L(A)` for every nondecreasing loss `L` with both
expectations finite; a restatement of TauCeti's `cdf_le_iff_integral_le_of_monotone`. -/
@[paper_result "Section 3.1, stochastic order" (verdict := specialization) (scope := definition)]
alias sec_3_1 := stochasticLE_iff_integral_le
/-- Eq. (1): if `B ≼ A`, the risk difference `E L(B) − E L(A)` is at most `0` for every
nondecreasing loss `L` with both expectations finite. -/
@[paper_result "Equation (1)" (verdict := specialization) (scope := definition)]
alias eq_1 := risk_difference_nonpos

/-- Eq. (2): the one-sided null `F_b ≥ F_a` is the null of Corollary 3.5, whose test has size at
most `α`. -/
@[paper_result "Equation (2)" (verdict := asStated) (scope := definition)]
alias eq_2 := measure_diffU_neg_le
/-- Eq. (3): the null `F_a = F_b`; the test of §3.2.6 has size at most `α`. -/
@[paper_result "Equation (3)" (verdict := asStated) (scope := definition)]
alias eq_3 := twoSided_typeI

/-! ### §3.2: fixed-`n` bands, tests and p-values -/

/-- Eq. (4): an i.i.d. real sample satisfies the DKW inequality with Massart's constant, for any
law (atoms allowed), from PaperLib's `dvoretzkyKieferWolfowitz_massart`. -/
@[paper_result "Equation (4)" (verdict := asStated) (scope := cited)]
alias eq_4 := dkw_iid
/-- Eq. (5): the DKW band at radius `ε_n(α)` fails with probability at most `α`. -/
@[paper_result "Equation (5)" (verdict := asStated) (scope := cited)]
alias eq_5 := band_fail_le
/-- Eq. (5) for an i.i.d. sample: the DKW hypothesis is discharged by Massart's inequality. -/
@[paper_result "Equation (5)" (verdict := asStated) (scope := cited)]
alias eq_5_iid := band_fail_le_iid
/-- Eq. (6): `ε_n(α) = √(log(2/α)/(2n))` solves `2 exp(−2nε²) = α`. -/
@[paper_result "Equation (6)" (verdict := asStated) (scope := definition)]
alias eq_6 := two_mul_exp_dkwEps
/-- Eq. (7): on the DKW event, `Q_n^→(p − ε) ≤ Q(p) ≤ Q_n(p + ε)` for every `p`, for the
left-continuous quantile. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7 := quantile_band
/-- Eq. (7) for the right-continuous quantile `sup {x : F(x) ≤ p}`, which needs no monotonicity. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7_right := quantileR_band
/-- Eq. (7) as a probability statement: the quantile band fails with probability at most `α`. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7_prob := measure_quantile_band_fail_le
/-- Eq. (7) as a probability statement for the right-continuous quantile. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7_right_prob := measure_quantileR_band_fail_le
/-- §3.2.2: `Q_n(p)` is the `(⌊np⌋ + 1)`-th order statistic for `p ∈ [0, 1)` and `Q_n^→(p)` the
`⌈np⌉`-th for `p ∈ (0, 1]`, ties allowed. -/
@[paper_result "Section 3.2.2, order statistics" (verdict := asStated)]
alias sec_3_2_2 := empirical_quantiles_eq_orderStatistic
/-- Eq. (8): both bands at level `α/2` hold except with probability `α`, by a union bound. -/
@[paper_result "Equation (8)" (verdict := asStated)]
alias eq_8 := two_band_fail_le

/-- Proposition 3.1: `d^l ≤ F_b − F_a ≤ d^u` everywhere, except with probability at most `α`. -/
@[paper_result "Proposition 3.1" (verdict := asStated)]
alias prop_3_1 := measure_diff_band_fail_le
/-- Proposition 3.1 on the two-band event, for any functions. -/
@[paper_result "Proposition 3.1" (verdict := asStated)]
alias prop_3_1_event := diffL_le_diff_le_diffU
/-- Eq. (9), the band of Proposition 3.1. -/
@[paper_result "Equation (9)" (verdict := asStated)]
alias eq_9 := measure_diff_band_fail_le

/-- Corollary 3.2: `[sup d^l, sup d^u]` and `[inf d^l, inf d^u]` cover `sup d` and `inf d`. -/
@[paper_result "Corollary 3.2" (verdict := asStated)]
alias cor_3_2 := measure_sup_inf_band_fail_le
/-- Corollary 3.2 for the supremum, on the two-band event. -/
@[paper_result "Corollary 3.2" (verdict := asStated)]
alias cor_3_2_sup := ciSup_diff_mem
/-- Corollary 3.2 for the infimum, on the two-band event. -/
@[paper_result "Corollary 3.2" (verdict := asStated)]
alias cor_3_2_inf := ciInf_diff_mem

/-- Corollary 3.3 with `l = max(0, sup d^l, −inf d^u)`: the interval `[l, u]` covers `‖d‖∞` with
probability at least `1 − α`. -/
@[paper_result "Corollary 3.3" (verdict := corrected) (severity := moderate)]
alias cor_3_3 := measure_supNorm_band_fail_le
/-- Corollary 3.3 as printed, `l = max(|inf d^u|, |sup d^l|)`, is false: with point-mass data the
interval misses `‖d‖∞ = 0` with probability more than `α` (in the proof, on every outcome). -/
@[paper_result "Corollary 3.3" (verdict := corrected) (severity := moderate)]
alias cor_3_3_counterexample := normLowPrinted_never_covers
/-- The printed `l` is positive, so above `‖d‖∞ = 0`, whenever `F_a = F_b` and the empirical
distribution functions coincide (it is at least `min(1, ε_a, ε_b)`, `min_le_normLowPrinted`). -/
@[paper_result "Corollary 3.3" (verdict := corrected) (severity := moderate)]
alias cor_3_3_printed_excludes := supNorm_lt_normLowPrinted
/-- Eq. (10) with the corrected `l = max(0, sup d^l, −inf d^u)`: `l ≤ ‖d‖∞ ≤ u` except with
probability at most `α`. -/
@[paper_result "Equation (10)" (verdict := corrected) (severity := moderate)]
alias eq_10 := measure_supNorm_band_fail_le
/-- Eq. (10) as printed is false: with point-mass data the printed `l` excludes `‖d‖∞ = 0` with
probability more than `α`. -/
@[paper_result "Equation (10)" (verdict := corrected) (severity := moderate)]
alias eq_10_counterexample := normLowPrinted_never_covers

/-- Theorem 3.4: under `F_a ≥ F_b` the test "some `d^l(α, x) > 0`" has size at most `α`. -/
@[paper_result "Theorem 3.4" (verdict := asStated) (severity := nit)]
alias thm_3_4 := measure_diffL_pos_le
/-- Theorem 3.4 for i.i.d. arms: the size bound holds with no DKW hypothesis. -/
@[paper_result "Theorem 3.4" (verdict := asStated) (severity := nit)]
alias thm_3_4_iid := measure_diffL_pos_le_of_iid
/-- Theorem 3.4: the test rejects iff `sup (F_{n_b} − F_{n_a}) > ε_{n_a}(α/2) + ε_{n_b}(α/2)`. -/
@[paper_result "Theorem 3.4" (verdict := asStated) (severity := nit)]
alias thm_3_4_reject_iff := exists_diffL_pos_iff
/-- Theorem 3.4: the p-value `inf {α : the test rejects}` of eq. (24) is valid, `μ{p ≤ s} ≤ s`. -/
@[paper_result "Theorem 3.4" (verdict := asStated) (severity := nit)]
alias thm_3_4_pvalue := measure_pValue_le
/-- Theorem 3.4: the p-value (24) of the test is `min(1, α*)` for the root `α*` of eq. (11) at
`D = ‖d^+‖∞`; the paper omits the cap at `1`. -/
@[paper_result "Theorem 3.4" (verdict := asStated) (severity := nit)]
alias thm_3_4_root := pLE_eq_root
/-- Appendix B's proof says some level rejects whenever some `d_{n_a,n_b}(x) > 0`; with
`n_a = n_b = n` some level below `1` rejects iff `4 exp(−nD²/2) < 1`. -/
@[paper_result "Theorem 3.4" (verdict := asStated) (severity := nit)]
alias thm_3_4_nonempty := exists_reject_dkw_iff
/-- Appendix B's claim fails: with `n_a = n_b = 1` no level below `1` rejects, even at `D = 1`. -/
@[paper_result "Theorem 3.4" (verdict := asStated) (severity := nit)]
alias thm_3_4_empty := never_rejects_one
/-- Eq. (11): the p-value is `min(1, root)` for the root of
`‖d^+‖∞ = ε_{n_a}(α/2) + ε_{n_b}(α/2)`; the paper omits the cap at `1`. -/
@[paper_result "Equation (11)" (verdict := asStated) (severity := nit)]
alias eq_11 := pLE_eq_root
/-- Eq. (11): a root exists for every `D ≥ 0`, namely
`4 exp(−2D²/(n_a^{−1/2} + n_b^{−1/2})²)`. -/
@[paper_result "Equation (11)" (verdict := asStated) (severity := nit)]
alias eq_11_exists := dkwEps_add_closedRoot

/-- Eq. (12) corrected: with `n_a = n_b = n` the p-value is `min(1, 4 exp(−n‖d^+‖²/2))`. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := minor)]
alias eq_12 := pLE_equal_eq
/-- Eq. (12) as printed, `2 exp(−n‖d^+‖²/2)`, is half the root of eq. (11). -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := minor)]
alias eq_12_half := printedPValue_mul_two
/-- Eq. (12) as printed is strictly below the p-value whenever it is below `1`. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := minor)]
alias eq_12_printed_lt := printedPValue_lt_pLE
/-- Eq. (12) as printed fails on data: with eight observations equal to `1` in arm A and eight equal
to `0` in arm B it is below `0.05`, but the level-`0.05` test does not reject and the p-value is
above `0.05`. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := minor)]
alias eq_12_counterexample := printedPValue_false_rejection

/-- Eq. (13): for `n_a ≠ n_b` the p-value lies between `p_{max(n_a,n_b)}` and `p_{min(n_a,n_b)}`
with `p_n(d) = min(1, 4 exp(−nd²/2))`; the paper omits the cap at `1`. -/
@[paper_result "Equation (13)" (verdict := asStated) (severity := nit)]
alias eq_13 := pLE_sandwich
/-- Eq. (13): for `n_a ≠ n_b` the root need not "be found numerically"; the p-value is
`min(1, 4 exp(−2‖d^+‖²/(n_a^{−1/2} + n_b^{−1/2})²))`. -/
@[paper_result "Equation (13)" (verdict := asStated) (severity := nit)]
alias eq_13_closed := pLE_eq_closedRoot

/-- Corollary 3.5: under `F_a ≤ F_b` the test "some `d^u(α, x) < 0`" has size at most `α`. -/
@[paper_result "Corollary 3.5" (verdict := asStated) (severity := nit)]
alias cor_3_5 := measure_diffU_neg_le
/-- Corollary 3.5: the test rejects iff
`sup (F_{n_a} − F_{n_b}) > ε_{n_a}(α/2) + ε_{n_b}(α/2)`. -/
@[paper_result "Corollary 3.5" (verdict := asStated) (severity := nit)]
alias cor_3_5_reject_iff := exists_diffU_neg_iff
/-- Corollary 3.5: the p-value is `min(1, α*)` for the root `α*` of eq. (14); the paper omits the
cap at `1`. -/
@[paper_result "Corollary 3.5" (verdict := asStated) (severity := nit)]
alias cor_3_5_root := pGE_eq_root
/-- Eq. (14): the p-value is `min(1, root)` for the root of
`‖d^-‖∞ = ε_{n_a}(α/2) + ε_{n_b}(α/2)`; the paper omits the cap at `1`. -/
@[paper_result "Equation (14)" (verdict := asStated) (severity := nit)]
alias eq_14 := pGE_eq_root

/-- §3.2.6: under `F_a = F_b` the two-sided test has size at most `α`, with no Bonferroni
correction. -/
@[paper_result "Section 3.2.6, test of A = B" (verdict := asStated) (severity := nit)]
alias sec_3_2_6_typeI := twoSided_typeI
/-- §3.2.6: the p-value of the two-sided test is `min(p^≼, p^≽)`. -/
@[paper_result "Section 3.2.6, test of A = B" (verdict := asStated) (severity := nit)]
alias sec_3_2_6_min := pEQ_eq_min
/-- §3.2.6: with `n_a = n_b = n` the two-sided p-value is `min(1, 4 exp(−n‖d‖∞²/2))`; the paper
omits the cap at `1`. -/
@[paper_result "Section 3.2.6, test of A = B" (verdict := asStated) (severity := nit)]
alias sec_3_2_6_closed := pEQ_equal_eq
/-- §3.2.6: for `n_a ≠ n_b` the two-sided p-value lies between `p_{max(n_a,n_b)}(‖d‖∞)` and
`p_{min(n_a,n_b)}(‖d‖∞)`, with `p_n` capped at `1`. -/
@[paper_result "Section 3.2.6, test of A = B" (verdict := asStated) (severity := nit)]
alias sec_3_2_6_sandwich := pEQ_sandwich

/-- §3.2.6 list, bullets 1–2: `l > 0` iff `sup d^l > 0` or `inf d^u < 0`, for the corrected
`l`. -/
@[paper_result "Section 3.2.6, equivalent statements" (verdict := corrected)
  (severity := moderate)]
alias sec_3_2_6_bullets_12 := normLow_pos_iff
/-- §3.2.6 list, bullets 2–3: the supremum and infimum conditions iff the band on `d` excludes `0`
at some `x`. -/
@[paper_result "Section 3.2.6, equivalent statements" (verdict := corrected)
  (severity := moderate)]
alias sec_3_2_6_bullets_23 := sup_inf_iff_exists
/-- §3.2.6 list, bullets 3–4: the band on `d` excludes `0` at `x` iff the bands on `F_a` and
`F_b` are disjoint at `x`. -/
@[paper_result "Section 3.2.6, equivalent statements" (verdict := corrected)
  (severity := moderate)]
alias sec_3_2_6_bullets_34 := reject_iff_bands_disjoint
/-- §3.2.6 list, bullets 3 and 5: the quantile bands are disjoint at some `p ∈ [0, 1]` iff the band
on `d` excludes `0` at some `x`, for any two samples. -/
@[paper_result "Section 3.2.6, equivalent statements" (verdict := corrected)
  (severity := moderate)]
alias sec_3_2_6_bullet_5 := quantile_bands_disjoint_ecdf_iff
/-- §3.2.6 list, bullet 1 with the printed `l`: `l > 0` while the test does not reject. -/
@[paper_result "Section 3.2.6, equivalent statements" (verdict := corrected)
  (severity := moderate)]
alias sec_3_2_6_counterexample := normLowPrinted_pos_not_reject

/-- Eq. (15): with `n_a = n_b = 2 log(4/α)/r²` the band on `d` has radius `r`. -/
@[paper_result "Equation (15)" (verdict := asStated)]
alias eq_15 := dkw_radius_eq
/-- Eq. (15): any larger `n` gives radius at most `r`. -/
@[paper_result "Equation (15)" (verdict := asStated)]
alias eq_15_le := dkw_radius_le

/-- §3.2.7: with radius `r ≤ τ/2`, the band on `d` contains `0` everywhere while `‖d‖∞ > τ` with
probability at most `α`. At `r = τ/2` the diameter can equal `τ`, where the text says "less
than". -/
@[paper_result "Section 3.2.7, tolerance" (verdict := asStated) (severity := remark)]
alias sec_3_2_7 := measure_tolerance_le
/-- §3.2.7: a band on `d` that contains `0` and has diameter at most `τ` gives `u ≤ τ`. -/
@[paper_result "Section 3.2.7, tolerance" (verdict := asStated) (severity := remark)]
alias sec_3_2_7_up := normUp_le_of_width
/-- §3.2.7: the band on `d` has diameter at most `2(ε_a + ε_b)`. -/
@[paper_result "Section 3.2.7, tolerance" (verdict := asStated) (severity := remark)]
alias sec_3_2_7_width := diffU_sub_diffL_le

/-! ### §3.3: sequential inference -/

/-- Eq. (16), a confidence sequence: the band holds at every `n ≥ 1` except with probability
`α`, for levels `α` below a cap `αmax`. -/
@[paper_result "Equation (16)" (verdict := asStated) (scope := definition)]
alias eq_16 := TimeUniform
/-- Eq. (16) for two arms at level `α/2` each holds at every `(n_a, n_b)` except with probability
`α`. -/
@[paper_result "Equation (16)" (verdict := asStated) (scope := definition)]
alias eq_16_two := allWithin_fail_le
/-- Eq. (17): for `n* ≥ 2` the band with radius `√((n+1)(2 log n − log(α(n* − 1)))/n²)` holds at
every `n ≥ n*` except with probability at most `α`, from the DKW inequality. -/
@[paper_result "Equation (17)" (verdict := asStated) (scope := cited)]
alias eq_17 := darlingRobbins_band_fail_le
/-- Eq. (17) for an i.i.d. sample, with no DKW hypothesis. -/
@[paper_result "Equation (17)" (verdict := asStated) (scope := cited)]
alias eq_17_iid := darlingRobbins_band_fail_le_iid
/-- Eq. (18): Szörényi et al.'s radius `√(log(π²n²/(3α))/(2n))`. -/
@[paper_result "Equation (18)" (verdict := asStated) (scope := cited)]
alias eq_18 := szEps_eq
/-- Eq. (18): the DKW inequality and `∑ 1/n² = π²/6` give a time-uniform band at every level. -/
@[paper_result "Equation (18)" (verdict := asStated) (scope := cited)]
alias eq_18_valid := szorenyi_timeUniform
/-- Eq. (18) for an i.i.d. sample: the time-uniform band holds with no DKW hypothesis. -/
@[paper_result "Equation (18)" (verdict := asStated) (scope := cited)]
alias eq_18_valid_iid := szorenyi_timeUniform_iid
/-- Eq. (19): given Howard & Ramdas's cited Theorem 2, the radius gives a confidence sequence at
every level `α < 1612e^{−35/4} ≈ 0.2554`; the paper states no restriction on `α`. -/
@[paper_result "Equation (19)" (verdict := conditional) (severity := minor) (scope := cited)]
alias eq_19 := timeUniform_howard
/-- Eq. (19): the condition `0.8 log(1612/α) ≥ 7` of Howard & Ramdas's theorem is
`α ≤ 1612e^{−35/4}`. -/
@[paper_result "Equation (19)" (verdict := conditional) (severity := minor) (scope := cited)]
alias eq_19_range := howard_range_iff
/-- Eq. (19): the radius is nonincreasing in `n ≥ 1` for `α ≤ 1`. -/
@[paper_result "Equation (19)" (verdict := conditional) (severity := minor) (scope := cited)]
alias eq_19_anti := howardEps_anti

/-- §3.3.1 corrected: with `n_a = n_b = n` the sequential p-value is
`min(1, 3224 exp(−(n((D/2)/0.85)² − log log(en))/0.8))`, not `3624/…`. -/
@[paper_result "Section 3.3.1, closed form" (verdict := corrected) (severity := minor)]
alias sec_3_3_1 := pValueOf_howard_eq
/-- §3.3.1: the printed closed form is `3624/3224` times the root. -/
@[paper_result "Section 3.3.1, closed form" (verdict := corrected) (severity := minor)]
alias sec_3_3_1_printed := printedSeq_eq
/-- §3.3.1: the printed closed form is strictly above the root. -/
@[paper_result "Section 3.3.1, closed form" (verdict := corrected) (severity := minor)]
alias sec_3_3_1_counterexample := howardRoot_lt_printedSeq
/-- §3.3.1: for `n_a ≠ n_b` the root lies between `p_{max(n_a,n_b)}` and `p_{min(n_a,n_b)}`. -/
@[paper_result "Section 3.3.1, closed form" (verdict := corrected) (severity := minor)]
alias sec_3_3_1_sandwich := pValueOf_sandwich_howard

/-- Eq. (20): under the null, `μ{p_{n_a,n_b} ≤ s for some (n_a, n_b)} ≤ s` for `s < min(1, 2αmax)`;
with eq. (19), `αmax ≈ 0.2554`, so only `s < 0.51` is covered. -/
@[paper_result "Equation (20)" (verdict := conditional) (severity := minor)]
alias eq_20 := measure_pSeq_le
/-- Eq. (21): `q_{t+1} = min(q_t, p_{t+1})`. -/
@[paper_result "Equation (21)" (verdict := conditional) (severity := minor)]
alias eq_21 := runMin_succ
/-- Eq. (21): the running minimum along any path through `ℕ × ℕ` is valid for
`s < min(1, 2αmax)`. -/
@[paper_result "Equation (21)" (verdict := conditional) (severity := minor)]
alias eq_21_valid := measure_runMin_le
/-- Eq. (21): the running minimum is anytime valid in the sense of Johari et al. when the radius is
time-uniform at every level (Szörényi et al.'s radius; not eq. (19)). -/
@[paper_result "Equation (21)" (verdict := conditional) (severity := minor)]
alias eq_21_anytime := runMin_anytimeValid
/-- Eq. (21) at any data-dependent stopping time. -/
@[paper_result "Equation (21)" (verdict := conditional) (severity := minor)]
alias eq_21_stopping := runMin_at_randomTime

/-- §3.3.2, `A ≼ B`: except with probability `α`, `sup d^u < τ` at any `(n_a, n_b)` means
`F_b − F_a < τ`, for `α` below twice the level cap of the time-uniform band. -/
@[paper_result "Section 3.3.2, approximate null" (verdict := conditional) (severity := minor)]
alias sec_3_3_2_le_prob := measure_seqError_LE_le
/-- §3.3.2, `A ≽ B`: except with probability `α`, `inf d^l > −τ` at any `(n_a, n_b)` means
`F_b − F_a > −τ`. -/
@[paper_result "Section 3.3.2, approximate null" (verdict := conditional) (severity := minor)]
alias sec_3_3_2_ge_prob := measure_seqError_GE_le
/-- §3.3.2, `A =ᵈ B`: except with probability `α`, `u < τ` at any `(n_a, n_b)` means
`|F_b − F_a| < τ`. -/
@[paper_result "Section 3.3.2, approximate null" (verdict := conditional) (severity := minor)]
alias sec_3_3_2_eq_prob := measure_seqError_EQ_le
/-- §3.3.2: stopping when `sup d^u < τ` ensures `F_b − F_a < τ` on the band event. -/
@[paper_result "Section 3.3.2, approximate null" (verdict := conditional) (severity := minor)]
alias sec_3_3_2_le := lt_of_accept
/-- §3.3.2: stopping when `inf d^l > −τ` ensures `F_b − F_a > −τ` on the band event. -/
@[paper_result "Section 3.3.2, approximate null" (verdict := conditional) (severity := minor)]
alias sec_3_3_2_ge := neg_lt_of_accept
/-- §3.3.2: stopping when `u < τ` ensures `|F_b − F_a| < τ` on the band event. -/
@[paper_result "Section 3.3.2, approximate null" (verdict := conditional) (severity := minor)]
alias sec_3_3_2_eq := abs_lt_of_accept

/-- Table 1, `A ≼ B`: any wrong conclusion at any `(n_a, n_b)` has probability at most `α`. -/
@[paper_result "Table 1" (verdict := corrected) (severity := moderate)]
alias table_1_le := measure_seqError_LE_le
/-- Table 1, `A ≽ B`: any wrong conclusion at any `(n_a, n_b)` has probability at most `α`. -/
@[paper_result "Table 1" (verdict := corrected) (severity := moderate)]
alias table_1_ge := measure_seqError_GE_le
/-- Table 1, `A =ᵈ B`, with the corrected `l`: any wrong conclusion has probability at most `α`. -/
@[paper_result "Table 1" (verdict := corrected) (severity := moderate)]
alias table_1_eq := measure_seqError_EQ_le
/-- Table 1, `A =ᵈ B`, with the printed `l`: on point-mass data the rule `l > 0` rejects a true null
at every `(n_a, n_b)` with probability more than `α` (in the proof, on every outcome). -/
@[paper_result "Table 1" (verdict := corrected) (severity := moderate)]
alias table_1_counterexample := normLowPrinted_const_rejects

/-- §3.3.3: if `2ε_n(α/2) ≤ r` for the radius of eq. (19) and `r < τ/2`, each test of Table 1 has
stopped once `n_a, n_b ≥ n`. The section prints no condition on `r`; at `r = τ/2` a test need not
have stopped. -/
@[paper_result "Section 3.3.3, maximum sample size" (verdict := asStated) (severity := remark)]
alias sec_3_3_3 := stops_of_sampleSize
/-- §3.3.3: such an `n` exists for every `τ > 0` and `α ∈ (0, 1]`. -/
@[paper_result "Section 3.3.3, maximum sample size" (verdict := asStated) (severity := remark)]
alias sec_3_3_3_exists := exists_sampleSize_stops
/-- §3.3.3: a band on `d` with `2(ε_a + ε_b) < τ` forces the test of `A =ᵈ B` to stop. -/
@[paper_result "Section 3.3.3, maximum sample size" (verdict := asStated) (severity := remark)]
alias sec_3_3_3_band := stops_of_band_lt

/-! ### Appendices -/

/-- Eq. (23): the band on `|d|`, `g(d^u, d^l) ≤ |d| ≤ max(|d^u|, |d^l|)`. -/
@[paper_result "Equation (23)" (verdict := asStated)]
alias eq_23 := measure_abs_band_fail_le
/-- Eq. (23) on the two-band event, for any interval `[l, u]` containing `d`. -/
@[paper_result "Equation (23)" (verdict := asStated)]
alias eq_23_event := absLow_le_abs_le

/-- Eq. (24) with `inf ∅ := 1` (`pValueOf`): the p-value is at most `1`. -/
@[paper_result "Equation (24)" (verdict := asStated) (severity := nit)]
alias eq_24 := pValueOf_le_one
/-- Eq. (24): the set of rejecting levels is empty with one observation per arm. -/
@[paper_result "Equation (24)" (verdict := asStated) (severity := nit)]
alias eq_24_empty := never_rejects_one
/-- Eq. (25) corrected: the p-value is `min(1, root)`, whether or not some level rejects. -/
@[paper_result "Equation (25)" (verdict := corrected) (severity := nit)]
alias eq_25 := pLE_eq_root
/-- Appendix B says the set of rejecting levels "is not empty" once some `d_{n_a,n_b}(x) > 0`. That
is false: with one observation per arm, `1` and `0`, no level in `(0, 1]` rejects. -/
@[paper_result "Equation (25)" (verdict := corrected) (severity := nit)]
alias eq_25_counterexample := appendixB_nonempty_false

/-- Eq. (26): given the time-uniform band, the intervals for `sup d` hold at every `(n_a, n_b)` at
once; with eq. (19) this covers `α < 2 · 0.2554`. -/
@[paper_result "Equation (26)" (verdict := conditional) (severity := minor)]
alias eq_26 := runningIntersection_cs
/-- Eq. (27): the running intersection for `inf d`, under the same hypothesis as eq. (26). -/
@[paper_result "Equation (27)" (verdict := conditional) (severity := minor)]
alias eq_27 := runningIntersection_cs
/-- Eq. (28) with the corrected `l`: the running intersection for `‖d‖∞`. -/
@[paper_result "Equation (28)" (verdict := corrected) (severity := moderate)]
alias eq_28 := runningIntersection_cs
/-- Eq. (28) with the printed `l` fails: with point-mass data `l > 0 = ‖d‖∞` at every `(n_a, n_b)`,
for any positive radius, with probability more than `α` (in the proof, on every outcome). -/
@[paper_result "Equation (28)" (verdict := corrected) (severity := moderate)]
alias eq_28_counterexample := normLowPrinted_const_rejects

/-! ### Non-vacuity -/

/-- Point-mass data satisfy the DKW inequality (4). -/
@[paper_witness "Theorem 3.4"]
alias witness_dkw := dkw_const
/-- Point-mass data satisfy every time-uniform band (16). -/
@[paper_witness "Equation (16)"]
alias witness_timeUniform := timeUniform_const
/-- With the corrected `l`, point-mass data are covered by Corollary 3.3's interval. -/
@[paper_witness "Corollary 3.3"]
alias witness_cor33 := normLow_const_covers
/-- With the corrected rule, point-mass data are never rejected. -/
@[paper_witness "Table 1"]
alias witness_table1 := const_not_rejected

/-! #### Satisfiability: each theorem applied to a concrete model (`WitnessApplied.lean`) -/

/-- The hypotheses of Equation (2) and Corollary 3.5 are satisfiable. -/
@[paper_witness "Equation (2)" "Corollary 3.5"]
alias witness_eq_2_cor_3_5_applied := WitnessApplied.measure_diffU_neg_le_model

/-- The hypotheses of Equation (3) and Section 3.2.6, test of A = B are satisfiable. -/
@[paper_witness "Equation (3)" "Section 3.2.6, test of A = B"]
alias witness_eq_3_sec_3_2_6_applied := WitnessApplied.twoSided_typeI_model

/-- The hypotheses of Equation (4) are satisfiable. -/
@[paper_witness "Equation (4)"]
alias witness_eq_4_applied := WitnessApplied.dkw_iid_model

/-- The hypotheses of Equation (5) (`eq_5`) are satisfiable. -/
@[paper_witness "Equation (5)"]
alias witness_eq_5_applied := WitnessApplied.band_fail_le_model

/-- The hypotheses of Equation (5) (`eq_5_iid`) are satisfiable. -/
@[paper_witness "Equation (5)"]
alias witness_eq_5_iid_applied := WitnessApplied.band_fail_le_iid_model

/-- The hypotheses of Equation (7) are satisfiable. -/
@[paper_witness "Equation (7)"]
alias witness_eq_7_prob_applied := WitnessApplied.measure_quantile_band_fail_le_model

/-- The hypotheses of Equation (8) are satisfiable. -/
@[paper_witness "Equation (8)"]
alias witness_eq_8_applied := WitnessApplied.two_band_fail_le_model

/-- The hypotheses of Proposition 3.1 and Equation (9) are satisfiable. -/
@[paper_witness "Proposition 3.1" "Equation (9)"]
alias witness_prop_3_1_eq_9_applied := WitnessApplied.measure_diff_band_fail_le_model

/-- The hypotheses of Corollary 3.2 are satisfiable. -/
@[paper_witness "Corollary 3.2"]
alias witness_cor_3_2_applied := WitnessApplied.measure_sup_inf_band_fail_le_model

/-- The hypotheses of Equation (7) (`eq_7_right_prob`) are satisfiable. -/
@[paper_witness "Equation (7)"]
alias witness_eq_7_right_prob_applied := WitnessApplied.measure_quantileR_band_fail_le_model

/-- The order-statistic identity at the sample `0, 1, 2`. -/
@[paper_witness "Section 3.2.2, order statistics"]
alias witness_sec_3_2_2_applied := WitnessApplied.qUpper_ecdf_model

/-- The quantile bands of two separated samples are disjoint. -/
@[paper_witness "Section 3.2.6, equivalent statements"]
alias witness_sec_3_2_6_bullet_5_applied := WitnessApplied.quantile_bands_disjoint_model

/-- The hypotheses of Section 3.2.7 are satisfiable. -/
@[paper_witness "Section 3.2.7, tolerance"]
alias witness_sec_3_2_7_applied := WitnessApplied.measure_tolerance_le_model

/-- The hypotheses of Equation (17) (`eq_17`) are satisfiable. -/
@[paper_witness "Equation (17)"]
alias witness_eq_17_applied := WitnessApplied.darlingRobbins_model

/-- The hypotheses of Equation (17) (`eq_17_iid`) are satisfiable. -/
@[paper_witness "Equation (17)"]
alias witness_eq_17_iid_applied := WitnessApplied.darlingRobbins_iid_model

/-- Howard & Ramdas's bound, the hypothesis of Equation (19), is satisfiable. -/
@[paper_witness "Equation (19)"]
alias witness_eq_19_applied := WitnessApplied.timeUniform_howard_model

/-- The hypotheses of Corollary 3.3 and Equation (10) are satisfiable. -/
@[paper_witness "Corollary 3.3" "Equation (10)"]
alias witness_cor_3_3_applied := WitnessApplied.measure_supNorm_band_fail_le_model

/-- The hypotheses of Theorem 3.4 (`thm_3_4`) are satisfiable. -/
@[paper_witness "Theorem 3.4"]
alias witness_thm_3_4_applied := WitnessApplied.measure_diffL_pos_le_model

/-- The hypotheses of Theorem 3.4 (`thm_3_4_iid`) are satisfiable. -/
@[paper_witness "Theorem 3.4"]
alias witness_thm_3_4_iid_applied := WitnessApplied.measure_diffL_pos_le_of_iid_model

/-- The hypotheses of Equation (16) (`eq_16`) are satisfiable. -/
@[paper_witness "Equation (16)"]
alias witness_eq_16_applied := WitnessApplied.timeUniform_model

/-- The hypotheses of Equation (16) (`eq_16_two`) are satisfiable. -/
@[paper_witness "Equation (16)"]
alias witness_eq_16_two_applied := WitnessApplied.allWithin_fail_le_model

/-- The hypotheses of Equation (18) (`eq_18_valid`) are satisfiable. -/
@[paper_witness "Equation (18)"]
alias witness_eq_18_valid_applied := WitnessApplied.szorenyi_timeUniform_model

/-- The hypotheses of Equation (18) (`eq_18_valid_iid`) are satisfiable. -/
@[paper_witness "Equation (18)"]
alias witness_eq_18_valid_iid_applied := WitnessApplied.szorenyi_timeUniform_iid_model

/-- The hypotheses of Equation (20) are satisfiable. -/
@[paper_witness "Equation (20)"]
alias witness_eq_20_applied := WitnessApplied.measure_pSeq_le_model

/-- The hypotheses of Equation (21) (`eq_21`) are satisfiable. -/
@[paper_witness "Equation (21)"]
alias witness_eq_21_applied := WitnessApplied.runMin_succ_model

/-- The hypotheses of Equation (21) (`eq_21_valid`) are satisfiable. -/
@[paper_witness "Equation (21)"]
alias witness_eq_21_valid_applied := WitnessApplied.measure_runMin_le_model

/-- The hypotheses of Equation (21) (`eq_21_anytime`) are satisfiable. -/
@[paper_witness "Equation (21)"]
alias witness_eq_21_anytime_applied := WitnessApplied.runMin_anytimeValid_model

/-- The hypotheses of Equation (21) (`eq_21_stopping`) are satisfiable. -/
@[paper_witness "Equation (21)"]
alias witness_eq_21_stopping_applied := WitnessApplied.runMin_at_randomTime_model

/-- The hypotheses of Table 1 (`table_1_le`) and Section 3.3.2 are satisfiable. -/
@[paper_witness "Table 1" "Section 3.3.2, approximate null"]
alias witness_table_1_le_applied := WitnessApplied.measure_seqError_LE_le_model

/-- The hypotheses of Table 1 (`table_1_ge`) and Section 3.3.2 are satisfiable. -/
@[paper_witness "Table 1" "Section 3.3.2, approximate null"]
alias witness_table_1_ge_applied := WitnessApplied.measure_seqError_GE_le_model

/-- The hypotheses of Table 1 (`table_1_eq`) and Section 3.3.2 are satisfiable. -/
@[paper_witness "Table 1" "Section 3.3.2, approximate null"]
alias witness_table_1_eq_applied := WitnessApplied.measure_seqError_EQ_le_model

/-- The hypotheses of Equation (23) are satisfiable. -/
@[paper_witness "Equation (23)"]
alias witness_eq_23_applied := WitnessApplied.measure_abs_band_fail_le_model

/-- The hypotheses of Equations (26), (27) and (28) are satisfiable. -/
@[paper_witness "Equation (26)" "Equation (27)" "Equation (28)"]
alias witness_eq_26_28_applied := WitnessApplied.runningIntersection_cs_model

/-! ### Not formalized -/

/-- The renewal likelihood of a censored sequence of waiting times. The product runs to `n − 1`
where `n_a − 1` is meant, and a parenthesis is missing. -/
paper_not_formalized "Equation (22)" (severity := nit) (scope := definition)

/-- Case studies on Netflix data. -/
paper_not_formalized "Section 4" (scope := noClaim)

/-- Simulation study. -/
paper_not_formalized "Appendix E" (scope := noClaim)

end Paper
end LindonSandenShirikian
end ExperimentLib
