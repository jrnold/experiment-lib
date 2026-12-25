/-
Index of Berger & Hsu, "Bioequivalence trials, intersection–union tests and equivalence confidence
sets" (Statistical Science 11(4), 283–319, 1996; no arXiv version), by the paper's numbering:
Theorems 1–5, equations (1)–(27) and Tables 1–2, with unnumbered claims labelled by section. The
discussion and rejoinder are not indexed. Theorems 1 and 2 restate Berger (1982), "Multiparameter
hypothesis testing and acceptance sampling" (Technometrics 24(4), 295–300), which is paywalled and
was not read; Theorem 2 is Berger & Hsu's generalization of Berger's Theorem 2.
`docs/notes/berger-hsu-proof-check.md` gives the verdicts.

Setting: a family of probability measures `P θ` on a sample space; a test is its rejection region
(`IUT.lean`). The TOST results use a pivotal location–scale model `D = δ + σZ`, `SE = σW` with any
pivot law (`TOST.lean`); the normal-theory `t` pivot of the paper is one instance.

Chow and Shao's test (22) and the region (24) are proved in the paper's normal model
(`NormalSample.lean`), and Section 6.2 in a model with an independent variance ratio
(`MeanVariance.lean`).

Not formalized:
* The new test of Section 4.2 and Appendix A.1 (a numerical construction), except equation (27). The
  TOST and new-test rows of Table 1 and the closed form of `F(b)` are checked in Python.
* The sizes of the `T₁/T₂` and `T₁*/T₂*` tests (Section 4.3) and Table 2 (`t` quantiles; Python).
* The printed values of `α′` for Chow and Shao's test (`F` and `t` quantiles; Python).
* Pratt's expected-length optimality of (16) and the region (20) (cited results).
-/
module

public import ExperimentLib.Papers.BergerHsu.TOST
public import ExperimentLib.Papers.BergerHsu.Intervals
public import ExperimentLib.Papers.BergerHsu.AlphaStar
public import ExperimentLib.Papers.BergerHsu.EqualAngle
public import ExperimentLib.Papers.BergerHsu.MeanVariance
public import ExperimentLib.Papers.BergerHsu.NormalSample
public import ExperimentLib.Papers.BergerHsu.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace BergerHsu
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Bioequivalence trials, intersection-union tests and equivalence confidence sets"
  authors := ["Roger L. Berger", "Jason C. Hsu"]
  arxiv := ""
  arxivVersion := 0
  venue := some "Statistical Science 11(4), 283–319 (1996)"
  doi := some "10.1214/ss/1032280304"
  license := "IMS copyright (free to read on Project Euclid; no open licence)"
  formalPapers := .ineligible
  linear := ["JRN-685"]
  note := "docs/notes/berger-hsu-proof-check.md"
  folders := ["ExperimentLib/Papers/BergerHsu"]
  source := .pdfText
  review := .rederivation

/-! ### §3: intersection–union tests -/

/-- Theorem 1 (Berger 1982, Theorem 1): an IUT of level-`α` tests is level `α`; holds for any
index set, any joint law and non-measurable regions. -/
@[paper_result "Theorem 1" (verdict := asStated) (scope := cited)]
alias theorem_1 := BergerHsu.isLevel_iut
/-- Theorem 1 with levels `αᵢ`: the IUT is level `maxᵢ αᵢ`, the form Section 3 uses after
Theorem 2. -/
@[paper_result "Theorem 1" (verdict := asStated) (scope := cited)]
alias theorem_1_max := Statistics.Testing.iut_isLevel_max

/-- Theorem 2: the IUT has size exactly `α` under the limit conditions. The hypothesis that `Rᵢ`
is size `α` is implied by the others. Stated for finitely many tests, as in the paper, with
measurable regions. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := remark)]
alias theorem_2 := BergerHsu.isSize_iut_of_tendsto
/-- Theorem 2 with levels `αⱼ`: size `maxⱼ αⱼ` when the limit condition holds at a maximizing
index, as stated after Theorem 2. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := remark)]
alias theorem_2_max := Statistics.Testing.iut_isSize_max
/-- Theorem 2: "`Rᵢ` is size `α`" follows from "`Rᵢ` is level `α`" and the limit along `Θᵢ`. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := remark)]
alias theorem_2_redundant := Statistics.Testing.IsLevel.isSize_of_tendsto
/-- Theorem 2 applied to the TOST with a two-point pivot: two tests, one with rejection probability
`1/2` along `σ = 1/(l + 1)` and the other with power tending to `1`. -/
@[paper_witness "Theorem 2"]
alias witness_theorem_2_two_tests := ExperimentLib.BergerHsu.WitnessApplied.theorem_2_two_tests
/-- Theorem 2 applied to a single test on a fair coin. -/
@[paper_witness "Theorem 2"]
alias witness_theorem_2_applied := ExperimentLib.BergerHsu.WitnessApplied.theorem_2_model

/-! ### §2 and §4.1: the TOST -/

/-- Eq. (7): the TOST rejection rule `TU < −t` and `TL > t`. Section 4.1 writes `≤` and `≥`
for the same tests. -/
@[paper_result "Equation (7)" (verdict := asStated) (severity := nit) (scope := definition)]
alias eq_7 := tostTests

/-- Section 2.1: for a standard normal `Z` independent of `W > 0`, the TOST has size exactly `α` and
rejects with probability strictly below `α` at every null point. -/
@[paper_result "Section 2.1, size of the TOST" (verdict := asStated)]
alias sec_2_1_tost_size := tost_size_and_real_lt_gaussian

/-- Section 4.1: the TOST is an IUT; level `α` by Theorem 1 and size `α` by Theorem 2, for any
pivot law with `W > 0`. -/
@[paper_result "Section 4.1" (verdict := asStated)]
alias sec_4_1 := tost_size
/-- Section 4.1 for several coordinates and unequal levels: size is the largest one-sided
level. -/
@[paper_result "Section 4.1" (verdict := asStated)]
alias sec_4_1_general := tost_isSize

/-! ### §2.3 and §5: confidence intervals -/

/-- Eq. (8): for `t ≥ 0`, the TOST rejects exactly when `[D − t SE, D + t SE] ⊂ (θL, θU)`. -/
@[paper_result "Equation (8)" (verdict := asStated)]
alias eq_8_interval := tost_iff_Icc_subset
/-- Eq. (8) by its endpoints, for any `t`: the TOST rejects exactly when `θL < D − t SE` and
`D + t SE < θU`. -/
@[paper_result "Equation (8)" (verdict := asStated)]
alias eq_8 := tost_iff_lt_lt

/-- Theorem 3 (Lehmann 1986): inverting level-`α` tests gives a `100(1 − α)%` confidence set. -/
@[paper_result "Theorem 3" (verdict := asStated) (scope := cited)]
alias theorem_3 := BergerHsu.coverage_ge_of_acceptance
/-- Theorem 3 for measurable tests stated as level-`α` tests, from TauCeti's duality of tests and
confidence sets. -/
@[paper_result "Theorem 3" (verdict := asStated) (scope := cited)]
alias theorem_3_duality := BergerHsu.hasConfidenceCoverage_of_isLevel

/-- Theorem 4: a `100(1 − α)%` confidence set gives a level-`α` test; the hypothesis
`Θ₀ ∩ Θ₁ = ∅` is not needed. -/
@[paper_result "Theorem 4" (verdict := asStated) (severity := remark)]
alias theorem_4 := BergerHsu.isLevel_of_coverage

/-- Eq. (16): the TOST rejects exactly when `[min(0, D − t SE), max(0, D + t SE)] ⊂ (θL, θU)`,
given `θL < 0 < θU` (left implicit in the paper). -/
@[paper_result "Equation (16)" (verdict := asStated) (severity := remark)]
alias eq_16 := tost_iff_ciWithZero_subset
/-- Eq. (16): exact coverage `1 − P(Z/W < −t)` at `δ > 0`. -/
@[paper_result "Equation (16)" (verdict := asStated) (severity := remark)]
alias eq_16_coverage_pos := coverage_ciWithZero_pos
/-- Eq. (16): exact coverage `1 − P(Z/W > t)` at `δ < 0`. -/
@[paper_result "Equation (16)" (verdict := asStated) (severity := remark)]
alias eq_16_coverage_neg := coverage_ciWithZero_neg
/-- Eq. (16): coverage `1` at `δ = 0`. -/
@[paper_result "Equation (16)" (verdict := asStated) (severity := remark)]
alias eq_16_coverage_zero := coverage_ciWithZero_zero
/-- Eq. (16) equals (8) when (8) contains `0`. -/
@[paper_result "Equation (16)" (verdict := asStated) (severity := remark)]
alias eq_16_eq_8 := ciWithZero_eq_Icc
/-- Eq. (16) runs from `0` to the upper endpoint of (8) when (8) lies right of `0`. -/
@[paper_result "Equation (16)" (verdict := asStated) (severity := remark)]
alias eq_16_pos := ciWithZero_eq_of_pos
/-- Eq. (16) runs from the lower endpoint of (8) to `0` when (8) lies left of `0`. -/
@[paper_result "Equation (16)" (verdict := asStated) (severity := remark)]
alias eq_16_neg := ciWithZero_eq_of_neg

/-- Eqs. (18)–(19): inverting the two one-sided families gives (16) away from `0`. -/
@[paper_result "Equations (18)–(19)" (verdict := asStated)]
alias eq_18_19 := mem_invSet_iff
/-- Eqs. (18)–(19): at `0` the inverted upper limit is open when `D + t SE < 0`. -/
@[paper_result "Equations (18)–(19)" (verdict := asStated)]
alias eq_18_19_zero := zero_mem_invSet_iff
/-- Eqs. (18)–(19): at `δ = 0` the inverted set has coverage `1 − P(Z/W < −t)`, which is `1 − α`. -/
@[paper_result "Equations (18)–(19)" (verdict := asStated)]
alias eq_18_19_coverage := invSet_coverage_zero
/-- Eqs. (18)–(19): at `δ ≠ 0` the inverted set has the coverage of (16). -/
@[paper_result "Equations (18)–(19)" (verdict := asStated)]
alias eq_18_19_coverage_ne := invSet_coverage_eq

/-- Theorem 5 (Casella & Berger 1990, Exercise 9.1): two one-sided bounds give a
`100(1 − α₁ − α₂)%` interval. -/
@[paper_result "Theorem 5" (verdict := asStated) (scope := cited)]
alias theorem_5 := BergerHsu.coverage_interval_ge

/-- Eq. (21): the IUT with an upper test of level `α₁` and a lower test of level `α₂` has size
`max(α₁, α₂)`. -/
@[paper_result "Equation (21)" (verdict := asStated)]
alias eq_21 := unequal_tails_size
/-- Eq. (21): that IUT rejects exactly when the interval (21) lies in `(θL, θU)`, for
`t₁ + t₂ ≥ 0`. -/
@[paper_result "Equation (21)" (verdict := asStated)]
alias eq_21_interval := two_critical_iff_Icc_subset
/-- Eq. (21): with `α₁ + α₂ = 2α` the size is `α` only for the equal-tailed interval. -/
@[paper_result "Equation (21)" (verdict := asStated)]
alias eq_21_unique := unequal_tails_isSize_iff
/-- Eq. (21): with `α₁ + α₂ = 2α` and `α₁ ≤ α` the size is `2α − α₁`, so it is as close to `2α` as
`α₁` is to `0`. -/
@[paper_result "Equation (21)" (verdict := asStated)]
alias eq_21_near_2alpha := unequal_tails_size_two_mul_sub

/-- Eq. (24): for normal data with a positive definite covariance matrix, the region covers `θ ≠ 0`
with probability exactly `1 − α`; for `t > 0` it covers every `θ`, `θ = 0` included, with
probability at least `1 − α` (`0` always belongs when `0/0` is read as `0`). -/
@[paper_result "Equation (24)" (verdict := asStated) (severity := remark)]
alias eq_24 := coverage_region24
/-- Eq. (24): the region is the inversion of the printed acceptance regions. -/
@[paper_result "Equation (24)" (verdict := asStated) (severity := remark)]
alias eq_24_inversion := mem_accept24_iff

/-! ### §4.2: the new test -/

/-- Section 4.2: the claim (from Brown, Hwang & Munk 1995, Table 1) that `α = 0.05 > α*` when
`r ≥ 4` fails at `r = 4`: `α*(4) = 1/2 − 5√2/16 ≈ 0.058`. -/
@[paper_result "Section 4.2, α* threshold" (verdict := falseCounterexample) (severity := minor)
  (scope := cited)]
alias sec_4_2_alpha_star := alphaStar_four_gt
/-- Section 4.2: `α*(4) = 1/2 − 5√2/16`. -/
@[paper_result "Section 4.2, α* threshold" (verdict := falseCounterexample) (severity := minor)
  (scope := cited)]
alias sec_4_2_alpha_star_value := alphaStar_four
/-- Section 4.2: at `r = 5` the claim holds, `α*(5) < 0.05`. -/
@[paper_result "Section 4.2, α* threshold" (verdict := falseCounterexample) (severity := minor)
  (scope := cited)]
alias sec_4_2_alpha_star_five := alphaStar_five_lt

/-- The closed forms of `F(b)` for odd and even `r`, and the density of `B`: checked numerically
in `tests/test_exact_berger_hsu.py` and by hand (polar coordinates of `(Z, χ_r)`). -/
paper_not_formalized "Section 4.2, F(b)"

/-- Section 4.2: `R₂` is called a size-`α`, unbiased rejection region for (6). It is not unbiased:
at `θ = −3Δ`, inside the alternative of (6), its power tends to `0` as `σ_D → 0`. Hand derivation,
and numerically at `r = 30`; the intersection `R₁ ∩ R₂` is not affected. -/
paper_not_formalized "Section 4.2, R₂" (severity := minor)

/-- Table 1: power of the TOST, the Brown–Hwang–Munk test and the new test. The TOST and new-test
entries for `σ_D` from `0.04` and `0.08` to `0.30` are reproduced to three decimals in Python; the
Brown–Hwang–Munk rows were not checked. -/
paper_not_formalized "Table 1" (scope := numerical)

/-- Appendix A.1: equation (27) lacks a minus sign. For `d_u < 0` the printed `d_l` is negative, but
the text asks for `d_l ≥ 0`, and it fails the equal-angle condition it is said to solve. -/
@[paper_result "Equation (27)" (verdict := corrected) (severity := minor)]
alias eq_27_counterexample := printedDl_neg_and_not_equalAngle
/-- Equation (27) with the sign restored: `d_l = −d_u (v² − Δ²)/(v² + 2 d_u Δ − Δ²)` is the unique
solution of the equal-angle condition. -/
@[paper_result "Equation (27)" (verdict := corrected) (severity := minor)]
alias eq_27_corrected := equalAngle_neg_printedDl

/-! ### §4.3: ratio hypotheses -/

/-- Section 4.3: `T₁* = T₁ √((n + mδL²)/(n + m))`, so the `T₁*/T₂*` test compares `T₁`, `T₂` with
rescaled critical values. The sizes `α₁ < α < α₂` are not proved. -/
@[paper_result "Section 4.3, T₁*/T₂* test" (verdict := partialProof)]
alias sec_4_3_t1star := t1star_eq
/-- Section 4.3: `T₁* > t` exactly when `T₁ > t √((n + m)/(n + mδL²))`. -/
@[paper_result "Section 4.3, T₁*/T₂* test" (verdict := partialProof)]
alias sec_4_3_t1star_gt := t1star_gt_iff
/-- Section 4.3: the scale of the critical value exceeds `1` for `0 ≤ δL < 1`. -/
@[paper_result "Section 4.3, T₁*/T₂* test" (verdict := partialProof)]
alias sec_4_3_scale_gt := t1star_scale_gt_one
/-- Section 4.3: the scale of the critical value is below `1` for `δU > 1`. -/
@[paper_result "Section 4.3, T₁*/T₂* test" (verdict := partialProof)]
alias sec_4_3_scale_lt := t1star_scale_lt_one

/-- Section 4.3 prints "δL = 0.80 and δL = 1.25"; the second is `δU`. -/
paper_not_formalized "Section 4.3, FDA limits" (severity := nit) (scope := noClaim)

/-- Table 2: the size of the `T₁*/T₂*` test, `P(T < −√(2/(1 + δU²)) t_{α,r})` with `δU = 1.25`;
all six entries reproduced in Python. -/
paper_not_formalized "Table 2" (scope := numerical)

/-- Chow and Shao's test (22): with `S` about the sample mean, `T_L √((n* − 1)/(n* − 2))`, not
`T_L`, has the `t_{n*−1}` law when `l_L′μ = 0`. -/
@[paper_result "Equation (22)" (verdict := corrected) (severity := moderate)]
alias eq_22_law := chowShaoT_hasLaw
/-- Equation (22): with critical value `c` the test has size
`P(t_{n*−1} > c √((n* − 1)/(n* − 2)))`; the paper's `α′` omits the factor. -/
@[paper_result "Equation (22)" (verdict := corrected) (severity := moderate)]
alias eq_22_size := chowShao_isSize
/-- Equation (22): the size is strictly below `P(t_{n*−1} > c)` for `c > 0`. So `α′` is overstated,
and the test recommended on p. 298, with `c = t_{α,n*−1}`, does not have size `α` (`0.042` at
`n* = 10`, `α = 0.05`, in Python). -/
@[paper_result "Equation (22)" (verdict := corrected) (severity := moderate)]
alias eq_22_counterexample := chowShao_not_isSize
/-- Equation (22), the repair: the critical value `t_{α,n*−1} √((n* − 2)/(n* − 1))` gives a test of
size exactly `α`. -/
@[paper_result "Equation (22)" (verdict := corrected) (severity := moderate)]
alias eq_22_corrected := chowShao_corrected_isSize

/-! ### §6: multiparameter problems -/

/-- Section 6.1: TOSTs for AUC and `Cmax` at level `α` each give a size-`α` joint test; at `α/2`
each (Westlake) the size is `α/2`. -/
@[paper_result "Section 6.1" (verdict := asStated)]
alias sec_6_1 := simultaneous_tost_size

/-- Section 6.2: the IUT of the size-`α` TOST and two size-`α` one-sided `F` tests of `σT²/σR²`,
independent of the TOST, does not have size `α`. This assumes that Liu and Chow's one-sided tests,
which the paper cites and we did not read, are `F` tests on independent variance estimates. -/
@[paper_result "Section 6.2" (verdict := corrected) (severity := moderate)]
alias sec_6_2_not_size := meanVariance_not_isSize_fisher
/-- Section 6.2: for any variance-ratio pivot that charges every interval of `(0, ∞)`, the combined
test is level `β` for some `β < α`. -/
@[paper_result "Section 6.2" (verdict := corrected) (severity := moderate)]
alias sec_6_2_level_lt := meanVariance_isLevel_lt
/-- Section 6.2: the IUT of the two one-sided variance tests alone rejects with probability at most
some `β < α` on its null. -/
@[paper_result "Section 6.2" (verdict := corrected) (severity := moderate)]
alias sec_6_2_variance := varianceIut_le
/-- Section 6.2, the mechanism on a fair coin: two size-`1/2` tests whose IUT has size `0`. -/
@[paper_result "Section 6.2" (verdict := corrected) (severity := moderate)]
alias sec_6_2_counterexample := iut_size_counterexample
/-- Section 6.2, the repair: the combined test is level `α`. -/
@[paper_result "Section 6.2" (verdict := corrected) (severity := moderate)]
alias sec_6_2_level := BergerHsu.isLevel_iut

/-- Eq. (26): `1 − (1 − α₁)(1 − α₂)` is at least `max(α₁, α₂)`, the level Theorem 1 gives the IUT,
so the rule is conservative. -/
@[paper_result "Equation (26)" (verdict := asStated)]
alias eq_26 := liuChow_alpha_ge_max
/-- Eq. (26): for independent tests with rejection probabilities at most `α₁` and `α₂`,
`1 − (1 − α₁)(1 − α₂)` bounds the probability that at least one rejects. -/
@[paper_result "Equation (26)" (verdict := asStated)]
alias eq_26_union := liuChow_union_le

end Paper
end BergerHsu
end ExperimentLib
