/-
Index of Berger & Hsu, "Bioequivalence trials, intersection–union tests and equivalence confidence
sets" (Statistical Science 11(4), 283–319, 1996; no arXiv version), by the paper's numbering:
Theorems 1–5, equations (1)–(26) and Tables 1–2, with unnumbered claims labelled by section. The
discussion and rejoinder are not indexed. Theorems 1 and 2 restate Berger (1982), "Multiparameter
hypothesis testing and acceptance sampling" (Technometrics 24(4), 295–300), which is paywalled and
was not read; Theorem 2 is Berger & Hsu's generalization of Berger's Theorem 2.
`docs/notes/berger-hsu-proof-check.md` gives the verdicts.

Setting: a family of probability measures `P θ` on a sample space; a test is its rejection region
(`IUT.lean`). The TOST results use a pivotal location–scale model `D = δ + σZ`, `SE = σW` with any
pivot law (`TOST.lean`); the normal-theory `t` pivot of the paper is one instance.

Not formalized:
* The new test of Section 4.2 and Appendix A (a numerical construction); its power (Table 1) and
  the closed form of `F(b)` are checked in Python.
* The `T₁/T₂` likelihood ratio test's size (Section 4.3) and Table 2 (`t` quantiles; Python).
* Chow and Shao's test (22) and its size `α₀` (Section 5.2; Python).
* Pratt's expected-length optimality of (16) and the Brown–Casella–Hwang regions (20), (24) beyond
  test inversion (cited results).
-/
module

public import ExperimentLib.Papers.BergerHsu.TOST
public import ExperimentLib.Papers.BergerHsu.Intervals
public import ExperimentLib.Papers.BergerHsu.AlphaStar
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

/-! ### §3: intersection–union tests -/

/-- Theorem 1 (Berger 1982, Theorem 1): an IUT of level-`α` tests is level `α`; holds for any
index set, any joint law and non-measurable regions. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias theorem_1 := BergerHsu.isLevel_iut
/-- Theorem 1 with levels `αᵢ`: the IUT is level `maxᵢ αᵢ`, the form Section 3 uses after
Theorem 2. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias theorem_1_max := Statistics.Testing.iut_isLevel_max

/-- Theorem 2: the IUT has size exactly `α` under the limit conditions. The hypothesis that `Rᵢ`
is size `α` is implied by the others; finitely many tests are needed. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := remark)]
alias theorem_2 := BergerHsu.isSize_iut_of_tendsto
/-- Theorem 2 with levels `αⱼ`: size `maxⱼ αⱼ` when the limit condition holds at a maximizing
index, as stated after Theorem 2. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := remark)]
alias theorem_2_max := Statistics.Testing.iut_isSize_max
/-- Theorem 2: "`Rᵢ` is size `α`" follows from "`Rᵢ` is level `α`" and the limit along `Θᵢ`. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := remark)]
alias theorem_2_redundant := Statistics.Testing.IsLevel.isSize_of_tendsto
/-- The hypotheses of `isSize_iut_of_tendsto` are satisfiable. -/
@[paper_witness "Theorem 2"]
alias witness_theorem_2_applied := ExperimentLib.BergerHsu.WitnessApplied.theorem_2_model

/-! ### §2 and §4.1: the TOST -/

/-- Eq. (7): the TOST rejection rule `TU < −t` and `TL > t`. Section 4.1 writes `≤` and `≥`
for the same tests; the difference has probability zero for the `t` pivot. -/
@[paper_result "Equation (7)" (verdict := asStated) (severity := nit)]
alias eq_7 := tostTests

/-- Section 2.1: the TOST has size exactly `α`, approached as `σ_D → 0` on the boundary. The
claim that every null point has rejection probability strictly below `α` is not formalized (it
needs the `t` law). -/
@[paper_result "Section 2.1, size of the TOST" (verdict := partialProof)]
alias sec_2_1_tost_size := tost_size

/-- Section 4.1: the TOST is an IUT; level `α` by Theorem 1 and size `α` by Theorem 2, for any
pivot law with `W > 0`. -/
@[paper_result "Section 4.1" (verdict := asStated)]
alias sec_4_1 := tost_size
/-- Section 4.1 for several coordinates and unequal levels: size is the largest one-sided
level. -/
@[paper_result "Section 4.1" (verdict := asStated)]
alias sec_4_1_general := tost_isSize

/-! ### §2.3 and §5: confidence intervals -/

/-- Eq. (8): the TOST rejects exactly when the `100(1 − 2α)%` interval lies in `(θL, θU)`. -/
@[paper_result "Equation (8)" (verdict := asStated)]
alias eq_8 := tost_iff_lt_lt

/-- Theorem 3 (Lehmann 1986): inverting level-`α` tests gives a `100(1 − α)%` confidence set. -/
@[paper_result "Theorem 3" (verdict := asStated)]
alias theorem_3 := BergerHsu.coverage_ge_of_acceptance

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

/-- Eqs. (18)–(19): inverting the two one-sided families gives (16) away from `0`. -/
@[paper_result "Equations (18)–(19)" (verdict := asStated)]
alias eq_18_19 := mem_invSet_iff
/-- Eqs. (18)–(19): at `0` the inverted upper limit is open when `D + t SE < 0`. -/
@[paper_result "Equations (18)–(19)" (verdict := asStated)]
alias eq_18_19_zero := zero_mem_invSet_iff
/-- Eqs. (18)–(19): the inverted set has coverage `1 − α` at `δ = 0` as well. -/
@[paper_result "Equations (18)–(19)" (verdict := asStated)]
alias eq_18_19_coverage := invSet_coverage_zero

/-- Theorem 5 (Casella & Berger 1990, Exercise 9.1): two one-sided bounds give a
`100(1 − α₁ − α₂)%` interval. -/
@[paper_result "Theorem 5" (verdict := asStated)]
alias theorem_5 := BergerHsu.coverage_interval_ge

/-- Eq. (21): the unequal-tailed interval defines a test of size `max(α₁, α₂)`. -/
@[paper_result "Equation (21)" (verdict := asStated)]
alias eq_21 := unequal_tails_size
/-- Eq. (21): size `α` only for the equal-tailed interval. -/
@[paper_result "Equation (21)" (verdict := asStated)]
alias eq_21_unique := equal_tailed_unique
/-- Eq. (21): the size `2α − α₁` approaches `2α` as `α₁ → 0`. -/
@[paper_result "Equation (21)" (verdict := asStated)]
alias eq_21_near_2alpha := unequal_tails_size_eq

/-- Eqs. (20) and (24): confidence regions from inverting one-sided tests, an instance of
Theorem 3. -/
@[paper_result "Equation (24)" (verdict := specialization)]
alias eq_24 := BergerHsu.coverage_ge_of_acceptance

/-! ### §4.2: the new test -/

/-- Section 4.2: the claim (from Brown, Hwang & Munk 1995, Table 1) that `α = 0.05 > α*` when
`r ≥ 4` fails at `r = 4`: `α*(4) = 1/2 − 5√2/16 ≈ 0.058`. -/
@[paper_result "Section 4.2, α* threshold" (verdict := falseCounterexample) (severity := minor)]
alias sec_4_2_alpha_star := alphaStar_four_gt
/-- Section 4.2: `α*(4) = 1/2 − 5√2/16`. -/
@[paper_result "Section 4.2, α* threshold" (verdict := falseCounterexample) (severity := minor)]
alias sec_4_2_alpha_star_value := alphaStar_four
/-- Section 4.2: at `r = 5`, `α*(5) = 1/4 − 2/(3π) ≈ 0.038 < 0.05`. -/
@[paper_result "Section 4.2, α* threshold" (verdict := falseCounterexample) (severity := minor)]
alias sec_4_2_alpha_star_five := alphaStar_five_lt

/-- The closed forms of `F(b)` for odd and even `r`, and the density of `B`: checked numerically
in `tests/test_exact_berger_hsu.py` and by hand (polar coordinates of `(Z, χ_r)`). -/
paper_not_formalized "Section 4.2, F(b)"

/-- Table 1: power of the TOST, the Brown–Hwang–Munk test and the new test. The TOST rows are
reproduced to three decimals in Python; the other rows need the numerical construction. -/
paper_not_formalized "Table 1"

/-! ### §4.3: ratio hypotheses -/

/-- Section 4.3: `T₁* = T₁ √((n + mδL²)/(n + m))`, so the `T₁*/T₂*` test compares `T₁`, `T₂` with
rescaled critical values. The sizes `α₁ < α < α₂` need the `t` law. -/
@[paper_result "Section 4.3, T₁*/T₂* test" (verdict := partialProof)]
alias sec_4_3_t1star := t1star_eq
/-- Section 4.3: `T₁* > t` exactly when `T₁ > t √((n + m)/(n + mδL²))`. -/
@[paper_result "Section 4.3, T₁*/T₂* test" (verdict := partialProof)]
alias sec_4_3_t1star_gt := t1star_gt_iff
/-- Section 4.3: the scale exceeds `1` for `δL < 1`, so `α₁ < α`. -/
@[paper_result "Section 4.3, T₁*/T₂* test" (verdict := partialProof)]
alias sec_4_3_scale_gt := t1star_scale_gt_one
/-- Section 4.3: the scale is below `1` for `δU > 1`, so `α₂ > α`. -/
@[paper_result "Section 4.3, T₁*/T₂* test" (verdict := partialProof)]
alias sec_4_3_scale_lt := t1star_scale_lt_one

/-- Section 4.3 prints "δL = 0.80 and δL = 1.25"; the second is `δU`. -/
paper_not_formalized "Section 4.3, FDA limits" (severity := nit)

/-- Table 2: the size of the `T₁*/T₂*` test, `P(T < −√(2/(1 + δU²)) t_{α,r})` with `δU = 1.25`;
all six entries reproduced in Python. -/
paper_not_formalized "Table 2"

/-- Chow and Shao's test (22) and its size `α₀`: the printed values follow from the printed
formula, but whether `TL` is exactly `t_{n*−1}` depends on Chow and Shao's `S` (not read). If `S`
has `n* − 1` degrees of freedom, as the `F(2, n* − 2)` ellipse implies, `α₀` is about `0.013` to
`0.016`, not `0.017`; the conclusion (very conservative) stands. Suspected, not verified. -/
paper_not_formalized "Equation (22)" (severity := remark)

/-! ### §6: multiparameter problems -/

/-- Section 6.1: TOSTs for AUC and `Cmax` at level `α` each give a size-`α` joint test; at `α/2`
each (Westlake) the size is `α/2`. -/
@[paper_result "Section 6.1" (verdict := asStated)]
alias sec_6_1 := simultaneous_tost_size

/-- Section 6.2: the IUT of the size-`α` TOST and Liu and Chow's variance-ratio test is level `α`
(Theorem 1) but not size `α` at a fixed sample size: the variance-ratio tests are scale invariant,
so Theorem 2's limit condition fails. The Lean counterexample (two size-`1/2` tests with an IUT of
size `0`) only illustrates the mechanism; the size `0.0232` for the F tests is checked in Python. -/
@[paper_result "Section 6.2" (verdict := corrected) (severity := moderate)]
alias sec_6_2_counterexample := iut_size_counterexample
/-- Section 6.2, the repair: the combined test is level `α`. -/
@[paper_result "Section 6.2" (verdict := corrected) (severity := moderate)]
alias sec_6_2_level := BergerHsu.isLevel_iut

/-- Eq. (26): Liu and Chow's `α = 1 − (1 − α₁)(1 − α₂)` is at least `max(α₁, α₂)`, the IUT's level;
choosing `α₁, α₂` by (26) is conservative. -/
@[paper_result "Equation (26)" (verdict := asStated)]
alias eq_26 := liuChow_alpha_ge_max

end Paper
end BergerHsu
end ExperimentLib
