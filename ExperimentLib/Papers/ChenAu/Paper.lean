/-
Index of Chen and Au, "Robust causal inference for incremental return on ad spend with randomized
paired geo experiments" (Ann. Appl. Stat. 16(1), 2022; arXiv:1908.02922v3), by result.
`docs/notes/chen-au-2022-proof-check.md` gives the verdicts.

Settings: the potential-outcome framework, Proposition 1, the paired design, Proposition 2,
Equation (3.3), and Section 7 (`Basic.lean`); Proposition 3 (`RankTests.lean`); the trimmed mean
(`TrimmedMean.lean`); Section 5 and the Appendix (`TrimmedMatch.lean`, `Algorithm1.lean`).

Not formalized: the t approximation of Section 5.2, and the numerical results of Sections 7
and 8.
-/
module

public import ExperimentLib.Papers.ChenAu.Algorithm1
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace ChenAu
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Robust causal inference for incremental return on ad spend with randomized paired \
    geo experiments"
  authors := ["Aiyou Chen", "Timothy C. Au"]
  arxiv := "1908.02922"
  arxivVersion := 3
  venue := some "The Annals of Applied Statistics 16(1), 2022"
  license := "CC BY-NC-SA 4.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/chen-au-2022-proof-check.md"
  folders := ["ExperimentLib/Papers/ChenAu"]
  source := .pdfText
  review := .rederivation

/-! ### Sections 1 and 3: the framework -/

/-- Lemma 1: `R^T - θ_g S^T = R^C - θ_g S^C`, given `S^T ≠ S^C` so that (1.1) is defined. -/
@[paper_result "Lemma 1" (verdict := asStated)]
alias lemma_1_alias := lemma_1

/-- Proposition 1: under complete randomization the treated geos carry the population's expected
empirical law of `Z_g`. -/
@[paper_result "Proposition 1" (verdict := asStated)]
alias prop_1_treated := prop1_treated
/-- Proposition 1: the control geos carry it too. -/
@[paper_result "Proposition 1" (verdict := asStated)]
alias prop_1_control := prop1_control

/-- Proposition 2: `ε_i(θ*) = (Z_{i1} - Z_{i2}) A_i`, even under budget interference. -/
@[paper_result "Proposition 2" (verdict := asStated)]
alias prop_2_eps_eq := prop2_eps_eq
/-- Proposition 2: the `ε_i(θ*)` are mutually independent. -/
@[paper_result "Proposition 2" (verdict := asStated)]
alias prop_2_iIndepFun := prop2_iIndepFun
/-- Proposition 2: each `ε_i(θ*)` is symmetric about 0. -/
@[paper_result "Proposition 2" (verdict := asStated)]
alias prop_2_symm := prop2_symm

/-- Equation (3.3): `Σ Y / Σ X` is the only root of the mean equation when `Σ X ≠ 0`. -/
@[paper_result "Equation (3.3)" (verdict := asStated)]
alias eq_3_3_root := eq_3_3_root_iff
/-- Equation (3.3): it equals the difference-in-means ratio (1.3) in the paired design. -/
@[paper_result "Equation (3.3)" (verdict := asStated)]
alias eq_3_3_coincides := eq_3_3_eq_eq_1_3

/-! ### Section 4: Proposition 3 -/

/-- Proposition 3: a perfectly matched pair (`ε_i(θ*) = 0`) makes the sign statistic symmetric
about `-1/2`, not 0. -/
@[paper_result "Proposition 3" (verdict := corrected) (severity := minor)]
alias prop_3_sign_counterexample := prop3_sign_counterexample
/-- Proposition 3, repaired: with every `ε_i(θ*) ≠ 0`, the sign statistic has the centred
Binomial(n, 1/2) law. -/
@[paper_result "Proposition 3" (verdict := corrected) (severity := minor)]
alias prop_3_sign_law := prop3_sign_law_eq
/-- Proposition 3, repaired: with every `ε_i(θ*) ≠ 0`, the sign statistic is symmetric about 0. -/
@[paper_result "Proposition 3" (verdict := corrected) (severity := minor)]
alias prop_3_sign_symm := prop3_sign_symm
/-- Proposition 3: the Wilcoxon statistic is symmetric about 0 for every `d` and rank rule. -/
@[paper_result "Proposition 3" (verdict := corrected) (severity := minor)]
alias prop_3_wilcoxon_symm := prop3_wilcoxon_symm
/-- Proposition 3: the Wilcoxon law depends on the data only through `|ε_i(θ*)|`. -/
@[paper_result "Proposition 3" (verdict := corrected) (severity := minor)]
alias prop_3_wilcoxon_law := prop3_wilcoxon_law_eq

/-! ### Section 5: Trimmed Match -/

/-- Equation (5.2): `ε̄_{nλ}(θ*)` has mean 0. -/
@[paper_result "Equation (5.2)" (verdict := asStated)]
alias eq_5_2_mean_zero := eq_5_2_integral
/-- Equation (5.2): its law is symmetric about 0. -/
@[paper_result "Equation (5.2)" (verdict := asStated)]
alias eq_5_2_symmetric := eq_5_2_symm

/-- Section 5.1: with no trimming, (5.2) has the single root `Σ Y / Σ X`. -/
@[paper_result "Section 5.1, zero trim rate" (verdict := asStated)]
alias sec_5_1_zero_trim := zero_trim_root_iff

/-- Equation (5.5): holds when `Σ_I X ≠ 0`, which the paper omits. -/
@[paper_result "Equation (5.5)" (verdict := corrected) (severity := minor)]
alias eq_5_5_of_ne := eq_5_5
/-- Equation (5.4): with one or two untrimmed values, `D` is 0 at every root, so the rule cannot
choose among them. -/
@[paper_result "Equation (5.5)" (verdict := corrected) (severity := minor)]
alias eq_5_4_no_choice := symDev_eq_zero_of_root
/-- Equation (5.4): for these three pairs, (5.2) has exactly three roots, and all have `D = 0`. -/
@[paper_result "Equation (5.5)" (verdict := corrected) (severity := minor)]
alias eq_5_4_three_roots_counterexample := eq_5_4_three_roots
/-- Equation (5.5): a continuum of roots can attain the minimum in (5.4), with `Σ_I X = 0`. -/
@[paper_result "Equation (5.5)" (verdict := corrected) (severity := minor)]
alias eq_5_5_counterexample := eq_5_4_not_unique

/-- Section 5.2: the t approximation of `T_{nλ}(θ*)` "under mild conditions" is asymptotic and
cited to Tukey and McLaughlin (1963), with no conditions given; the randomization alternative rests
on Equation (5.2)'s symmetry, which is proved. -/
paper_not_formalized "Equations (5.6) and (5.7)" (scope := imprecise)

/-! ### Appendix -/

/-- Lemma 2: `ε_i(θ) < ε_j(θ) ↔ θ < θ_ij` when `x_i < x_j`. -/
@[paper_result "Lemma 2" (verdict := asStated)]
alias lemma_2_alias := lemma_2

/-- Algorithm 1 never examines values below the first crossing point that changes the untrimmed
set; here the only root lies below every crossing point, and the algorithm does not output it. -/
@[paper_result "Algorithm 1" (verdict := falseCounterexample) (severity := minor)]
alias algorithm_1_counterexample := algorithm1_misses_root
/-- Algorithm 1: for any data, each output is at least some crossing point. -/
@[paper_result "Algorithm 1" (verdict := falseCounterexample) (severity := minor)]
alias algorithm_1_output_ge := exists_crossing_le_of_mem_algorithm1

/-- Theorem 1 (1): `ε̄_{nλ}` is continuous in `θ` (the paper omits the proof). -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_part_1 := thm_1_continuous
/-- Theorem 1 (2): a nonzero trimmed sum of the `x_i` gives a root (the paper omits the proof). -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_part_2 := thm_1_exists_root

/-- Appendix A.3: under Theorem 1's hypothesis the Trimmed Match estimate (5.4) exists. -/
@[paper_result "Appendix A.3, existence" (verdict := asStated)]
alias appendix_a_3_existence := existence_trim_estimate

/-! ### Sections 7 and 8 -/

/-- Section 7: the virtual experiment gives `ΔS_g = 0.5 r S_g^{(C)}`. -/
@[paper_result "Section 7, virtual-experiment iROAS" (verdict := asStated)]
alias sec_7_increment := sec7_virtual_increment
/-- Section 7: the displayed formula for the virtual-experiment `θ*`. -/
@[paper_result "Section 7, virtual-experiment iROAS" (verdict := asStated)]
alias sec_7_iroas := sec7_virtual_iroas

/-- Simulation tables and case studies; no mathematical claim to formalize. -/
paper_not_formalized "Sections 7 and 8, numerical results" (scope := noClaim)

end Paper
end ChenAu
end ExperimentLib
