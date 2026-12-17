/-
Index of Lee, Sun, Sun & Taylor, "Exact post-selection inference, with application to the lasso"
(arXiv:1311.6238v8; Annals of Statistics 44(3), 2016), by the paper's numbering. Each numbered
result has an alias pointing to the Lean result that formalizes it; where the printed statement is
wrong, the alias names the counterexample and the repair.
`docs/notes/lee-sun-sun-taylor-proof-check.md` gives the verdicts.

The general pieces live in subject folders and are not lasso-specific:
* `ExperimentLib.Probability.ConditionalPIT`: the truncated CDF `F^T` and a conditional
  probability integral transform for any atomless `Y` independent of `Z` and any measurable region.
* `ExperimentLib.Statistics.Selective.Polyhedral`: the polyhedral lemma, the truncated-Gaussian
  pivot (Theorem 5.2) and its union version (Theorem 5.3, corrected).
* `ExperimentLib.Statistics.Selective.Coverage`: monotonicity in the mean (Lemma A.1) and exact
  conditional coverage of the inverted interval (Theorem 6.1).
* `ExperimentLib.Statistics.Selective.FCR`: the false coverage rate (Lemma 2.1).
* `ExperimentLib.Statistics.Regression.LassoSelection`: lasso KKT conditions and the selection
  event as a polyhedron (Lemma 4.1, Proposition 4.2, Theorem 4.3, Corollary 4.4).
* `ExperimentLib.Statistics.Selective.Lasso`: the lasso specializations.

Not formalized: the existence and uniqueness of the endpoints `L`, `U` in Theorem 6.1 (continuity
and limits of the truncated CDF in the mean); Lean proves exact coverage of the inverted set and
that it is an interval. Sections 7 to 9 (the marginal screening, orthogonal matching pursuit and
non-Gaussian extensions in the discussion) and the simulations are out of scope.
-/
module

public import ExperimentLib.Papers.LeeSunSunTaylor.Witness
public import ExperimentLib.Papers.LeeSunSunTaylor.WitnessApplied
public import ExperimentLib.Statistics.Selective.FCR
public import ExperimentLib.Meta.ResultsIndex
public import PaperLib.Statistics.LinearModel.PolyhedralSelection
public import PaperLib.Optimization.Sparse.LassoScreening

@[expose] public section

namespace ExperimentLib
namespace LeeSunSunTaylor
namespace Paper

open ExperimentLib.ResultsIndex ExperimentLib.Statistics.Selective
  ExperimentLib.Statistics.Regression

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Exact post-selection inference, with application to the lasso"
  authors := ["Jason D. Lee", "Dennis L. Sun", "Yuekai Sun", "Jonathan E. Taylor"]
  arxiv := "1311.6238"
  arxivVersion := 8
  venue := some "Annals of Statistics 44(3), 907–927 (2016)"
  doi := some "10.1214/15-AOS1371"
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := ["JRN-702"]
  note := "docs/notes/lee-sun-sun-taylor-proof-check.md"
  folders := ["ExperimentLib/Papers/LeeSunSunTaylor"]
  source := .latex
  review := .rederivation

/-! ### Section 2: the false coverage rate -/

/-- Lemma 2.1: conditional `(1 - α)` coverage gives `FCR ≤ α P(M̂ ≠ ∅) ≤ α`. -/
@[paper_result "Lemma 2.1" (verdict := asStated)]
alias lemma_2_1 := falseCoverageRate_le_alpha
/-- Lemma 2.1, sharper form: `FCR ≤ α P(M̂ ≠ ∅)` (the paper's `pFCR ≤ α` step). -/
@[paper_result "Lemma 2.1" (verdict := asStated)]
alias lemma_2_1_sharp := falseCoverageRate_le

/-! ### Section 4: the lasso selection event -/

/-- Lemma 4.1, counterexample: at `X = I₂`, `λ = 1`, `y = (1, 0)` the lasso selects `E = {0}`,
`s = +1`, but `w = 0`, so `sign(w) = s` fails. -/
@[paper_result "Lemma 4.1" (verdict := corrected) (severity := minor)]
alias lemma_4_1_counterexample := lemma_4_1_false
/-- Lemma 4.1, repair: `{(Ê, ŝ) = (E, s)} = {sᵢwᵢ ≥ 0, ‖u‖_∞ < 1}` when `X_EᵀX_E` is
invertible. -/
@[paper_result "Lemma 4.1" (verdict := corrected) (severity := minor)]
alias lemma_4_1 := lassoSelects_iff
/-- Lemma 4.1, Eq. (4.6): the closed form of `u` through `(X_Eᵀ)^†` and `P_E`. -/
@[paper_result "Lemma 4.1" (verdict := corrected) (severity := minor)]
alias lemma_4_1_u := lassoU_eq
/-- Lemma 4.1, the KKT conditions characterize lasso solutions (sufficiency). -/
@[paper_result "Lemma 4.1" (verdict := corrected) (severity := minor)]
alias lemma_4_1_kkt_sufficient := isMinOn_lassoObj_of_kkt
/-- Lemma 4.1, the KKT conditions characterize lasso solutions (necessity). -/
@[paper_result "Lemma 4.1" (verdict := corrected) (severity := minor)]
alias lemma_4_1_kkt_necessary := IsLassoKKT.of_isMinOn
/-- Lemma 4.1, the subgradient (hence `Ê` and `ŝ`) does not depend on the lasso solution. -/
@[paper_result "Lemma 4.1" (verdict := corrected) (severity := minor)]
alias lemma_4_1_unique := IsLassoKKT.subgrad_eq
/-- Lemma 4.1, the KKT characterization in PaperLib (weighted lasso, sign form, no explicit
subgradient vector). -/
@[paper_result "Lemma 4.1" (verdict := corrected) (severity := minor)]
alias lemma_4_1_kkt_paperlib := Optimization.isWeightedLassoMin_iff_isWeightedLassoKKT

/-- Proposition 4.2: `{sign(w) = s, ‖u‖_∞ < 1} = {A₁y < b₁, A₀y < b₀}`. -/
@[paper_result "Proposition 4.2" (verdict := asStated)]
alias proposition_4_2 := sign_and_abs_iff_polyhedron

/-- Theorem 4.3, counterexample: at `y = (2, 1)` the closed polyhedron `{Ay ≤ b}` holds but the
lasso's equicorrelation set is `{0, 1}`. -/
@[paper_result "Theorem 4.3" (verdict := corrected) (severity := minor)]
alias theorem_4_3_counterexample := theorem_4_3_false
/-- Theorem 4.3, repair: `{(Ê, ŝ) = (E, s)} = {A₁y ≤ b₁, A₀y < b₀}`. -/
@[paper_result "Theorem 4.3" (verdict := corrected) (severity := minor)]
alias theorem_4_3 := lassoSelects_iff_polyhedron
/-- Theorem 4.3, repair: under a Gaussian law with `aᵀSa > 0` for the rows of `A₀`, the event
and the closed polyhedron differ by a null set. -/
@[paper_result "Theorem 4.3" (verdict := corrected) (severity := minor)]
alias theorem_4_3_ae := lassoSelects_ae_eq_polyhedron

/-- Corollary 4.4, counterexample: the printed `{Ê = E} = ⋃ₛ {A(E, s)y ≤ b(E, s)}` with closed
polyhedra fails at `y = (2, 1)`, for the reason Theorem 4.3 fails. -/
@[paper_result "Corollary 4.4" (verdict := corrected) (severity := minor)]
alias corollary_4_4_counterexample := corollary_4_4_false
/-- Corollary 4.4, repair: `{Ê = E}` is the union over sign vectors of `{(Ê, ŝ) = (E, s)}`, each
of which is `{A₁y ≤ b₁, A₀y < b₀}` (`theorem_4_3`). -/
@[paper_result "Corollary 4.4" (verdict := corrected) (severity := minor)]
alias corollary_4_4 := lassoModel_iff

/-! ### Section 5: the polyhedral lemma and the pivot -/

/-- Lemma 5.1: `{Ay ≤ b} = {V⁻(z) ≤ ηᵀy ≤ V⁺(z), V⁰(z) ≥ 0}`, for any direction `c`. -/
@[paper_result "Lemma 5.1" (verdict := asStated)]
alias lemma_5_1 := polyhedron_iff
/-- Lemma 5.1: the slice of the polyhedron along `c` through `z` is `[V⁻, V⁺]` or empty. -/
@[paper_result "Lemma 5.1" (verdict := asStated)]
alias lemma_5_1_slice := polySlice_eq
/-- Lemma 5.1: `ηᵀy` and `z = y - cηᵀy` are independent for `c = Sη/(ηᵀSη)`. -/
@[paper_result "Lemma 5.1" (verdict := asStated)]
alias lemma_5_1_indep := indepFun_dotProduct_residual
/-- Lemma 5.1, PaperLib's independent formalization (its `PolyhedralSelection` module), found by
the upstream search after this folder was written. -/
@[paper_result "Lemma 5.1" (verdict := asStated)]
alias lemma_5_1_paperlib := ProbabilityTheory.mem_polyhedron_iff_polyhedralBounds_residual

/-- Theorem 5.2: the truncated-Gaussian pivot is `Uniform(0, 1)` given `Ay ≤ b`. The printed
variance `σ²‖η‖²` should read `ηᵀΣη` in the general statement (a notational slip). -/
@[paper_result "Theorem 5.2" (verdict := asStated) (severity := nit)]
alias theorem_5_2 := polyhedral_pivot_uniform
/-- Theorem 5.2, "Furthermore": given `Ay ≤ b` and `z = z₀`, `ηᵀy` has CDF `F^{slice z₀}`, that
of `TN(ηᵀμ, ηᵀΣη, V⁻(z₀), V⁺(z₀))`, stated as a disintegration over the law of `z`. -/
@[paper_result "Theorem 5.2" (verdict := asStated) (severity := nit)]
alias theorem_5_2_furthermore := polyhedral_conditional_law
/-- Theorem 5.2 for the lasso: the pivot is uniform given `(Ê, ŝ) = (E, s)`, for every design
with `X_EᵀX_E` invertible (no condition on `A₀`). -/
@[paper_result "Theorem 5.2" (verdict := asStated) (severity := nit)]
alias theorem_5_2_lasso := lasso_signs_pivot_uniform
/-- Theorem 5.2, PaperLib's version: the pivot has law `Uniform(0, 1)` under the measure conditioned
on `Ay ≤ b`, for positive definite `Σ`, `η ≠ 0` and a polyhedron of positive probability. -/
@[paper_result "Theorem 5.2" (verdict := asStated) (severity := nit)]
alias theorem_5_2_paperlib := ProbabilityTheory.polyhedralPivotStat_hasLaw_uniformMeasure

/-- Theorem 5.3, counterexample: truncating to `⋃ₛ [V⁻ₛ, V⁺ₛ]` without `V⁰ₛ ≥ 0` gives a pivot
that is not uniform given the union (`y ~ N(0, I₂)`, `P₁ = {y₀ ≤ 0}`, `P₂ = {y₀ ≥ 1, y₁ ≤ 0}`). -/
@[paper_result "Theorem 5.3" (verdict := corrected) (severity := moderate)]
alias theorem_5_3_counterexample := theorem_5_3_false
/-- Theorem 5.3, repair: the pivot truncated to `⋃ {[V⁻ₛ, V⁺ₛ] : V⁰ₛ ≥ 0}` is uniform given the
union. The polyhedra need not be disjoint. -/
@[paper_result "Theorem 5.3" (verdict := corrected) (severity := moderate)]
alias theorem_5_3 := union_pivot_uniform
/-- Theorem 5.3, repair: the corrected truncation set as a union of intervals. -/
@[paper_result "Theorem 5.3" (verdict := corrected) (severity := moderate)]
alias theorem_5_3_set := iUnion_polySlice_eq

/-! ### Section 6: confidence intervals -/

/-- Theorem 6.1, repair: conditional on `Ê = E`, the interval from inverting the pivot over the
corrected truncation set covers `ηᵀμ` with probability exactly `1 - α`. The printed truncation set
is Theorem 5.3's, which is wrong (`theorem_5_3_counterexample`). The failure for the lasso itself
is shown numerically, not in Lean: in `test_theorem_6_1_lasso_counterexample` (`X` with unit
columns of correlation 0.6, `λ = 1`, `E = {0}`) the printed 90% interval covers with conditional
probability 0.8614. What Lean proves is exact coverage of the inverted set
`C = {β : α/2 ≤ F_β(ηᵀy) ≤ 1 - α/2}`, not of `[L, U]` with unique finite endpoints (`C` is an
interval, `theorem_6_1_interval`), and the lasso version assumes `aᵀΣa > 0` for every row `a` of
`A₀`, which the paper does not state and which fails when the columns of `X_E` span `ℝⁿ`. -/
@[paper_result "Theorem 6.1" (verdict := corrected) (severity := moderate)]
alias theorem_6_1 := lasso_model_coverage
/-- Theorem 6.1, general form: exact coverage for any countable union of polyhedra. -/
@[paper_result "Theorem 6.1" (verdict := corrected) (severity := moderate)]
alias theorem_6_1_general := union_selectiveCI_coverage
/-- Theorem 6.1: the inverted set `{β : α/2 ≤ F_β(ηᵀy) ≤ 1 - α/2}` is an interval. -/
@[paper_result "Theorem 6.1" (verdict := corrected) (severity := moderate)]
alias theorem_6_1_interval := ordConnected_selectiveCI

/-! ### Appendix A -/

/-- Lemma A.1: the truncated Gaussian CDF is non-increasing in the mean, for any measurable
truncation set. The printed proof claims strict decrease at every `x`, false for `x` outside the
interior of the truncation set. -/
@[paper_result "Lemma A.1" (verdict := asStated) (severity := minor)]
alias lemma_A_1 := truncCdf_gaussianReal_antitone

/-! ### Non-vacuity -/

/-- The Gaussian hypotheses of the pivot theorems can be met. -/
@[paper_witness "Theorem 5.2"]
alias witness_5_2 := witness_gaussian
/-- The Gaussian hypotheses of the union pivot can be met. -/
@[paper_witness "Theorem 5.3"]
alias witness_5_3 := witness_gaussian
/-- The lasso hypotheses (invertible Gram matrix, `aᵀSa > 0` on the rows of `A₀`) can be met, and
the lasso event is nonempty. -/
@[paper_witness "Theorem 4.3"]
alias witness_4_3 := witness_lasso
/-- The hypotheses of the lasso coverage theorem can be met. -/
@[paper_witness "Theorem 6.1"]
alias witness_6_1 := witness_lasso
/-- The hypotheses of `lassoSelects_iff_polyhedron` are satisfiable. -/
@[paper_witness "Theorem 4.3"]
alias witness_lassoSelects_iff_polyhedron_applied :=
  WitnessApplied.lassoSelects_iff_polyhedron_model
/-- The hypotheses of `polyhedral_pivot_uniform` are satisfiable. -/
@[paper_witness "Theorem 5.2"]
alias witness_polyhedral_pivot_uniform_applied := WitnessApplied.polyhedral_pivot_uniform_model
/-- The hypotheses of `union_pivot_uniform` are satisfiable. -/
@[paper_witness "Theorem 5.3"]
alias witness_union_pivot_uniform_applied := WitnessApplied.union_pivot_uniform_model
/-- The hypotheses of `lasso_model_coverage` are satisfiable. -/
@[paper_witness "Theorem 6.1"]
alias witness_lasso_model_coverage_applied := WitnessApplied.lasso_model_coverage_model

end Paper
end LeeSunSunTaylor
end ExperimentLib
