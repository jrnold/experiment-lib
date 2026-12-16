/-
Index of Thiyageswaran, McCormick, and Brennan, "Data-adaptive exposure thresholds for the
Horvitz-Thompson estimator of the Average Treatment Effect in experiments with network
interference" (arXiv:2405.15887v2), by the paper's numbering. Each numbered result with
mathematical content has an alias pointing to the Lean result that formalizes it; where the
printed statement is false, the alias names the counterexample and, where there is one, the
repair. `docs/notes/thiyageswaran-mccormick-brennan-proof-check.md` gives the verdicts and the
severities.

Not formalized:
* Proposition 5 (undefined function classes, a Donsker sketch for dependent data).
* The concentration half of Theorem 1 and Corollary 1 (unspecified constants, cited theorems).
-/
module

public import ExperimentLib.Papers.ThiyageswaranMcCormickBrennan.CycleUnit
public import ExperimentLib.Papers.ThiyageswaranMcCormickBrennan.Cluster
public import ExperimentLib.Papers.ThiyageswaranMcCormickBrennan.Selection
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace TMB
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title :=
    "Data-adaptive exposure thresholds for the Horvitz-Thompson estimator of the Average Treatment Effect in experiments with network interference"
  authors := ["Vydhourie Thiyageswaran", "Tyler McCormick", "Jennifer Brennan"]
  arxiv := "2405.15887"
  arxivVersion := 2
  license := "CC BY 4.0"
  formalPapers := .eligible
  linear := []
  note := "docs/notes/thiyageswaran-mccormick-brennan-proof-check.md"
  folders := ["ExperimentLib/Papers/ThiyageswaranMcCormickBrennan"]
  source := .latex
  review := .rederivation

/-! ### §2: the model and the estimator -/

/-- Eq. (1): potential outcomes `α + g(zᵢ) + f(eᵢ) + εᵢ` of the fractional exposure. -/
@[paper_result "Eq. (1)" (verdict := asStated)]
alias eq_1 := outcome

/-- Eq. (3): the linear model `α + βᵢzᵢ + γᵢeᵢ + εᵢ`. -/
@[paper_result "Eq. (3)" (verdict := asStated)]
alias eq_3 := linOutcome

/-- Eq. (4)–(6): the ATE contrasts everyone treated with no one treated, and equals
`(1/n)∑ᵢ(βᵢ + γᵢ)` under the linear model. -/
@[paper_result "Eq. (4)" (verdict := asStated)]
alias eq_4 := gate_linOutcome

/-- Eq. (7): the threshold-`h` HT estimator with events `{zᵢ = 1, eᵢ ≥ h}` and
`{zᵢ = 0, eᵢ ≤ 1 − h}`. -/
@[paper_result "Eq. (7)" (verdict := asStated)]
alias eq_7 := htH

/-- Eq. (9): the MSE-optimal threshold minimizes `Bias² + Var` over the candidates. -/
@[paper_result "Eq. (9)" (verdict := asStated)]
alias eq_9 := IsMSEOptimal

/-! ### §2.1: the power-cycle toy results -/

/-- Proposition 1: the printed "absolute bias" `γ(ρ_l − 1)` is the signed bias; the absolute
bias is `|γ|(1 − ρ_l)`. -/
@[paper_result "Proposition 1" (verdict := corrected) (severity := minor)]
alias prop_1 := abs_cycleBias_eq

/-- Proposition 1: the printed value is the signed bias `E τ̂_h − τ`, for every `l ≤ 2k`. -/
@[paper_result "Proposition 1" (verdict := corrected) (severity := minor)]
alias prop_1_signed := cycleBias_eq

/-- Proposition 1: at `k = 1`, `l = 0`, `γ = 1` the printed "absolute bias" is `−1`. -/
@[paper_result "Proposition 1" (verdict := corrected) (severity := minor)]
alias prop_1_counterexample := prop1_counterexample

/-- Proposition 2 is false: the printed bound is identically `0` at `k = 1`, `h = 1/2`,
`α = 0`, `β = −1`, `γ = 2`, while the variance is positive for every `n ≥ 3`. -/
@[paper_result "Proposition 2" (verdict := falseCounterexample) (severity := moderate)]
alias prop_2_counterexample := prop2_counterexample

/-- Proposition 3 is false: with clusters of three on the 6-cycle at `h = 1/2` the bias is
`−γ/3`, not `2γ(h − 1) = −γ`. -/
@[paper_result "Proposition 3" (verdict := falseCounterexample) (severity := moderate)]
alias prop_3_counterexample := prop3_counterexample

/-- Proposition 4's display is false at `h = 0`: its left side is a positive multiple of `1/n`
and its right side is `0`. This refutes the display's arithmetic, not a design variance. -/
@[paper_result "Proposition 4" (verdict := falseCounterexample) (severity := minor)]
alias prop_4_counterexample := prop4_counterexample

/-! ### §4: assumptions and threshold selection -/

/-- Assumption 1 (positivity): each unit has both assignments with positive probability. -/
@[paper_result "Assumption 1" (verdict := asStated)]
alias assumption_1 := Positivity

/-- Assumption 2: `e ↦ ψ(z, e)` has bounded variation on `[0, 1]` for each `z`. -/
@[paper_result "Assumption 2" (verdict := asStated)]
alias assumption_2 := BoundedVariationPsi

/-- Assumption 3: the closed neighborhoods have uniformly bounded size. -/
@[paper_result "Assumption 3" (verdict := asStated)]
alias assumption_3 := BoundedFirstOrder

/-- Theorem 1, first inequality, with `≥ Δ/2`; the printed `> Δ/2` fails at ties. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := moderate)]
alias thm_1_union_bound := selection_error_le

/-- Theorem 1, first inequality as printed, when the boundary events have probability zero. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := moderate)]
alias thm_1_union_bound_strict := selection_error_le_strict

/-- Theorem 1, proof step 3 (squared-bias deviation) holds. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := moderate)]
alias thm_1_step_3 := bias_sq_event_subset

/-- Theorem 1, proof step 4 (reduction to the regression slope) fails pointwise; the probability
version fails in the mirror test. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := moderate)]
alias thm_1_step_4_fails := step_slope_counterexample

/-- Corollary 1, first inequality with `≥ Δ/2`, centered at the true criterion `M**`. -/
@[paper_result "Corollary 1" (verdict := partialProof) (severity := moderate)]
alias cor_1_union_bound := cor1_selection_error_le

/-- Corollary 1: outcomes within `δ` give biases within `4δ`. -/
@[paper_result "Corollary 1" (verdict := partialProof) (severity := moderate)]
alias cor_1_bias := abs_bias_sub_le

/-- Corollary 1: `|b*² − b**²| ≤ 16δ² + 8δU*`. -/
@[paper_result "Corollary 1" (verdict := partialProof) (severity := moderate)]
alias cor_1_sq_bias := abs_sq_sub_sq_le_deltaTilde

/-- Corollary 1: the triangle step `|M̂ − M**| > Δ/2 ⇒ |M̂ − M*| > Δ/2 − δ̃`. -/
@[paper_result "Corollary 1" (verdict := partialProof) (severity := moderate)]
alias cor_1_triangle := event_subset_of_close

/-- Proposition 5 is not formalized: its function classes and "double prediction" are not
defined, the proof is a Donsker sketch for dependent data, and with a finite `H` the supremum is
over an empty set once `δ` is below the spacing of `H`. -/
paper_not_formalized "Proposition 5" (severity := remark)

end Paper
end TMB
end ExperimentLib
