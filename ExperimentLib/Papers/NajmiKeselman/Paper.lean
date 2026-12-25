/-
Index of Najmi and Keselman, "Optimal Variance Reduction in Randomized Experiments"
(arXiv:2608.23615v1, arXiv non-exclusive licence), by the paper's printed numbering (separate
lemma and theorem counters). Each numbered result, the unnumbered definition of `VarDM`, and the
unnumbered constraint (16) of Section 4.1 have aliases to the Lean results that formalize them.
`docs/notes/najmi-keselman-proof-check.md` gives the verdicts and findings.

Not formalized: nothing in scope. Sections 5 to 7 apply Theorem 3 to particular metrics and
algorithms; the failure case of Section 5.4 enters through constraint (16).
-/
module

public import ExperimentLib.Papers.NajmiKeselman.Examples
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace NajmiKeselman
namespace Paper

open ExperimentLib.ResultsIndex ExperimentLib.Statistics.Asymptotics
  ExperimentLib.Statistics.Regression

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Optimal Variance Reduction in Randomized Experiments"
  authors := ["Amir Najmi", "Michael D. Keselman"]
  arxiv := "2608.23615"
  arxivVersion := 1
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := ["JRN-752"]
  note := "docs/notes/najmi-keselman-proof-check.md"
  folders := ["ExperimentLib/Papers/NajmiKeselman"]
  source := .latex
  review := .rederivation

/-! ### Lemma 1 -/

/-- Lemma 1 holds as stated, for any measurable covariate space and any measurable versions
of `E[Y_w | X = x]`: `J(f) = J(f*) + (1/w₁ + 1/w₀) Var(f(X) - f*(X))`, so `f*` minimizes. -/
@[paper_result "Lemma 1" (verdict := asStated)]
alias lemma_1 := adjustmentCost_comp_eq_add
/-- Lemma 1 for adjustments measurable for a sub-σ-algebra, the form the proof uses. -/
@[paper_result "Lemma 1" (verdict := asStated)]
alias lemma_1_sigma := adjustmentCost_eq_add
/-- Sharper: the minimizers of `J` are exactly `f* + c`, `c` a constant. -/
@[paper_result "Lemma 1" (verdict := asStated)]
alias lemma_1_iff := adjustmentCost_eq_optimal_iff

/-! ### The definition of `VarDM` -/

/-- `VarDM` is the variance of the root-`n` limit law (not a limit of `n Var A_n`). -/
@[paper_result "Definition (VarDM)" (verdict := asStated) (scope := definition)]
alias def_varDM := HasAsymptoticVariance
/-- `VarDM` is well defined: the centre and the limit law are unique. -/
@[paper_result "Definition (VarDM)" (verdict := asStated) (scope := definition)]
alias def_varDM_unique := HasAsymptoticVariance.unique
/-- The sample mean of `n` i.i.d. `N(0, 1)` draws has `VarDM = 1`. -/
@[paper_witness "Definition (VarDM)"]
alias witness_def_varDM := varDM_witness

/-! ### Theorem 1 -/

/-- Theorem 1 holds as stated; `h'(θ) ≠ 0` is not needed, and `h` need only be measurable
and differentiable at `θ`. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1 := HasAsymptoticLaw.hasAsymptoticVariance_comp
/-- `exp` of a Gaussian sample mean. -/
@[paper_witness "Theorem 1"]
alias witness_thm_1 := theorem_1_witness

/-! ### Lemma 2 -/

/-- Lemma 2 holds as stated. The proof combines the two marginal limits by the continuous
mapping theorem, which needs their joint convergence; independence of `A_n` and `B_n` supplies
it (here through characteristic functions). -/
@[paper_result "Lemma 2" (verdict := asStated) (severity := minor)]
alias lemma_2 := HasAsymptoticVariance.add_of_indepFun
/-- Lemma 2 at the level of limit laws, for vectors. -/
@[paper_result "Lemma 2" (verdict := asStated) (severity := minor)]
alias lemma_2_law := HasAsymptoticLaw.add_of_indepFun
/-- The difference of the covariate means of two independent arms. -/
@[paper_witness "Lemma 2"]
alias witness_lemma_2 := lemma_2_witness

/-! ### Theorem 2 and Corollary 2.1 -/

/-- Theorem 2 holds as stated, reading "obeys the CLT" as finite variance. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2 := hasAsymptoticVariance_sampleMean_ceil
/-- The limit law `N(0, Var X / λ)`. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_law := hasAsymptoticLaw_sampleMean_ceil
/-- `⌈2n⌉` i.i.d. `N(0, 1)` draws. -/
@[paper_witness "Theorem 2"]
alias witness_thm_2 := theorem_2_witness

/-- Corollary 2.1 holds as stated. -/
@[paper_result "Corollary 2.1" (verdict := asStated)]
alias cor_2_1 := hasAsymptoticVariance_sampleMean
/-- `n` i.i.d. `N(0, 1)` draws. -/
@[paper_witness "Corollary 2.1"]
alias witness_cor_2_1 := corollary_2_1_witness

/-! ### Theorem 3 -/

/-- Theorem 3, existence and formula: `VarDM = λ₁⁻¹ Var(v_a Y(1) - v_g g(X))
+ λ₀⁻¹ Var(v_b Y(0) + v_g g(X))`. The closing penalty sentence drops a factor that the proof's
own display (`eq:g_suboptim`) has (see `thm_3_penalty`). -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3 := hasAsymptoticVariance_adjustedEstimator
/-- Theorem 3, with the limit law centred at `δ = f(μ₁, μ₀)`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3_law := exists_hasAsymptoticLaw_adjustedEstimator
/-- The cancellation `h(a, b, c, c) = f(a, b)` forces `∂_c h = -∂_d h`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3_cancel := partialC_eq_neg_partialD
/-- Every admissible adjustment has `VarDM ≥ VarDM(F*)`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3_lower := asymptoticVariance_adjustedEstimator_ge
/-- An adjustment with `v_g g* = F*` minimizes `VarDM`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3_min := asymptoticVariance_adjustedEstimator_le
/-- Sharper: the minimizers are exactly the adjustments with `v_g g = F* + c`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3_iff := asymptoticVariance_adjustedEstimator_eq_min_iff
/-- The minimum is attained by the scalar `g = F*` with the additive `h`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3_scalar := hasAsymptoticVariance_additive_optimal
/-- Repair of the penalty, as in the proof's display `eq:g_suboptim`: a suboptimal scalar
adjustment adds `(1/λ₁ + 1/λ₀) Var(v_g g - F*)`, not the `Var(v_g (g - g*))` of the theorem's
closing sentence. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3_penalty := asymptoticVariance_adjustedEstimator_eq_add
/-- With `λ₁ = λ₀ = 1` the increase is `2` where the statement's penalty is `1`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3_penalty_counterexample := penalty_counterexample
/-- The unadjusted difference in means of a two-arm Gaussian experiment. -/
@[paper_witness "Theorem 3"]
alias witness_thm_3 := theorem_3_witness

/-! ### Theorem 4 -/

/-- Theorem 4 holds as stated: `VarDM{t(M)} = t'(δ)² VarDM{M}` with `δ` independent of the
adjustment; `t'(δ) ≠ 0` is not needed for the stated direction. -/
@[paper_result "Theorem 4" (verdict := asStated) (severity := remark)]
alias thm_4 := hasAsymptoticVariance_comp_adjustedEstimator
/-- A minimizer of `VarDM{M}` minimizes `VarDM{t(M)}`. -/
@[paper_result "Theorem 4" (verdict := asStated) (severity := remark)]
alias thm_4_min := asymptoticVariance_comp_adjustedEstimator_le
/-- `exp` of the unadjusted difference in means. -/
@[paper_witness "Theorem 4"]
alias witness_thm_4 := theorem_4_witness

/-! ### Section 4.1, constraint (16) -/

/-- Constraint (16) follows from the optimality display, but it is not necessary: an `h` for
which no `g` satisfies it is not excluded from the minimum. In the paper's own failure case
(Section 5.4), `g = F* + 1` attains the minimum of Theorem 3 while
`v_g μ_g = 1 ≠ 0 = (1 - γ) v_a μ₁ - γ v_b μ₀`. The optimality condition holds only up to an
additive constant. -/
@[paper_result "Section 4.1, constraint (16)" (verdict := falseCounterexample)
  (severity := moderate)]
alias sec_4_1_constraint := constraint_16_counterexample
/-- The counterexample applies Theorem 3 to a two-arm Gaussian experiment. -/
@[paper_witness "Section 4.1, constraint (16)"]
alias witness_sec_4_1 := constraint_16_counterexample

end Paper
end NajmiKeselman
end ExperimentLib
