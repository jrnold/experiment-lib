/-
Index of Cai, Zhang & Airoldi, "Independent-Set Design of Experiments for Estimating Treatment and
Spillover Effects under Network Interference" (arXiv:2312.04026v1), by the paper's numbering:
Assumptions 1 to 3, Algorithm 1, Equations (1) to (5) and Theorems 1 to 4, plus three unnumbered
claims of Section 2 under their own labels (see the outline in the proof-check note).

The design-based results are formalized exactly: the identity `ρ_I = Γ Z_A` on an independent set,
Theorem 2's bias and variance bounds under complete randomization of half of `V_I`, and the OLS
mean and variance of Theorems 3 and 4 under homoskedastic uncorrelated errors with the design
fixed (Theorem 4's variance holds as printed; the means are conditioned on the outcomes in the
paper). Theorem 1 (the greedy independent set on `G(n, s/n)`) is not formalized; the note shows it
fails for part of its stated regime. `docs/notes/cai-zhang-airoldi-proof-check.md` gives the
verdicts.

Each alias carries a `paper_result` tag for the results index (`lake exe results_index`); the
result without Lean content is recorded with `paper_not_formalized`.
-/
module

public import ExperimentLib.Papers.CaiZhangAiroldi.Setting
public import ExperimentLib.Papers.CaiZhangAiroldi.Direct
public import ExperimentLib.Papers.CaiZhangAiroldi.Regression
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace CaiZhangAiroldi
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Independent-Set Design of Experiments for Estimating Treatment and Spillover Effects \
    under Network Interference"
  authors := ["Chencheng Cai", "Xu Zhang", "Edoardo M. Airoldi"]
  arxiv := "2312.04026"
  arxivVersion := 1
  license := "CC BY 4.0"
  formalPapers := .eligible
  linear := []
  note := "docs/notes/cai-zhang-airoldi-proof-check.md"
  folders := ["ExperimentLib/Papers/CaiZhangAiroldi"]
  source := .latex
  review := .rederivation

/-! ### Section 2: the setting -/

/-- Equation (1): `ρ_i` is the proportion of `i`'s neighbors that are treated (`0` when `i` has
no neighbors, a case the paper leaves out). -/
@[paper_result "Equation (1)" (verdict := asStated)]
alias eq_1_rho := rho

/-- Assumption 1: the outcome depends on `Z` only through `Z_i` and `ρ_i`. -/
@[paper_result "Assumption 1" (verdict := asStated)]
alias assumption_1 := InterferenceOnProportion
/-- Assumption 1 gives the paper's notation `Y_i(Z_i, ρ_i)`: a function of the two arguments. -/
@[paper_result "Assumption 1" (verdict := asStated)]
alias assumption_1_factor := exists_factor_of_interferenceOnProportion

/-- Section 2.2: on an independent set, `ρ_i = (Γ Z_A)_i` with `Γ_{ij} = d_i⁻¹ 1{(i, j) ∈ E}`. -/
@[paper_result "Section 2.2 (rho_I = Gamma Z_A)" (verdict := asStated)]
alias sec_2_2_rho_eq_gamma := rho_eq_sum_gammaMat
/-- Section 2.2: `ρ_I` is determined by `Z_A`; changing `Z_I` leaves it unchanged. -/
@[paper_result "Section 2.2 (rho_I = Gamma Z_A)" (verdict := asStated)]
alias sec_2_2_rho_indep_ZI := rho_eq_of_eqOn_compl

/-- Remark after (2): `Z_A = 1` gives `ρ_i = 1` at every independent unit with a neighbor; units
without neighbors have `ρ_i = 0` whatever `Z_A`, so the claim for `ρ = 1` needs `d_i > 0`. -/
@[paper_result "Remark after Equation (2)" (verdict := asStated) (severity := remark)]
alias remark_eq_2_one := rho_eq_one_of_aux_true
/-- Remark after (2): `Z_A = 0` gives `ρ_i = 0` at every independent unit. -/
@[paper_result "Remark after Equation (2)" (verdict := asStated) (severity := remark)]
alias remark_eq_2_zero := rho_eq_zero_of_aux_false
/-- Remark after (2): an isolated unit has `ρ_i = 0` for every assignment. -/
@[paper_result "Remark after Equation (2)" (verdict := asStated) (severity := remark)]
alias remark_eq_2_isolated := rho_eq_zero_of_isolated

/-- Remark after (4): "bounded below by `n_I/4`" is a slip for "above". Read literally, the
objective `∑(ρ_i − ρ̄)²` is not bounded below by `n_I/4` (`Z_A = 0` gives `0`, an `n_I = 2`
instance); the centering matrix's largest eigenvalue is `1`, not `n_I/4`. -/
@[paper_result "Remark after Equation (4)" (verdict := corrected) (severity := minor)]
alias remark_eq_4_counterexample := objective_lower_bound_counterexample
/-- Remark after (4), corrected: the objective is at most `n_I/4` on `[0, 1]^{n_I}`. -/
@[paper_result "Remark after Equation (4)" (verdict := corrected) (severity := minor)]
alias remark_eq_4_upper := sum_sq_dev_le_card_div_four
/-- Remark after (4): the bound `n_I/4` is attained at `(1, 0)`, the `n_I = 2` instance of
`(1, …, 1, 0, …, 0)`; attainment needs `n_I` even. -/
@[paper_result "Remark after Equation (4)" (verdict := corrected) (severity := minor)]
alias remark_eq_4_attained := objective_bound_attained
/-- Remark after (4): the objective of (4) is `∑_i (ρ_i − ρ̄)²` with `ρ_I = Γ Z_A`. -/
@[paper_result "Remark after Equation (4)" (verdict := corrected) (severity := minor)]
alias remark_eq_4_quadForm := centering_quadForm

/-! ### Section 3.2: the greedy algorithm -/

/-- Theorem 1 (greedy independent set on `G(n, s/n)` has size at least `n log s/s` w.h.p.) is
false for part of its regime: for `s = n/log n` the probability tends to `0` (Chebyshev on the
martingale `q^{-t}(X_t + q/p)` of the greedy chain, checked by an exact recursion and Monte
Carlo); the proof's error term beats the margin only for `s ≪ n^{1/9}`. Not formalized: the
greedy process on a random graph and its chain law are not upstream. -/
paper_not_formalized "Theorem 1" (severity := major)

/-! ### Section 3.3.1: direct effects -/

/-- Equation (3): the difference in means over `V_I`, with `Z_A` fixed. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3_estimator := tauHatG

/-- Theorem 2's bias bound fails for the printed estimand, the average over all `n` units: on the
path `0 - 1 - 2` with `V_I = {0, 2}`, `Δ = 0` but `E τ̂ − τ̄^{(d)} = 1/3`. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_population_counterexample := population_bias_counterexample
/-- Theorem 2, bias, for the average over `V_I` (the proof's estimand), with absolute value. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_bias := direct_bias_le
/-- Theorem 2, variance bound, with `Y_max` any bound on the deviations; holds as printed. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_variance := direct_variance_le
/-- Theorem 2: the exact mean of `τ̂` under complete randomization of half of `V_I`. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_mean_exact := E_tauHat
/-- Theorem 2: the exact variance of `τ̂`, `S_I[Y(1, r) + Y(0, r)]/n_I` at the realized `ρ_I`. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_variance_exact := Var_tauHat

/-! ### Section 3.3.2: spillover and total effects by regression -/

/-- Equation (5): the linear potential outcomes `α + β z + γ ρ + ε_i`. -/
@[paper_result "Equation (5)" (verdict := asStated)]
alias eq_5_linear_model := linPO

/-- Theorem 3 holds with the errors random and the design fixed: `E γ̂ = γ`,
`Var γ̂ = σ²/(n_I Var ρ_I)`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3 := spillover_mean_variance
/-- Theorem 3: under (5) the spillover effect `τ̄^{(i)}(z, 1, 0)` is `γ`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3_estimand := avg_spillover_linPO
/-- Theorem 3 as printed fails: given `𝒴` the errors are fixed, and with a point-mass graph law
`γ̂ = γ + 1 ≠ τ̄^{(i)}`. Lean states only the arithmetic; the conditioning step is in the note. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3_given_outcomes_counterexample := spillover_given_outcomes_counterexample
/-- Theorem 3: with `Z_I = z 1` the three-column design is singular; the regression is on
`[1, ρ_I]`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3_design_singular := design3_const_not_injective

/-- Theorem 4 holds with the errors random and the design fixed: `E(β̂ + γ̂) = β + γ`, repaired
from conditioning on `𝒴`, and the variance formula, as printed. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := minor)]
alias thm_4 := total_mean_variance
/-- Theorem 4: the lower bound `σ²/(n_I Var ρ_I)`. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := minor)]
alias thm_4_lower_bound := total_variance_ge
/-- Theorem 4: under (5) the total effect `τ̄^{(t)}` is `β + γ`. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := minor)]
alias thm_4_estimand := avg_total_linPO
/-- Theorem 4's mean fails given `𝒴`: with a point-mass graph law, `β̂ + γ̂ = β + γ + 1`. Lean
states only the arithmetic; the conditioning step is in the note. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := minor)]
alias thm_4_given_outcomes_counterexample := total_given_outcomes_counterexample
/-- Theorem 4: the lower bound is attained with a binary `Z_I`, `Z = (0, 0, 1)`,
`ρ = (0, 1/2, 1)`. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := minor)]
alias thm_4_bound_attained := total_lower_bound_attained
/-- Theorem 4: at `Z_I = ρ_I`, where Appendix D says the bound is attained, the design is
singular. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := minor)]
alias thm_4_attainment_singular := design3_self_not_injective

end Paper
end CaiZhangAiroldi
end ExperimentLib
