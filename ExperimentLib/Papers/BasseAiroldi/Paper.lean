/-
Index of Basse & Airoldi, "Limitations of design-based causal inference and A/B testing under
arbitrary and network interference" (arXiv:1705.05752v1), by the paper's numbering. The paper's
numbering restarts in the appendix; "Proposition 2" is the §3 variance proposition and
"Proposition 3" the §4.1 one, as in the main text. Each numbered result with Lean content has an
alias pointing to the Lean result that formalizes it, in this directory or in `Core/`. Where the
printed statement is wrong, the alias names the counterexample and the repair;
`docs/notes/basse-airoldi-proof-check.md` gives the verdicts.

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`).

Assumptions 1 and 3 and Definition 1 are the framework of `Core/Model/ReferenceGroups.lean`
(outcomes in a set `𝒴`, reference groups, `UnbiasedOn`) and are not tagged separately.
-/
module

public import ExperimentLib.Papers.BasseAiroldi.BasseAiroldi
public import ExperimentLib.Papers.BasseAiroldi.BasseAiroldiNetwork
public import ExperimentLib.Papers.BasseAiroldi.BasseAiroldiAsymptotic
public import ExperimentLib.Papers.BasseAiroldi.Witness
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace BasseAiroldi
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title :=
    "Limitations of design-based causal inference and A/B testing under arbitrary and network \
      interference"
  authors := ["Guillaume Basse", "Edoardo Airoldi"]
  arxiv := "1705.05752"
  arxivVersion := 1
  venue := some "Sociological Methodology 48(1), 136–151 (2018)"
  doi := some "10.1177/0081175018782569"
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/basse-airoldi-proof-check.md"
  folders := ["ExperimentLib/Papers/BasseAiroldi"]
  source := .latex
  review := .rederivation

/-! ### §2: impossibility under arbitrary interference -/

/-- Theorem 1: no unbiased estimator when `P(A) = P(B) = 0`. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1 := not_unbiasedOn_of_Pr_eq_zero
/-- Theorem 1 for complete randomization with `0 < N_A < N`. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_crd := not_unbiasedOn_crd
/-- Theorem 1 for the ATE is an iff: unbiased estimation is possible iff `P(A), P(B) > 0`. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_iff := exists_unbiased_gate_iff_arbitrary
/-- Theorem 1 generalized to reference-group interference. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_groups := exists_unbiased_gate_iff
/-- Proposition 1: only additive estimands have unbiased estimators (under every design). -/
@[paper_result "Proposition 1" (verdict := asStated) (severity := nit)]
alias prop_1_additive := estimand_additive_of_unbiasedOn
/-- Proposition 1: a non-additive estimand has no unbiased estimator. -/
@[paper_result "Proposition 1" (verdict := asStated) (severity := nit)]
alias prop_1_not_additive := not_unbiased_of_not_additive
/-- Proposition 1: the unbiased estimators of an additive estimand under the Bernoulli design. -/
@[paper_result "Proposition 1" (verdict := asStated) (severity := nit)]
alias prop_1 := unbiasedOn_additive_iff
/-- Example 2: the printed estimator has mean `τ/2ᴺ`. -/
@[paper_result "Example 2" (verdict := corrected) (severity := moderate)]
alias example_2_printed := E_gateEstPrinted
/-- Example 2: the printed estimator is biased whenever `τ ≠ 0`. -/
@[paper_result "Example 2" (verdict := corrected) (severity := moderate)]
alias example_2_printed_biased := not_unbiasedOn_gateEstPrinted
/-- Example 2, corrected: with the factor `2ᴺ` the estimator is unbiased. -/
@[paper_result "Example 2" (verdict := corrected) (severity := moderate)]
alias example_2_corrected := unbiasedOn_gateEstCorrected
/-- Theorem 2 for the general design: some schedule has
`MSE ≥ (1 − Pr(Z = A) − Pr(Z = B))((v − u)/2)²`; this repairs the proof, which assumes an
estimator constant off `{A, B}`. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_mse := mse_lower_bound
/-- Theorem 2 in terms of `Pr(Z = A) + Pr(Z = B)`. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_of_Pr_le := exists_mse_ge_of_Pr_le
/-- Theorem 2 for complete randomization, with `M²/4`. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_crd := exists_mse_ge_crd
/-- Theorem 2 for the Bernoulli design with `N ≥ 2`. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_bd := exists_mse_ge_bd
/-- Theorem 2 is false for the Bernoulli design with `N = 1`: worst-case MSE `≤ M²/16`. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_bd_one_counterexample := mse_lower_bound_fails_bd_one
/-- The remark after Theorem 2 (`Ȳ(A) − Ȳ(B)` onto `[0, M]`) fails under the strict bounds of
Assumption 1; the sharper form is `Pr(|θ̂ − τ| ≥ M − δ) ≥ (1 − Pr(A) − Pr(B))/2`. -/
@[paper_result "Remark after Theorem 2" (verdict := corrected) (severity := nit)]
alias remark_thm_2_gate := gate_error_lower_bound
/-- The consequence of Theorem 2 that no estimator is consistent needs a probability bound, not
only an MSE bound: error `≥ (v − u)/2` with probability `≥ (1 − Pr(A) − Pr(B))/2`. -/
@[paper_result "Consequence of Theorem 2" (verdict := asStated) (severity := minor)]
alias thm_2_prob_error := prob_error_lower_bound
/-- No consistent estimator of the global effect, for every `N ≥ 2`. -/
@[paper_result "Consequence of Theorem 2" (verdict := asStated) (severity := minor)]
alias thm_2_no_consistent := no_consistent_gate_estimator

/-! ### §2.2: A/B testing and the difference in means -/

/-- The difference in means can be identically `0` under complete randomization while
`τ = M − δ`. -/
@[paper_result "§2.2 difference in means under interference" (verdict := asStated)]
alias sec_2_2_dim_blind := dim_blind_crd
/-- §2.2: Neyman's conservative bound on `Var(DIM)`. -/
@[paper_result "§2.2 variance bound" (verdict := corrected) (severity := moderate)]
alias sec_2_2_neyman := var_diffInMeans_le_neyman
/-- §2.2: the corrected bound `Var ≤ N M²/(4(N − 1))·(1/N_A + 1/N_B)` for outcomes in a range. -/
@[paper_result "§2.2 variance bound" (verdict := corrected) (severity := moderate)]
alias sec_2_2_range := var_diffInMeans_le_range
/-- §2.2: the printed last step `N/N_A + N/N_B ≤ 4` holds only for `N_A = N_B`. -/
@[paper_result "§2.2 variance bound" (verdict := corrected) (severity := moderate)]
alias sec_2_2_step_iff := paper_step_le_four_iff
/-- §2.2: the corrected bound for the paper's estimator (eq. (1) in v1) under Assumptions 1–2. -/
@[paper_result "§2.2 variance bound" (verdict := corrected) (severity := moderate)]
alias sec_2_2_var_le := var_dim_noInt_le
/-- §2.2: the printed bound `4M²/(N − 1)` holds when `N² ≤ 16 N_A N_B`. -/
@[paper_result "§2.2 variance bound" (verdict := corrected) (severity := moderate)]
alias sec_2_2_printed_bound := var_dim_noInt_le_printed
/-- §2.2: under balance the bound is `M²/(N − 1)`. -/
@[paper_result "§2.2 variance bound" (verdict := corrected) (severity := moderate)]
alias sec_2_2_balanced := var_dim_noInt_le_of_half
/-- §2.2: the variance of the difference in means for `N_A = 1` and outcomes on two halves. -/
@[paper_result "§2.2 variance bound" (verdict := corrected) (severity := moderate)]
alias sec_2_2_var_halves := var_dim_halves
/-- §2.2: the printed bound fails for `N_A = 1` and `N ≥ 28`. -/
@[paper_result "§2.2 variance bound" (verdict := corrected) (severity := moderate)]
alias sec_2_2_printed_false := var_dim_printed_bound_fails
/-- §2.2: `Var(DIM) ≤ (hi − lo)²/(cN)` under balance `c N ≤ N_A ≤ (1 − c) N`. -/
@[paper_result "§2.2 rate" (verdict := conditional) (severity := minor)]
alias sec_2_2_balanced_rate := var_diffInMeans_le_of_balanced
/-- §2.2: `Var(DIM) = O(1/N)` along an eventually balanced sequence. -/
@[paper_result "§2.2 rate" (verdict := conditional) (severity := minor)]
alias sec_2_2_isBigO := var_diffInMeans_isBigO
/-- §2.2: without balance the variance is `M²/16` for every `N`. -/
@[paper_result "§2.2 rate" (verdict := conditional) (severity := minor)]
alias sec_2_2_rate_needs_balance := var_dim_rate_fails_unbalanced

/-! ### §3: `k`-local interference -/

/-- Proposition 2: the variance of the `k`-local HT estimator under the Bernoulli design. -/
@[paper_result "Proposition 2" (verdict := asStated)]
alias prop_2 := var_htExp_grpExp_eq
/-- Proposition 2: the all-pairs form for any `p`. -/
@[paper_result "Proposition 2" (verdict := asStated)]
alias prop_2_all_pairs := var_htGrp_bernoulli
/-- Example 3: the closed form of `E_G Var` for `G(N, p)`, with the factor `(N − 1)/N` on the
pair terms that the appendix's final `h_N` drops (its exact sandwich fails at `N = 2`, `p = 1`);
the main-text display also has a stray `N(N − 1)/2`. -/
@[paper_result "Example 3 (closed form)" (verdict := corrected) (severity := minor)]
alias example_3_closed_form := E_er_hGrp
/-- Example 3: bounds on `E_G Var` for `G(N, p)`. -/
@[paper_result "Example 3 (closed form)" (verdict := corrected) (severity := minor)]
alias example_3_bounds := E_er_var_bounds
/-- Example 3, sparse case `p < 1/N`: `E_G Var = O(1/N)`. -/
@[paper_result "Example 3 (sparse)" (verdict := asStated)]
alias example_3_sparse := E_var_htExp_le_sparse
/-- Example 3, dense case: the printed lower bound `4e^{(N−1)/√N}K²/N` fails at `N = 36`. -/
@[paper_result "Example 3 (dense)" (verdict := corrected) (severity := moderate)]
alias example_3_dense_counterexample := E_var_htExp_printed_dense_fails
/-- Example 3, dense case, corrected: `E_G Var ≥ 4K²e^{√N−1}/N`, so the conclusion stands. -/
@[paper_result "Example 3 (dense)" (verdict := corrected) (severity := moderate)]
alias example_3_dense_corrected := E_var_htExp_ge_dense

/-! ### §4: effective treatments and informative sets -/

/-- Proposition 3: the unbiased estimators of the average primary effect under the Bernoulli
design; the appendix restatement drops the factor `1/N`. -/
@[paper_result "Proposition 3" (verdict := asStated) (severity := nit)]
alias prop_3 := unbiasedOn_primaryEffect_iff
/-- Proposition 3: the appendix restatement has mean `N θ`. -/
@[paper_result "Proposition 3" (verdict := asStated) (severity := nit)]
alias prop_3_appendix_mean := E_singletonPrimaryEst
/-- Proposition 3: the appendix restatement is biased for `N ≥ 2`. -/
@[paper_result "Proposition 3" (verdict := asStated) (severity := nit)]
alias prop_3_appendix_biased := not_unbiasedOn_primaryEstAppendix
/-- §4.2: the number of effective treatments is `Eᵢ = 2^{|Gᵢ|}`. -/
@[paper_result "Equation (5)" (verdict := asStated)]
alias eq_8_card_effective := card_effective
/-- §4.2: the informative set of `Yᵢ(Z)` has `2^{N−|Gᵢ|}` assignments. -/
@[paper_result "Equation (5)" (verdict := asStated)]
alias eq_8_card_informative := card_informative
/-- Equation (5): `Fᵢ = 1/Eᵢ` under the Bernoulli design; Table 1. -/
@[paper_result "Equation (5)" (verdict := asStated)]
alias eq_8_fraction := fraction_informative
/-- Table 2: `E_G Eᵢ = 2(1 + p)^{N−1}`. -/
@[paper_result "Table 2" (verdict := asStated) (severity := nit)]
alias table_2_E_effective := E_er_effective
/-- Table 2: `E_G Fᵢ = (1 − p/2)^{N−1}/2`. -/
@[paper_result "Table 2" (verdict := asStated) (severity := nit)]
alias table_2_E_fraction := E_er_fraction
/-- Table 2: `E_G Eᵢ → 2e` at `p = 1/N`. -/
@[paper_result "Table 2" (verdict := asStated) (severity := nit)]
alias table_2_effective_sparse := tendsto_E_card_effTreat_sparse
/-- Table 2: `E_G Eᵢ → ∞` at `p = 1/√N`. -/
@[paper_result "Table 2" (verdict := asStated) (severity := nit)]
alias table_2_effective_dense := tendsto_E_card_effTreat_dense
/-- Table 2: `E_G Fᵢ → 1/(2√e)` at `p = 1/N`. -/
@[paper_result "Table 2" (verdict := asStated) (severity := nit)]
alias table_2_fraction_sparse := tendsto_E_infoSet_frac_sparse
/-- Table 2: `E_G Fᵢ → 0` at `p = 1/√N`. -/
@[paper_result "Table 2" (verdict := asStated) (severity := nit)]
alias table_2_fraction_dense := tendsto_E_infoSet_frac_dense

/-! ### Witnesses -/

/-- Theorem 1 for complete randomization is not vacuous. -/
@[paper_witness "Theorem 1"]
alias witness_thm_1 := ExperimentLib.Witness.BasseAiroldi.not_unbiasedOn_crd_witness
/-- Theorem 2 for the Bernoulli design is not vacuous. -/
@[paper_witness "Theorem 2"]
alias witness_thm_2 := ExperimentLib.Witness.BasseAiroldi.exists_mse_ge_bd_witness
/-- The no-consistent-estimator hypothesis (`Pr(A) + Pr(B) ≤ 1/2`) is satisfiable. -/
@[paper_witness "Consequence of Theorem 2"]
alias witness_no_consistent :=
    ExperimentLib.Witness.BasseAiroldi.no_consistent_gate_estimator_witness
/-- Table 2, sparse effective treatments, along a sequence of populations. -/
@[paper_witness "Table 2"]
alias witness_table_2 := tendsto_E_card_effTreat_sparse_witness
/-- §2.2 variance bounds along a sequence of designs. -/
@[paper_witness "§2.2 variance bound"]
alias witness_sec_2_2 := var_dim_noInt_le_witness
/-- §2.2 rate along an eventually balanced sequence. -/
@[paper_witness "§2.2 rate"]
alias witness_sec_2_2_rate := var_diffInMeans_isBigO_witness

end Paper
end BasseAiroldi
end ExperimentLib
