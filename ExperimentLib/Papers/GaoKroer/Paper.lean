/-
Index of Gao and Kroer, "Infinite-Dimensional Fisher Markets and Tractable Fair Division"
(arXiv:2010.03025v5, 2021), by the numbering of the arXiv version. Results without a number are
labeled by section. `docs/notes/gao-kroer-proof-check.md` gives the findings and what is not
formalized.
-/
module

public import ExperimentLib.Economics.Market.Continuum.Quasilinear
public import ExperimentLib.Economics.Market.Continuum.Welfare
public import ExperimentLib.Papers.GaoKroer.Counterexamples
public import ExperimentLib.Papers.GaoKroer.LinearEquilibrium
public import ExperimentLib.Papers.GaoKroer.Piecewise
public import ExperimentLib.Papers.GaoKroer.Witness
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib.GaoKroer.Paper

open ExperimentLib.ResultsIndex ExperimentLib.Economics.Continuum

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Infinite-Dimensional Fisher Markets and Tractable Fair Division"
  authors := ["Yuan Gao", "Christian Kroer"]
  arxiv := "2010.03025"
  arxivVersion := 5
  venue := "Operations Research 71(2), 688-707 (2023)"
  doi := "10.1287/opre.2022.2344"
  source := .latex
  review := .rederivation
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/gao-kroer-proof-check.md"
  folders := ["ExperimentLib/Papers/GaoKroer"]

/-! ### Section 2: the market -/

/-- Values: integrable, nonnegative, with a positive integral. -/
@[paper_result "Section 2 (setup)" (verdict := asStated) (scope := definition)]
alias sec_2_valuations := IsValuations
/-- Supply-feasible allocations. -/
@[paper_result "Section 2 (setup)" (verdict := asStated) (scope := definition)]
alias sec_2_feasible := IsFeasible
/-- Pure allocations: indicators of almost everywhere disjoint sets. -/
@[paper_result "Section 2 (setup)" (verdict := asStated) (scope := definition)]
alias sec_2_pure := IsPure

/-- The demand set of a buyer. -/
@[paper_result "Section 2 (market equilibrium)" (verdict := asStated) (scope := definition)]
alias sec_2_demand := demand
/-- Market equilibrium. Unsold items are free. -/
@[paper_result "Section 2 (market equilibrium)" (verdict := asStated) (scope := definition)]
alias sec_2_equilibrium := IsEquilibrium

/-- Normalizations. Results that use them assume them as hypotheses. -/
paper_not_formalized "Section 2 (normalizations)" (scope := definition)

/-- The utilities of the pure and the mixed allocation; the second is `14/75`, not `23/120`. -/
@[paper_result "Example 1" (verdict := corrected) (severity := nit)]
alias example_1 := example_one
/-- The printed `23/120` belongs to `x₁ = 0.5 + 0.1 θ`. -/
@[paper_result "Example 1" (verdict := corrected) (severity := nit)]
alias example_1_printed := example_one_printed

/-- The Eisenberg–Gale objective. -/
@[paper_result "Program (P_EG)" (verdict := asStated) (scope := definition)]
alias p_eg_obj := primalObj
/-- Solutions of the Eisenberg–Gale program. -/
@[paper_result "Program (P_EG)" (verdict := asStated) (scope := definition)]
alias p_eg := IsPrimalOptimal

/-- The dual objective. -/
@[paper_result "Program (D_EG)" (verdict := asStated) (scope := definition)]
alias d_eg_obj := dualObj
/-- Feasible points of the dual. -/
@[paper_result "Program (D_EG)" (verdict := asStated) (scope := definition)]
alias d_eg_feasible := IsDualFeasible
/-- Solutions of the dual. -/
@[paper_result "Program (D_EG)" (verdict := asStated) (scope := definition)]
alias d_eg := IsDualOptimal

/-- (a) The program has a pure solution when the measure is atomless. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_a := exists_isPrimalOptimal_pure
/-- (b) The dual has a solution, with unique multipliers and prices `max_i β_i v_i`. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_b := exists_dual_unique
/-- (c) Equilibria are the pairs of optimal solutions. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_c := isEquilibrium_iff_isOptimal

/-- A discussion of why general duality theory does not give strong duality here. -/
paper_not_formalized "Remark 1" (scope := noClaim)

/-- `U = U'` for an atomless measure. -/
@[paper_result "Lemma 1" (verdict := asStated)]
alias lemma_1_pure := pureUtilitySet_eq
/-- `U` is convex. -/
@[paper_result "Lemma 1" (verdict := asStated)]
alias lemma_1_convex := convex_utilitySet
/-- `U` is compact, for any finite measure. -/
@[paper_result "Lemma 1" (verdict := asStated)]
alias lemma_1_compact := isCompact_utilitySet

/-- The reduced dual has exactly one minimizer `β > 0`. -/
@[paper_result "Lemma 2" (verdict := asStated)]
alias lemma_2 := existsUnique_reducedDual
/-- Every dual solution has these multipliers and the prices `max_i β_i v_i`. -/
@[paper_result "Lemma 2" (verdict := asStated)]
alias lemma_2_dual := IsPrimalOptimal.dual_unique

/-- (a) Weak duality. -/
@[paper_result "Lemma 3" (verdict := asStated) (severity := moderate)]
alias lemma_3_a := weak_duality
/-- (b) Both points are optimal exactly when the KKT conditions hold. The paper uses strong duality
here without proving it. -/
@[paper_result "Lemma 3" (verdict := asStated) (severity := moderate)]
alias lemma_3_b := isOptimal_iff_isKKT
/-- The missing step: a primal solution gives a dual solution. -/
@[paper_result "Lemma 3" (verdict := asStated) (severity := moderate)]
alias lemma_3_strong_duality := IsPrimalOptimal.isDualOptimal

/-- Optimal solutions form an equilibrium; budgets are spent, and utilities are `B_i / β_i`. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2 := IsPrimalOptimal.isEquilibrium
/-- Conversely, an equilibrium gives optimal solutions. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_converse := IsEquilibrium.isOptimal

/-- The prices and `β_i = B_i / ⟨v_i, x_i⟩` are dual feasible. -/
@[paper_result "Corollary 1" (verdict := asStated)]
alias cor_1_feasible := IsEquilibrium.isDualFeasible
/-- An equilibrium satisfies the KKT conditions. -/
@[paper_result "Corollary 1" (verdict := asStated)]
alias cor_1 := IsEquilibrium.isKKT
/-- A buyer gets nothing outside their winning set. -/
@[paper_result "Corollary 1" (verdict := asStated)]
alias cor_1_winning := IsKKT.ae_eq

/-- (a), (b), and (c), for a pure solution. -/
@[paper_result "Corollary 2" (verdict := asStated)]
alias cor_2 := IsPrimalOptimal.pureAlloc_prices

/-- The conditions characterize pure equilibrium allocations, once `v_i(Θ_i) > 0` is part of them.
-/
@[paper_result "Corollary 3" (verdict := asStated) (severity := remark)]
alias cor_3 := exists_isEquilibrium_pureAlloc_iff

/-! ### Section 3: fairness -/

/-- Pareto optimality. -/
@[paper_result "Section 3 (fairness definitions)" (verdict := asStated) (scope := definition)]
alias sec_3_pareto := IsParetoOptimal
/-- Budget-weighted envy-freeness. -/
@[paper_result "Section 3 (fairness definitions)" (verdict := asStated) (scope := definition)]
alias sec_3_envy_free := IsEnvyFree
/-- Proportionality. -/
@[paper_result "Section 3 (fairness definitions)" (verdict := asStated) (scope := definition)]
alias sec_3_proportional := IsProportional

/-- Equilibria are Pareto optimal. -/
@[paper_result "Theorem 3" (verdict := asStated)]
alias thm_3_pareto := IsEquilibrium.isParetoOptimal
/-- Equilibria are envy-free. -/
@[paper_result "Theorem 3" (verdict := asStated)]
alias thm_3_envy_free := IsEquilibrium.isEnvyFree
/-- Equilibria are proportional. -/
@[paper_result "Theorem 3" (verdict := asStated)]
alias thm_3_proportional := IsEquilibrium.isProportional

/-- A pure equilibrium with equal budgets is a fair division with Weller's three price properties.
The printed `v_i(Θ)` in `β_i` should be `v_i(Θ_i)`. -/
@[paper_result "Section 3 (Weller's fair division)" (verdict := asStated) (severity := nit)]
alias sec_3_weller := IsEquilibrium.fair_division

/-- Total price one, `B_i ≤ u_i ≤ 1`, and `B_i ≤ β_i ≤ 1`. -/
@[paper_result "Lemma 4" (verdict := asStated)]
alias lemma_4 := IsEquilibrium.bounds

/-- An equilibrium exists for every finite measure, atoms included. The other results above do not
assume an atomless measure either, except for pure solutions. -/
@[paper_result "Section 3 (discrete item spaces)" (verdict := asStated)]
alias sec_3_discrete := exists_isEquilibrium
/-- With one item and two buyers no solution is pure. -/
@[paper_result "Section 3 (discrete item spaces)" (verdict := asStated)]
alias sec_3_discrete_no_pure := exists_no_pure_solution

/-! ### Section 4: linear and piecewise linear values -/

/-- The value of an interval. -/
@[paper_result "Section 4.1 (eval and cut)" (verdict := corrected) (severity := nit)]
alias sec_4_1_eval := setIntegral_linear
/-- The cut point, with the sign in the discriminant corrected. -/
@[paper_result "Section 4.1 (eval and cut)" (verdict := corrected) (severity := nit)]
alias sec_4_1_cut := cut_formula
/-- The printed discriminant can be negative. -/
@[paper_result "Section 4.1 (eval and cut)" (verdict := corrected) (severity := nit)]
alias sec_4_1_cut_counterexample := cut_formula_printed_counterexample

/-- Nonnegative linear values `c_i θ + d_i` with integral one and strictly decreasing intercepts.
Results assume only the parts that they need. -/
@[paper_result "Assumption 1" (verdict := asStated) (scope := definition)]
alias assumption_1 := IsNormalizedLinear

/-- Consecutive intervals with unique breakpoints are the only equilibrium allocation. -/
@[paper_result "Lemma 5" (verdict := asStated)]
alias lemma_5 := exists_unique_interval_equilibrium

/-- A Pareto optimal allocation is an equilibrium allocation if all values are positive almost
everywhere. -/
@[paper_result "Lemma 6" (verdict := corrected) (severity := moderate)]
alias lemma_6 := IsParetoOptimal.exists_isEquilibrium
/-- Without that, no budgets and prices may support it. -/
@[paper_result "Lemma 6" (verdict := corrected) (severity := moderate)]
alias lemma_6_counterexample := pareto_not_equilibrium

/-- Feasible utilities are met by consecutive intervals. -/
@[paper_result "Lemma 7" (verdict := asStated) (severity := nit)]
alias lemma_7 := exists_cuts_lin

/-- The linear and quadratic constraints. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := minor)]
alias thm_4_rep := IsConicRep
/-- They describe the feasible utilities, ties included. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := minor)]
alias thm_4 := mem_utilitySet_iff_conicRep
/-- They bound `s_i` and `t_i` where the intercepts differ. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := minor)]
alias thm_4_bounds := IsConicRep.mem_Icc
/-- With tied intercepts they do not. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := minor)]
alias thm_4_counterexample := conicRep_bounds_counterexample

/-- The feasible utilities of two buyers. -/
@[paper_result "Example 2" (verdict := corrected) (severity := nit)]
alias example_2 := mem_utilitySet_two_iff
/-- The convex hull of the arc is `s² ≤ t ≤ s`. -/
@[paper_result "Example 2" (verdict := corrected) (severity := nit)]
alias example_2_hull := convexHull_parabola
/-- The printed description of the hull contains `(0, 1)`, which is not in it. -/
@[paper_result "Example 2" (verdict := corrected) (severity := nit)]
alias example_2_hull_counterexample := convexHull_parabola_printed_counterexample

/-- Feasible utilities on `[l, h]` are a scaled permutation of those of normalized values on `[0,
1]`. -/
@[paper_result "Theorem 5" (verdict := asStated) (severity := nit)]
alias thm_5 := utilitySet_eq_image
/-- The rescaled values have integral one. -/
@[paper_result "Theorem 5" (verdict := asStated) (severity := nit)]
alias thm_5_normalized := setIntegral_hat

/-- The greedy cuts exist and meet the utilities, with equality for all but the last buyer. -/
@[paper_result "Algorithm 1" (verdict := asStated) (severity := nit)]
alias algorithm_1 := greedy_partition

/-- Rounded numbers. The utilities it quotes are not those of Example 5, which it cites. -/
paper_not_formalized "Example 3" (severity := nit) (scope := numerical)

/-- Piecewise linear values. -/
@[paper_result "Section 4.3 (program in u_ik)" (verdict := asStated) (scope := definition)]
alias sec_4_3_values := IsPiecewiseLinear
/-- Solutions of the program in the utilities `u i k` from each piece. -/
@[paper_result "Section 4.3 (program in u_ik)" (verdict := asStated) (scope := definition)]
alias sec_4_3_program := IsPieceOptimal

/-- The program has a solution, and its value is that of the Eisenberg–Gale program. -/
@[paper_result "Theorem 6" (verdict := partialProof) (severity := remark)]
alias thm_6_value := exists_isPieceOptimal
/-- Its totals are the equilibrium utilities, and intervals with exactly the utilities `u i k` form
an equilibrium allocation. A buyer may have no value for a piece. -/
@[paper_result "Theorem 6" (verdict := partialProof) (severity := remark)]
alias thm_6_equilibrium := IsPieceOptimal.exists_equilibrium
/-- On a piece where all buyers have positive value, the constraint is that of Theorem 4. -/
@[paper_result "Theorem 6" (verdict := partialProof) (severity := remark)]
alias thm_6_piece := mem_piece_iff_conic
/-- The quadratic constraints are second-order cone constraints. -/
@[paper_result "Theorem 6" (verdict := partialProof) (severity := remark)]
alias thm_6_quadratic := epigraph_iff_mem_cone
/-- The logarithms are exponential cone constraints. The assembled standard form, with its
dimensions and nonzero count, is not formalized. -/
@[paper_result "Theorem 6" (verdict := partialProof) (severity := remark)]
alias thm_6_log := le_log_iff_mem_cone

/-- The ellipsoid method, cited from lecture notes of Ben-Tal and Nemirovski. -/
paper_not_formalized "Theorem 7" (scope := cited)

/-- A bound on running time. It needs Theorem 7 for convex programs with an explicit count of
operations; upstream has only polynomial time, with no exponent, for finding a feasible point. The
printed `n⁴ K` is not what the proof derives, which is `(n K)⁴`. -/
paper_not_formalized "Theorem 8" (severity := moderate)

/-- Rounded output of a solver. -/
paper_not_formalized "Example 4" (scope := numerical)

/-- Rounded output of a solver. The appendix swaps two entries in the text. -/
paper_not_formalized "Example 5" (severity := nit) (scope := numerical)

/-! ### Section 5: stochastic optimization -/

/-- The subgradient of `β ↦ max_i β_i v_i(θ)`. -/
@[paper_result "Lemma 8" (verdict := asStated)]
alias lemma_8_item := add_sum_subgrad_le
/-- The subgradient of its integral. -/
@[paper_result "Lemma 8" (verdict := asStated)]
alias lemma_8 := add_sum_integral_subgrad_le

/-- Dual averaging for a general regularizer and given subgradients. -/
@[paper_result "Algorithm 2" (verdict := asStated) (scope := definition)]
alias algorithm_2_general := ExperimentLib.Optimization.IsDualAveraging
/-- Stochastic dual averaging for the dual of the market. -/
@[paper_result "Algorithm 2" (verdict := asStated) (scope := definition)]
alias algorithm_2 := IsSDA
/-- It can be run from any start. -/
@[paper_result "Algorithm 2" (verdict := asStated) (scope := definition)]
alias algorithm_2_exists := isSDA_sdaState
/-- The start determines the run. -/
@[paper_result "Algorithm 2" (verdict := asStated) (scope := definition)]
alias algorithm_2_unique := IsSDA.eq_sdaState
/-- The step is the printed projection. -/
@[paper_result "Algorithm 2" (verdict := asStated) (scope := definition)]
alias algorithm_2_projection := sdaStep_eq_projection
/-- A run in a two-buyer market with independent uniform items. -/
@[paper_witness "Algorithm 2"]
alias algorithm_2_witness := exists_sdaSetting

/-- The mean square bound for the iterates, from any start. -/
@[paper_result "Theorem 9" (verdict := partialProof) (severity := minor)]
alias thm_9_iterates := integral_sq_dist_le
/-- The mean square bound for the averages. The bound with high probability is not formalized; as
printed, its `G` has two meanings. -/
@[paper_result "Theorem 9" (verdict := partialProof) (severity := minor)]
alias thm_9_averages := integral_sq_dist_average_le
/-- Both bounds in a two-buyer market with independent uniform items. -/
@[paper_witness "Theorem 9"]
alias thm_9_witness := integral_sq_dist_witness

/-! ### Section 6: quasilinear utilities -/

/-- Quasilinear demand. -/
@[paper_result "Section 6 (QLME)" (verdict := corrected) (severity := nit) (scope := definition)]
alias sec_6_demand := qlDemand
/-- Quasilinear equilibrium, with the supply constraint that the paper omits. -/
@[paper_result "Section 6 (QLME)" (verdict := corrected) (severity := nit) (scope := definition)]
alias sec_6_qlme := IsQLEquilibrium
/-- Without it, buyers can hold more items than there are. -/
@[paper_result "Section 6 (QLME)" (verdict := corrected) (severity := nit) (scope := definition)]
alias sec_6_qlme_counterexample := printed_qlme_not_feasible

/-- The primal objective. -/
@[paper_result "Programs (P_QLEG) and (D_QLEG)" (verdict := asStated) (scope := definition)]
alias p_qleg_obj := qlPrimalObj
/-- Solutions of the primal. -/
@[paper_result "Programs (P_QLEG) and (D_QLEG)" (verdict := asStated) (scope := definition)]
alias p_qleg := IsQLPrimalOptimal
/-- Solutions of the dual. -/
@[paper_result "Programs (P_QLEG) and (D_QLEG)" (verdict := asStated) (scope := definition)]
alias d_qleg := IsQLDualOptimal

/-- (a) The primal has a pure solution. -/
@[paper_result "Theorem 10" (verdict := corrected) (severity := minor)]
alias thm_10_a := exists_isQLPrimalOptimal_pure
/-- (b) The dual has a solution, with unique multipliers and prices. -/
@[paper_result "Theorem 10" (verdict := corrected) (severity := minor)]
alias thm_10_b := exists_qlDual_unique
/-- (c) Optimality is equivalent to the KKT conditions with `⟨v_i, x_i⟩ + δ_i = B_i / β_i`. -/
@[paper_result "Theorem 10" (verdict := corrected) (severity := minor)]
alias thm_10_c := isQLOptimal_iff_isQLKKT
/-- (c) The printed conditions, which lack that equation, do not imply optimality. -/
@[paper_result "Theorem 10" (verdict := corrected) (severity := minor)]
alias thm_10_c_counterexample := printed_kkt_not_optimal
/-- (d) Equilibria are the optimal solutions. -/
@[paper_result "Theorem 10" (verdict := corrected) (severity := minor)]
alias thm_10_d := isQLEquilibrium_iff_isQLOptimal

/-- `B_i / β_i ≤ v_i(Θ) + B_i`, and the lower bound on `β_i`. -/
@[paper_result "Section 6 (bounds)" (verdict := corrected) (severity := nit)]
alias sec_6_bounds := IsQLKKT.multiplier_bounds
/-- The bound `1 + B_i` needs `v_i(Θ) ≤ 1`. -/
@[paper_result "Section 6 (bounds)" (verdict := corrected) (severity := nit)]
alias sec_6_bounds_counterexample := qlBound_counterexample

/-- Cited from Dvoretzky, Wald, and Wolfowitz. The case the paper uses is proved under Lemma 1. -/
paper_not_formalized "Lemma EC.1" (scope := cited)

end ExperimentLib.GaoKroer.Paper
