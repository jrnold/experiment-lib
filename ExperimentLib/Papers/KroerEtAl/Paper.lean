/-
Index of Kroer, Peysakhovich, Sodomka, and Stier-Moses, "Computing Large Market Equilibria Using
Abstractions" (arXiv:1901.06230v2, 2021; Operations Research 70, 2022), by the numbering of the
arXiv version. Results without a number are labeled by section.
`docs/notes/kroer-et-al-proof-check.md` gives the findings and what is not formalized.
-/
module

public import ExperimentLib.Papers.KroerEtAl.Appendix
public import ExperimentLib.Papers.KroerEtAl.Examples
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib.KroerEtAl.Paper

open ExperimentLib.ResultsIndex ExperimentLib.Economics.Fisher

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Computing Large Market Equilibria Using Abstractions"
  authors := ["Christian Kroer", "Alexander Peysakhovich", "Eric Sodomka",
    "Nicolas E. Stier-Moses"]
  arxiv := "1901.06230"
  arxivVersion := 2
  venue := "Operations Research 70(1), 329-351 (2022)"
  doi := "10.1287/opre.2021.2163"
  source := .latex
  review := .rederivation
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/kroer-et-al-proof-check.md"
  folders := ["ExperimentLib/Papers/KroerEtAl"]

/-! ### Section 3: Fisher markets -/

/-- The supply-aware demand. -/
@[paper_result "Definition 1" (verdict := asStated) (scope := definition)]
alias def_1 := demand

/-- Market equilibrium: nonnegative prices, demanded bundles, and a full allocation. -/
@[paper_result "Definition 2" (verdict := asStated) (scope := definition)]
alias def_2 := IsEquilibrium

/-- The Eisenberg–Gale program has a solution. -/
@[paper_result "Section 3 (Eisenberg-Gale program)" (verdict := asStated) (scope := cited)]
alias sec_3_eg_exists := exists_isEGOptimal
/-- Its solutions are equilibria, also when buyers ignore the supply. -/
@[paper_result "Section 3 (Eisenberg-Gale program)" (verdict := asStated) (scope := cited)]
alias sec_3_eg_isWalrasian := IsEGOptimal.isWalrasian
/-- An equilibrium without supply caps is an equilibrium of Definition 2. -/
@[paper_result "Section 3 (Eisenberg-Gale program)" (verdict := asStated) (scope := cited)]
alias sec_3_walrasian_isEquilibrium := IsWalrasian.isEquilibrium
/-- Every equilibrium without supply caps solves the program. -/
@[paper_result "Section 3 (Eisenberg-Gale program)" (verdict := asStated) (scope := cited)]
alias sec_3_walrasian_isEGOptimal := IsWalrasian.isEGOptimal
/-- All items a buyer holds give the same value per unit of money. -/
@[paper_result "Section 3 (Eisenberg-Gale program)" (verdict := asStated) (scope := cited)]
alias sec_3_bang_per_buck := IsWalrasian.value_div_price_eq
/-- The utilities are unique. -/
@[paper_result "Section 3 (Eisenberg-Gale program)" (verdict := asStated) (scope := cited)]
alias sec_3_utilities_unique := IsEGOptimal.value_eq
/-- The prices are unique. -/
@[paper_result "Section 3 (Eisenberg-Gale program)" (verdict := asStated) (scope := cited)]
alias sec_3_prices_unique := IsWalrasian.price_eq

/-- A market with two equilibria of Definition 2 that differ in prices and utilities. -/
@[paper_result "Section 3 (multiple equilibria)" (verdict := asStated)]
alias sec_3_multiple := multiple_equilibria

/-! ### Section 4: bounds under abstraction -/

/-- `‖ΔV‖_{1,∞}`, the largest `ℓ₁` error of a buyer's values. -/
@[paper_result "Definition 3" (verdict := asStated) (scope := definition)]
alias def_3 := normError

/-- Per-buyer LQFS properties. The minimum over an empty group, which the paper uses for envy, is
read as zero. -/
@[paper_result "Definition 4" (verdict := asStated) (scope := definition)]
alias def_4_perBuyer := IsPerBuyerLQFS
/-- Global LQFS properties. -/
@[paper_result "Definition 4" (verdict := asStated) (scope := definition)]
alias def_4_global := IsGlobalLQFS

/-- Per-buyer properties: true as printed. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := nit)]
alias thm_1_perBuyer := PerBuyer.holds_of_holds
/-- Global properties, with the weight `wᵢ` in place of the printed `w₁`. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := nit)]
alias thm_1_global := Global.holds_of_holds
/-- With the printed weight `w₁` the global bound fails. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := nit)]
alias thm_1_counterexample := global_printed_weight_counterexample

/-- With divisible items the maximin share is the value of `1/n` of every item. -/
@[paper_result "Section 4.2 (MMS and the proportional share)" (verdict := asStated)]
alias sec_4_2_mms := mms_eq_proportional

/-- Equilibria without supply caps are Pareto optimal. -/
@[paper_result "Section 4.2 (Pareto optimality)" (verdict := corrected) (severity := moderate)]
alias sec_4_2_pareto := IsWalrasian.value_eq_of_le
/-- Equilibria of Definition 2 have no strong Pareto improvement, as claimed. -/
@[paper_result "Section 4.2 (Pareto optimality)" (verdict := corrected) (severity := moderate)]
alias sec_4_2_strong := IsEquilibriumOn.exists_util_le
/-- An equilibrium of Definition 2 can have a Pareto improvement. -/
@[paper_result "Section 4.2 (Pareto optimality)" (verdict := corrected) (severity := moderate)]
alias sec_4_2_pareto_counterexample := equilibrium_not_pareto

/-- Equilibria without supply caps maximize welfare with the inverse bang-per-buck weights. -/
@[paper_result "Section 4.2 (Negishi weights)" (verdict := corrected) (severity := moderate)]
alias sec_4_2_negishi := walrasian_negishi
/-- For an equilibrium of Definition 2 there may be no positive welfare weights. -/
@[paper_result "Section 4.2 (Negishi weights)" (verdict := corrected) (severity := moderate)]
alias sec_4_2_negishi_counterexample := equilibrium_no_negishi_weights

/-- Zero regret is a per-buyer LQFS property. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_regret := isPerBuyerLQFS_regret
/-- So is zero envy. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_envy := isPerBuyerLQFS_envy
/-- So is getting the maximin share. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_mms := isPerBuyerLQFS_mms
/-- So is getting the proportional share. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_proportional := isPerBuyerLQFS_proportional
/-- So is the absence of strong Pareto improvements. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_pareto := isPerBuyerLQFS_pareto
/-- Weighted welfare maximization is a global LQFS property. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_welfare := isGlobalLQFS_welfare

/-- Regret and strong Pareto improvements are bounded for all budgets, envy and the MMS gap when
budgets are equal. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := moderate)]
alias thm_3 := metric_bounds_linear
/-- With unequal budgets envy and the MMS gap can be positive although `V = V̂`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := moderate)]
alias thm_3_counterexample := envy_mms_unequal_budgets

/-- For any nonnegative weights for which `X̂` maximizes welfare under `V̂`. -/
@[paper_result "Theorem 4" (verdict := asStated)]
alias thm_4 := welfare_bound
/-- For the inverse bang-per-buck weights of an Eisenberg–Gale solution. -/
@[paper_result "Theorem 4" (verdict := asStated)]
alias thm_4_eg := welfare_bound_eg

/-- The bounds of Theorem 3 with bundles restricted to any set; envy and the MMS gap again need
equal budgets. The other results of Section 4 are not restated for this setting. -/
@[paper_result "Section 4 (indivisible goods)" (verdict := partialProof) (severity := moderate)]
alias sec_4_indivisible := indivisible_bounds

/-- With equal budgets, the equilibrium allocations without supply caps are the maximizers of Nash
welfare. -/
@[paper_result "Section 4.3 (equilibria and NSW)" (verdict := corrected) (severity := moderate)]
alias sec_4_3_nsw := exists_isWalrasian_iff_prod_max
/-- An equilibrium of Definition 2 need not maximize Nash welfare. -/
@[paper_result "Section 4.3 (equilibria and NSW)" (verdict := corrected) (severity := moderate)]
alias sec_4_3_nsw_counterexample := equilibrium_not_nsw_max

/-- With equal budgets, and with a second factor for the error at `X̂`. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := major)]
alias thm_5 := nsw_le_true
/-- With equal budgets the printed bound holds if `NSW(X̂)` uses the approximate values. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := major)]
alias thm_5_approx := nsw_le_approx
/-- With unequal budgets that bound holds for the budget-weighted Nash welfare. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := major)]
alias thm_5_budget := nsw_le_approx_budget
/-- With Nash welfare as defined, under the true values, the printed bound can read `1 ≤ 0`. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := major)]
alias thm_5_counterexample_true := nsw_true_values_counterexample
/-- With unequal budgets it fails also when `NSW(X̂)` uses the approximate values. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := major)]
alias thm_5_counterexample_budgets := nsw_unequal_budgets_counterexample

/-- The printed equilibrium is not unique, and splitting item 3 instead of item 2 gains `1/2 − ε/2`
(printed `1/2 − ε`). -/
@[paper_result "Section 4.3 (Pareto gap example)" (verdict := corrected) (severity := minor)]
alias sec_4_3_paretoGap := paretoGap_example

/-- Envy, regret, and every buyer's gain equal `mε`, for every rotation of the blocks. (The MMS gap
is only `mε/n` here; the paper does not claim otherwise.) -/
@[paper_result "Example 1" (verdict := asStated)]
alias example_1 := tightness

/-! ### Section 5: abstractions in practice -/

/-- The chain of norm inequalities. -/
@[paper_result "Section 5 (Frobenius bound)" (verdict := asStated)]
alias sec_5_frobenius := frobenius_bound

/-- The sum runs over the singular values after the first `k`. -/
@[paper_result "Section 5 (low-rank error)" (verdict := corrected) (severity := nit)
  (scope := cited)]
alias sec_5_lowRank := lowRank_error
/-- Started at the `k`-th singular value, as printed, the sum is too large. -/
@[paper_result "Section 5 (low-rank error)" (verdict := corrected) (severity := nit)
  (scope := cited)]
alias sec_5_lowRank_counterexample := lowRank_printed_index_counterexample

/-- The proportional lift is a full allocation. -/
@[paper_result "Section 5.2 (proportional lift)" (verdict := corrected) (severity := moderate)]
alias sec_5_2_full := lift_full
/-- If the representative equilibrium has no supply caps, its lift is an equilibrium of the
approximate market. -/
@[paper_result "Section 5.2 (proportional lift)" (verdict := corrected) (severity := moderate)]
alias sec_5_2_lift := lift_isWalrasian
/-- The bounds of Theorem 3 then apply to the lift. -/
@[paper_result "Section 5.2 (proportional lift)" (verdict := corrected) (severity := moderate)]
alias sec_5_2_bounds := lift_bounds
/-- For an equilibrium of Definition 2 the lift can have positive regret with an exact
approximation. -/
@[paper_result "Section 5.2 (proportional lift)" (verdict := corrected) (severity := moderate)]
alias sec_5_2_counterexample := lift_counterexample

/-- Local lifts, with nonnegative bundles. -/
@[paper_result "Definition 5" (verdict := asStated) (scope := definition)]
alias def_5 := IsLocalLift

/-- Buyers 2 and 3 get a quarter of every item; local lifts give them at most half together. -/
@[paper_result "Example 2" (verdict := asStated)]
alias example_2 := localLift_example

/-- The program with budget weights yields an equilibrium of every local market, if representatives
receive only items that one of their buyers values. -/
@[paper_result "Section 5.2 (RRME and local equilibria)" (verdict := corrected)
  (severity := minor)]
alias sec_5_2_program := exists_isWalrasian_of_program
/-- With a common budget the printed program has the same solutions. -/
@[paper_result "Section 5.2 (RRME and local equilibria)" (verdict := corrected)
  (severity := minor)]
alias sec_5_2_program_const := isEGOptimal_const_iff
/-- With budgets 2 and 1 the solution of the printed program is not an equilibrium allocation. -/
@[paper_result "Section 5.2 (RRME and local equilibria)" (verdict := corrected)
  (severity := minor)]
alias sec_5_2_program_counterexample := rrme_program_counterexample

/-- True for Nash welfare with the budgets as exponents, and for local equilibria without supply
caps in the demand. -/
@[paper_result "Section 5.2 (RRME and NSW)" (verdict := corrected) (severity := moderate)]
alias sec_5_2_nsw := isMax_budgetNsw_iff_rrme
/-- With budgets 2 and 1 the RRME does not maximize the unweighted product. -/
@[paper_result "Section 5.2 (RRME and NSW)" (verdict := corrected) (severity := moderate)]
alias sec_5_2_nsw_counterexample := rrme_not_nsw_max
/-- With equal budgets it can fail too, if demand in the local market is supply-aware. -/
@[paper_result "Section 5.2 (RRME and NSW)" (verdict := corrected) (severity := moderate)]
alias sec_5_2_nsw_counterexample_caps := rrme_supplyAware_not_nsw_max

/-- True for local market equilibria with the original budgets, as in the proof. For the printed
program, which omits the budgets, it fails (`rrme_program_counterexample`). -/
@[paper_result "Theorem 6" (verdict := asStated) (severity := minor)]
alias thm_6 := rrme_improves
/-- The step behind it: every buyer gets at least the value of the proportional lift. -/
@[paper_result "Theorem 6" (verdict := asStated) (severity := minor)]
alias thm_6_step := rrme_value_ge

/-- The recursive lift creates envy `ε`. -/
@[paper_result "Example 3" (verdict := asStated)]
alias example_3 := envy_example

/-- Equilibrium allocations can jump, so allocations need not be close when `‖ΔV‖` is small.
Continuity of the prices, also claimed, is not formalized. -/
@[paper_result "Remark 1" (verdict := falseCounterexample) (severity := minor)]
alias remark_1 := allocation_not_continuous

/-! ### Appendix -/

/-- The error is `(∑ |A_ij|) ‖ΔV‖_{1,∞}`. -/
@[paper_result "Appendix A.1 (linear properties)" (verdict := corrected) (severity := minor)]
alias app_A_1 := linear_property_bound
/-- The printed error holds for nonnegative coefficients. -/
@[paper_result "Appendix A.1 (linear properties)" (verdict := corrected) (severity := minor)]
alias app_A_1_nonneg := linear_property_bound_nonneg
/-- Equitability can be violated by twice the printed error. -/
@[paper_result "Appendix A.1 (linear properties)" (verdict := corrected) (severity := minor)]
alias app_A_1_counterexample := equitability_counterexample

/-- The bounds on equilibria, `‖K‖ = √n`, and the largest squared norms `D_x` and `D_p` (the text
calls them norms). -/
@[paper_result "Appendix A.4 (norms and diameters)" (verdict := asStated) (severity := nit)]
alias app_A_4_constants := primalDual_constants

/-- The gradient is Lipschitz with constant `max Bᵢ ‖vᵢ‖₂² / MMSᵢ²`. -/
@[paper_result "Appendix A.4 (gradient bound)" (verdict := corrected) (severity := moderate)]
alias app_A_4_gradient := gradient_lipschitz
/-- The function bounded there is the gradient of the objective. -/
@[paper_result "Appendix A.4 (gradient bound)" (verdict := corrected) (severity := moderate)]
alias app_A_4_isGradient := hasDerivAt_gradEG
/-- The printed constant is too small in a market with two buyers and one item. -/
@[paper_result "Appendix A.4 (gradient bound)" (verdict := corrected) (severity := moderate)]
alias app_A_4_counterexample := gradient_counterexample

/-- Regret and strong Pareto improvements are bounded for all budgets, envy, the MMS gap, and the
shortfall from the proportional share when budgets are equal; for any value `q` of leftover money,
with `q = 1` the quasi-linear market. -/
@[paper_result "Theorem 7" (verdict := corrected) (severity := moderate)]
alias thm_7 := metric_bounds
/-- Weighted welfare is preserved, for any `q`. -/
@[paper_result "Theorem 7" (verdict := corrected) (severity := moderate)]
alias thm_7_welfare := welfare_bound
/-- The first claim, that the properties are LQFS, is proved for any `q` under Theorem 2. This is
the case of regret. -/
@[paper_result "Theorem 7" (verdict := corrected) (severity := moderate)]
alias thm_7_regret := isPerBuyerLQFS_regret
/-- Envy is LQFS. -/
@[paper_result "Theorem 7" (verdict := corrected) (severity := moderate)]
alias thm_7_envy := isPerBuyerLQFS_envy
/-- The maximin share is LQFS. -/
@[paper_result "Theorem 7" (verdict := corrected) (severity := moderate)]
alias thm_7_mms := isPerBuyerLQFS_mms
/-- The proportional share is LQFS. -/
@[paper_result "Theorem 7" (verdict := corrected) (severity := moderate)]
alias thm_7_proportional := isPerBuyerLQFS_proportional
/-- Strong Pareto improvement is LQFS. -/
@[paper_result "Theorem 7" (verdict := corrected) (severity := moderate)]
alias thm_7_pareto := isPerBuyerLQFS_pareto
/-- Weighted welfare maximization is LQFS. -/
@[paper_result "Theorem 7" (verdict := corrected) (severity := moderate)]
alias thm_7_isGlobal := isGlobalLQFS_welfare
/-- With unequal budgets envy and the MMS gap can be positive although `V = V̂`. -/
@[paper_result "Theorem 7" (verdict := corrected) (severity := moderate)]
alias thm_7_counterexample := envy_mms_unequal_budgets

/-! ### Not formalized -/

/-- A normalization. The bounds of Section 4 are stated for unit supplies. -/
paper_not_formalized "Section 4 (unit supplies)" (scope := definition)

/-- The rate follows from the saddle-point theorem of Chambolle and Pock with the constants of this
appendix. The printed Lipschitz constant is wrong, and with the correct one the simplified rate
fails to follow in the worst case. -/
paper_not_formalized "Appendix A.4 (convergence rate)" (severity := moderate)

/-- Informal results "under mild assumptions". Result 2 states as a residual rate what the appendix
derives as a running time. -/
paper_not_formalized "Results 2 and 3 (convergence, informal)" (severity := minor)
  (scope := imprecise)

end ExperimentLib.KroerEtAl.Paper
