module

public import ExperimentLib.Economics.Market.BudgetSplit

/-!
# Deprecated names for Liao and Kroer (2023)

Deprecated aliases at the old `ExperimentLib.LiaoKroer` names of the declarations that moved to
`ExperimentLib/Economics/Market/`: to `EisenbergGale.lean` (JRN-663), and to `Observed.lean` and
`BudgetSplit.lean` when the long version of the paper needed them. Nothing in the library imports
this file; it keeps the old names available to code outside it until the next cleanup.
-/

@[expose] public section

namespace ExperimentLib.LiaoKroer

@[deprecated (since := "2026-12-17")]
alias itemUtility := ExperimentLib.Economics.itemUtility
@[deprecated (since := "2026-12-17")]
alias leftover := ExperimentLib.Economics.leftover
@[deprecated (since := "2026-12-17")]
alias utility := ExperimentLib.Economics.utility
@[deprecated (since := "2026-12-17")]
alias bundleUtility := ExperimentLib.Economics.bundleUtility
@[deprecated (since := "2026-12-17")]
alias egObjective := ExperimentLib.Economics.egObjective
@[deprecated (since := "2026-12-17")]
alias spend_eq_mul_itemUtility := ExperimentLib.Economics.spend_eq_mul_itemUtility
@[deprecated (since := "2026-12-17")]
alias utility_eq_div := ExperimentLib.Economics.utility_eq_div
@[deprecated (since := "2026-12-17")]
alias sub_one_mul_leftover := ExperimentLib.Economics.sub_one_mul_leftover
@[deprecated (since := "2026-12-17")]
alias first_order_condition := ExperimentLib.Economics.first_order_condition
@[deprecated (since := "2026-12-17")]
alias SCS := ExperimentLib.Economics.SCS
@[deprecated (since := "2026-12-17")]
alias revenue_eq_sum_budget_sub_leftover :=
  ExperimentLib.Economics.revenue_eq_sum_budget_sub_leftover
@[deprecated (since := "2026-12-17")]
alias revenue_eq_sum_budget_of_paced := ExperimentLib.Economics.revenue_eq_sum_budget_of_paced
@[deprecated (since := "2026-12-17")]
alias revenue_eq_sum_mul_itemUtility := ExperimentLib.Economics.revenue_eq_sum_mul_itemUtility
@[deprecated (since := "2026-12-17")]
alias auctionPrice_mul := ExperimentLib.Economics.auctionPrice_mul
@[deprecated (since := "2026-12-17")]
alias auctionRevenue_mul := ExperimentLib.Economics.auctionRevenue_mul
@[deprecated (since := "2026-12-17")]
alias buyer_satisfaction := ExperimentLib.Economics.buyer_satisfaction
@[deprecated (since := "2026-12-17")]
alias sum_mul_itemUtility_le_revenue := ExperimentLib.Economics.sum_mul_itemUtility_le_revenue
@[deprecated (since := "2026-12-17")]
alias egObjective_sub_ge := ExperimentLib.Economics.egObjective_sub_ge
@[deprecated (since := "2026-12-17")]
alias egObjective_le := ExperimentLib.Economics.egObjective_le
@[deprecated (since := "2026-12-17")]
alias beta_unique := ExperimentLib.Economics.beta_unique
@[deprecated (since := "2026-12-17")]
alias auctionPrice_unique := ExperimentLib.Economics.auctionPrice_unique
@[deprecated (since := "2026-12-17")]
alias revenue_unique := ExperimentLib.Economics.revenue_unique
@[deprecated (since := "2026-12-17")]
alias utility_unique := ExperimentLib.Economics.utility_unique
@[deprecated (since := "2026-12-17")]
alias auctionPrice_scale := ExperimentLib.Economics.auctionPrice_scale
@[deprecated (since := "2026-12-17")]
alias auctionSpend_scale := ExperimentLib.Economics.auctionSpend_scale
@[deprecated (since := "2026-12-17")]
alias auctionRevenue_scale := ExperimentLib.Economics.auctionRevenue_scale
@[deprecated (since := "2026-12-17")]
alias isFPPE_scale := ExperimentLib.Economics.isFPPE_scale
@[deprecated (since := "2026-12-17")]
alias isFPPE_scale_iff := ExperimentLib.Economics.isFPPE_scale_iff
@[deprecated (since := "2026-12-17")]
alias NoTies := ExperimentLib.Economics.NoTies
@[deprecated (since := "2026-12-17")]
alias auctionPrice_eventually := ExperimentLib.Economics.auctionPrice_eventually
@[deprecated (since := "2026-12-17")]
alias egObjective_eventuallyEq := ExperimentLib.Economics.egObjective_eventuallyEq
@[deprecated (since := "2026-12-17")]
alias partialDeriv := ExperimentLib.Economics.partialDeriv
@[deprecated (since := "2026-12-17")]
alias tendsto_update := ExperimentLib.Economics.tendsto_update
@[deprecated (since := "2026-12-17")]
alias hasDerivAt_separable_line := ExperimentLib.Economics.hasDerivAt_separable_line
@[deprecated (since := "2026-12-17")]
alias hasDerivAt_egObjective_line := ExperimentLib.Economics.hasDerivAt_egObjective_line
@[deprecated (since := "2026-12-17")]
alias partialDeriv_egObjective := ExperimentLib.Economics.partialDeriv_egObjective
@[deprecated (since := "2026-12-17")]
alias partialDeriv_eventually := ExperimentLib.Economics.partialDeriv_eventually
@[deprecated (since := "2026-12-17")]
alias hasDerivAt_partialDeriv_egObjective :=
  ExperimentLib.Economics.hasDerivAt_partialDeriv_egObjective

/-! ### Moved to `Observed.lean` and `BudgetSplit.lean` -/

@[deprecated (since := "2026-12-27")]
alias IsObservedFPPE := ExperimentLib.Economics.IsObservedFPPE
@[deprecated (since := "2026-12-27")]
alias IsObservedFPPE.beta_pos := ExperimentLib.Economics.IsObservedFPPE.beta_pos
@[deprecated (since := "2026-12-27")]
alias isObservedFPPE_iff := ExperimentLib.Economics.isObservedFPPE_iff
@[deprecated (since := "2026-12-27")]
alias IsObservedFPPE.scale := ExperimentLib.Economics.IsObservedFPPE.scale
@[deprecated (since := "2026-12-27")]
alias isObservedFPPE_scale_budget_value := ExperimentLib.Economics.isObservedFPPE_scale_budget_value
@[deprecated (since := "2026-12-27")]
alias isObservedFPPE_scale_value_supply := ExperimentLib.Economics.isObservedFPPE_scale_value_supply
@[deprecated (since := "2026-12-27")]
alias not_isObservedFPPE_scale_value_supply_printed :=
  ExperimentLib.Economics.not_isObservedFPPE_scale_value_supply_printed
@[deprecated (since := "2026-12-27")]
alias budgetSplit_estimator_eq := ExperimentLib.Economics.budgetSplit_estimator_eq
@[deprecated (since := "2026-12-27")]
alias budgetSplit_estimator_eq_global := ExperimentLib.Economics.budgetSplit_estimator_eq_global
@[deprecated (since := "2026-12-27")]
alias budgetSplit_printed_estimator_eq := ExperimentLib.Economics.budgetSplit_printed_estimator_eq
@[deprecated (since := "2026-12-27")]
alias HasObservedRevenue := ExperimentLib.Economics.HasObservedRevenue
@[deprecated (since := "2026-12-27")]
alias oneBuyer_auctionPrice := ExperimentLib.Economics.oneBuyer_auctionPrice
@[deprecated (since := "2026-12-27")]
alias oneBuyer_hasObservedRevenue := ExperimentLib.Economics.oneBuyer_hasObservedRevenue
@[deprecated (since := "2026-12-27")]
alias printedEstimator_ne_effect := ExperimentLib.Economics.printedEstimator_ne_effect
@[deprecated (since := "2026-12-27")]
alias printedEstimator_ne_effect_half := ExperimentLib.Economics.printedEstimator_ne_effect_half

end ExperimentLib.LiaoKroer
