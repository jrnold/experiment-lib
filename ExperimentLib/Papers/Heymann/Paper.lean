/-
Index of Heymann, "Counterfactual simulations for large scale systems with burnout variables"
(arXiv:2509.04038v1, 2025), by the paper's numbering. Claims without a number are labeled by
section.
`docs/notes/heymann-proof-check.md` gives the findings and what is not formalized.
-/
module

public import ExperimentLib.Papers.Heymann.ManyCampaigns
public import ExperimentLib.Papers.Heymann.Witness
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib.Heymann.Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Counterfactual simulations for large scale systems with burnout variables"
  authors := ["Benjamin Heymann"]
  arxiv := "2509.04038"
  arxivVersion := 1
  source := .latex
  review := .rederivation
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/heymann-proof-check.md"
  folders := ["ExperimentLib/Papers/Heymann"]

/-! ### Section 3: the model -/

/-- The spend dynamics, as a recursion over the events. -/
@[paper_result "Section 3 (dynamics)" (verdict := asStated) (scope := definition)]
alias sec_3_dynamics := spend

/-- The share of the orders of the events, for sampling without replacement. -/
@[paper_result "Assumption 3.1" (verdict := asStated) (scope := definition)]
alias assumption_3_1 := orderProb

/-- Every contribution is below `C / N`. -/
@[paper_result "Assumption 3.2" (verdict := asStated) (scope := definition)]
alias assumption_3_2 := SmallContribution

/-- As printed, a bound on increases only. The main theorem is false with it. -/
@[paper_result "Assumption 3.3" (verdict := asStated) (severity := major) (scope := definition)]
alias assumption_3_3 := SmoothOn

/-- In the sequential simulation a campaign ends less than `C / N` above its budget. -/
@[paper_result "Section 3 (overspend)" (verdict := asStated)]
alias sec_3_overspend := spend_lt_budget_add

/-- "The smoothness assumption holds whenever `γ` is sufficiently large" is false for any `ε` below
1: a campaign that spends nothing can keep another one from spending. With a large `ε` every rule is
smooth, whatever `γ` is. -/
@[paper_result "Section 3 (large gamma)" (verdict := falseCounterexample) (severity := minor)]
alias sec_3_large_gamma := large_gamma_not_smooth

/-! ### Section 4: sequential simulation -/

/-- The paper's `S_T` is the cap of the first `T - 1` terms, not of all `T`. -/
@[paper_result "Section 4 (trivial algorithm)" (verdict := corrected) (severity := nit)]
alias sec_4_trivial := cappedSum_eq

/-- Two terms equal to 1 and a cap of 5. -/
@[paper_result "Section 4 (trivial algorithm)" (verdict := corrected) (severity := nit)]
alias sec_4_trivial_counterexample := cappedSum_index_counterexample

/-! ### Section 5: parallel simulation -/

/-- Runs of the algorithm, for every way of breaking ties. The printed floor can be negative, which
moves the algorithm backwards; here such a step processes no events. -/
@[paper_result "Algorithm 2" (verdict := corrected) (severity := minor) (scope := definition)]
alias algorithm_2 := ParRun

/-- The algorithm always has a run. -/
@[paper_result "Algorithm 2" (verdict := corrected) (severity := minor) (scope := definition)]
alias algorithm_2_exists := exists_parRun

/-- Proved for any block of positions, from Serfling's inequality. -/
@[paper_result "Lemma 5.1" (verdict := asStated)]
alias lemma_5_1 := orderProb_block_le

/-- False, for every small `t` and every order of the events: Assumption 3.3 does not bound how
much a campaign loses when another one stops. -/
@[paper_result "Theorem 5.2" (verdict := corrected) (severity := major)]
alias thm_5_2_counterexample := main_theorem_counterexample

/-- No other factor in front of the printed error terms helps. -/
@[paper_result "Theorem 5.2" (verdict := corrected) (severity := major)]
alias thm_5_2_any_factor := printed_bound_fails

/-- Smoothness in both directions is not enough: the errors `ε` of the campaigns add up, but the
printed bound counts `ε` once. -/
@[paper_result "Theorem 5.2" (verdict := corrected) (severity := major)]
alias thm_5_2_two_sided := two_sided_counterexample

/-- With smoothness in both directions and an `ε` term that grows with the number of campaigns. The
constants and the union bound are larger than printed. -/
@[paper_result "Theorem 5.2" (verdict := corrected) (severity := major)]
alias thm_5_2 := corrected_main_theorem

/-- At small `t` the printed probability is not positive. -/
@[paper_result "Theorem 5.2" (verdict := corrected) (severity := major)]
alias thm_5_2_small_t := printed_probability_nonpos

/-- The same market, with `D = 3`. -/
@[paper_result "Corollary 5.3" (verdict := corrected) (severity := major)]
alias cor_5_3_counterexample := corollary_counterexample

/-- No fixed factor in front of the printed error terms helps, even with smoothness in both
directions. -/
@[paper_result "Corollary 5.3" (verdict := corrected) (severity := major)]
alias cor_5_3_two_sided := two_sided_bound_fails

/-- With smoothness in both directions. The factors in front do not grow with the number `k` of
campaigns, but `ε` is multiplied by `(2 k + 1) k`. -/
@[paper_result "Corollary 5.3" (verdict := corrected) (severity := major)]
alias cor_5_3 := corrected_corollary

/-! ### Section 6: sort2aggregate -/

/-- True in the paper's model, where a campaign that never runs spends nothing and budgets are
positive. -/
@[paper_result "Section 6 (variational inequality)" (verdict := asStated) (severity := remark)]
alias sec_6_vi := complementarity_iff_vi

/-- Without that condition the equivalence fails. -/
@[paper_result "Section 6 (variational inequality)" (verdict := asStated) (severity := remark)]
alias sec_6_vi_condition := vi_not_complementarity

/-! ### Witnesses -/

/-- The sequential simulation of the counterexample. -/
@[paper_witness "Section 3 (dynamics)"]
alias witness_dynamics := spend_final

/-- The market of the counterexample satisfies it. -/
@[paper_witness "Assumption 3.3"]
alias witness_assumption_3_3 := cexRule_smoothOn

/-- A first-price auction with two campaigns. -/
@[paper_witness "Section 3 (overspend)"]
alias witness_overspend := spend_lt_budget_add_fpa

/-- Terms equal to 1 and a cap of 5. -/
@[paper_witness "Section 4 (trivial algorithm)"]
alias witness_sec_4 := cappedSum_eq_one

/-- A first-price auction with two campaigns. -/
@[paper_witness "Algorithm 2"]
alias witness_algorithm_2 := exists_parRun_fpa

/-- A first-price auction with two campaigns. -/
@[paper_witness "Lemma 5.1"]
alias witness_lemma_5_1 := orderProb_block_le_fpa

/-- A first-price auction with two campaigns. -/
@[paper_witness "Theorem 5.2"]
alias witness_thm_5_2 := corrected_main_theorem_fpa

/-- A first-price auction with two campaigns. -/
@[paper_witness "Corollary 5.3"]
alias witness_cor_5_3 := corrected_corollary_fpa

/-! ### Not formalized -/

/-- "Typically, in a first-price auction, we have `γ ≤ 1`." The witness `fpaRule_smoothTwo` is an
instance. -/
paper_not_formalized "Section 3 (first-price auctions)" (scope := imprecise)

/-- A remark on the number of evaluations, without a cost model. -/
paper_not_formalized "Section 5 (insights)" (scope := imprecise)

/-- The paper says that conditions for convergence are left for further work. The section's lattice
algorithm, said to converge by Tarski's theorem, is not specified. -/
paper_not_formalized "Section 6 (convergence of Algorithm 4)" (scope := imprecise)

/-- Expected computing times, without a cost model. -/
paper_not_formalized "Section 6 (computing time)" (scope := imprecise)

/-- Simulations and an experiment on Yahoo data. -/
paper_not_formalized "Section 7" (scope := noClaim)

end ExperimentLib.Heymann.Paper
