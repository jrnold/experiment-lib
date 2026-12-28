/-
Index of Doudchenko, Zhang, Zhao, Drynkin, Airoldi, Mirrokni, and Pouget-Abadie, "Causal inference
with bipartite designs: A generalized propensity score approach" (arXiv:2010.02108v4), by the
paper's numbering. `docs/notes/doudchenko-gps-proof-check.md` gives the findings.

The generalized propensity score is read as the probability `Pr(E = e | W)` (the paper's proofs
and example use it so; Definition 1 says "density"). Theorems 2 and 3 need positivity, which the
paper leaves implicit; the Section 3.3.2 variance bound needs uncorrelated summands; and
Propositions 1 and 2 need each unit's potential outcomes independent of every unit's exposure,
not only its own.

Not formalized: Theorems 4 and 6 (bootstrap and sandwich confidence intervals, asymptotic, with
regularity conditions given only as a sketch) and Assumptions 3 and 4, which serve only them.
-/
module

public import ExperimentLib.Papers.DoudchenkoEtAl.Positivity
public import ExperimentLib.Papers.DoudchenkoEtAl.Naive
public import ExperimentLib.Papers.DoudchenkoEtAl.Variance
public import ExperimentLib.Papers.DoudchenkoEtAl.Bootstrap
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib.DoudchenkoEtAl.Paper

open ExperimentLib.ResultsIndex

@[paper_metadata] def metadata : PaperMeta where
  title := "Causal inference with bipartite designs: A generalized propensity score approach"
  authors := ["Nick Doudchenko", "Minzhengxiong Zhang", "Evgeni Drynkin", "Edoardo M. Airoldi",
    "Vahab Mirrokni", "Jean Pouget-Abadie"]
  arxiv := "2010.02108"
  arxivVersion := 4
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/doudchenko-gps-proof-check.md"
  folders := ["ExperimentLib/Papers/DoudchenkoEtAl"]
  source := .latex
  review := .rederivation

/-! ### Section 2: assumptions and the generalized propensity score -/

/-- Assumption 0: the network weights are independent of the treatment assignment. -/
@[paper_result "Assumption 0" (verdict := asStated) (scope := definition)]
alias assumption_0 := ExperimentLib.DoudchenkoEtAl.FixedNetworkWeights
/-- Assumption 1 (strong unconfoundedness): `E ⊥ {Y(e)}_e | W`. -/
@[paper_result "Assumption 1" (verdict := asStated) (scope := definition)]
alias assumption_1 := ExperimentLib.DoudchenkoEtAl.StrongUnconfoundedness
/-- Assumption 2 (weak unconfoundedness): `Y(e) ⊥ 1{E = e} | W` for each `e`. -/
@[paper_result "Assumption 2" (verdict := asStated) (scope := definition)]
alias assumption_2 := ExperimentLib.DoudchenkoEtAl.WeakUnconfoundedness
/-- Definition 1, read as `r(e, W) = Pr(E = e | W)`; the paper's "density" does not match its
proofs or example. -/
@[paper_result "Definition 1" (verdict := asStated) (severity := minor) (scope := definition)]
alias definition_1 := ExperimentLib.DoudchenkoEtAl.gps

/-! ### Section 3: balancing and unconfoundedness given the GPS -/

/-- Lemma 1: the GPS is a balancing score, `1{E = e} ⊥ W | r(e, W)`. -/
@[paper_result "Lemma 1" (verdict := asStated)]
alias lemma_1 := ExperimentLib.DoudchenkoEtAl.lemma_1
/-- Lemma 2: weak unconfoundedness given `W` passes to the GPS. -/
@[paper_result "Lemma 2" (verdict := asStated)]
alias lemma_2 := ExperimentLib.DoudchenkoEtAl.lemma_2
/-- Theorem 1 (i): `E[1{E = e} Y | r] = r · E[Y(e) | r]`. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_i := ExperimentLib.DoudchenkoEtAl.thm_1_i
/-- Theorem 1 (i), ratio form: `E[Y | E = e, r] = E[Y(e) | r]` where `r > 0`. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_i_ratio := ExperimentLib.DoudchenkoEtAl.thm_1_i_ratio
/-- Theorem 1 (ii): averaging `E[Y(e) | r(e, W)]` gives `μ(e)`. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_ii := ExperimentLib.DoudchenkoEtAl.thm_1_ii
/-- Theorem 2 without positivity: the weighted mean recovers `E[Y(e); r > 0]`, not `μ(e)`. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_general := ExperimentLib.DoudchenkoEtAl.integral_ipw_eq_setIntegral_pos
/-- Theorem 2 repaired: with `r ≥ δ > 0`, `E[1{E = e} Y / r(e, W)] = μ(e)`. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_repair := ExperimentLib.DoudchenkoEtAl.thm_2_repair
/-- Theorem 2 fails without positivity, under weak unconfoundedness (Assumption 2). -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_counterexample := ExperimentLib.DoudchenkoEtAl.Positivity.thm_2_counterexample
/-- Lemma 3: the GPS of the GPS is the GPS. -/
@[paper_result "Lemma 3" (verdict := asStated)]
alias lemma_3 := ExperimentLib.DoudchenkoEtAl.lemma_3
/-- Theorem 3 without positivity: the doubly robust form recovers `E[Y(e); r > 0]`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := moderate)]
alias thm_3_general := ExperimentLib.DoudchenkoEtAl.integral_dd_eq_setIntegral_pos
/-- Theorem 3 repaired: with `r ≥ δ > 0` the estimating equation identifies `μ(e)`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := moderate)]
alias thm_3_repair := ExperimentLib.DoudchenkoEtAl.thm_3_repair
/-- Theorem 3 fails without positivity, under weak unconfoundedness (Assumption 2). -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := moderate)]
alias thm_3_counterexample := ExperimentLib.DoudchenkoEtAl.Positivity.thm_3_counterexample

/-! ### Section 3.3.2: the variance bound -/

/-- The bound `Var(μ̂(e)) ≤ M² Pr(E = e)/(n δ²)` holds under the appendix's uncorrelated
summands. -/
@[paper_result "Section 3.3.2 variance upper bound" (verdict := corrected) (severity := moderate)]
alias variance_bound_repair := ExperimentLib.DoudchenkoEtAl.variance_bound_repair
/-- The cruder bound `M²/(n δ²)`, under the same hypothesis. -/
@[paper_result "Section 3.3.2 variance upper bound" (verdict := corrected) (severity := moderate)]
alias variance_bound_repair_simple := ExperimentLib.DoudchenkoEtAl.variance_bound_repair_simple
/-- Both bounds fail when five outcome units share one diversion unit. -/
@[paper_result "Section 3.3.2 variance upper bound" (verdict := corrected) (severity := moderate)]
alias variance_bound_counterexample := ExperimentLib.DoudchenkoEtAl.variance_bound_counterexample

/-! ### Section 5: the linear model -/

/-- Model (5)'s error covariance is `σ_ε² I + σ_γ² W Wᵀ`. -/
@[paper_result "Theorem 5" (verdict := partialProof) (severity := minor)]
alias thm_5_error_cov := ExperimentLib.DoudchenkoEtAl.cov_error
/-- Theorem 5, first display, exact at each `N`: `Cov(√N (β̂ - β)) = σ_ε² Q⁻¹ +
σ_γ² Q⁻¹ Q_{ΦW} Q⁻¹`. The bootstrap claim is not formalized; its HC0 target differs from the
printed formula unless `‖Wᵢ‖²` is uncorrelated with `Φᵢ Φᵢᵀ` (for example, equal row norms;
mirror test). -/
@[paper_result "Theorem 5" (verdict := partialProof) (severity := minor)]
alias thm_5_cov := ExperimentLib.DoudchenkoEtAl.thm_5_cov

/-- Theorem 4 (bootstrap intervals under model (4)): asymptotic, with regularity conditions
given only as a sketch. PaperLib's bootstrap CLTs cover i.i.d. observations; the paper's rows are
independent but not identically distributed given `(E, W)`, and the parametric bootstrap needs a
separate argument. -/
paper_not_formalized "Theorem 4"

/-- Theorem 6 (sandwich intervals under model (5)): asymptotic, as Theorem 4; the proof's
quadratic-form variance step is incomplete for non-Gaussian errors (mirror test). -/
paper_not_formalized "Theorem 6" (severity := minor)

/-- Assumption 3: a regularity condition used only by the limit statements of Theorems 4 to 6. -/
paper_not_formalized "Assumption 3" (scope := definition)

/-- Assumption 4: a regularity condition used only by the limit statements of Theorems 4 to 6. -/
paper_not_formalized "Assumption 4" (scope := definition)

/-! ### Appendix: naive estimators -/

/-- Proposition 1 is false: the naive mean is biased under Assumptions 0 and 2 when outcomes
depend on other units' exposures. -/
@[paper_result "Proposition 1" (verdict := falseCounterexample) (severity := moderate)]
alias prop_1_counterexample := ExperimentLib.DoudchenkoEtAl.Naive.prop_1_counterexample
/-- Proposition 2 is false: the naive regression slope is biased under Assumptions 0, 1, and 2. -/
@[paper_result "Proposition 2" (verdict := falseCounterexample) (severity := moderate)]
alias prop_2_counterexample := ExperimentLib.DoudchenkoEtAl.Naive.prop_2_counterexample

end ExperimentLib.DoudchenkoEtAl.Paper
