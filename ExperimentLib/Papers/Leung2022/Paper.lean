/-
Index of Leung, "Rate-optimal cluster-randomized designs for spatial interference" (arXiv:2111.04219v4;
Annals of Statistics 50(5)), by the paper's numbering. Each numbered result and remark with Lean
content has an alias pointing to the Lean result that formalizes it. Where the printed statement
is wrong, the alias names the counterexample and the repair; `docs/notes/leung-proof-check.md`
gives the verdicts and severities.

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`). `bias_expHat_linB` (the exact
bias of the exposure estimator, generalizing `BiasReduction`) is new and has no paper label.
-/
module

public import ExperimentLib.Papers.Leung2022.LeungWitness
public import ExperimentLib.Papers.Leung2022.LeungGridCLT
public import ExperimentLib.Papers.Leung2022.LeungRemarks
public import ExperimentLib.Papers.Leung2022.LeungLowerBound
public import ExperimentLib.Papers.Leung2022.LeungSuperpopMixing
public import ExperimentLib.Papers.Leung2022.LeungSuperpopReach
public import ExperimentLib.Papers.Leung2022.LeungLemmaB1
public import ExperimentLib.Papers.Leung2022.WitnessSuperpopMixing
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace Leung
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Rate-optimal cluster-randomized designs for spatial interference"
  authors := ["Michael P. Leung"]
  arxiv := "2111.04219"
  arxivVersion := 4
  venue := some "The Annals of Statistics 50(5), 3064–3087 (2022)"
  doi := some "10.1214/22-AOS2224"
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/leung-proof-check.md"
  folders := ["ExperimentLib/Papers/Leung2022"]

/-! ### Sections 2 and 3: assumptions, bias and variance -/

/-- Proposition 1: Cliff–Ord interference satisfies Assumption 3. -/
@[paper_result "Proposition 1" (verdict := asStated)]
alias prop_1 := interference_cliffOrd
/-- Proposition 1: the power-law rate is summable for `γ > 2`. -/
@[paper_result "Proposition 1" (verdict := asStated)]
alias prop_1_summable := summable_rate
/-- Remark 3: a unit's exposure cells meet at most 4 clusters. -/
@[paper_result "Remark 3" (verdict := asStated)]
alias remark_3_cells := card_cells_near_le_four
/-- Remark 3: the treated-exposure probability. -/
@[paper_result "Remark 3" (verdict := asStated)]
alias remark_3_E_T1 := E_T1
/-- Remark 3: the control-exposure probability. -/
@[paper_result "Remark 3" (verdict := asStated)]
alias remark_3_E_T0 := E_T0

/-- Theorem 1, bias `≲ ψ(rₙ/2)`: the finite-sample bound. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_bias := abs_bias_expHat_le
/-- Theorem 1, variance `≲ 1/mₙ`: the finite-sample bound. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_var := var_expHat_le
/-- Theorem 1, explicit on the grid. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1 := expHat_bias_var_le
/-- Theorem 1 as a rate. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_rate := rate_of_bound

/-- Section 3.2: the worst-case mean squared error lower bound. -/
@[paper_result "Section 3.2" (verdict := asStated)]
alias sec_3_2_worstCase_lower := worstCase_mse_lower
/-- Section 3.2: the worst-case mean squared error is attained. -/
@[paper_result "Section 3.2" (verdict := asStated)]
alias sec_3_2_worstCase_attained := worstCase_mse_attained
/-- Section 3.2: the untrimmed mean squared error lower bound. -/
@[paper_result "Section 3.2" (verdict := asStated)]
alias sec_3_2_untrimmed_lower := untrimmed_mse_lower
/-- Section 3.2: the untrimmed mean squared error is attained. -/
@[paper_result "Section 3.2" (verdict := asStated)]
alias sec_3_2_untrimmed_attained := untrimmed_mse_attained

/-- Lemma B.1: `[B] ≲ (n mₙ)^{-1/2}`, with an explicit constant. Step 1 prints the depth of the
wrong unit in one covariance term; harmless by symmetry. -/
@[paper_result "Lemma B.1" (verdict := asStated) (severity := minor)]
alias lemma_B_1 := abs_termB_le_sqrt
/-- Lemma B.1 on the grid. -/
@[paper_result "Lemma B.1" (verdict := asStated) (severity := minor)]
alias lemma_B_1_grid := abs_termB_le_grid
/-- Lemma B.1, step 1 corrected: the covariance bound for disjoint watched clusters carries both
depths. -/
@[paper_result "Lemma B.1" (verdict := asStated) (severity := minor)]
alias lemma_B_1_step1 := abs_Cov_expZ_le_disjoint

/-- Theorem 2 (lower bound): the supplement's construction violates Assumption 3, because `Yᵢ`
changes by a constant when a unit inside the gate flips. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_construction_fails := gate_interference_lower
/-- Theorem 2: no summable `ψ` can bound the gate construction's interference. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_not_summable := not_summable_of_const_le
/-- Theorem 2, repaired: the linear outcome with weights `ψ(t) − ψ(t+1)` satisfies Assumption 3. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_linB := interference_linB
/-- Theorem 2, repaired construction: bias and variance lower bounds. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2 := ringOut_bias_var_ge
/-- Theorem 2, repaired, for the power-law `ψ`. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := moderate)]
alias thm_2_powerLaw := ringOut_bias_var_ge_powerLaw

/-! ### Section 4: the CLT and the variance estimator -/

/-- Theorem 3 (CLT). Quotes Ross (2011) Theorem 3.6 with `∑Xᵢ/σ²` for `∑Xᵢ/σ`. -/
@[paper_result "Theorem 3" (verdict := asStated) (severity := nit)]
alias thm_3 := expHat_clt
/-- Theorem 3, step 1 on the grid. -/
@[paper_result "Theorem 3" (verdict := asStated) (severity := nit)]
alias thm_3_step1_grid := var_sum_remZ_grid_le
/-- Theorem 3, the step-1 bound. -/
@[paper_result "Theorem 3" (verdict := asStated) (severity := nit)]
alias thm_3_step1 := var_sum_remZ_bound_le
/-- Theorem 4 (variance estimator). -/
@[paper_result "Theorem 4" (verdict := asStated)]
alias thm_4 := sigmaHat_consistent
/-- Theorem 4: the bound on `σ̂`. -/
@[paper_result "Theorem 4" (verdict := asStated)]
alias thm_4_sigmaHat := sigmaHat_bound
/-- Theorem 4: the variance of the dependency sum. -/
@[paper_result "Theorem 4" (verdict := asStated)]
alias thm_4_var_G := var_G_le

/-! ### Section 7: the superpopulation extension -/

/-- Eq. (A.1): the upper kernel bandwidth `2rₙ + κₙ` is wrong; `ρ(i, j)` reaches `3rₙ`. -/
@[paper_result "Eq. (A.1)" (verdict := corrected) (severity := minor)]
alias eq_A_1_counterexample := dep_dist_counterexample
/-- Eq. (A.1), repaired: dependent units are within `3rₙ`. -/
@[paper_result "Eq. (A.1)" (verdict := corrected) (severity := minor)]
alias eq_A_1_repair := dist_lt_of_dep

/-- Theorem SA, `Rₙ = o_p(1)` under α-mixing of pairs, under weaker conditions than the paper's
(`mₙ → ∞` and SA.2(b) dropped, `mₙ/n → 0` added). The proof's centering and bandwidth slips are
harmless. -/
@[paper_result "Theorem SA" (verdict := asStated) (severity := nit)]
alias thm_SA_mixing := tendsto_prob_biasR_of_mixing
/-- Theorem SA, the finite-sample bound under mixing. -/
@[paper_result "Theorem SA" (verdict := asStated) (severity := nit)]
alias thm_SA_mixing_fixed := integral_biasR_sq_le_of_mixing
/-- Theorem SA under finite-range dependence. -/
@[paper_result "Theorem SA" (verdict := asStated) (severity := nit)]
alias thm_SA := tendsto_prob_biasR_of_separated
/-- Theorem SA under a dependency graph. -/
@[paper_result "Theorem SA" (verdict := asStated) (severity := nit)]
alias thm_SA_depGraph := tendsto_prob_biasR_of_depGraph
/-- Theorem SA, the finite-sample bound under finite-range dependence. -/
@[paper_result "Theorem SA" (verdict := asStated) (severity := nit)]
alias thm_SA_fixed := integral_biasR_sq_le_of_indep

/-- Theorem SA(a) as printed (`mₙ → ∞` only) is false: with bounded `rₙ`, `E σ̃̂² ↛ σ̃²`. -/
@[paper_result "Theorem SA(a)" (verdict := corrected) (severity := moderate)]
alias thm_SA_a_counterexample := hac_unbiased_fails_of_fixed_kappa
/-- Theorem SA(a), repaired: `E σ̃̂² → σ̃²` under single-unit α-mixing when `κₙ → ∞`. -/
@[paper_result "Theorem SA(a)" (verdict := corrected) (severity := moderate)]
alias thm_SA_a_mixing := tendsto_integral_hac_of_mixing
/-- Theorem SA(a), the finite-sample bound `|E σ̃̂² − Var|`. -/
@[paper_result "Theorem SA(a)" (verdict := corrected) (severity := moderate)]
alias thm_SA_a_finite := abs_sigmaTilde_sub_le
/-- Theorem SA(a) for the `ν`-centered statistic under finite-range dependence: exactly
unbiased. -/
@[paper_result "Theorem SA(a)" (verdict := corrected) (severity := moderate)]
alias thm_SA_a := integral_hac_eq_of_cover
/-- Theorem SA(b): `Var σ̃̂² = O(n/m²)`, proved under finite-range dependence only. The paper
prints `var(σ̃̂)` for `var(σ̃̂²)`. -/
@[paper_result "Theorem SA(b)" (verdict := partialProof) (severity := nit)]
alias thm_SA_b := var_hac_le

/-- Eq. (nointer): `Rₙ = (1/n)∑(τᵢ − τ̄)²` without interference. -/
@[paper_result "Eq. (nointer)" (verdict := asStated)]
alias eq_nointer := leung_nointer
/-- Remark "Necessity of rate condition": the `8s` lattice points on a sphere. -/
@[paper_result "Remark: Necessity of rate condition" (verdict := asStated)]
alias remark_necessity_sphere := card_sphere
/-- Remark "Necessity of rate condition": the box count. -/
@[paper_result "Remark: Necessity of rate condition" (verdict := asStated)]
alias remark_necessity_box := card_box
/-- Remark "Necessity of rate condition": a sphere meets a finite set in few points. -/
@[paper_result "Remark: Necessity of rate condition" (verdict := asStated)]
alias remark_necessity_sphere_inter := card_sphere_inter_le

/-! ### Witnesses -/

/-- The hypotheses of Lemma B.1 are satisfiable. -/
@[paper_witness "Lemma B.1"]
alias witness_lemma_B_1 := Reach.abs_termB_le_sqrt_witness
/-- The hypotheses of Theorem 3 are satisfiable. -/
@[paper_witness "Theorem 3"]
alias witness_thm_3 := ExperimentLib.LeungWitness.expHat_clt_witness
/-- The hypotheses of Theorem 4 are satisfiable. -/
@[paper_witness "Theorem 4"]
alias witness_thm_4 := ExperimentLib.LeungWitness.sigmaHat_consistent_witness
/-- The hypotheses of the repaired Theorem SA(a) are satisfiable. -/
@[paper_witness "Theorem SA(a)"]
alias witness_thm_SA_a := Reach.tendsto_integral_hac_of_mixing_witness

/-! ### Not formalized -/

/-- The variance identity (a regrouping of a double sum). -/
paper_not_formalized "Remark: variance identity in Necessity of rate condition"
/-- An informal consequence of Theorems 1, 3 and 4. -/
paper_not_formalized "Remark: Confidence interval"
/-- Beyond the `worstCase_mse_*` and `untrimmed_mse_*` optima. -/
paper_not_formalized "Section 3.2, design discussion"
/-- Near-epoch dependence needs Jenish's `L²`-NED definition and the covariance bound it implies,
neither in Mathlib nor PaperLib; the paper itself only states the mixing case. -/
paper_not_formalized "Theorem SA under near-epoch dependence"
/-- The `O(n/m²)` bound on `Var σ̃̂²` under mixing: the same calculation gives it, but it is not
formalized separately. -/
paper_not_formalized "Theorem SA(b) under mixing"

end Paper
end Leung
end ExperimentLib
