/-
Index of Athey, Eckles, and Imbens, "Exact P-values for Network Interference" (arXiv:1506.02084v1,
2015; Journal of the American Statistical Association 113, 2018), by the numbering of the arXiv
version. Results without a number are labeled by section.
`docs/notes/athey-eckles-imbens-proof-check.md` gives the findings and what is not formalized.
-/
module

public import ExperimentLib.Papers.AtheyEcklesImbens.Witness
public import ExperimentLib.Papers.AtheyEcklesImbens.Examples
public import ExperimentLib.Papers.AtheyEcklesImbens.EndogenousScore
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib.AtheyEcklesImbens.Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Exact P-values for Network Interference"
  authors := ["Susan Athey", "Dean Eckles", "Guido W. Imbens"]
  arxiv := "1506.02084"
  arxivVersion := 1
  venue := "Journal of the American Statistical Association 113(521), 230-240 (2018)"
  doi := "10.1080/01621459.2016.1241178"
  source := .latex
  review := .rederivation
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-878"]
  note := "docs/notes/athey-eckles-imbens-proof-check.md"
  folders := ["ExperimentLib/Papers/AtheyEcklesImbens"]

/-! ### Null hypotheses, p-values, and level sets -/

/-- A null hypothesis is a set of potential outcome functions. -/
@[paper_result "Definition 1" (verdict := asStated) (scope := definition)]
alias def_1 := Null

/-- Sharpness for the assignments `A` and the units `F`: the outcomes at one assignment determine
those at the others. -/
@[paper_result "Definition 2" (verdict := asStated) (scope := definition)]
alias def_2 := IsSharp

/-- The p-value, for any statistic; the paper takes the absolute value of `T`. -/
@[paper_result "Section 3.1 (p-value)" (verdict := asStated) (scope := definition)]
alias sec_3_1_pval := Statistics.Testing.pval

/-- Twice the smaller tail probability. -/
@[paper_result "Section 3.1 (two-sided p-value)" (verdict := asStated) (scope := definition)]
alias sec_3_1_pvalTwo := Statistics.Testing.pvalTwo

/-- The simulated p-value is unbiased. -/
@[paper_result "Section 3.1 (Monte Carlo p-value)" (verdict := asStated)]
alias sec_3_1_mc_mean := integral_monteCarlo
/-- With independent draws its variance is at most `1 / (4 B)`. -/
@[paper_result "Section 3.1 (Monte Carlo p-value)" (verdict := asStated)]
alias sec_3_1_mc_var := variance_monteCarlo_le

/-- The level sets: equality of the outcomes under every function in the null hypothesis. -/
@[paper_result "Definition 3" (verdict := asStated) (scope := definition)]
alias def_3 := levelSet

/-- Without effects the level set is the whole assignment space. -/
@[paper_result "Section 3.1 (examples of level sets)" (verdict := asStated)]
alias sec_3_1_all := levelSet_noEffects
/-- Without spillovers it fixes the own treatment. -/
@[paper_result "Section 3.1 (examples of level sets)" (verdict := asStated)]
alias sec_3_1_own := levelSet_noSpillovers
/-- Without restrictions it is a singleton. -/
@[paper_result "Section 3.1 (examples of level sets)" (verdict := asStated)]
alias sec_3_1_none := levelSet_univ

/-- The level sets of one unit partition the assignment space. -/
@[paper_result "Section 3.1 (partition for one unit)" (verdict := asStated)]
alias sec_3_1_partition := isPartition_levelSet
/-- Without spillovers there are two of them. -/
@[paper_result "Section 3.1 (partition for one unit)" (verdict := asStated)]
alias sec_3_1_two := ncard_levelSet_noSpillovers

/-- No treatment effects. -/
@[paper_result "Hypothesis 1" (verdict := asStated) (scope := definition)]
alias hyp_1 := noEffects

/-- No spillovers. -/
@[paper_result "Hypothesis 2" (verdict := asStated) (scope := definition)]
alias hyp_2 := noSpillovers

/-- No second-order and higher-order spillovers. -/
@[paper_result "Hypothesis 3" (verdict := asStated) (scope := definition)]
alias hyp_3 := noSecondOrder

/-- No `k`-th and higher-order spillovers. -/
@[paper_result "Hypothesis 4" (verdict := asStated) (scope := definition)]
alias hyp_4 := noKthOrder

/-- No direct effects. -/
@[paper_result "Hypothesis 5" (verdict := asStated) (scope := definition)]
alias hyp_5 := noDirect

/-- A sparser network suffices, as printed: the condition does not mention the own treatment. -/
@[paper_result "Hypothesis 6" (verdict := asStated) (scope := definition)]
alias hyp_6 := sparse

/-- No heterogeneity in peer effects, as printed: the condition does not mention the own treatment.
-/
@[paper_result "Hypothesis 7" (verdict := asStated) (scope := definition)]
alias hyp_7 := noHeterogeneity

/-- Threshold peer effects, as printed: the condition does not mention the own treatment. -/
@[paper_result "Hypothesis 8" (verdict := asStated) (scope := definition)]
alias hyp_8 := threshold

/-- The hypothesis of no effects is sharp in the original experiment. -/
@[paper_result "Section 3.2 (sharpness)" (verdict := asStated)]
alias sec_3_2_sharp := isSharp_noEffects

/-- The hypothesis of no spillovers is not. -/
@[paper_result "Section 3.2 (no spillovers is not sharp)" (verdict := asStated)]
alias sec_3_2_not_sharp := not_isSharp_noSpillovers

/-- Hypothesis 4 with `k = 0` is Hypothesis 1. -/
@[paper_result "Section 3.2 (special cases)" (verdict := asStated)]
alias sec_3_2_zero := noKthOrder_zero
/-- With `k = 1` it is Hypothesis 2. -/
@[paper_result "Section 3.2 (special cases)" (verdict := asStated)]
alias sec_3_2_one := noKthOrder_one
/-- With `k = 2` it is Hypothesis 3. -/
@[paper_result "Section 3.2 (special cases)" (verdict := asStated)]
alias sec_3_2_two := noKthOrder_two

/-- Hypothesis 7 implies Hypothesis 3 and is strictly stronger, also when it allows the own
treatment to matter. -/
@[paper_result "Section 3.4 (relation to Hypothesis 3)" (verdict := asStated)]
alias sec_3_4 := noHeterogeneity_ssubset

/-! ### The artificial experiment -/

/-- The restricted sets, one for each value of the focal units' level sets, partition the assignment
space. -/
@[paper_result "Proposition 4.1" (verdict := asStated)]
alias prop_4_1 := isPartition_strata

/-- The conditional assignment probabilities, zero if the stratum has probability zero. -/
@[paper_result "Section 4 (assignment mechanism)" (verdict := asStated)]
alias sec_4_mass := artificialMass
/-- They add up to one on a stratum of positive probability. -/
@[paper_result "Section 4 (assignment mechanism)" (verdict := asStated)]
alias sec_4_sum := sum_artificialMass
/-- Drawing the stratum and then the assignment gives the original design. -/
@[paper_result "Section 4 (assignment mechanism)" (verdict := asStated)]
alias sec_4_two_stage := sum_mul_artificialMass

/-- Every null hypothesis is sharp for the focal units on a stratum. -/
@[paper_result "Section 4 (sharpness)" (verdict := asStated)]
alias sec_4_sharp := isSharp_stratum

/-- Under the null hypothesis the conditional p-value is valid within each stratum. -/
@[paper_result "Section 4 (validity)" (verdict := asStated)]
alias sec_4_valid_stratum := artificialPval_valid_stratum
/-- It is valid over the original experiment. -/
@[paper_result "Section 4 (validity)" (verdict := asStated)]
alias sec_4_valid := artificialPval_valid

/-! ### No spillovers -/

/-- Complete randomization: the mass function of `crdOn`. -/
@[paper_result "Assumption 5.1" (verdict := asStated) (scope := definition)]
alias asm_5_1 := Statistics.DesignBased.crdOn_p

/-- The restricted set fixes the treatments of the focal units. -/
@[paper_result "Section 5.1.1" (verdict := asStated)]
alias sec_5_1_1_set := stratum_noSpillovers
/-- The assignment probabilities with half of the units focal. -/
@[paper_result "Section 5.1.1" (verdict := asStated)]
alias sec_5_1_1 := artificialMass_dyads

/-- The derivative of the log-likelihood of the focal units. The printed sum runs over all units and
should run over the focal ones. -/
@[paper_result "Section 5.1.2 (score)" (verdict := asStated) (severity := nit)]
alias sec_5_1_2_score := hasDerivAt_logLikelihood

/-- The score statistic for dyads. -/
@[paper_result "Section 5.1.2 (score statistic)" (verdict := asStated) (scope := definition)]
alias sec_5_1_2_stat := scoreDyad

/-- The factor is `N₁ N₀ / N_F²`, with `N₁` and `N₀` the numbers of focal units with a treated and
with a control neighbor. -/
@[paper_result "Section 5.1.2 (edge-level contrast)" (verdict := corrected) (severity := minor)]
alias sec_5_1_2_elc := elcDyad_eq
/-- The printed factor `N₁ / N₀` is wrong in a network of two dyads. -/
@[paper_result "Section 5.1.2 (edge-level contrast)" (verdict := corrected) (severity := minor)]
alias sec_5_1_2_printed := elcDyad_ne

/-- The restricted set on a general network. -/
@[paper_result "Section 5.2" (verdict := asStated)]
alias sec_5_2_set := stratum_noSpillovers
/-- The assignment probabilities for any number of focal units, under complete randomization. -/
@[paper_result "Section 5.2" (verdict := asStated)]
alias sec_5_2 := artificialMass_noSpillovers

/-- Without spillovers, but with direct effects, the outcomes at one assignment do not determine the
statistic at another. -/
@[paper_result "Section 5.3.1 (Bond et al. statistic)" (verdict := asStated)]
alias sec_5_3_1_bond := bond_not_determined
/-- The p-values of Bond et al. are not valid: with two pairs the p-value is `1 / 3` at every
assignment. -/
@[paper_result "Section 5.3.1 (Bond et al. statistic)" (verdict := asStated)]
alias sec_5_3_1_invalid := bondPval_two

/-- With dyads the general statistic is that of Section 5.1.2 up to the factor `N₁ N₀ / N_F²`. -/
@[paper_result "Section 5.3.1 (reduction to dyads)" (verdict := corrected) (severity := minor)]
alias sec_5_3_1_dyads := elcDyad_eq_mul_elc

/-- With dyads the two score statistics agree. -/
@[paper_result "Section 5.3.2, Remark 1" (verdict := asStated)]
alias sec_5_3_2_rem_1 := score_dyad

/-- The likelihood score of the endogenous model is a multiple of the statistic of Section 5.3.2
when every focal unit has a neighbor and no two focal units are neighbors. -/
@[paper_result "Section 5.3.2, Remark 3" (verdict := corrected) (severity := minor)]
alias sec_5_3_2_rem_3 := endogScore_eq
/-- In general there is a second term, from the links between focal units. -/
@[paper_result "Section 5.3.2, Remark 3" (verdict := corrected) (severity := minor)]
alias sec_5_3_2_rem_3_general := endogScore_eq_add
/-- If focal units are neighbors, the statistic can be zero while the score is not. -/
@[paper_result "Section 5.3.2, Remark 3" (verdict := corrected) (severity := minor)]
alias sec_5_3_2_rem_3_printed := endogScore_ne

/-- The has-treated-neighbor statistic, with divisor `N_F` in the standard deviations. -/
@[paper_result "Section 5.3.3" (verdict := asStated) (scope := definition)]
alias sec_5_3_3 := htn

/-! ### The choice of the focal units -/

/-- An `ε`-net. The distance condition is for distinct units. -/
@[paper_result "Definition 4" (verdict := asStated) (severity := nit) (scope := definition)]
alias def_4 := IsNet

/-- The units of a 2-net are not neighbors. -/
@[paper_result "Section 5.4.2 (independent sets)" (verdict := asStated) (severity := remark)]
alias sec_5_4_2_indep := IsNet.indep
/-- The algorithm gives a maximal independent set. -/
@[paper_result "Section 5.4.2 (independent sets)" (verdict := asStated) (severity := remark)]
alias sec_5_4_2_greedy := maxIndep_of_seeds
/-- A maximal independent set is a 2-net. -/
@[paper_result "Section 5.4.2 (independent sets)" (verdict := asStated) (severity := remark)]
alias sec_5_4_2_net := MaxIndep.isNet
/-- A 2-net need not be a maximal independent set. -/
@[paper_result "Section 5.4.2 (independent sets)" (verdict := asStated) (severity := remark)]
alias sec_5_4_2_converse := isNet_not_maximal

/-- The change in the number of focal-auxiliary edges. -/
@[paper_result "Section 5.4.3 (edge gain)" (verdict := asStated)]
alias sec_5_4_3_gain := edges_insert

/-- For units with the same number of neighbors, dividing the gain by it does not change the order.
-/
@[paper_result "Section 5.4.3 (regular graphs)" (verdict := asStated)]
alias sec_5_4_3_regular := relGain_le_relGain_iff

/-- With dyads the 2-nets are the sets with one unit of each dyad. -/
@[paper_result "Section 5.4.3 (dyads)" (verdict := asStated)]
alias sec_5_4_3_net := isNet_dyads
/-- These sets, and no others, maximize the number of edges. -/
@[paper_result "Section 5.4.3 (dyads)" (verdict := asStated)]
alias sec_5_4_3_edges := edges_dyads

/-- If every unit has a neighbor, the fractional rule first selects a maximal independent set, and
any further units come after it. -/
@[paper_result "Section 5.4.3 (relation to 2-nets)" (verdict := asStated)]
alias sec_5_4_3_prefix := greedy_prefix

/-! ### Clusters, higher-order spillovers, and sparsification -/

/-- The restricted set is an intersection of level sets. -/
@[paper_result "Section 5.5 (artificial experiment)" (verdict := asStated) (severity := nit)]
alias sec_5_5_set := stratum
/-- The conditional assignment probabilities, for any assignment mechanism. -/
@[paper_result "Section 5.5 (artificial experiment)" (verdict := asStated) (severity := nit)]
alias sec_5_5_mass := artificialMass
/-- They add up to one. -/
@[paper_result "Section 5.5 (artificial experiment)" (verdict := asStated) (severity := nit)]
alias sec_5_5_sum := sum_artificialMass

/-- The treatments of the units in the clusters of the focal units do not vary. -/
@[paper_result "Section 5.5 (clusters of focal units)" (verdict := asStated)]
alias sec_5_5_cluster := eq_of_mem_stratum_cluster

/-- The level sets for Hypothesis 3. -/
@[paper_result "Section 6 (restricted assignments)" (verdict := asStated)]
alias sec_6_level := levelSet_noSecondOrder
/-- Focal, buffer, and auxiliary units. -/
@[paper_result "Section 6 (restricted assignments)" (verdict := asStated)]
alias sec_6_partition := focal_buffer_auxiliary
/-- The restricted set fixes the treatments of the focal and the buffer units. -/
@[paper_result "Section 6 (restricted assignments)" (verdict := asStated)]
alias sec_6_set := stratum_noSecondOrder

/-- The example. The set of auxiliary units is misprinted as `P_F`. -/
@[paper_result "Section 6 (three units)" (verdict := asStated) (severity := nit)]
alias sec_6_three := threeUnits

/-- The edge-level contrast for second-order spillovers. -/
@[paper_result "Section 6.1 (edge-level contrast)" (verdict := asStated) (scope := definition)]
alias sec_6_1_elc := elcHigh

/-- The score statistic for second-order spillovers, from least-squares residuals, over the focal
units. The printed condition omits that the units are focal. -/
@[paper_result "Section 6.1 (score statistic)"
  (verdict := asStated) (severity := minor) (scope := definition)]
alias sec_6_1 := IsScoreHigh

/-- The change in the number of comparisons when a unit is added. The first printed expression for
the lost comparisons counts some twice; the others are right. -/
@[paper_result "Section 6.2 (edge gain)" (verdict := asStated) (severity := nit)]
alias sec_6_2 := edges₂_insert

/-- The printed level set is too small for Hypothesis 6, which does not mention the own treatment.
-/
@[paper_result "Section 7 (level sets)" (verdict := corrected) (severity := minor)]
alias sec_7_printed := levelSet_sparse_ne
/-- It is the level set of the hypothesis with the own treatment added. -/
@[paper_result "Section 7 (level sets)" (verdict := corrected) (severity := minor)]
alias sec_7_level := levelSet_sparseOwn
/-- The restricted set of that hypothesis. -/
@[paper_result "Section 7 (level sets)" (verdict := corrected) (severity := minor)]
alias sec_7_set := stratum_sparseOwn
/-- Hypothesis 6 implies the hypothesis with the own treatment added, so tests of the latter are
valid. -/
@[paper_result "Section 7 (level sets)" (verdict := corrected) (severity := minor)]
alias sec_7_subset := sparse_subset

/-- The edge-level contrast for competing networks. -/
@[paper_result "Section 7 (edge-level contrast)" (verdict := asStated) (scope := definition)]
alias sec_7_elc := elcCompeting

/-- The score statistic for competing networks, over the focal units. The printed condition omits
that the units are focal. -/
@[paper_result "Section 7 (score statistic)"
  (verdict := asStated) (severity := minor) (scope := definition)]
alias sec_7_score := IsScoreCompeting

/-- The printed level set is too small for Hypothesis 7, which does not mention the own treatment.
-/
@[paper_result "Section 8 (level sets)" (verdict := corrected) (severity := minor)]
alias sec_8_printed := levelSet_noHeterogeneity_ne
/-- It is the level set of the hypothesis with the own treatment added. -/
@[paper_result "Section 8 (level sets)" (verdict := corrected) (severity := minor)]
alias sec_8_level := levelSet_noHeterogeneityOwn
/-- Hypothesis 7 implies the hypothesis with the own treatment added. -/
@[paper_result "Section 8 (level sets)" (verdict := corrected) (severity := minor)]
alias sec_8_subset := noHeterogeneity_subset_own

/-- The score statistic for heterogeneity by degree, over the focal units. The printed condition
omits that the units are focal. -/
@[paper_result "Section 8 (score statistic)"
  (verdict := asStated) (severity := minor) (scope := definition)]
alias sec_8_score := IsScoreDegree

/-! ### Appendix A -/

/-- With own effects of different signs the p-value can be `1` at every assignment, while the exact
p-value of the statistic is `1 / 3` at some of them. -/
@[paper_result "Appendix A (p-values too small)"
  (verdict := falseCounterexample) (severity := moderate)]
alias app_A_too_small := bondPval_eq_one

/-- In the example the mean is `-1 / (2 N - 1)`, not zero. -/
@[paper_result "Appendix A (expected value)" (verdict := corrected) (severity := moderate)]
alias app_A_mean := E_bond

/-- `M₀₀ = M₁₁`. -/
@[paper_result "Appendix A (setting)" (verdict := asStated)]
alias app_A_equal := both_eq_neither
/-- `M₀₁ = N - 2 M`. -/
@[paper_result "Appendix A (setting)" (verdict := asStated)]
alias app_A_mixed := mixed_eq

/-- The mean of `M` is `N (N - 1) / (2 (2 N - 1))`. -/
@[paper_result "Appendix A (expected number of pairs)" (verdict := corrected) (severity := minor)]
alias app_A_EM := E_both
/-- The printed value is wrong with two or more pairs. -/
@[paper_result "Appendix A (expected number of pairs)" (verdict := corrected) (severity := minor)]
alias app_A_EM_printed := E_both_ne

/-- The limit of the three counts, as printed. -/
@[paper_result "Appendix A (joint limit)" (verdict := corrected) (severity := minor)]
alias app_A_joint := tendstoInDistribution_counts
/-- The limit of the two combinations: the second variance is `8 / 16`, and the second variable must
be centered. -/
@[paper_result "Appendix A (joint limit)" (verdict := corrected) (severity := minor)]
alias app_A_joint_two := tendstoInDistribution_counts₂
/-- The printed variance `12 / 16` is wrong, also with the right centering. -/
@[paper_result "Appendix A (joint limit)" (verdict := corrected) (severity := minor)]
alias app_A_joint_printed := not_tendstoInDistribution_printed

/-- `√N (M / N - 1 / 4) → N(0, 1 / 16)`. -/
@[paper_result "Appendix A (limit of the number of pairs)" (verdict := asStated)]
alias app_A_M := tendstoInDistribution_both

/-- The statistic is `4 (M / N - 1 / 4)`. -/
@[paper_result "Appendix A (value and limit of the statistic)" (verdict := asStated)]
alias app_A_T := bond_pairs
/-- `√N T → N(0, 1)`. -/
@[paper_result "Appendix A (value and limit of the statistic)" (verdict := asStated)]
alias app_A_T_limit := tendstoInDistribution_bond

/-- With the outcomes fixed the statistic is `2 Ȳ_t - 1`. -/
@[paper_result "Appendix A (randomization distribution)" (verdict := asStated) (severity := nit)]
alias app_A_perm := bond_eq_meanTreatedAlter
/-- The mean and the variance of `Ȳ_t`. The text then gives `1 / 8` as the variance of `N Ȳ_t`; it
is that of `√N Ȳ_t`. -/
@[paper_result "Appendix A (randomization distribution)" (verdict := asStated) (severity := nit)]
alias app_A_perm_moments := meanTreatedAlter_moments
/-- `√N T → N(0, 1 / 2)` with the outcomes fixed. -/
@[paper_result "Appendix A (randomization distribution)" (verdict := asStated) (severity := nit)]
alias app_A_perm_limit := tendstoInDistribution_perm

/-- The rejection probability at level `α` tends to `P(|Z| > z / √2)`, where `P(|Z| > z) = α`. -/
@[paper_result "Appendix A (rejection rate)" (verdict := corrected) (severity := minor)]
alias app_A_rate := tendsto_rejection
/-- The limit is above `α`. -/
@[paper_result "Appendix A (rejection rate)" (verdict := corrected) (severity := minor)]
alias app_A_rate_gt := lt_rejection_limit
/-- At level `0.05` it is between `0.165` and `0.167`. -/
@[paper_result "Appendix A (rejection rate)" (verdict := corrected) (severity := minor)]
alias app_A_rate_exact := rejection_limit_bounds
/-- So is `P(|Z| > 1.96 / √2)`, printed as `0.157`. -/
@[paper_result "Appendix A (rejection rate)" (verdict := corrected) (severity := minor)]
alias app_A_rate_printed := rejection_bounds

/-! ### Appendix B -/

/-- The expected outcomes solve the structural equation. -/
@[paper_result "Appendix B (derivative)" (verdict := asStated) (severity := nit)]
alias app_B_model := expected_eq
/-- Their derivative at `τ_endog = 0`, in the two forms. The display names the wrong variable of
differentiation. -/
@[paper_result "Appendix B (derivative)" (verdict := asStated) (severity := nit)]
alias app_B_deriv := hasDerivAt_expected

/-- The average score is the difference of the arm means times the covariance, when every focal unit
has a neighbor. -/
@[paper_result "Appendix B (score statistic)" (verdict := conditional) (severity := minor)]
alias app_B_score := averageScore_eq

/-! ### Witnesses -/

/-- The fractional rule on two linked units. -/
@[paper_witness "Section 5.4.3 (relation to 2-nets)"]
alias witness_greedy := Witness.greedy
/-- The seed algorithm on two linked units. -/
@[paper_witness "Section 5.4.2 (independent sets)"]
alias witness_seeds := Witness.seeds
/-- Independent fair assignment exists. -/
@[paper_witness "Appendix A (joint limit)"]
alias witness_counts := Witness.counts
/-- The two limits along one sequence of realized assignments. -/
@[paper_witness "Appendix A (value and limit of the statistic)"
  "Appendix A (randomization distribution)"]
alias witness_two_limits := Witness.two_limits
/-- A tail probability of the number of pairs. -/
@[paper_witness "Appendix A (limit of the number of pairs)"]
alias witness_both_tail := Witness.both_tail
/-- The test at level `0.05`. -/
@[paper_witness "Appendix A (rejection rate)"]
alias witness_rejection := Witness.rejection

/-! ### Not formalized -/

/-- A simulation with 1,000 pairs. -/
paper_not_formalized "Appendix A (simulation)" (scope := numerical)

/-- Tables of simulated rejection rates. -/
paper_not_formalized "Section 9" (scope := numerical)

end ExperimentLib.AtheyEcklesImbens.Paper
