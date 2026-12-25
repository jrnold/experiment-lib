/-
Index of Ugander, Karrer, Backstrom & Kleinberg, "Graph cluster randomization: network exposure to
multiple universes" (KDD 2013, arXiv:1305.6979v1), by the paper's numbering. Each numbered result
and each section with mathematical content has an alias pointing to the Lean result that
formalizes it, in this directory or in `Core/Exposure/`. The theorem counter runs within sections
(Definition 2.1; Propositions 3.1–3.3 in §3; Propositions 4.2–4.4 in §4); the §2 exposure
conditions, §3 estimator and §4.1 cycle computations carry the section number. Where the printed
statement is wrong, the alias names the counterexample and the repair, or the exact value;
`docs/notes/ugander-proof-check.md` gives the verdicts and severities.

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`).

Not formalized: Monte Carlo core-exposure probabilities (§3.1); the greedy marking procedure of
§4.2 as an algorithm (`ThreeNet` records its output and `ThreeNet.exists_` constructs one);
Figure 2(c) (simulation).
-/
module

public import ExperimentLib.Papers.UganderKarrerBackstromKleinberg.Witness
public import ExperimentLib.Papers.UganderKarrerBackstromKleinberg.UganderAsymptotic
public import ExperimentLib.Papers.UganderKarrerBackstromKleinberg.WitnessApplied
public import ExperimentLib.Papers.UganderKarrerBackstromKleinberg.CoreExposure
public import ExperimentLib.Papers.UganderKarrerBackstromKleinberg.VertexRemark
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace UganderKarrerBackstromKleinberg
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Graph cluster randomization: network exposure to multiple universes"
  authors := ["Johan Ugander", "Brian Karrer", "Lars Backstrom", "Jon Kleinberg"]
  arxiv := "1305.6979"
  arxivVersion := 1
  venue := some "Proceedings of the 19th ACM SIGKDD International Conference on Knowledge \
    Discovery and Data Mining (KDD 2013)"
  doi := some "10.1145/2487575.2487695"
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := []
  source := .latex
  review := .rederivation
  note := "docs/notes/ugander-proof-check.md"
  folders := ["ExperimentLib/Papers/UganderKarrerBackstromKleinberg",
    "ExperimentLib/Core/Exposure"]

/-! ### §2: exposure conditions -/

/-- §2: full neighborhood exposure is threshold exposure at the degree. Absolute-`k` and
fractional-`q` exposure are thresholds by definition (`absExp`, `fracExp`). -/
@[paper_result "§2 exposure conditions" (verdict := asStated) (scope := definition)]
alias sec_2_full_iff_thresh := fullExp_iff_threshExp
/-- §2: a lower threshold is a weaker exposure condition. -/
@[paper_result "§2 exposure conditions" (verdict := asStated) (scope := definition)]
alias sec_2_thresh_mono := threshExp_mono
/-- Definition 2.1: membership in the heterogeneous core of the units that receive the condition,
as "some set of such units, each with enough neighbors inside it, contains the unit". The
fractional thresholds `q dᵥ` use degrees in `G`. Read literally, §2 applies the fractional core to
`G[V']`, whose own degrees make every treated unit exposed when `q ≤ 1`. -/
@[paper_result "Definition 2.1" (verdict := asStated) (severity := nit) (scope := definition)]
alias def_2_1 := coreExp
/-- Definition 2.1: the maximal set exists, and core exposure is membership in it. -/
@[paper_result "Definition 2.1" (verdict := asStated) (severity := nit) (scope := definition)]
alias def_2_1_maximal := exists_max_core
/-- §2: core exposure implies neighborhood exposure. -/
@[paper_result "§2 core exposure implies neighborhood exposure" (verdict := asStated)]
alias sec_2_core_imp_nbhd := threshExp_of_coreExp
/-- §2: component exposure implies neighborhood exposure, for thresholds at most the degree. -/
@[paper_result "§2 core exposure implies neighborhood exposure" (verdict := asStated)]
alias sec_2_component_imp_nbhd := threshExp_of_componentExp
/-- §2, "but not vice versa": on the path `0 – 1 – 2` a unit can be fully neighborhood exposed and
neither component exposed nor fractional 1-core exposed. -/
@[paper_result "§2 core exposure implies neighborhood exposure" (verdict := asStated)]
alias sec_2_not_vice_versa := fullExp_not_componentExp_path
/-- §2: component exposure, a unit and everything it can reach receive the condition. -/
@[paper_result "§2 component exposure" (verdict := asStated)]
alias sec_2_component := componentExp
/-- §2: fractional `q`-core exposure at `q = 1` is component exposure. -/
@[paper_result "§2 component exposure" (verdict := asStated)]
alias sec_2_one_core_iff_component := coreExp_deg_iff_componentExp
/-- §2 says that core exposure is strictly stronger than the associated neighborhood exposure;
absolute 1-core and absolute 1-neighborhood exposure are the same condition on every graph. -/
@[paper_result "§2 core exposure strictly stronger" (verdict := corrected) (severity := nit)]
alias sec_2_core_not_strict := coreExp_one_iff_threshExp_one
/-- §2 repaired: core exposure always implies the associated neighborhood exposure, and the
containment is strict in some cases (`q = 1` on a path). -/
@[paper_result "§2 core exposure strictly stronger" (verdict := corrected) (severity := nit)]
alias sec_2_core_contained := coreExp_contained_strict_path
/-- "Heterogeneous `max(degree, k)`-core exposure" should read `min`: with `max`, a unit of degree
below `k` is never exposed. (The sentence is in §2.) -/
@[paper_result "§3.1 max-degree core exposure" (verdict := corrected) (severity := minor)]
alias sec_2_max_core_infeasible := not_coreExp_max_of_deg_lt
/-- With thresholds `min(degree, k)`, every unit is core exposed when everyone receives the
condition. -/
@[paper_result "§3.1 max-degree core exposure" (verdict := corrected) (severity := minor)]
alias sec_2_min_core_feasible := coreExp_min_of_all

/-! ### §3: the estimator and its variance -/

/-- §3: the Horvitz–Thompson estimator under an exposure model is unbiased. -/
@[paper_result "§3 Horvitz–Thompson unbiasedness" (verdict := asStated)]
alias sec_3_ht_unbiased := E_htExp
/-- §3.1: the full-exposure probability is `p^{|Sᵢ|}` (the paper swaps `σ⁰` and `σ¹`). -/
@[paper_result "§3.1 full-exposure probability" (verdict := asStated) (severity := nit)]
alias sec_3_1_prob_treat := expProb_fullExp_true
/-- §3.1: the full-exposure-to-control probability is `(1 − p)^{|Sᵢ|}`. -/
@[paper_result "§3.1 full-exposure probability" (verdict := asStated) (severity := nit)]
alias sec_3_1_prob_control := expProb_fullExp_false

/-- Proposition 3.1 as printed: the base case `f(1, T) = p·1[T < w_{i1}]` gives `0` for a
probability `p²` and `1 − p` for `(1 − p)²` on two adjacent singleton clusters. -/
@[paper_result "Proposition 3.1" (verdict := corrected) (severity := moderate)]
alias prop_3_1_counterexample := published_expProb_counterexample
/-- Proposition 3.1 repaired (base case `f(0, T) = 1[T ≤ 0]`): treatment exposure probability,
for any threshold. -/
@[paper_result "Proposition 3.1" (verdict := corrected) (severity := moderate)]
alias prop_3_1_treat := expProb_threshExp_treat_eq
/-- Proposition 3.1 repaired: control exposure probability, for any threshold. -/
@[paper_result "Proposition 3.1" (verdict := corrected) (severity := moderate)]
alias prop_3_1_control := expProb_threshExp_control_eq
/-- Proposition 3.1 repaired: the recursion equals the direct sum over cluster assignments. -/
@[paper_result "Proposition 3.1" (verdict := corrected) (severity := moderate)]
alias prop_3_1_recursion := Pr_wsum_ge

/-- Proposition 3.2: core exposure is rarer than neighborhood exposure. -/
@[paper_result "Proposition 3.2" (verdict := asStated)]
alias prop_3_2 := expProb_coreExp_le_threshExp

/-- Equation (4) preamble and (5): the exact variance decomposition (the paper's `π^{xy}_{ij}`
has `∪` for `∩`, and (5) has `Yᵢ(^0_i)`). -/
@[paper_result "Equations (3)–(5)" (verdict := asStated) (severity := nit)]
alias eq_3_5_decomp := var_htExp_decomp
/-- Equations (3)–(5): the variance of one exposure-mean estimate. -/
@[paper_result "Equations (3)–(5)" (verdict := asStated) (severity := nit)]
alias eq_3_5_var_mean := var_hatY
/-- Equations (3)–(5): the covariance between the treatment and control means (needs
`σ¹ᵢ ∩ σ⁰ᵢ = ∅`). -/
@[paper_result "Equations (3)–(5)" (verdict := asStated) (severity := nit)]
alias eq_3_5_cov_means := cov_hatY
/-- Equations (3)–(5): the all-pairs variance formula, with no disjointness needed. -/
@[paper_result "Equations (3)–(5)" (verdict := asStated) (severity := nit)]
alias eq_3_5_var_all_pairs := var_htExp

/-- Proposition 3.3 with an explicit constant: bounded degree, bounded cluster size, and outcomes
with `|Y| ≤ Y_M` (either sign) give `O(1/n)` variance. -/
@[paper_result "Proposition 3.3" (verdict := asStated) (severity := moderate)]
alias prop_3_3 := var_htExp_le_of_bounded_degree
/-- The proof of Proposition 3.3 claims `π^{xx}_{ij} = πˣᵢπˣⱼ` iff `Sᵢ ∩ Sⱼ = ∅`; absolute
`k = 1` exposure with a shared cluster that does not affect one unit's exposure refutes the
"only if". -/
@[paper_result "Proposition 3.3" (verdict := asStated) (severity := moderate)]
alias prop_3_3_proof_iff_false := shared_cluster_indep_counterexample
/-- The direction the proof of Proposition 3.3 needs: disjoint cluster sets give uncorrelated
Horvitz–Thompson terms. -/
@[paper_result "Proposition 3.3" (verdict := asStated) (severity := moderate)]
alias prop_3_3_proof_if := cov_htUnit_eq_zero

/-! ### §4.1: cycles and cycle powers -/

/-- §4.1: singleton clusters on the `n`-cycle have `Var(τ̂) = 15Ȳ²/n` exactly for `n ≥ 5`, twice
the printed `(15/2)Ȳ²/n`. -/
@[paper_result "§4.1 cycle variances" (verdict := corrected) (severity := moderate)]
alias sec_4_1_cycle_singleton := ugander_cycle_singleton
/-- §4.1: at every `n ≥ 5`, `n · Var(τ̂)` differs from the printed constant `(15/2)Ȳ²`. The
printed remainder `O(1/n²)` is refuted by `sec_4_1_cycle_singleton_not_bigO`. -/
@[paper_result "§4.1 cycle variances" (verdict := corrected) (severity := moderate)]
alias sec_4_1_cycle_singleton_false := ugander_cycle_singleton_published_false
/-- §4.1: `Var − (15/2)Ȳ²/n` is not `O(1/n²)`. -/
@[paper_result "§4.1 cycle variances" (verdict := corrected) (severity := moderate)]
alias sec_4_1_cycle_singleton_not_bigO := not_isBigO_cycleSingletonVar_published
/-- §4.1: blocks of `c ≥ 2` have `Var(τ̂) = (c + 4 + 8/c)Ȳ²/n` exactly when `c | n` and
`n/c ≥ 3`, twice the printed `(c/2 + 2 + 4/c)Ȳ²/n`. -/
@[paper_result "§4.1 cycle variances" (verdict := corrected) (severity := moderate)]
alias sec_4_1_cycle_blocks := ugander_cycle_blocks
/-- §4.1: `n · Var(τ̂)` is twice the printed block constant `(c/2 + 2 + 4/c)Ȳ²`. The printed
remainder is refuted by `sec_4_1_cycle_blocks_not_bigO`. -/
@[paper_result "§4.1 cycle variances" (verdict := corrected) (severity := moderate)]
alias sec_4_1_cycle_blocks_false := ugander_cycle_blocks_published_false
/-- §4.1: the block variance error `Var − (c/2 + 2 + 4/c)Ȳ²/n` is not `O(1/n²)`. -/
@[paper_result "§4.1 cycle variances" (verdict := corrected) (severity := moderate)]
alias sec_4_1_cycle_blocks_not_bigO := not_isBigO_cycleBlockVar_published
/-- §4.1: the paper's bracketed sum for `c ≥ 3`, divided by `n`, equals `c + 4 + 8/c`; the factor
of 2 is lost in "This reduces to". -/
@[paper_result "§4.1 cycle variances" (verdict := corrected) (severity := moderate)]
alias sec_4_1_cycle_bracket := ugander_cycle_bracket

/-- §4.1 with `Ȳ = 1` and blocks of `c = 3`: both non-`O(1/n²)` statements apply. -/
@[paper_witness "§4.1 cycle variances"]
alias witness_cycle_not_bigO := WitnessApplied.cycle_not_bigO_model

/-- §4.1: on a cycle that both tile with at least three blocks, blocks of 3 have strictly smaller
variance than blocks of any other size `c ≥ 1`. -/
@[paper_result "§4.1 cycle, c = 3 is optimal" (verdict := asStated)]
alias sec_4_1_c_three_optimal := var_cycle_three_lt
/-- §4.1: the comparison of the constants, `15` at `c = 1` and `c + 4 + 8/c` at `c ≥ 2` (the
factor of 2 in the printed constants does not move the minimizer). -/
@[paper_result "§4.1 cycle, c = 3 is optimal" (verdict := asStated)]
alias sec_4_1_c_three_constants := cycleConst_three_lt

/-- §4.1: the cycle-power bound `Var ≤ Y_M²(p⁻² − 1)(3d + 2)/n` holds for `|Yᵢ(σ¹)| ≤ Y_M` and
zero control outcomes. The paper prints only `Yᵢ(σ¹) ≤ Y_M`. -/
@[paper_result "§4.1 cycle powers bound" (verdict := asStated) (severity := nit)]
alias sec_4_1_cycle_power_bound := ugander_cycle_power_bound
/-- §4.1: the exact cycle-power variance with uniform outcomes, which at `p = 1/2`
grows like `5d`, not the bound's `9d`. -/
@[paper_result "§4.1 cycle powers bound" (verdict := asStated) (severity := nit)]
alias sec_4_1_cycle_power_exact := ugander_cycle_power_exact

/-- The cycle-power hypotheses have a model with edges for every reach `k ≥ 1`. -/
@[paper_witness "§4.1 cycle powers bound"]
alias witness_cycle_power := ugander_cycle_power_bound_witness

/-! ### §4.2: clusterings of restricted-growth graphs -/

/-- Proposition 4.2: a 3-net clustering of a `d`-regular graph with restricted growth `κ` puts at
most `κ³` clusters in each closed neighborhood. -/
@[paper_result "Proposition 4.2" (verdict := asStated)]
alias prop_4_2 := card_clusSet_le_pow_three
/-- A 3-net clustering exists on every finite graph. -/
@[paper_result "Proposition 4.2" (verdict := asStated)]
alias prop_4_2_exists := ThreeNet.exists_
/-- The remark after Proposition 4.2: without regularity there are at most `κ⁶` clusters per
neighborhood (the paper only sketches the proof). -/
@[paper_result "Remark after Proposition 4.2" (verdict := asStated)]
alias remark_prop_4_2_general := card_clusSet_le_pow_six

/-- Proposition 4.2 is not vacuous (single edge, `κ = 1`, `d = 1`). -/
@[paper_witness "Proposition 4.2"]
alias witness_prop_4_2 := Witness.Ugander.witness_card_clusSet_le

/-- Proposition 4.3 (vertex randomization has variance exponential in the degree), in a sharper
form than the stated and proved bounds. The statement writes `O` for `Ω`, and statement and proof
end with different constants, both valid. -/
@[paper_result "Proposition 4.3" (verdict := asStated) (severity := nit)]
alias prop_4_3 := le_var_htExp_fullExp
/-- Proposition 4.3 with the printed constant `… − 1`. -/
@[paper_result "Proposition 4.3" (verdict := asStated) (severity := nit)]
alias prop_4_3_stated := le_var_htExp_fullExp_sub_one
/-- Proposition 4.3 with the proof's constant `… − 2`. -/
@[paper_result "Proposition 4.3" (verdict := asStated) (severity := nit)]
alias prop_4_3_proof := le_var_htExp_fullExp_sub_two
/-- Proposition 4.3 for any clustering, with `|Sᵢ|` in place of `d + 1`. -/
@[paper_result "Proposition 4.3" (verdict := asStated) (severity := nit)]
alias prop_4_3_any_clustering := var_htExp_fullExp_ge

/-- The arbitrary-degree remark prints `Var ≥ O(1/n) ∑ᵢ (…)`. With no edges, `p = 1/2`, and all
outcomes 1, the variance falls below `(c/n) ∑ᵢ (…)` for every constant `c > 0`. -/
@[paper_result "Remark after Proposition 4.3" (verdict := corrected) (severity := minor)]
alias remark_prop_4_3_false := vertexRemark_published_false
/-- In that example the variance is exactly `4/n`. -/
@[paper_result "Remark after Proposition 4.3" (verdict := corrected) (severity := minor)]
alias remark_prop_4_3_edgeless := var_edgeless
/-- The arbitrary-degree remark with `1/n²`, the factor it needs. -/
@[paper_result "Remark after Proposition 4.3" (verdict := corrected) (severity := minor)]
alias prop_4_3_vertex := var_fullExp_vertex_ge

/-- Proposition 4.4 with the paper's constants (the exponent `−2κ³ − 1` is looser than the
proof's `1 − 2κ³`, so the statement holds). -/
@[paper_result "Proposition 4.4" (verdict := asStated) (severity := remark)]
alias prop_4_4 := var_htExp_threeNet_le
/-- Proposition 4.4 with a smaller constant: `p^{−⌊κ³⌋}` replaces `p^{−2κ³−1}` in the bound on the
variance. -/
@[paper_result "Proposition 4.4" (verdict := asStated) (severity := remark)]
alias prop_4_4_sharp := var_htExp_threeNet_le_floor
/-- Proposition 4.4 specialized to full exposure. -/
@[paper_result "Proposition 4.4" (verdict := asStated) (severity := remark)]
alias prop_4_4_full := var_htExp_threeNet_fullExp_le
/-- Proposition 4.4 for arbitrary degrees (the paper's closing remark), with `κ⁶` clusters per
neighborhood. -/
@[paper_result "Proposition 4.4" (verdict := asStated) (severity := remark)]
alias prop_4_4_general := var_htExp_threeNet_le_of_maxDeg

/-- Proposition 4.4 is not vacuous (single edge, `κ = 1`, `d = 1`, `p = 1/2`). -/
@[paper_witness "Proposition 4.4"]
alias witness_prop_4_4 := Witness.Ugander.witness_var_htExp_threeNet_le

/-- Monte Carlo estimation of core-exposure probabilities (§3.1): the paper only mentions it. -/
paper_not_formalized "§3.1 Monte Carlo core-exposure probabilities" (scope := noClaim)

/-- The greedy marking procedure of §4.2 as an algorithm; `ThreeNet` records its output
properties and `ThreeNet.exists_` constructs one non-algorithmically. -/
paper_not_formalized "§4.2 greedy marking procedure" (scope := definition)

/-- Figure 2(c), simulated variance for cycle powers: a simulation, not a claim. -/
paper_not_formalized "Figure 2(c)" (scope := numerical)

end Paper
end UganderKarrerBackstromKleinberg
end ExperimentLib
