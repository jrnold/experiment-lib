/-
Index of Ogburn, Sofrygin, Díaz & van der Laan, "Causal inference for social network data"
(arXiv:1705.08527v6; JASA 119(545), 2024), by the paper's numbering. The paper numbers one
theorem (Theorem 1, the CLT for the TMLE), four lemmas (Lemmas 1–4, all in the proof of
Theorem 1), the assumptions (A1)–(A7) and equations (1)–(8). The unnumbered displays the index
cites are labelled by section: §3.3 (TMLE steps), §3.4 (rate of convergence), §3.5 (plug-in
variance), §4.1–§4.4 and the appendix variance estimator.

The identification results, the double robustness of the influence function and the TMLE update are
exact and are formalized on finite laws. Theorem 1 is false as stated under (A2) and (A3):
`rook_counterexample` gives networks with `K²/n → 0` on which every listed assumption holds and the
first-order estimator with the true nuisance functions is inconsistent. The dependency radius is
four, not two, under (A3) (`latent_pairs_counterexample`). Nothing here refutes Theorem 1 under (A4)
and (A5) with a static intervention. Lemma 1 is false without a variance floor
(`not_tendsto_cdf_telescope`), and its corrected form (`tendsto_cdf_depSum_of_var_floor`) is proved
from the library's growing-degree dependency-graph CLT. The equal-degree rate of §3.4
(`clique_rate_counterexample`) and the plug-in variance of §3.5 (`plugIn_counterexample`) are also
false as stated. `docs/notes/ogburn-proof-check.md` gives the verdicts.

Each alias carries a `paper_result` or `paper_witness` tag for the results index
(`lake exe results_index`, `docs/notes/results-index.md`); the results without Lean content are
recorded with `paper_not_formalized`.
-/
module

public import ExperimentLib.Papers.Ogburn.Witness
public import ExperimentLib.Papers.Ogburn.NetSEM
public import ExperimentLib.Papers.Ogburn.IdCounterexamples
public import ExperimentLib.Papers.Ogburn.WitnessApplied
public import ExperimentLib.Papers.Ogburn.RookCounterexample
public import ExperimentLib.Papers.Ogburn.VarianceCounterexamples
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace Ogburn
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Causal inference for social network data"
  authors := ["Elizabeth L. Ogburn", "Oleg Sofrygin", "Iván Díaz", "Mark J. van der Laan"]
  arxiv := "1705.08527"
  arxivVersion := 6
  venue := some "Journal of the American Statistical Association 119(545), 597–611 (2024)"
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-667"]
  note := "docs/notes/ogburn-proof-check.md"
  source := .latex
  review := .rederivation
  folders := ["ExperimentLib/Papers/Ogburn"]

/-! ### §2 and §3.1: the structural equations and the assumptions -/

/-- Eq. (1): `Cᵢ = f_C(ε_C,i)`, `Xᵢ = f_X({Cⱼ : A_ij = 1}, ε_X,i)` and
`Yᵢ = f_Y({Xⱼ}, {Cⱼ}, ε_Y,i)` on a network, each equation reading only units with `A_ij = 1`. -/
@[paper_result "Eq. 1" (verdict := asStated) (scope := definition)]
alias eq_1 := NetworkModel

/-- Eq. (1): every model in the summary form (A6) is a model of eq. (1). -/
@[paper_result "Eq. 1" (verdict := asStated) (scope := definition)]
alias eq_1_from_a6 := NetSEM.toNetworkModel

/-- (A6): the model depends on alters through summaries `Wᵢ = s_C,i({Cⱼ : A_ij = 1})` and
`Vᵢ = s_X,i({Xⱼ : A_ij = 1})` with values in types shared by all units (finite in the theorems
that use them). The equations may depend on `Kᵢ`, as the text after eq. (1) allows. -/
@[paper_result "(A6)" (verdict := asStated) (scope := definition)]
alias a6 := NetSEM

/-- (A1): the vectors `ε_C`, `ε_X` and `ε_Y` are mutually independent, for errors on a finite
probability space. -/
@[paper_result "(A1)" (verdict := asStated) (scope := definition)]
alias a1 := ErrorsIndep

/-- (A1) gives the product form `(ε_C, ε_X) ⊥ ε_Y` that identification uses. -/
@[paper_result "(A1)" (verdict := asStated) (scope := definition)]
alias a1_block := blockIndep_of_errorsIndep

/-- (A1) is needed: a latent trait shared by treatment and outcome breaks the g-formula. -/
@[paper_result "(A1)" (verdict := asStated) (scope := definition)]
alias a1_needed := gFormula_ne_of_shared_latent

/-- (A2a): the unit errors are identically distributed, asked of `ε_X` and of `ε_Y`. -/
@[paper_result "(A2a)" (verdict := asStated) (scope := definition)]
alias a2a := IdentDistErr

/-- (A2a) with an outcome equation that is the same at every unit's degree gives
unit-independent outcome means. -/
@[paper_result "(A2a)" (verdict := asStated) (scope := definition)]
alias a2a_homogeneous := NetSEM.homogeneous_of_identical

/-- (A2b) as printed: independence only for pairs with no tie and exactly one mutual contact. -/
@[paper_result "(A2b)" (verdict := corrected) (severity := minor) (scope := definition)]
alias a2bPrinted := UniqueContactIndep

/-- (A2b) as printed is vacuous on a graph with no ties and allows complete dependence. -/
@[paper_result "(A2b)" (verdict := corrected) (severity := minor) (scope := definition)]
alias a2b_printed_false := uniqueContactIndep_allows_dependence

/-- (A2b), repaired: for any two sets of units with no tie and no mutual contact between them,
the errors of one are jointly independent of those of the other, the form §3.5 writes as
`{C_I} ⊥ {C_J}`. -/
@[paper_result "(A2b)" (verdict := corrected) (severity := minor) (scope := definition)]
alias a2bJoint := FarIndep

/-- (A2b) with `∄` for `∃!`: pairwise independence outside `B₂(i)`. -/
@[paper_result "(A2b)" (verdict := corrected) (severity := minor) (scope := definition)]
alias a2bPairwise := FarPairIndep

/-- (A2b): the joint form implies the pairwise one. -/
@[paper_result "(A2b)" (verdict := corrected) (severity := minor) (scope := definition)]
alias a2b_joint_pairwise := FarIndep.farPairIndep

/-- (A2b): `j ∈ B₂(i)` iff `i` and `j` share a tie or a mutual contact. -/
@[paper_result "(A2b)" (verdict := corrected) (severity := minor) (scope := definition)]
alias a2b_ball_two := mem_ball_two_iff

/-- (A2b), pairwise: fair-sign errors on a graph with no ties that meet every stated condition
of Lemma 1 except the dependency neighbourhoods. -/
@[paper_result "(A2b)" (verdict := corrected) (severity := minor) (scope := definition)]
alias a2b_pairwise_false := farPairIndep_counterexample

/-- (A2b), pairwise, does not give a CLT, so joint independence of sets is needed. -/
@[paper_result "(A2b)" (verdict := corrected) (severity := minor) (scope := definition)]
alias a2b_pairwise_not_clt := pairwise_not_clt

/-- (A3a): the covariate errors `ε_C` are identically distributed. -/
@[paper_result "(A3a)" (verdict := asStated) (scope := definition)]
alias a3a := IdentDistErr

/-- (A3b), repaired: the covariate errors of any two sets of units with no tie and no mutual
contact between them are jointly independent. -/
@[paper_result "(A3b)" (verdict := corrected) (severity := moderate) (scope := definition)]
alias a3bJoint := FarIndep

/-- (A3b) has the printed `∃!` of (A2b), and the same example applies with `ε_C` for `ε_Y`. -/
@[paper_result "(A3b)" (verdict := corrected) (severity := moderate) (scope := definition)]
alias a3b_printed_false := uniqueContactIndep_allows_dependence

/-- (A3b) in the joint form makes statistics that read `C` one tie away uncorrelated beyond four
ties, not two. -/
@[paper_result "(A3b)" (verdict := corrected) (severity := moderate) (scope := definition)]
alias a3b_radius_four := cov_eq_zero_of_farIndep

/-- (A3b) does allow covariance at four ties, even under static interventions. -/
@[paper_result "(A3b)" (verdict := corrected) (severity := moderate) (scope := definition)]
alias a3b_radius := latent_radius_counterexample

/-- (A3b): the latent law of that example is jointly independent across far sets. -/
@[paper_result "(A3b)" (verdict := corrected) (severity := moderate) (scope := definition)]
alias a3b_joint_example := latent_indep_of_far

/-- (A3b), pairwise form, does not give a CLT. -/
@[paper_result "(A3b)" (verdict := corrected) (severity := moderate) (scope := definition)]
alias a3b_pairwise_not_clt := pairwise_not_clt

/-- (A4): given `C` the errors `ε_X` are i.i.d., and given `(C, X)` the errors `ε_Y` are; each
half is this predicate. -/
@[paper_result "(A4)" (verdict := asStated) (scope := definition)]
alias a4 := IIDGiven

/-- (A4): independent node errors give a dependency graph whose neighbourhoods are hop balls. -/
@[paper_result "(A4)" (verdict := asStated) (scope := definition)]
alias a4_dep_graph := ballDepGraph

/-- (A5): the covariate errors `ε_C` are i.i.d. -/
@[paper_result "(A5)" (verdict := asStated) (scope := definition)]
alias a5 := IIDErrors

/-- (A5): the same dependency graph, for the covariate components. -/
@[paper_result "(A5)" (verdict := asStated) (scope := definition)]
alias a5_dep_graph := ballDepGraph

/-- (A5): the neighbourhoods of `ballDepGraph` are the radius-`2r` balls. -/
@[paper_result "(A5)" (verdict := asStated) (scope := definition)]
alias a5_nbhd := nbhd_ballDepGraph

/-- (A7): `P(Vᵢ = v | Wᵢ = w) > 0` for every unit, every `w` in the support of `Wᵢ` and every
`v` in the range of `V*ᵢ`. -/
@[paper_result "(A7)" (verdict := asStated) (scope := definition)]
alias a7 := Positivity

/-- (A7) implies the weaker support inclusion that the identification theorems assume. -/
@[paper_result "(A7)" (verdict := asStated) (scope := definition)]
alias a7_support := Positivity.support

/-! ### §3.1–§3.2: identification -/

/-- Eq. (2) with each unit's own regression `mᵢ`: `E[Ȳ*] = (1/n) ∑ᵢ E[mᵢ(s_X,i(x*), Wᵢ)]`. -/
@[paper_result "Eq. 2" (verdict := corrected) (severity := minor)]
alias eq_2 := NetSEM.ogburn_identification_static

/-- Eq. (2) as printed, with one regression `m`, when the units' outcome means agree. -/
@[paper_result "Eq. 2" (verdict := corrected) (severity := minor)]
alias eq_2_pooled := NetSEM.ogburn_identification_static_pooled

/-- Eq. (2) with a common `m` fails when `f_Y` depends on `Kᵢ` and `W` does not record it:
`E[Ȳ*] = 7/3`, formula `2`. -/
@[paper_result "Eq. 2" (verdict := corrected) (severity := minor)]
alias eq_2_false := degree_pooled_counterexample

/-- Eq. (3) with each unit's own regression: `E[Ȳ*] = (1/n) ∑ᵢ ∑_{v,w} h*ᵢ(v, w) mᵢ(v, w)`. -/
@[paper_result "Eq. 3" (verdict := corrected) (severity := minor)]
alias eq_3 := gFormula

/-- Eq. (3) for one unit. -/
@[paper_result "Eq. 3" (verdict := corrected) (severity := minor)]
alias eq_3_unit := gFormula_unit

/-- Eq. (3) in the network model, for any intervention, with each unit's own regression. -/
@[paper_result "Eq. 3" (verdict := corrected) (severity := minor)]
alias eq_3_sem := NetSEM.ogburn_identification

/-- Eq. (3) with the common `m` holds when the units' outcome means agree. -/
@[paper_result "Eq. 3" (verdict := corrected) (severity := minor)]
alias eq_3_pooled := gFormula_pooled

/-- Eq. (3): then each unit's regression is the pooled one. -/
@[paper_result "Eq. 3" (verdict := corrected) (severity := minor)]
alias eq_3_mreg := mReg_eq_mPool

/-- Eq. (3) with a common `m` fails when `f_Y` depends on `Kᵢ` and `W` does not record it. -/
@[paper_result "Eq. 3" (verdict := corrected) (severity := minor)]
alias eq_3_false := degree_pooled_counterexample

/-- Eq. (3): the same failure in two units with unit-specific equations, `2` against `5/3`. -/
@[paper_result "Eq. 3" (verdict := corrected) (severity := minor)]
alias eq_3_false_two_units := pooled_counterexample

/-- Eq. (3): in that example each unit's own regression recovers `E[Ȳ*] = 2`. -/
@[paper_result "Eq. 3" (verdict := corrected) (severity := minor)]
alias eq_3_unit_ok := pooled_counterexample_unit

/-- Eq. (4): the likelihood factorization; not formalized (the finite-law model factorizes by
construction). -/
paper_not_formalized "Eq. 4" (scope := definition)

/-! ### §3.3: the influence function and the TMLE -/

/-- Eq. (5): the mean of the estimating function for any working regression, weight and centre.
That `D_n` is an influence function is cited and not formalized. -/
@[paper_result "Eq. 5" (verdict := partialProof) (scope := cited)]
alias eq_5 := E_eif

/-- Eq. (5): with the true `h̄*/h̄`, the estimating function has mean zero at `ψ_pool` for any
`m'`. -/
@[paper_result "Eq. 5" (verdict := partialProof) (scope := cited)]
alias eq_5_dr_h := eif_doubleRobust_h

/-- Eq. (5): with the true pooled `m`, it has mean zero at `ψ_pool` for any weight. -/
@[paper_result "Eq. 5" (verdict := partialProof) (scope := cited)]
alias eq_5_dr_m := eif_doubleRobust_m

/-- Eq. (5): `ψ_pool = E[Ȳ*]` when the units' outcome means agree. -/
@[paper_result "Eq. 5" (verdict := partialProof) (scope := cited)]
alias eq_5_causal := psiPool_eq_causal

/-- §3.3, TMLE step 1: the printed weight `h̄*(V*ᵢ, Wᵢ)/h̄(Vᵢ, Wᵢ)`; `V*ᵢ` should be `Vᵢ`, a
typo-level slip. -/
@[paper_result "§3.3, TMLE step 1" (verdict := corrected) (severity := minor) (scope := definition)]
alias tmleStep1Printed := printedClever

/-- §3.3, TMLE step 1: the literal reading loses double robustness (mean `−1` against `0`). -/
@[paper_result "§3.3, TMLE step 1" (verdict := corrected) (severity := minor) (scope := definition)]
alias tmle_step_1_false := printedClever_counterexample

/-- §3.3, TMLE step 1, corrected: the weight of eq. (5). -/
@[paper_result "§3.3, TMLE step 1" (verdict := corrected) (severity := minor) (scope := definition)]
alias tmle_step_1 := cleverPool

/-- §3.3, TMLE steps 3–5: the logistic fluctuation has a unique root when the weighted outcomes
are not degenerate. -/
@[paper_result "§3.3, TMLE steps 3–5" (verdict := partialProof) (severity := remark)]
alias tmle_steps_unique := tmle_exists_unique

/-- §3.3, TMLE steps 3–5: the root maximizes the fluctuation likelihood. -/
@[paper_result "§3.3, TMLE steps 3–5" (verdict := partialProof) (severity := remark)]
alias tmle_steps_max := tmle_isMax

/-- §3.3, TMLE steps 3–5: the update solves the influence-function equation. The stated
consistency is not formalized, and asymptotic normality under (A2) and (A3) fails with Theorem 1
(in Lean for the first-order estimator; for the TMLE by hand). -/
@[paper_result "§3.3, TMLE steps 3–5" (verdict := partialProof) (severity := remark)]
alias tmle_steps_eif := tmle_solves_eif

/-- §3.3, TMLE steps 3–5: a second fluctuation returns a zero update. -/
@[paper_result "§3.3, TMLE steps 3–5" (verdict := partialProof) (severity := remark)]
alias tmle_steps_one_step := tmle_one_step

/-! ### §3.4: asymptotics -/

/-- Theorem 1 is false under (A2) and (A3): on a rook's graph with leaves, `K²/n → 0` and every
listed assumption holds, but the first-order estimator with the true nuisance functions stays at
least `1/8` from `ψₙ` with probability tending to one, so no scaling `Cₙ ≥ n/K²` gives a normal
limit. -/
@[paper_result "Theorem 1" (verdict := falseCounterexample) (severity := major)]
alias theorem_1_false := rook_counterexample

/-- Theorem 1, the same example: no probability law has a distribution function that those of
`√Cₙ(ψ̂ − ψₙ)` converge to at every `s ≠ 0`, so no normal law, degenerate or not, is its
limit. -/
@[paper_result "Theorem 1" (verdict := falseCounterexample) (severity := major)]
alias theorem_1_no_limit := rook_no_limit

/-- Theorem 1, the same example, at a finite size: `P(|ψ̂ − ψₙ| < 1/8) ≤ 192/n` for `D ≥ 15`. -/
@[paper_result "Theorem 1" (verdict := falseCounterexample) (severity := major)]
alias theorem_1_far := rook_far

/-- Theorem 1: the example satisfies (A1), (A2), (A3) and (A7) for every size. -/
@[paper_result "Theorem 1" (verdict := falseCounterexample) (severity := major)]
alias theorem_1_conditions := rook_conditions

/-- §3.4: with equal degrees the rate need not be `√(n/K²)`. On cliques of size `K` with i.i.d.
outcomes it is `√n`: at `√(n/K²)` the variance tends to zero. -/
@[paper_result "§3.4: rate of convergence" (verdict := falseCounterexample) (severity := moderate)]
alias rate_equal_degree_false := clique_rate_counterexample

/-- §3.4, a case where the lower bound on the rate holds: for independent node errors and
summands that read one hop, `Var(∑ Uᵢ) ≤ B² n K²`. -/
@[paper_result "§3.4: rate of convergence" (verdict := falseCounterexample) (severity := moderate)]
alias rate_lower := var_sum_le_ball

/-- §3.4: the variance identity behind that bound. -/
@[paper_result "§3.4: rate of convergence" (verdict := falseCounterexample) (severity := moderate)]
alias rate_var := var_sum_eq_ball

/-- §3.4: bounded, mean-zero summands with radius-one dependence whose sum has variance `1` for
every `n`, so bounded degrees do not force the rate `√n` for general summands. -/
@[paper_result "§3.4: rate of convergence" (verdict := falseCounterexample) (severity := moderate)]
alias rate_upper := var_sum_telescopeU

/-- Lemma 1, as printed: the telescoping summands meet every hypothesis but have no CLT. -/
@[paper_result "Lemma 1" (verdict := corrected) (severity := moderate)]
alias lemma_1_false := not_tendsto_cdf_telescope

/-- Lemma 1: the finite statement behind the counterexample. -/
@[paper_result "Lemma 1" (verdict := corrected) (severity := moderate)]
alias lemma_1_false_finite := telescope_clt_counterexample

/-- Lemma 1, corrected: add a variance floor `Var ≥ c·n`; then `m⁴/n → 0` suffices. -/
@[paper_result "Lemma 1" (verdict := corrected) (severity := moderate)]
alias lemma_1 := tendsto_cdf_depSum_of_var_floor

/-- Lemma 1, dependency-neighbourhood size: `|D_i| ≤ K²`, as printed, since `K = Δ + 1` counts
the unit. -/
@[paper_result "Lemma 1, dependency-neighbourhood size" (verdict := asStated)]
alias lemma_1_nbhd := card_ball_le

/-- Lemma 2 (remove the dependence on ties): inherits Lemma 1's gap, and the proof ignores the
renormalization. The corrected Lemma 1 covers irregular neighbourhoods. -/
@[paper_result "Lemma 2" (verdict := corrected) (severity := moderate)]
alias lemma_2 := tendsto_cdf_depSum_of_var_floor

/-- Lemma 2: the same counterexample. -/
@[paper_result "Lemma 2" (verdict := corrected) (severity := moderate)]
alias lemma_2_false := not_tendsto_cdf_telescope

/-- Lemma 3: conditional CLT given `C` to a marginal CLT. Not formalized: the proof writes
`P(Z ≤ x) = ∫ P(Z' ≤ x | C)` with the conditional standardization in place of the marginal one,
which gives a scale mixture of normals unless `σ(C)/σ → 1` in probability. -/
paper_not_formalized "Lemma 3" (severity := moderate)

/-- Lemma 4: sum of three asymptotically normal processes. Not formalized: the same
normalization gap as Lemma 3, and `Φ(x₂)` is printed for `Φ(x₁)`. -/
paper_not_formalized "Lemma 4" (severity := moderate)

/-- Eq. (7): Stein's bound for dependency neighbourhoods, cited from Ross (2011); the library's
Rinott-type bound is used instead in `tendsto_cdf_depSum_of_var_floor`. -/
paper_not_formalized "Eq. 7" (scope := cited)

/-- Eq. (8): the ratio to show in the proof of Theorem 1; depends on Lemma 3's normalization. -/
paper_not_formalized "Eq. 8" (severity := moderate)

/-! ### §3.5 and the appendix: inference -/

/-- §3.5: the plug-in variance that puts `ψ̂` for `ψₙ` in every unit's term is inconsistent when
unit means differ. On isolated units and tied pairs `n Var(ψ̂) = 1/64`, and the plug-in value is
at least `1/12` for every data set and every fitted `m`. -/
@[paper_result "§3.5: plug-in variance" (verdict := falseCounterexample) (severity := moderate)]
alias plug_in_false := plugIn_counterexample

/-- §3.5, the rest: the parametric bootstrap and the options under latent dependence; not
formalized. Its `{C_I} ⊥ {C_J}` is the joint form of (A3b) (`FarIndep`). -/
paper_not_formalized "§3.5"

/-- Appendix, variance estimation: under (A3b) the pairs sharing a tie or a mutual contact are
not enough. On a path with a shared trait two ties apart the variance is `53/4` and those pairs
give `47/4`. -/
@[paper_result "Appendix: variance estimation" (verdict := corrected) (severity := moderate)]
alias app_var_false := latent_pairs_counterexample

/-- Appendix, variance estimation, corrected: under the joint form of (A3b), sum over pairs
within four ties for components that read `C` one tie away. -/
@[paper_result "Appendix: variance estimation" (verdict := corrected) (severity := moderate)]
alias app_var_four := var_sum_eq_ball_four

/-- Appendix, variance estimation: with independent node errors and components that read one tie
away, the pairs within two ties are enough. -/
@[paper_result "Appendix: variance estimation" (verdict := corrected) (severity := moderate)]
alias app_var := var_sum_eq_ball

/-- Appendix, variance estimation: the example satisfies the joint form of (A3b). -/
@[paper_result "Appendix: variance estimation" (verdict := corrected) (severity := moderate)]
alias app_var_law := latent_farIndep

/-- Appendix, variance estimation: a pair at distance four with covariance `1/36` under a
stochastic intervention with i.i.d. covariates. §4.1 asserts that Theorem 1 covers these
interventions. -/
@[paper_result "Appendix: variance estimation" (verdict := corrected) (severity := moderate)]
alias app_var_radius := radius_counterexample

/-- Appendix, variance estimation: a pair at distance four with covariance `1/4` under (A3b). -/
@[paper_result "Appendix: variance estimation" (verdict := corrected) (severity := moderate)]
alias app_var_latent := latent_radius_counterexample

/-- Appendix, regularity conditions (bounded `h̄*/h̄`, entropy, rates for the nuisance
estimators); the asymptotics they serve are not formalized. -/
paper_not_formalized "Appendix: regularity conditions" (scope := definition)

/-! ### §4: interventions -/

/-- Eq. (6): `X*ⱼ = f_X(s*_C,X,j(C), ε_X,j)` and `V*ᵢ = s*_X,i(X*)` for user-specified `s*_C,X`
and `s*_X`, with the model's own treatment equation and errors. -/
@[paper_result "Eq. 6" (verdict := asStated) (scope := definition)]
alias eq6 := NetSEM.summaryIntervention

/-- Eq. (6): the counterfactual treatments `X*`. -/
@[paper_result "Eq. 6" (verdict := asStated) (scope := definition)]
alias eq6Treatments := NetSEM.Xstar

/-- §4.1: identification for any intervention, with each unit's own regression. -/
@[paper_result "§4.1" (verdict := corrected) (severity := minor)]
alias sec_4_1 := NetSEM.ogburn_identification

/-- §4.1: the display as printed, with one regression `m`, when the units' outcome means agree. -/
@[paper_result "§4.1" (verdict := corrected) (severity := minor)]
alias sec_4_1_pooled := NetSEM.ogburn_identification_pooled

/-- §4.1: the display with a common `m` fails when `f_Y` depends on `Kᵢ`; the example is static,
a degenerate stochastic intervention. -/
@[paper_result "§4.1" (verdict := corrected) (severity := minor)]
alias sec_4_1_false := degree_pooled_counterexample

/-- §4.1: the dynamic intervention. -/
@[paper_result "§4.1" (verdict := corrected) (severity := minor)]
alias sec41Dynamic := NetSEM.dynamicIntervention

/-- §4.1: a stochastic intervention drawn from a user-specified kernel through separate
randomness. -/
@[paper_result "§4.1" (verdict := corrected) (severity := minor)]
alias sec41Stochastic := NetSEM.stochasticIntervention

/-- §4.2: peer effects as contrasts of interventions on alters' treatments; not formalized
beyond the intervention types. -/
paper_not_formalized "§4.2" (scope := definition)

/-- §4.3: interventions on the ties in `s_X`, with a fixed adjacency matrix. -/
@[paper_result "§4.3" (verdict := asStated) (scope := definition)]
alias sec43 := NetSEM.tieIntervention

/-- §4.3: interventions on the ties in `s_C,X`: treatments respond to the covariates of the
units tied in `A*`. -/
@[paper_result "§4.3" (verdict := asStated) (scope := definition)]
alias sec43Covariate := NetSEM.covTieIntervention

/-- §4.3: interventions on network features, with a random adjacency matrix. -/
@[paper_result "§4.3" (verdict := asStated) (scope := definition)]
alias sec43Random := NetSEM.randomTieIntervention

/-- §4.4: targeting hubs; a substantive discussion, not formalized. -/
paper_not_formalized "§4.4" (scope := noClaim)

/-! ### Non-vacuity witnesses -/

/-- (A1) holds for the errors of the Theorem 1 example. -/
@[paper_witness "(A1)"]
alias witness_a1 := rook_errorsIndep
/-- The joint form of (A2b) holds for its outcome errors. -/
@[paper_witness "(A2b)"]
alias witness_a2b_joint := rook_outcomes
/-- The joint form of (A3b) holds for its covariate errors, which are dependent across units. -/
@[paper_witness "(A3b)"]
alias witness_a3b_joint := rook_covariates
/-- (A7) holds in that example. -/
@[paper_witness "(A7)"]
alias witness_a7 := rook_positivity
/-- Eq. (2) with a common `m` applies to that example. -/
@[paper_witness "Eq. 2"]
alias witness_eq_2 := rook_identification

/-- The identification hypotheses hold together with latent dependence inside each block. -/
@[paper_witness "Eq. 3"]
alias witness_eq_3 := Witness.witness_identification
/-- `gFormula_pooled` applied to the witness. -/
@[paper_witness "Eq. 3"]
alias witness_eq_3_pooled := Witness.witness_identification_pooled
/-- The TMLE fluctuation has a unique root for a non-degenerate sample. -/
@[paper_witness "§3.3, TMLE steps 3–5"]
alias witness_tmle := Witness.witness_tmle
/-- Every hypothesis of the corrected Lemma 1 holds for i.i.d. signs. -/
@[paper_witness "Lemma 1"]
alias witness_lemma_1 := Witness.tendsto_cdf_depSum_signs
/-- Every hypothesis of the corrected Lemma 1 holds on a cycle with overlapping neighbourhoods
(`U_k = ξ_k + ξ_{k+1}`, `m = 9`). -/
@[paper_witness "Lemma 1"]
alias witness_lemma_1_cycle := Witness.tendsto_cdf_depSum_cycle
/-- (A2b): pairwise (A2b) holds on two signs, and `pairwise_not_clt` holds for its family. -/
@[paper_witness "(A2b)"]
alias witness_a2b_pairwise_applied := WitnessApplied.a2b_pairwise_model
/-- The hypotheses of `latent_indep_of_far` are satisfiable. -/
@[paper_witness "(A3b)"]
alias witness_latent_indep_of_far_applied := WitnessApplied.latent_indep_of_far_model
/-- Every hypothesis of `tendsto_cdf_depSum_of_var_floor` (Lemma 2, corrected) holds for i.i.d.
signs. -/
@[paper_witness "Lemma 2"]
alias witness_lemma_2 := Witness.tendsto_cdf_depSum_signs

end Paper
end Ogburn
end ExperimentLib
