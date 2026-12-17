/-
Index of Ogburn, Sofrygin, Díaz & van der Laan, "Causal inference for social network data"
(arXiv:1705.08527v6; JASA 119(545), 2024), by the paper's numbering. The paper numbers one
theorem (Theorem 1, the CLT for the TMLE), four lemmas (Lemmas 1–4, all in the proof of
Theorem 1), the assumptions (A1)–(A7) and equations (1)–(8). The unnumbered displays the index
cites are labelled by section: §3.3 (TMLE steps), §3.4 (rate of convergence), §4.1–§4.4 and the
appendix variance estimator.

The identification results, the efficient influence function and the TMLE update are exact and are
formalized on finite laws. The asymptotic results are not formalized as stated: Lemma 1 is false
without a variance floor (`not_tendsto_cdf_telescope`), and its corrected form
(`tendsto_cdf_depSum_of_var_floor`) is proved from the library's growing-degree dependency-graph
CLT. Theorem 1 rests on Lemmas 2–4, two of which have gaps, and on a neighbourhood radius that is
wrong under (A3) and under dynamic or stochastic interventions (`latent_radius_counterexample`,
`radius_counterexample`). `docs/notes/ogburn-proof-check.md` gives the verdicts.

Each alias carries a `paper_result` or `paper_witness` tag for the results index
(`lake exe results_index`, `docs/notes/results-index.md`); the results without Lean content are
recorded with `paper_not_formalized`.
-/
module

public import ExperimentLib.Papers.Ogburn.Witness
public import ExperimentLib.Papers.Ogburn.NetSEM
public import ExperimentLib.Papers.Ogburn.IdCounterexamples
public import ExperimentLib.Papers.Ogburn.WitnessApplied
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
  folders := ["ExperimentLib/Papers/Ogburn"]

/-! ### §2: the structural equations and the assumptions -/

/-- Eq. (1): the network structural equation model `C = f_C(ε_C)`, `X = f_X(W, ε_X)`,
`Y = f_Y(V, W, ε_Y)` with the summaries `Wᵢ = s_W(C, A)ᵢ`, `Vᵢ = s_X(X, A)ᵢ`. -/
@[paper_result "Eq. 1" (verdict := asStated)]
alias eq_1 := NetSEM

/-- (A6): the summary functions `s_W`, `s_X` have a fixed dimension; formalized by letting the
summaries take values in fixed finite types `𝒲`, `𝒱` shared by every unit. -/
@[paper_result "(A6)" (verdict := asStated)]
alias a6 := NetSEM

/-- (A1): the error vectors are independent. Formalized by its consequence `(ε_C, ε_X) ⊥ ε_Y`,
a product of the two blocks of the joint law, which is all identification uses. -/
@[paper_result "(A1)" (verdict := asStated)]
alias a1 := BlockIndep
/-- (A1) is needed: a latent trait shared by treatment and outcome breaks the g-formula. -/
@[paper_result "(A1)" (verdict := asStated)]
alias a1_needed := gFormula_ne_of_shared_latent

/-- (A2a): identically distributed errors give unit-independent outcome means. -/
@[paper_result "(A2a)" (verdict := asStated)]
alias a2a := NetSEM.homogeneous_of_identical

/-- (A2b) as printed: independence only for pairs with exactly one mutual contact. -/
@[paper_result "(A2b)" (verdict := corrected) (severity := minor)]
alias a2bPrinted := UniqueContactIndep
/-- (A2b) as printed is vacuous on a graph with no ties and allows complete dependence. -/
@[paper_result "(A2b)" (verdict := corrected) (severity := minor)]
alias a2b_printed_false := uniqueContactIndep_allows_dependence
/-- (A2b) with `∄`: pairwise independence outside `B₂(i)`. -/
@[paper_result "(A2b)" (verdict := corrected) (severity := minor)]
alias a2bPairwise := FarPairIndep
/-- `j ∈ B₂(i)` iff a tie or a mutual contact, the corrected reading of the quantifier. -/
@[paper_result "(A2b)" (verdict := corrected) (severity := minor)]
alias a2b_ball_two := mem_ball_two_iff
/-- Pairwise (A2b) on a graph with no ties (`K = 0`) and every other condition of Lemma 1. -/
@[paper_result "(A2b)" (verdict := corrected) (severity := minor)]
alias a2b_pairwise_false := farPairIndep_counterexample
/-- Pairwise (A2b) does not give a CLT: joint independence of sets is needed. -/
@[paper_result "(A2b)" (verdict := corrected) (severity := minor)]
alias a2b_pairwise_not_clt := pairwise_not_clt

/-- (A3b) in the joint form, for a latent trait shared within distance two. -/
@[paper_result "(A3b)" (verdict := corrected) (severity := moderate)]
alias a3b_joint := latent_indep_of_far
/-- (A3b) makes the dependency radius four, not two, even under static interventions. -/
@[paper_result "(A3b)" (verdict := corrected) (severity := moderate)]
alias a3b_radius := latent_radius_counterexample
/-- (A3b) has the same printed `∃!` and pairwise form as (A2b); the same counterexamples apply
with `ε_C` for `ε_Y`. -/
@[paper_result "(A3b)" (verdict := corrected) (severity := moderate)]
alias a3b_printed_false := uniqueContactIndep_allows_dependence
/-- (A3b), pairwise form, does not give a CLT. -/
@[paper_result "(A3b)" (verdict := corrected) (severity := moderate)]
alias a3b_pairwise_not_clt := pairwise_not_clt

/-- (A3a) is a condition on the joint law of `C` (identically distributed covariates); it enters
only the asymptotics, which are not formalized. -/
paper_not_formalized "(A3a)"

/-- (A4): the treatment and outcome errors are i.i.d. given the covariates. Independent node
errors give a dependency graph whose neighbourhoods are hop balls. -/
@[paper_result "(A4)" (verdict := asStated)]
alias a4 := ballDepGraph
/-- (A5): the covariate errors are i.i.d.; the same dependency graph, for the covariate
components. -/
@[paper_result "(A5)" (verdict := asStated)]
alias a5 := ballDepGraph
/-- (A5): the neighbourhoods of `ballDepGraph` are the radius-`2r` balls. -/
@[paper_result "(A5)" (verdict := asStated)]
alias a5_nbhd := nbhd_ballDepGraph

/-- (A7): positivity, the hypothesis `hpos` of the identification theorem. -/
@[paper_result "(A7)" (verdict := asStated)]
alias a7 := NetSEM.ogburn_identification

/-! ### §3.1–§3.2: identification -/

/-- Eq. (2): for a static intervention, `E[Ȳ*] = (1/n) ∑ᵢ E[m(s_X,i(x*), Wᵢ)]`, here with each
unit's own regression `mᵢ` (the corrected form; the printed common `m` needs homogeneity). -/
@[paper_result "Eq. 2" (verdict := corrected) (severity := minor)]
alias eq_2 := NetSEM.ogburn_identification_static
/-- Eq. (2) with the common `m` fails without homogeneity: `E[Ȳ*] = 2`, pooled value `5/3`. -/
@[paper_result "Eq. 2" (verdict := corrected) (severity := minor)]
alias eq_2_false := pooled_counterexample

/-- Eq. (3): `E[Ȳ*] = (1/n) ∑ᵢ ∑_{v,w} h*ᵢ(v, w) mᵢ(v, w)`, per unit. -/
@[paper_result "Eq. 3" (verdict := corrected) (severity := minor)]
alias eq_3 := gFormula
/-- Eq. (3) for one unit. -/
@[paper_result "Eq. 3" (verdict := corrected) (severity := minor)]
alias eq_3_unit := gFormula_unit
/-- Eq. (3) under a network SEM with any intervention. -/
@[paper_result "Eq. 3" (verdict := corrected) (severity := minor)]
alias eq_3_sem := NetSEM.ogburn_identification
/-- Eq. (3) with the common `m`: holds when the units' outcome means agree. -/
@[paper_result "Eq. 3" (verdict := corrected) (severity := minor)]
alias eq_3_pooled := gFormula_pooled
/-- Eq. (3): under homogeneity each unit's regression is the pooled one. -/
@[paper_result "Eq. 3" (verdict := corrected) (severity := minor)]
alias eq_3_mreg := mReg_eq_mPool
/-- Eq. (3) with the common `m` fails without homogeneity. -/
@[paper_result "Eq. 3" (verdict := corrected) (severity := minor)]
alias eq_3_false := pooled_counterexample
/-- Eq. (3): in the same example each unit's own regression recovers `E[Ȳ*] = 2`. -/
@[paper_result "Eq. 3" (verdict := corrected) (severity := minor)]
alias eq_3_unit_ok := pooled_counterexample_unit

/-- Eq. (4): the likelihood factorization; not formalized (the finite-law SEM factorizes by
construction). -/
paper_not_formalized "Eq. 4"

/-! ### §3.3: the efficient influence function and the TMLE -/

/-- Eq. (5): the influence function has mean zero at the truth. -/
@[paper_result "Eq. 5" (verdict := asStated)]
alias eq_5 := E_eif
/-- Eq. (5): double robustness in `h̄`. -/
@[paper_result "Eq. 5" (verdict := asStated)]
alias eq_5_dr_h := eif_doubleRobust_h
/-- Eq. (5): double robustness in `m̄`. -/
@[paper_result "Eq. 5" (verdict := asStated)]
alias eq_5_dr_m := eif_doubleRobust_m
/-- Eq. (5): the pooled parameter is the causal parameter under homogeneity. -/
@[paper_result "Eq. 5" (verdict := asStated)]
alias eq_5_causal := psiPool_eq_causal

/-- §3.3, TMLE step 1: the printed clever covariate `h̄*(V*ᵢ, Wᵢ)/h̄(Vᵢ, Wᵢ)`; typo-level, `V*ᵢ`
should be `Vᵢ`. -/
@[paper_result "§3.3, TMLE step 1" (verdict := corrected) (severity := minor)]
alias tmleStep1Printed := printedClever
/-- §3.3, TMLE step 1: the literal reading loses double robustness (mean −1 vs 0). -/
@[paper_result "§3.3, TMLE step 1" (verdict := corrected) (severity := minor)]
alias tmle_step_1_false := printedClever_counterexample
/-- §3.3, TMLE step 1, corrected: the clever covariate of Eq. (5). -/
@[paper_result "§3.3, TMLE step 1" (verdict := corrected) (severity := minor)]
alias tmle_step_1 := cleverPool

/-- §3.3, TMLE steps 3–5: the logistic fluctuation has a unique root when the weighted outcomes
are not degenerate. -/
@[paper_result "§3.3, TMLE steps 3–5" (verdict := asStated) (severity := remark)]
alias tmle_steps_unique := tmle_exists_unique
/-- §3.3, TMLE steps 3–5: the root maximizes the fluctuation likelihood. -/
@[paper_result "§3.3, TMLE steps 3–5" (verdict := asStated) (severity := remark)]
alias tmle_steps_max := tmle_isMax
/-- §3.3, TMLE steps 3–5: the update solves the influence-function equation. -/
@[paper_result "§3.3, TMLE steps 3–5" (verdict := asStated) (severity := remark)]
alias tmle_steps_eif := tmle_solves_eif
/-- §3.3, TMLE steps 3–5: the plug-in estimator equals a one-step estimator. -/
@[paper_result "§3.3, TMLE steps 3–5" (verdict := asStated) (severity := remark)]
alias tmle_steps_one_step := tmle_one_step

/-! ### §3.4: asymptotics -/

/-- Theorem 1: not formalized; its proof rests on Lemmas 2–4 and on dependency neighbourhoods of
radius two. The radius is four under (A3) or dynamic and stochastic interventions, Lemma 1 lacks
a variance floor, and Lemmas 3 and 4 conflate conditional and marginal normalizations.
`tendsto_cdf_depSum_of_var_floor` is the CLT the repair would use. -/
paper_not_formalized "Theorem 1" (severity := moderate)

/-- §3.4, rate of convergence: the lower bound `n/K² ≤ C_n` follows from the variance bound
`Var(∑ Uᵢ) ≤ B² n (K + 1)^{2r}`; the rest of the claim rides on Theorem 1. -/
@[paper_result "§3.4: rate of convergence" (verdict := partialProof) (severity := remark)]
alias rate_lower := var_sum_le_ball
/-- §3.4, rate of convergence: the variance identity behind the lower bound. -/
@[paper_result "§3.4: rate of convergence" (verdict := partialProof) (severity := remark)]
alias rate_var := var_sum_eq_ball
/-- §3.4, rate of convergence: bounded, mean-zero summands with radius-one dependence whose sum
has variance `1` for every `n`. The nondegenerate rate can then exceed `n`; at `C_n = n` the limit
is the degenerate `N(0, 0)`, which "some finite `σ²`" allows. -/
@[paper_result "§3.4: rate of convergence" (verdict := partialProof) (severity := remark)]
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

/-- Lemma 1, dependency-neighbourhood size: `|B_{2r}(i)| ≤ (K + 1)^{2r}` for maximum degree `K`, so
`|D_i| ≤ (K + 1)²` for friends of friends. -/
@[paper_result "Lemma 1, dependency-neighbourhood size" (verdict := corrected) (severity := nit)]
alias lemma_1_nbhd := card_ball_le
/-- Lemma 1, dependency-neighbourhood size: on the 5-cycle `|B₂(i)| = 5 > 2² = K²` when `K` counts
ties without the unit itself. -/
@[paper_result "Lemma 1, dependency-neighbourhood size" (verdict := corrected) (severity := nit)]
alias lemma_1_nbhd_cycle := c5_ball_two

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

/-- Lemma 4: sum of three asymptotically normal processes. Not formalized: the same normalization
gap as Lemma 3, and `Φ(x₂)` is printed for `Φ(x₁)`. -/
paper_not_formalized "Lemma 4" (severity := moderate)

/-- Eq. (7): Stein's bound for dependency neighbourhoods, cited from Ross (2011); the library's
Rinott-type bound is used instead in `tendsto_cdf_depSum_of_var_floor`. -/
paper_not_formalized "Eq. 7"

/-- Eq. (8): the ratio to show in the proof of Theorem 1; depends on Lemma 3's normalization. -/
paper_not_formalized "Eq. 8" (severity := moderate)

/-! ### §3.5 and the appendix: inference -/

/-- §3.5: the i.i.d. and parametric bootstrap variance estimators; not formalized. Its
`{C_I} ⊥ {C_J}` is the joint form of (A3b) (`pairwise_not_clt`). -/
paper_not_formalized "§3.5"

/-- Appendix, variance estimation: the estimator sums over pairs within distance two, but under
(A3) or dynamic and stochastic interventions dependent pairs reach distance four. -/
@[paper_result "Appendix: variance estimation" (verdict := corrected) (severity := moderate)]
alias app_var := var_sum_eq_ball
/-- Appendix, variance estimation, extension caveat: a pair at distance four with covariance
`1/36` under a stochastic intervention with i.i.d. covariates. The paper proves no theorem for the
§4 interventions, so this is a caveat for extending the estimator to them, not an error in a
stated result; the moderate finding rests on `app_var_latent`. -/
@[paper_result "Appendix: variance estimation" (verdict := corrected) (severity := moderate)]
alias app_var_radius := radius_counterexample
/-- Appendix, variance estimation: a pair at distance four with covariance `1/4` under (A3b). -/
@[paper_result "Appendix: variance estimation" (verdict := corrected) (severity := moderate)]
alias app_var_latent := latent_radius_counterexample

/-- Appendix, regularity conditions (bounded `h̄`, rates for the nuisance estimators); the
asymptotics they serve are not formalized. -/
paper_not_formalized "Appendix: regularity conditions"

/-! ### §4: interventions -/

/-- Eq. (6): the stochastic-intervention SEM, `X* ~ g*(· | W)`. -/
@[paper_result "Eq. 6" (verdict := asStated)]
alias eq6 := NetSEM.stochasticIntervention

/-- §4.1: identification under stochastic interventions, per unit. -/
@[paper_result "§4.1" (verdict := corrected) (severity := minor)]
alias sec_4_1 := NetSEM.ogburn_identification
/-- §4.1: the dynamic intervention. -/
@[paper_result "§4.1" (verdict := corrected) (severity := minor)]
alias sec41Dynamic := NetSEM.dynamicIntervention
/-- §4.1: the common-`m` display needs homogeneity. -/
@[paper_result "§4.1" (verdict := corrected) (severity := minor)]
alias sec_4_1_false := pooled_counterexample

/-- §4.2: peer effects as contrasts of interventions on alters' treatments; not formalized beyond
the intervention types. -/
paper_not_formalized "§4.2"

/-- §4.3: interventions on ties, deterministic. -/
@[paper_result "§4.3" (verdict := asStated)]
alias sec43 := NetSEM.tieIntervention
/-- §4.3: interventions on ties, random. -/
@[paper_result "§4.3" (verdict := asStated)]
alias sec43Random := NetSEM.randomTieIntervention

/-- §4.4: targeting hubs; a substantive discussion, not formalized. -/
paper_not_formalized "§4.4"

/-! ### Non-vacuity witnesses -/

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
