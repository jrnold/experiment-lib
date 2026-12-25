/-
Index of Sussman & Airoldi, "Elements of estimation theory for causal effects in the presence of
network interference" (arXiv:1702.03578), by the paper's numbering. Definitions, remarks, examples,
propositions and theorems share one counter per section, as in the paper; equations are cited by
their LaTeX label's printed number. Each numbered result with Lean content has an alias pointing to
the Lean result that formalizes it. Where the printed statement is wrong, the alias names the
counterexample and the repair; `docs/notes/sussman-airoldi-proof-check.md` gives the verdicts and
severities.

The results the note marks as new (the exposure HT estimator is the MIV LUE for every uncorrelated
prior, and the `tauHat`, Ugander and SNIPE bridges) have no paper label and are not tagged.

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`).
-/
module

public import ExperimentLib.Papers.SussmanAiroldi.Witness
public import ExperimentLib.Papers.SussmanAiroldi.SussmanAiroldiSANASIA
public import ExperimentLib.Papers.SussmanAiroldi.SussmanAiroldiSnipe
public import ExperimentLib.Papers.SussmanAiroldi.SussmanAiroldiUnique
public import ExperimentLib.Papers.SussmanAiroldi.SussmanAiroldiExamples
public import ExperimentLib.Papers.SussmanAiroldi.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace SussmanAiroldi
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title :=
    "Elements of estimation theory for causal effects in the presence of network interference"
  authors := ["Daniel L. Sussman", "Edoardo M. Airoldi"]
  arxiv := "1702.03578"
  arxivVersion := 1
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/sussman-airoldi-proof-check.md"
  folders := ["ExperimentLib/Papers/SussmanAiroldi"]
  source := .latex
  review := .rederivation

/-! ### Sections 3 and 4: assumptions and parametrizations -/

/-- Definition 3.1: neighborhood interference (NIA). -/
@[paper_result "Definition 3.1" (verdict := asStated) (scope := definition)]
alias def_3_1 := NIA
/-- Definition 3.3: additive main effects. -/
@[paper_result "Definition 3.3" (verdict := asStated) (scope := definition)]
alias definition33 := AddMain
/-- Definition 3.4: additive interference. -/
@[paper_result "Definition 3.4" (verdict := asStated) (scope := definition)]
alias definition34 := AddInterf
/-- Definition 3.5: symmetrically received interference. -/
@[paper_result "Definition 3.5" (verdict := asStated) (scope := definition)]
alias definition35 := SymRecv
/-- Definition 3.5, "equivalently": under NIA, symmetric reception means depending only on the
treated degree. -/
@[paper_result "Definition 3.5" (verdict := asStated) (scope := definition)]
alias def_3_5_equiv := nia_and_symRecv_iff
/-- Definition 3.6: symmetrically sent interference. -/
@[paper_result "Definition 3.6" (verdict := asStated) (scope := definition)]
alias definition36 := SymSent

/-- Eq. (4.2): the SANIA parametrization, as an iff. -/
@[paper_result "Eq. (4.2)" (verdict := asStated)]
alias eq_4_2 := sania_iff
/-- Appendix A: the ANAIA parametrization; it is the linear model of `BiasReduction` with `B` on
the network and the diagonal. The appendix writes `g_ij` for `g_ji`. -/
@[paper_result "Appendix A, ANAIA parametrization" (verdict := asStated) (severity := nit)]
alias appA_anaia := anaia_iff
/-- Appendix A: the ANAIA parametrization is the linear model `linB`. -/
@[paper_result "Appendix A, ANAIA parametrization" (verdict := asStated) (severity := nit)]
alias appA_anaia_linB := anaia_iff_linB
/-- Proposition 4.1: under SANASIA, `γ` is constant on components of `h`. -/
@[paper_result "Proposition 4.1" (verdict := asStated) (severity := remark)]
alias prop_4_1 := sanasia_param
/-- Proposition 4.1, sharpened to an iff along `h`-edges. -/
@[paper_result "Proposition 4.1" (verdict := asStated) (severity := remark)]
alias prop_4_1_iff := sanasia_iff
/-- §4.2: under NIA, `β̄` is the mean of the `βᵢ` in
`Yᵢ(z) = αᵢ + βᵢ zᵢ + Γᵢ(z_{Nᵢ}) + zᵢ Δᵢ(z_{Nᵢ})`. -/
@[paper_result "§4.2, β̄ is the mean of the βᵢ" (verdict := asStated)]
alias sec_4_2_nia := dirEffect_niaOut
/-- §4.2: the NIA parametrization the previous alias uses, as an iff. -/
@[paper_result "§4.2, β̄ is the mean of the βᵢ" (verdict := asStated)]
alias sec_4_2_nia_iff := nia_iff
/-- §4.2: under SANIA, `β̄` is the mean of the `βᵢ`. -/
@[paper_result "§4.2, β̄ is the mean of the βᵢ" (verdict := asStated)]
alias sec_4_2_sania := dirEffect_saniaOut
/-- §4.2: under SANASIA, `β̄` is the mean of the `βᵢ`. -/
@[paper_result "§4.2, β̄ is the mean of the βᵢ" (verdict := asStated)]
alias sec_4_2_sanasia := dirEffect_sanasiaOut

/-! ### Section 5: existence of linear unbiased estimators -/

/-- Proposition 5.1: the NIA constraints C1–C4 characterize linear unbiased estimators. -/
@[paper_result "Proposition 5.1" (verdict := asStated)]
alias prop_5_1 := nia_isLUE_iff
/-- §5.1.2: the SANIA constraints C1, C2, C3′. The paper restates the parametrization with
`βᵢ` for `βᵢzᵢ`. -/
@[paper_result "§5.1.2, SANIA constraints" (verdict := asStated) (severity := nit)]
alias sec_5_1_2 := sania_isLUE_iff
/-- Proposition 5.2: under NIA an unbiased linear estimator exists iff each unit is treated and in
control with no treated neighbor with positive probability. The proof's second weight has a typo
(`p(z)⁻¹` for `p(z')⁻¹`). -/
@[paper_result "Proposition 5.2" (verdict := asStated) (severity := nit)]
alias prop_5_2 := nia_exists_lue_iff
/-- Proposition 5.2: the stratified HT estimator on the cells `(1, 0)`, `(0, 0)` is unbiased. -/
@[paper_result "Proposition 5.2" (verdict := asStated) (severity := nit)]
alias prop_5_2_stratHT := nia_isLUE_stratHT_zero
/-- Proposition 5.4: existence of an unbiased linear estimator under SANIA. -/
@[paper_result "Proposition 5.4" (verdict := asStated)]
alias prop_5_4 := sania_exists_lue_iff
/-- Proposition 5.4: the degree-stratified HT estimator is unbiased. -/
@[paper_result "Proposition 5.4" (verdict := asStated)]
alias prop_5_4_stratHT := stratHT_isLUE
/-- §5.1.3: the SANASIA constraint C3″. -/
@[paper_result "§5.1.3, constraint C3″" (verdict := asStated)]
alias sec_5_1_3 := sanasia_isLUE_iff
/-- §5.1.3: a necessary and sufficient condition for existence under SANASIA, which the paper
says it has not found. -/
@[paper_result "§5.1.3, existence under SANASIA" (verdict := asStated) (severity := remark)]
alias sec_5_1_3_exists := sanasia_exists_lue_iff
/-- Example 5.6: on the complete graph no design supported on `k` treated has an unbiased linear
estimator under NIA, SANIA, or SANASIA. -/
@[paper_result "Example 5.6" (verdict := corrected) (severity := minor)]
alias example_5_6 := complete_no_lue
/-- Example 5.6: under NIA an unbiased linear estimator exists iff every `p(eᵢ)` and `p(0)` are
positive. -/
@[paper_result "Example 5.6" (verdict := corrected) (severity := minor)]
alias example_5_6_exists := complete_nia_exists_lue_iff
/-- Example 5.6: a Bernoulli trial admits an unbiased linear estimator (on every network). -/
@[paper_result "Example 5.6" (verdict := corrected) (severity := minor)]
alias example_5_6_bernoulli := bernoulli_exists_lue
/-- Example 5.6: the Horvitz–Thompson weights as displayed, without the factor `1/n`, estimate
`n β̄`, so they are biased for `β̄` when `n ≥ 2`. -/
@[paper_result "Example 5.6" (verdict := corrected) (severity := minor)]
alias example_5_6_ht_printed := completeHtPrinted_not_isLUE
/-- Example 5.6, corrected: with the factor `1/n` the Horvitz–Thompson weights are unbiased. -/
@[paper_result "Example 5.6" (verdict := corrected) (severity := minor)]
alias example_5_6_ht := completeHtW_isLUE
/-- Example 5.6: on the complete graph with `n ≥ 2` the difference in means is never unbiased under
NIA. -/
@[paper_result "Example 5.6" (verdict := corrected) (severity := minor)]
alias example_5_6_naive := complete_dimW_not_isLUE
/-- Example 5.6: a design that gives every assignment with `k` or `k + 1 ≤ n` treated positive
probability admits an unbiased linear estimator under SANIA. -/
@[paper_result "Example 5.6, CRD mixture" (verdict := asStated)]
alias example_5_6_mixture := complete_mixture_exists_lue
/-- Example 5.7: triangle plus tail, no design supported on `k` treated has an unbiased linear
estimator under SANIA, for any `k`. -/
@[paper_result "Example 5.7" (verdict := asStated)]
alias example_5_7 := tt_no_lue_sania_card
/-- Example 5.7: a Bernoulli trial admits an unbiased linear estimator under SANIA (on every
network). -/
@[paper_result "Example 5.7" (verdict := asStated)]
alias example_5_7_bernoulli := bernoulli_exists_lue

/-! ### Section 6: minimum integrated variance estimators -/

/-- Theorem 6.1, part 1, corrected: with the factor `1/n`, HT is unbiased and is the MIV LUE under
SUTVA for every prior uncorrelated across units, unique wherever the prior second moment is
positive. -/
@[paper_result "Theorem 6.1 part 1" (verdict := corrected) (severity := minor)]
alias thm_6_1_part_1 := ht_isMIV_unique_sutva
/-- Theorem 6.1, part 1: the displayed weights omit the factor `1/n`, so they estimate `n β̄` and
are biased for `β̄` when `n ≥ 2`. -/
@[paper_result "Theorem 6.1 part 1" (verdict := corrected) (severity := minor)]
alias thm_6_1_part_1_printed := sutvaHtPrinted_not_isLUE
/-- Theorem 6.1, part 2: the difference in means attains the minimum under a constant prior, but
trivially (zero integrated variance). -/
@[paper_result "Theorem 6.1 part 2" (verdict := corrected) (severity := minor)]
alias thm_6_1_part_2 := dim_isMIV_sutva
/-- Theorem 6.1, part 2: "the" MIV LUE is not unique. -/
@[paper_result "Theorem 6.1 part 2" (verdict := corrected) (severity := minor)]
alias thm_6_1_part_2_not_unique := miv_not_unique
/-- Theorem 6.2: the printed weights are the MIV LUE under SANIA for a prior uncorrelated across
units, unique at every visited assignment. -/
@[paper_result "Theorem 6.2" (verdict := asStated)]
alias thm_6_2 := sania_isMIV_unique
/-- Theorem 6.2: the MIV weights are the inverse-variance-weighted average of degree-stratified
HT estimators. -/
@[paper_result "Theorem 6.2" (verdict := asStated)]
alias thm_6_2_sum := mivSania_eq_sum
/-- Proposition 6.5: the stratified naive estimator is unbiased under heterogeneous SANIA on a
vertex-transitive network. -/
@[paper_result "Proposition 6.5" (verdict := corrected) (severity := minor)]
alias prop_6_5 := stratNaive_isLUE
/-- Proposition 6.5: the stratified naive estimator is exact under equal parameters. -/
@[paper_result "Proposition 6.5" (verdict := corrected) (severity := minor)]
alias prop_6_5_exact := stratNaive_exact
/-- Proposition 6.5, corrected: the stratified naive estimator is an MIV LUE, with zero integrated
variance. -/
@[paper_result "Proposition 6.5" (verdict := corrected) (severity := minor)]
alias prop_6_5_miv := stratNaive_isLUE_isMIV
/-- Proposition 6.5: "the" MIV LUE is not unique. On three units with no edges and one unit
treated at random, a second unbiased estimator also has zero integrated variance. -/
@[paper_result "Proposition 6.5" (verdict := corrected) (severity := minor)]
alias prop_6_5_not_unique := stratNaive_not_unique
/-- Lemma B.4 (Appendix B, in the proof of Proposition 6.5): on a vertex-transitive network, as many
automorphisms map `i` to `j` as map `i` to `k`. -/
@[paper_result "Lemma B.4" (verdict := asStated)]
alias lemma_B_4 := card_aut_map_eq
/-- Lemma B.5 (Appendix B): on a vertex-transitive network, for an automorphism-invariant design
supported on one orbit, unit `i` falls in the cell `(z, d)` with probability `n_{z,d}/n`. -/
@[paper_result "Lemma B.5" (verdict := asStated)]
alias lemma_B_5 := Pr_cell_eq_cellCount_div
/-- The hypotheses of `stratNaive_exact` are satisfiable. -/
@[paper_witness "Proposition 6.5"]
alias witness_prop_6_5_exact := ExperimentLib.Witness.SussmanAiroldi.witness_stratNaive_exact
/-- Theorem 6.6: under NIA, HT on the cells `dᵢᶻ = 0` is unbiased and is the MIV LUE for a prior
uncorrelated across units, unique wherever the prior second moment is positive. The §6.3 text has
a notational slip in the NIA outcome (`Γᵢ`, `Δᵢ` take `z_{Nᵢ}`, not `dᵢᶻ`). -/
@[paper_result "Theorem 6.6" (verdict := asStated) (severity := nit)]
alias thm_6_6_nia := nia_isMIV_unique
/-- Theorem 6.6: the same under SNIA. -/
@[paper_result "Theorem 6.6" (verdict := asStated) (severity := nit)]
alias thm_6_6_snia := snia_isMIV_unique

/-! ### Appendix C: the MIV LUE under SANASIA -/

/-- Theorem C.1: the exact integrated variance, whose interference term is `σ_γ(∑ᵢ wᵢdᵢᶻ)²`. The
appendix minimizes a diagonal surrogate for it. -/
@[paper_result "Theorem C.1" (verdict := corrected) (severity := major)]
alias thm_C_1_ivar := sanasiaPrior_ivar
/-- Theorem C.1: on the triangle plus tail, the exact MIV weights `wStar` are unbiased. -/
@[paper_result "Theorem C.1" (verdict := corrected) (severity := major)]
alias thm_C_1_wStar_lue := tt_wStar_isLUE
/-- Theorem C.1: `wStar` is the MIV LUE. -/
@[paper_result "Theorem C.1" (verdict := corrected) (severity := major)]
alias thm_C_1_wStar_miv := tt_wStar_isMIV
/-- Theorem C.1: `wStar` is the unique MIV LUE. -/
@[paper_result "Theorem C.1" (verdict := corrected) (severity := major)]
alias thm_C_1_wStar_unique := tt_wStar_unique
/-- Theorem C.1: `wStar` is not of the printed closed form. -/
@[paper_result "Theorem C.1" (verdict := corrected) (severity := major)]
alias thm_C_1_not_paper_form := tt_wStar_not_paper_form
/-- Theorem C.1: no unbiased estimator of the printed form is the MIV LUE. -/
@[paper_result "Theorem C.1" (verdict := corrected) (severity := major)]
alias thm_C_1_counterexample := tt_paper_form_not_MIV
/-- Theorem C.1, corrected: a sufficient Karush–Kuhn–Tucker condition for an MIV LUE under
SANASIA. -/
@[paper_result "Theorem C.1" (verdict := corrected) (severity := major)]
alias thm_C_1_kkt := sanasia_isMIV_of_kkt

/-! ### Witnesses -/

/-- A model satisfying the hypotheses of Theorem 6.2. -/
@[paper_witness "Theorem 6.2"]
alias witness_thm_6_2 := ExperimentLib.Witness.SussmanAiroldi.sania_isMIV_witness
/-- The same model, applied to the statement with uniqueness. -/
@[paper_witness "Theorem 6.2"]
alias witness_thm_6_2_unique := sania_isMIV_unique_witness

/-! ### Not formalized -/

/-- Designs from a proper coloring plus `0` satisfy Proposition 5.2: correct by inspection. -/
paper_not_formalized "Remark 5.3"
/-- Not a claim of the published text (the sentence is commented out in the source). Under SANASIA
an unbiased estimator exists for one, two, or three treated on the triangle plus tail; checked in
Python only. -/
paper_not_formalized "Example 5.7, under SANASIA" (scope := noClaim)
/-- The weight table is not formalized. An exact solve in Python, with the tail at unit 1 as the
example's text says and `α`, `β`, `Γ(1)`, `Γ(2)`, `Γ(3)` independent, reproduces it to within
0.05. -/
paper_not_formalized "Example 6.3" (scope := numerical)
/-- The other Appendix A parametrizations, the parameter counts, and the bipartite remark after
Proposition 4.1. The NASIA and SNASIA forms do not satisfy Definition 3.6 as printed, which
compares units with different own treatments; checked by hand and in Python. -/
paper_not_formalized "Appendix A, other parametrizations" (severity := minor)
/-- The general (correlated-prior) Lagrange system, beyond what the Gauss–Markov criterion
covers. -/
paper_not_formalized "Appendix B, general Lagrange system"
/-- The claim that no uniformly minimum variance LUE exists even under SUTVA was not checked. -/
paper_not_formalized "No uniformly MVLUE under SUTVA"
/-- Simulations; skimmed, not checked. -/
paper_not_formalized "§7" (scope := noClaim)

end Paper
end SussmanAiroldi
end ExperimentLib
