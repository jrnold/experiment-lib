/-
Index of Wang, Samii, Chang & Aronow, "Design-Based Inference for Spatial Experiments under
Unknown Interference" (arXiv:2010.13599v5), by the paper's numbering. Propositions are numbered
1–10 through the main text and appendices; conditions C1–C12 (with C4a) have their own counter;
appendix lemmas are A.1–A.6 and C.1–C.10, with Theorem A.1 (cited from Chen, Goldstein & Shao),
Remark C.1 and Definition 1 (`L²`-NED).

The design-based results are formalized on Causalean's unknown-interference API: the AME is
`EATE` of circle averages, `I_ij(d)` and `s_ij(d)` are `Interferes` and `InterfDep`. Proposition 1,
Lemmas A.1–A.2, Proposition 6 (corrected), Proposition 7 (variance in `(m₁, m₀)`), the
observational HT estimator (corrected) and the HAC-PD claims are exact; Proposition 2 is proved
through the growing-degree dependency-graph CLT. The Hájek CLT, the HAC consistency results and the
weak-dependence appendix are not formalized. `docs/notes/wang-samii-chang-aronow-proof-check.md`
gives the verdicts.

Each alias carries a `paper_result` or `paper_witness` tag for the results index
(`lake exe results_index`, `docs/notes/results-index.md`); the results without Lean content are
recorded with `paper_not_formalized`.
-/
module

public import ExperimentLib.Papers.WangSamiiChangAronow.Witness
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace WangSamiiChangAronow
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Design-Based Inference for Spatial Experiments under Unknown Interference"
  authors := ["Ye Wang", "Cyrus Samii", "Haoge Chang", "P. M. Aronow"]
  arxiv := "2010.13599"
  arxivVersion := 5
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-668"]
  note := "docs/notes/wang-samii-chang-aronow-proof-check.md"
  folders := ["ExperimentLib/Papers/WangSamiiChangAronow"]

/-! ### §3: the estimand -/

/-- Eq. (8): the AME of circle averages is the circle average of the point-level effects. -/
@[paper_result "Eq. (8)" (verdict := asStated)]
alias eq_8_ame := ame_circleAvg

/-! ### §5: estimation and inference -/

/-- Proposition 1: HT is unbiased for the AME under Bernoulli(`p`). -/
@[paper_result "Proposition 1" (verdict := asStated)]
alias prop_1 := E_htEst_eq_EATE

/-- Proposition 2: the standardized HT estimator is asymptotically normal under C1, C2 and C4a
(bounded degree, in place of the geometric C3 and C4). -/
@[paper_result "Proposition 2" (verdict := asStated)]
alias prop_2 := tendsto_cdf_std_htEst

/-- Section 5, HAC-PD: the positive-part kernel gives a nonnegative quadratic form. -/
@[paper_result "Section 5 HAC-PD" (verdict := asStated)]
alias hac_pd_nonneg := hacPD_nonneg
/-- Section 5, HAC-PD: it dominates the plain HAC form. -/
@[paper_result "Section 5 HAC-PD" (verdict := asStated)]
alias hac_pd_ge := hacPD_ge

/-! ### §6.4: observational studies -/

/-- Section 6.4: the printed HT estimator divides the control term by `p(C_i)`; expectation `−2`
against AME `0`. -/
@[paper_result "Section 6.4 HT estimator" (verdict := corrected) (severity := nit)]
alias obs_ht_counterexample := obsHT_counterexample
/-- Section 6.4, corrected: with `1 − p(C_i)` the estimator is unbiased. -/
@[paper_result "Section 6.4 HT estimator" (verdict := corrected) (severity := nit)]
alias obs_ht_corrected := obsHT_corrected

/-! ### Appendix A -/

/-- Lemma A.1, C1.1. -/
@[paper_result "Lemma A.1" (verdict := corrected) (severity := nit)]
alias lemma_A1_one := E_ite_mul_eq_update_true
/-- Lemma A.1, C1.1 for the control arm. -/
@[paper_result "Lemma A.1" (verdict := corrected) (severity := nit)]
alias lemma_A1_one_ctrl := E_ite_mul_eq_update_false
/-- Lemma A.1, C1.2, for `i ≠ j`. -/
@[paper_result "Lemma A.1" (verdict := corrected) (severity := nit)]
alias lemma_A1_two := E_ite_mul_ite_mul_eq_update
/-- Lemma A.1, C1.2 with `i = j` gives `p`, not `p²`. -/
@[paper_result "Lemma A.1" (verdict := corrected) (severity := nit)]
alias lemma_A1_two_self := E_ite_mul_ite_self_mul_eq

/-- Lemma A.2: the HT variance bound. -/
@[paper_result "Lemma A.2" (verdict := asStated) (severity := nit)]
alias lemma_A2 := var_htEst_le
/-- Lemma A.2: summands of nodes with no common interfering node are uncorrelated. -/
@[paper_result "Lemma A.2" (verdict := asStated) (severity := nit)]
alias lemma_A2_cov_zero := Cov_shift_zero

/-- Proposition 6, corrected: the SAH bound with `μᵢ(0)` against `μ̄⁰`, unsquared. -/
@[paper_result "Proposition 6" (verdict := corrected) (severity := nit)]
alias prop_6_corrected := var_htEst_shiftY_le
/-- Proposition 6: the printed `V̄_HA` is `2` while the variance is `9/2`. -/
@[paper_result "Proposition 6" (verdict := corrected) (severity := nit)]
alias prop_6_counterexample := printedVbar_counterexample
/-- Proposition 6: the neighborhood bound `Var[∑ Xᵢ] ≤ ∑ |B(i)| Var[Xᵢ]` used in its proof. -/
@[paper_result "Proposition 6" (verdict := corrected) (severity := nit)]
alias prop_6_nbhd := var_sum_le_nbhd

/-- Proposition 7: `τ̂(m₁, m₀) = τ̂_HT − (m₁/p + m₀/(1 − p))(N₁ − Np)/N`. -/
@[paper_result "Proposition 7" (verdict := partialProof) (severity := nit)]
alias prop_7_estimator := tauHat_eq
/-- Proposition 7: the variance is a quadratic in `m₁/p + m₀/(1 − p)`. -/
@[paper_result "Proposition 7" (verdict := partialProof) (severity := nit)]
alias prop_7_var := var_tauHat_eq

/-! ### Witnesses -/

/-- Own-treatment circle averages at `p = 1/2` satisfy every hypothesis of Proposition 2. -/
@[paper_witness "Proposition 2"]
alias witness_prop_2 := Witness.witness_tendsto_cdf_std_htEst
/-- The counterexample's two-node schedule with `B(i) = {i}` satisfies the hypotheses of the
corrected Proposition 6, which gives `9/2 ≤ 5`. -/
@[paper_witness "Proposition 6"]
alias witness_prop_6 := Witness.witness_var_htEst_two_node

/-! ### Not formalized -/

/-- C1 (Bernoulli design) is `bd p`. -/
paper_not_formalized "C1" (severity := none)
/-- C2 (bounded outcomes) is the hypothesis `|μᵢ| ≤ Y` of Proposition 2. -/
paper_not_formalized "C2" (severity := none)
/-- C3 (local interference) enters as `¬ InterfDep` outside `B(i; d)` (Proposition 6) and as the
degree bound of Proposition 2. -/
paper_not_formalized "C3" (severity := none)
/-- C4 (node spacing) is asymptotic; only its consequence C4a enters the formal results. -/
paper_not_formalized "C4" (severity := none)
/-- C4a (bounded `c_N(d)`) is the degree hypothesis of Proposition 2. -/
paper_not_formalized "C4a" (severity := none)
/-- C5 (homophily in effects): a sign condition on population quantities; used in Lemma A.4. -/
paper_not_formalized "C5" (severity := none)
/-- C6 (probabilistic assignment): independent Bernoulli with unit-specific propensities, the
design of `obsHT_corrected`. -/
paper_not_formalized "C6" (severity := none)
/-- C7 (logistic MLE), C8 (observational homophily), C9 (NED), C10 (node spacing), C11 (kernel),
C12 (extended homophily): asymptotic conditions for Propositions 8–10. -/
paper_not_formalized "C7" (severity := none)
/-- See C7. -/
paper_not_formalized "C8" (severity := none)
/-- See C7. -/
paper_not_formalized "C9" (severity := none)
/-- See C7. -/
paper_not_formalized "C10" (severity := none)
/-- See C7. -/
paper_not_formalized "C11" (severity := none)
/-- See C7. -/
paper_not_formalized "C12" (severity := none)
/-- Definition 1 (`L²`-NED): used only in Appendix C. -/
paper_not_formalized "Definition 1" (severity := none)
/-- Proposition 3 (Hájek CLT): a delta-method step on top of Proposition 2's CLT; not formalized.
The linearization it uses is Lemma A.3. -/
paper_not_formalized "Proposition 3" (severity := none)
/-- Proposition 4 (coverage): asymptotic. Part (i) rests on the SAH bound, whose printed population
form is wrong (counted at Proposition 6); the statement says `α < 1` and the proof uses
`α < 1/2`. -/
paper_not_formalized "Proposition 4" (severity := nit)
/-- Proposition 5 (HAC consistency): asymptotic. -/
paper_not_formalized "Proposition 5" (severity := none)
/-- Proposition 8 (observational IPW with a logistic propensity model): asymptotic. The coverage
statements put `|·|` with the lower quantile, use `τ̂_HA` for `τ̂_IPW`, and the variance display
drops `(−1)^{a+b}`. -/
paper_not_formalized "Proposition 8" (severity := nit)
/-- Proposition 9 (CLT under weak dependence, NED): needs a mixingale CLT that the library lacks. -/
paper_not_formalized "Proposition 9" (severity := none)
/-- Proposition 10 (HAC under weak dependence): asymptotic. -/
paper_not_formalized "Proposition 10" (severity := none)
/-- Lemma A.3 (linearization of Hájek): asymptotic. The printed expansion divides the control
term by `Np`; it should be `N(1 − p)`, as Lemma A.4 and Proposition 7 use. -/
paper_not_formalized "Lemma A.3" (severity := nit)
/-- Lemma A.4 (variance of the linearized Hájek estimator): the exact identity is checked by
enumeration in the Python test; it is Lemma A.2's computation on shifted outcomes. Under C5 the
bound `Ṽ_HA` holds exactly at every `N`, not only in the limit. -/
paper_not_formalized "Lemma A.4" (severity := remark)
/-- Lemma A.5 (Ogburn et al.): cited. -/
paper_not_formalized "Lemma A.5" (severity := none)
/-- Lemma A.6 (logistic regression): cited, asymptotic. -/
paper_not_formalized "Lemma A.6" (severity := none)
/-- Theorem A.1 (Chen, Goldstein & Shao, Theorem 9.6): cited; Proposition 2 is proved here through
Rinott's bound instead. -/
paper_not_formalized "Theorem A.1" (severity := none)
/-- Lemmas C.1–C.10 and Remark C.1: mixingale and NED machinery for Appendix C. -/
paper_not_formalized "Lemma C.1" (severity := none)
/-- See Lemma C.1. -/
paper_not_formalized "Lemma C.2" (severity := none)
/-- See Lemma C.1. -/
paper_not_formalized "Lemma C.3" (severity := none)
/-- See Lemma C.1. -/
paper_not_formalized "Lemma C.4" (severity := none)
/-- See Lemma C.1. -/
paper_not_formalized "Lemma C.5" (severity := none)
/-- See Lemma C.1. -/
paper_not_formalized "Lemma C.6" (severity := none)
/-- See Lemma C.1. -/
paper_not_formalized "Lemma C.7" (severity := none)
/-- See Lemma C.1. -/
paper_not_formalized "Lemma C.8" (severity := none)
/-- See Lemma C.1. -/
paper_not_formalized "Lemma C.9" (severity := none)
/-- See Lemma C.1. -/
paper_not_formalized "Lemma C.10" (severity := none)
/-- See Lemma C.1. -/
paper_not_formalized "Remark C.1" (severity := none)

end Paper
end WangSamiiChangAronow
end ExperimentLib
