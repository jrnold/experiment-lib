/-
Index of Wang, Samii, Chang & Aronow, "Design-Based Inference for Spatial Experiments under
Unknown Interference" (arXiv:2010.13599v5), by the paper's numbering. Propositions are numbered
1–10 through the main text and appendices; conditions C1–C12 (with C4a) have their own counter;
appendix lemmas are A.1–A.6 and C.1–C.10, with Remark C.1 and Definition 1 (`L²`-NED).

The design-based results are formalized on Causalean's unknown-interference API: the AME is
`EATE` of circle averages, `I_ij(d)` and `s_ij(d)` are `Interferes` and `InterfDep`. Proposition 1,
Lemmas A.1–A.2 and the HAC-PD claims are proved as stated, at every sample size; Proposition 2 is
proved through the growing-degree dependency-graph CLT. The variance bound of Proposition 6 and the
observational HT estimator are false as printed and proved in corrected form; consistency of the
variance estimator `V̂_SAH` (the second half of Proposition 6) is not formalized. Eq. (8) is proved
for a finite outcome space, and Proposition 7 up to the identification of its constant `K`.
Proposition 8 is false as printed; its counterexample is checked by hand and in the Python test, not
in Lean. The Hájek CLT, the HAC consistency results and the weak-dependence appendix are not
formalized. `docs/notes/wang-samii-chang-aronow-proof-check.md` gives the verdicts.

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
  source := .latex
  review := .rederivation
  folders := ["ExperimentLib/Papers/WangSamiiChangAronow"]

/-! ### §3: the estimand -/

/-- Eq. (8): the AME of circle averages is the average over nodes of the circle averages of the
point-level effects, for an outcome space with finitely many points; the paper integrates over a
measure on a general outcome space. -/
@[paper_result "Eq. (8)" (verdict := partialProof)]
alias eq_8_ame := ame_circleAvg

/-! ### §5: estimation and inference -/

/-- Proposition 1: HT is unbiased for the AME under Bernoulli(`p`). -/
@[paper_result "Proposition 1" (verdict := asStated)]
alias prop_1 := E_htEst_eq_EATE

/-- Proposition 2: the standardized HT estimator is asymptotically normal under C1, C2, C4a (bounded
degree, which the paper derives from C3 and C4) and `N·Var(τ̂_HT)` bounded below by a positive
constant for all large `N`. -/
@[paper_result "Proposition 2" (verdict := asStated)]
alias prop_2 := tendsto_cdf_std_htEst

/-- Section 5, HAC-PD: the positive-part kernel gives a nonnegative quadratic form. -/
@[paper_result "Section 5 HAC-PD" (verdict := asStated)]
alias hac_pd_nonneg := hacPD_nonneg
/-- Section 5, HAC-PD: the positive-part quadratic form is at least the plain HAC form. -/
@[paper_result "Section 5 HAC-PD" (verdict := asStated)]
alias hac_pd_ge := hacPD_ge

/-! ### §6.4: observational studies -/

/-- Section 6.4: the printed HT estimator divides the control term by `p(C_i)`; expectation `−2`
against AME `0`. -/
@[paper_result "Section 6.4 HT estimator" (verdict := corrected) (severity := minor)]
alias obs_ht_counterexample := obsHT_counterexample
/-- Section 6.4, corrected: with `1 − p(C_i)` the estimator is unbiased. -/
@[paper_result "Section 6.4 HT estimator" (verdict := corrected) (severity := minor)]
alias obs_ht_corrected := obsHT_corrected

/-! ### Appendix A -/

/-- Lemma A.1, C1.1. -/
@[paper_result "Lemma A.1" (verdict := asStated) (severity := remark)]
alias lemma_A1_one := E_ite_mul_eq_update_true
/-- Lemma A.1, C1.1 for the control arm, which the paper does not state. -/
@[paper_result "Lemma A.1" (verdict := asStated) (severity := remark)]
alias lemma_A1_one_ctrl := E_ite_mul_eq_update_false
/-- Lemma A.1, C1.2, for `i ≠ j`, which the paper's `Z_{-(i,j)}` presupposes. -/
@[paper_result "Lemma A.1" (verdict := asStated) (severity := remark)]
alias lemma_A1_two := E_ite_mul_ite_mul_eq_update
/-- Lemma A.1: with `i = j`, which the paper's notation excludes, the factor is `p`, not
`p²`. -/
@[paper_result "Lemma A.1" (verdict := asStated) (severity := remark)]
alias lemma_A1_two_self := E_ite_mul_ite_self_mul_eq

/-- Lemma A.2: the HT variance bound, as displayed. The slips are in the proof, which prints
`1/(Np)` for `1/(N²p)` and `O(1)` where the rate needs `O(1/N)`. -/
@[paper_result "Lemma A.2" (verdict := asStated) (severity := nit)]
alias lemma_A2 := var_htEst_le_moments
/-- Lemma A.2: `Var[τ̂_HT] ≤ c Y² (1/p + 1/(1 − p))/N` for outcomes bounded by `Y` and at most `c`
dependent nodes per node, which is the lemma's `O(1/N)`. -/
@[paper_result "Lemma A.2" (verdict := asStated) (severity := nit)]
alias lemma_A2_rate := var_htEst_le_div
/-- Lemma A.2: summands of nodes with no common interfering node are uncorrelated. -/
@[paper_result "Lemma A.2" (verdict := asStated) (severity := nit)]
alias lemma_A2_cov_zero := Cov_shift_zero

/-- Proposition 6, corrected: the variance bound with `μᵢ(0)` against `μ̄⁰`, unsquared. The
proposition's second claim, consistency of the variance estimator `V̂_SAH`, is not formalized. -/
@[paper_result "Proposition 6" (verdict := corrected) (severity := minor)]
alias prop_6_corrected := var_htEst_shiftY_le
/-- Proposition 6: the printed `V̄_HA` uses `μᵢ(1)` in the control term and squares an expectation;
on two nodes it is `2` while the variance is `9/2`. -/
@[paper_result "Proposition 6" (verdict := corrected) (severity := minor)]
alias prop_6_counterexample := printedVbar_counterexample
/-- Proposition 6: the neighborhood bound `Var[∑ Xᵢ] ≤ ∑ |B(i)| Var[Xᵢ]` used in its proof. -/
@[paper_result "Proposition 6" (verdict := corrected) (severity := minor)]
alias prop_6_nbhd := var_sum_le_nbhd

/-- Proposition 7: `τ̂(m₁, m₀) = τ̂_HT − (m₁/p + m₀/(1 − p))(N₁ − Np)/N`. -/
@[paper_result "Proposition 7" (verdict := partialProof) (severity := nit)]
alias prop_7_estimator := tauHat_eq
/-- Proposition 7: the variance is a quadratic in `m₁/p + m₀/(1 − p)`, centred at
`K = Cov[τ̂_HT, N₁]/(p(1 − p))`. The paper's formulas for the variance and for `K` through the arm
means and `Δ(1)` are not proved in Lean; the Python test checks the one for `K` on examples. -/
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
paper_not_formalized "C1" (severity := none) (scope := definition)
/-- C2 (bounded outcomes) is the hypothesis `|μᵢ| ≤ Y` of Proposition 2. -/
paper_not_formalized "C2" (severity := none) (scope := definition)
/-- C3 (local interference) enters as `¬ InterfDep` outside `B(i; d)` (Proposition 6) and as the
degree bound of Proposition 2. -/
paper_not_formalized "C3" (severity := none) (scope := definition)
/-- C4 (node spacing) is asymptotic; only its consequence C4a enters the formal results. -/
paper_not_formalized "C4" (severity := none) (scope := definition)
/-- C4a (bounded `c_N(d)`) is the degree hypothesis of Proposition 2. -/
paper_not_formalized "C4a" (severity := none) (scope := definition)
/-- C5 (homophily in effects): a sign condition on population quantities; used in Lemma A.4. -/
paper_not_formalized "C5" (severity := none) (scope := definition)
/-- C6 (probabilistic assignment): independent Bernoulli with unit-specific propensities, the
design of `obsHT_corrected`. -/
paper_not_formalized "C6" (severity := none) (scope := definition)
/-- C7 (logistic MLE), C8 (observational homophily), C9 (NED), C11 (kernel),
C12 (extended homophily): asymptotic conditions for Propositions 8–10. -/
paper_not_formalized "C7" (severity := none) (scope := definition)
/-- See C7. -/
paper_not_formalized "C8" (severity := none) (scope := definition)
/-- See C7. -/
paper_not_formalized "C9" (severity := none) (scope := definition)
/-- C10 (node spacing for Appendix C). As printed it cannot hold at radius `s = 0`: the bound
`b(s) = C_b s²` is `0` there, while `B(i; 0)` contains `i`. Read `b(s) = C_b (1 + s²)`. -/
paper_not_formalized "C10" (severity := nit) (scope := definition)
/-- See C7. -/
paper_not_formalized "C11" (severity := none) (scope := definition)
/-- See C7. -/
paper_not_formalized "C12" (severity := none) (scope := definition)
/-- Definition 1 (`L²`-NED): used only in Appendix C. -/
paper_not_formalized "Definition 1" (severity := none) (scope := definition)
/-- Proposition 3 (Hájek CLT): a delta-method step on top of Proposition 2's CLT; not attempted. The
converging-together lemma it needs is in Causalean (`finiteDesign_cdf_converging_together`). The
linearization it uses is Lemma A.3. -/
paper_not_formalized "Proposition 3" (severity := none)
/-- Proposition 4 (coverage): asymptotic. Part (i) rests on the SAH bound, whose printed population
form is wrong (counted at Proposition 6). -/
paper_not_formalized "Proposition 4" (severity := none)
/-- Proposition 5 (HAC consistency): asymptotic. -/
paper_not_formalized "Proposition 5" (severity := none)
/-- Proposition 8 (observational IPW with a logistic propensity model): false as printed when the
propensity varies and the model is not saturated. The linearization corrects unit `i` by
`(Zᵢ − pᵢ)/pᵢ · Cᵢ'β₁` where the gradient gives `(Zᵢ − pᵢ) Cᵢ'H⁻¹g`, so the linearization, variance,
CLT and coverage claims fail. Witness: `C ∈ {1, 2}` with `p = 2/3, 4/5`, half the nodes each, no
interference, `μᵢ(0) = 0` and `μᵢ(1) = Cᵢ ± 1/100`: the printed limit of `N·V` is `3/80000`, the
true one `40291/7760000`. Checked by hand and in the Python test, not in Lean. -/
paper_not_formalized "Proposition 8" (severity := moderate)
/-- Proposition 9 (CLT under weak dependence, NED): asymptotic; the upstream search found no CLT for
spatial near-epoch-dependent arrays. -/
paper_not_formalized "Proposition 9" (severity := none)
/-- Proposition 10 (HAC under weak dependence): asymptotic. -/
paper_not_formalized "Proposition 10" (severity := none)
/-- Lemma A.3 (linearization of Hájek): asymptotic. The printed expansion divides the control
term by `Np`; it should be `N(1 − p)`, as Lemma A.4 and Proposition 7 use. For `p ≠ 1/2` the printed
expansion is not within `o_p(N^{-1/2})` of the Hájek estimator in general (by hand). -/
paper_not_formalized "Lemma A.3" (severity := minor)
/-- Lemma A.4 (variance of the linearized Hájek estimator): the exact identity is checked by
enumeration in the Python test; it is Lemma A.2's computation on shifted outcomes. Under C5 the
bound `Ṽ_HA` holds exactly at every `N`, not only in the limit. -/
paper_not_formalized "Lemma A.4" (severity := remark)
/-- Lemma A.5 (Ogburn et al.): cited. As quoted it needs a lower bound on the variance of the sum:
with `U₁ = ±1` and every other `Uᵢ = 0` the standardized sum is `±1` for every `N` (by hand). The
paper applies it with `N·Var` bounded below. The cited source was not checked. -/
paper_not_formalized "Lemma A.5" (severity := minor) (scope := cited)
/-- Lemma A.6 (logistic regression): cited, asymptotic. -/
paper_not_formalized "Lemma A.6" (severity := none) (scope := cited)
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
paper_not_formalized "Remark C.1" (severity := none) (scope := noClaim)

end Paper
end WangSamiiChangAronow
end ExperimentLib
