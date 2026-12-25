/-
Index of Aronow & Samii, "Estimating average causal effects under general interference, with
application to a social network experiment" (arXiv:1305.6156), by the paper's numbering. Lemmas,
propositions and corollaries are numbered within sections; conditions are numbered globally.
Each numbered result with Lean content has an alias pointing to the Lean result that formalizes
it, in this directory, in `Core/Exposure/` or in Causalean. Where the printed statement is wrong,
the alias names the counterexample and the repair; `docs/notes/aronow-samii-proof-check.md` gives
the verdicts.

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`).

Not formalized: see the `paper_not_formalized` entries at the end. The Ugander et al. and Leung
instances (`htExp_eq_htEffectObs`, `expHat_eq_htEffectObs`, ...) are bridges to this project's
estimators and have no paper label, so they are not tagged.
-/
module

public import ExperimentLib.Papers.AronowSamii.AronowSamii
public import ExperimentLib.Papers.AronowSamii.AronowSamiiSim
public import ExperimentLib.Papers.AronowSamii.AronowSamiiAsymptotic
public import ExperimentLib.Papers.AronowSamii.Witness
public import ExperimentLib.Papers.AronowSamii.WitnessApplied
public import ExperimentLib.Papers.AronowSamii.WaldInterval
public import ExperimentLib.Papers.AronowSamii.WitnessWald
public import ExperimentLib.Papers.AronowSamii.WitnessWaldPairs
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace AronowSamii
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title :=
    "Estimating average causal effects under general interference, with application to a social \
      network experiment"
  authors := ["Peter M. Aronow", "Cyrus Samii"]
  arxiv := "1305.6156"
  arxivVersion := 4
  venue := some "Annals of Applied Statistics 11(4), 1912–1947 (2017)"
  doi := some "10.1214/16-AOAS1005"
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/aronow-samii-proof-check.md"
  folders := ["ExperimentLib/Papers/AronowSamii"]
  source := .latex
  review := .rederivation

/-! ### §3: the framework and simulated exposure probabilities -/

/-- §3: the pair probabilities of two distinct units with different exposures. -/
@[paper_result "§3 framework" (verdict := asStated) (scope := definition)]
alias sec_3_propPairCross_self_of_ne :=
    Causalean.Experimentation.DesignBased.propPairCross_self_of_ne
/-- Proposition 3.1: the smoothed simulated pair probabilities converge almost surely. -/
@[paper_result "Proposition 3.1" (verdict := asStated) (severity := nit)]
alias prop_3_1 := ae_tendsto_simSame_and_simCross
/-- Proposition 3.1: the diagonal, `(#{r : Dᵢ = d} + 1)/(R + 1) → πᵢ(d)`. -/
@[paper_result "Proposition 3.1" (verdict := asStated) (severity := nit)]
alias prop_3_1_diag := ae_tendsto_simSame_diag
/-- Proposition 3.1: the hypotheses hold for iid draws on `D^ℕ`. -/
@[paper_result "Proposition 3.1" (verdict := asStated) (severity := nit)]
alias prop_3_1_infinitePi := ae_tendsto_simSame_and_simCross_infinitePi

/-! ### §4: the Horvitz–Thompson estimators -/

/-- Condition 1: proper specification of the exposure mapping. -/
@[paper_result "Condition 1" (verdict := asStated) (scope := definition)]
alias condition_1 := Causalean.Experimentation.DesignBased.ProperlySpecified
/-- Condition 2: the observed outcome is `∑_d 1[Dᵢ = d] yᵢ(d)`. -/
@[paper_result "Condition 2" (verdict := asStated) (scope := definition)]
alias condition_2 := Causalean.Experimentation.DesignBased.Yobs_eq_sum
/-- Lemma 4.1: the HT total is unbiased. -/
@[paper_result "Lemma 4.1" (verdict := asStated)]
alias lemma_4_1 := E_htTotal_and_Var_htTotal
/-- Lemma 4.1: the HT total is unbiased (Causalean). -/
@[paper_result "Lemma 4.1" (verdict := asStated)]
alias lemma_4_1_E := Causalean.Experimentation.DesignBased.E_htTotal
/-- Lemma 4.1, eq. (2): the variance of the HT total (Causalean). -/
@[paper_result "Lemma 4.1" (verdict := asStated)]
alias lemma_4_1_var := Causalean.Experimentation.DesignBased.Var_htTotal
/-- Proposition 4.1: the first display of the proof, the exact bias with `R` simulated
replicates, `−∑ᵢ yᵢ(d)(1 − πᵢ(d))^{R+1}`. -/
@[paper_result "Proposition 4.1" (verdict := corrected) (severity := moderate)]
alias prop_4_1_bias := E_htTotalSim_sub_eq
/-- Proposition 4.1 is false for outcomes of mixed sign: two units, `y = (1, −1/2)`. -/
@[paper_result "Proposition 4.1" (verdict := corrected) (severity := moderate)]
alias prop_4_1_counterexample' := htTotalSim_relBias_counterexample
/-- Proposition 4.1, corrected: the relative-bias bound holds when all outcomes share a sign. -/
@[paper_result "Proposition 4.1" (verdict := corrected) (severity := moderate)]
alias prop_4_1_corrected := abs_relBias_htTotalSim_le_of_sameSign
/-- Proposition 4.2: the contrast estimator is unbiased, eqs. (4)–(6). -/
@[paper_result "Proposition 4.2" (verdict := asStated)]
alias prop_4_2 := E_Var_htEffect_and_Cov_htTotal
/-- Proposition 4.2, eq. (4): the HT contrast is unbiased (Causalean). -/
@[paper_result "Proposition 4.2" (verdict := asStated)]
alias prop_4_2_E := Causalean.Experimentation.DesignBased.E_htEffect
/-- Proposition 4.2: the covariance of two HT totals (Causalean). -/
@[paper_result "Proposition 4.2" (verdict := asStated)]
alias prop_4_2_cov := Causalean.Experimentation.DesignBased.Cov_htTotal
/-- Proposition 4.2, eq. (5): the variance of the contrast. -/
@[paper_result "Proposition 4.2" (verdict := asStated)]
alias prop_4_2_var := Var_htEffect

/-! ### §5: variance estimation -/

open Causalean.Experimentation.ExposureMappingInterference in
/-- Lemma 5.1: the expectation of the HT variance estimator. -/
@[paper_result "Lemma 5.1" (verdict := asStated)]
alias lemma_5_1 := E_htVarEst
open Causalean.Experimentation.ExposureMappingInterference in
/-- Proposition 5.1: `E V̂` is `Var` plus an explicit bias term. -/
@[paper_result "Proposition 5.1" (verdict := asStated)]
alias prop_5_1 := E_htVarEst_eq_addBias
open Causalean.Experimentation.ExposureMappingInterference in
/-- Proposition 5.2: `E[V̂ + Â₂] ≥ Var`. -/
@[paper_result "Proposition 5.2" (verdict := asStated) (severity := remark)]
alias prop_5_2 := E_htVarEst_add_htA2_ge
/-- Proposition 5.2, sharpened: `E Â₂` in closed form. -/
@[paper_result "Proposition 5.2" (verdict := asStated) (severity := remark)]
alias prop_5_2_E_htA2 := E_htA2
/-- Proposition 5.2, sharpened: `E[V̂ + Â₂] = Var + ∑_{πᵢⱼ=0, i≠j} (yᵢ + yⱼ)²/2`. -/
@[paper_result "Proposition 5.2" (verdict := asStated) (severity := remark)]
alias prop_5_2_exact := E_htVarEst_add_htA2
/-- Proposition 5.2, sharpened: unbiased iff `yᵢ + yⱼ = 0` on every zero pair. -/
@[paper_result "Proposition 5.2" (verdict := asStated) (severity := remark)]
alias prop_5_2_eq_iff := E_htVarEst_add_htA2_eq_iff
/-- Proposition 5.2: the Young-corrected estimator is conservative. -/
@[paper_result "Proposition 5.2" (verdict := asStated) (severity := remark)]
alias prop_5_2_conservative := isConservative_htVarEst_add_htA2
open Causalean.Experimentation.ExposureMappingInterference in
/-- Proposition 5.3: `E Ĉov ≤ Cov`. -/
@[paper_result "Proposition 5.3" (verdict := asStated)]
alias prop_5_3 := E_htCovEst_le
open Causalean.Experimentation.ExposureMappingInterference in
/-- Proposition 5.4: with no effect, `Ĉov` is unbiased. -/
@[paper_result "Proposition 5.4" (verdict := asStated) (severity := remark)]
alias prop_5_4 := E_htCovEst_eq_of_noEffect
/-- Proposition 5.4, sharpened: `Ĉov` is unbiased iff `yᵢ(d_k) = yᵢ(d_l)` for all `i`. -/
@[paper_result "Proposition 5.4" (verdict := asStated) (severity := remark)]
alias prop_5_4_iff := E_htCovEst_eq_iff
/-- Proposition 5.4: with positive off-diagonal cross probabilities `Ĉov_A = Ĉov`. -/
@[paper_result "Proposition 5.4" (verdict := asStated) (severity := remark)]
alias prop_5_4_CovA_eq := htCovEstA_eq_htCovEst
/-- Proposition 5.4 does not extend to `Ĉov_A`: no effect does not make it unbiased. -/
@[paper_result "Proposition 5.4" (verdict := asStated) (severity := remark)]
alias prop_5_4_CovA_biased := htCovEstA_noEffect_biased
open Causalean.Experimentation.ExposureMappingInterference in
/-- Proposition 5.5: `E Ĉov_A ≤ Cov`. -/
@[paper_result "Proposition 5.5" (verdict := asStated) (severity := remark)]
alias prop_5_5 := E_htCovEstA_le
/-- Proposition 5.5, sharpened: `Cov − E Ĉov_A = ∑_{πᵢⱼ(k,l)=0} (yᵢ(d_k) − yⱼ(d_l))²/2`. -/
@[paper_result "Proposition 5.5" (verdict := asStated) (severity := remark)]
alias prop_5_5_exact := E_htCovEstA
/-- Proposition 5.5, sharpened: unbiased iff `yᵢ(d_k) = yⱼ(d_l)` on every zero pair. -/
@[paper_result "Proposition 5.5" (verdict := asStated) (severity := remark)]
alias prop_5_5_eq_iff := E_htCovEstA_eq_iff
open Causalean.Experimentation.ExposureMappingInterference in
/-- Proposition 5.6: the effect-variance estimator (eq. (11)) is conservative. -/
@[paper_result "Proposition 5.6" (verdict := asStated) (severity := remark)]
alias prop_5_6 := E_htEffectVarEstA_ge
/-- Proposition 5.6, sharpened: the exact bias `N⁻²[B_k + B_l + 2C]`. -/
@[paper_result "Proposition 5.6" (verdict := asStated) (severity := remark)]
alias prop_5_6_exact := E_htEffectVarEstA
/-- Proposition 5.6: the estimator satisfies Causalean's `IsConservativeVarEst`. -/
@[paper_result "Proposition 5.6" (verdict := asStated) (severity := remark)]
alias prop_5_6_conservative := isConservative_htEffectVarEstA
/-- Proposition 5.6 with Chebyshev: `Pr(|τ̂ − τ| ≥ ε) ≤ E V̂/ε²`. -/
@[paper_result "Proposition 5.6" (verdict := asStated) (severity := remark)]
alias prop_5_6_chebyshev := chebyshev_htEffect

/-! ### §6: consistency and intervals -/

/-- Proposition 6.1: consistency under Conditions 3 and 4. -/
@[paper_result "Proposition 6.1" (verdict := asStated)]
alias prop_6_1 := htEffect_consistent_of_bounded_dep
open Causalean.Experimentation.ExposureMappingInterference in
/-- Proposition 6.1 for the one-exposure mean, with a covariance-based dependency indicator
(Causalean). -/
@[paper_result "Proposition 6.1" (verdict := asStated)]
alias prop_6_1_mean := htMean_consistent_of_bounded_dependency
/-- Condition 5 as printed is vacuous: a reflexive `h` satisfies it for every design.
Prop. 6.2 fails under the printed reading because of this condition. -/
@[paper_result "Condition 5" (verdict := falseCounterexample) (severity := moderate)
  (scope := definition)]
alias condition_5_vacuous := literalDep_of_refl
/-- Proposition 6.2, repaired: under Conditions 3 and 6, Condition 5 read as a dependency graph
(symmetric, bounded degree), and the added bound `|1/πᵢⱼ| ≤ c₃`, the Wald interval
`τ̂ ± z √V̂` has liminf coverage at least `1 − α`. As printed the claim fails, which is verified
in Python, not in Lean: Condition 5 is vacuous (coverage 0.457 at `N = 400`, finding 2), and
even under the dependency-graph reading `πᵢⱼ ~ N⁻²` gives coverage about 0.91 at nominal 0.95
(finding 9). -/
@[paper_result "Proposition 6.2" (verdict := corrected) (severity := major)]
alias prop_6_2_repaired := htEffect_wald_coverage
/-- Proposition 6.2, the proof's quadruple count: `Var(∑ᵢ∑ⱼ aᵢⱼ) ≤ 8 (8T₀)² (m + 1)³ N`, so
`Var(N V̂) = O(1/N)`, once `1/πᵢⱼ` is bounded. -/
@[paper_result "Proposition 6.2" (verdict := corrected) (severity := major)]
alias prop_6_2_var_bound := Var_sum_vhatPair_le
/-- Proposition 6.2, the failing step: Condition 3 does not bound the terms `aᵢⱼ` of `V̂`; with
`πᵢ = 1/2` and `|yᵢ| = 1` a pair term equals `1/ε − 4` when `π₁₂ = ε`. -/
@[paper_result "Proposition 6.2" (verdict := corrected) (severity := major)]
alias prop_6_2_step_counterexample := varPairTerm_unbounded

/-! ### §7: difference, regression and Hájek estimators -/

/-- §7.1: the difference estimator is the HT total of the residuals plus the predicted total. -/
@[paper_result "§7.1 difference estimator" (verdict := corrected) (severity := minor)]
alias sec_7_1_diff_eq_resid := diffTotal_eq_resid
/-- §7.1: the difference estimator is unbiased for fixed `g`. The printed sufficient condition
`Cov[g, Zᵢ] = 0` fails when `g` is random (checked by hand). -/
@[paper_result "§7.1 difference estimator" (verdict := corrected) (severity := minor)]
alias sec_7_1_diff_E := E_diffTotal
/-- §7.1: the variance of the difference estimator is that of the HT total of the residuals. -/
@[paper_result "§7.1 difference estimator" (verdict := corrected) (severity := minor)]
alias sec_7_1_diff_var := Var_diffTotal
/-- §7.1: the residual variance estimator is conservative. -/
@[paper_result "§7.1 difference estimator" (verdict := corrected) (severity := minor)]
alias sec_7_1_resid_varEst := E_resid_varEst_ge
/-- §7.1: the residual effect-variance estimator is conservative. -/
@[paper_result "§7.1 difference estimator" (verdict := corrected) (severity := minor)]
alias sec_7_1_resid_effectVarEst := E_resid_effectVarEst_ge
/-- §7.1: shifting outcomes and predictions by `c` shifts the difference estimator by `N c`. -/
@[paper_result "§7.1 difference estimator" (verdict := corrected) (severity := minor)]
alias sec_7_1_diff_shift := diffTotal_shift
/-- §7.1: the gap between the regression and difference estimators is `(ξ̂ − ξ*)(xᵀ − x̂ᵀ)`. -/
@[paper_result "§7.1 regression estimator" (verdict := conditional) (severity := remark)]
alias sec_7_1_reg_gap := regTotal_sub_diffTotal
/-- §7.1: with `ξ̂ → ξ*` and a bounded dependency degree, the regression and difference
estimators agree to `o_p(√N)`. -/
@[paper_result "§7.1 regression estimator" (verdict := conditional) (severity := remark)]
alias sec_7_1_reg_asymp_equiv := regTotal_asymp_equiv
/-- §7.1: the regression estimator of the mean is consistent. -/
@[paper_result "§7.1 regression estimator" (verdict := conditional) (severity := remark)]
alias sec_7_1_reg_consistent := regTotal_consistent
/-- §7.2: `E Ŵ = N`. -/
@[paper_result "§7.2 Hájek: finite sample" (verdict := asStated)]
alias sec_7_2_E_weight := E_htWeight
/-- §7.2: the exact bias of the Hájek mean, `−Cov(μ̂_H, Ŵ/N)`. -/
@[paper_result "§7.2 Hájek: finite sample" (verdict := asStated)]
alias sec_7_2_bias := hajekMean_bias
/-- §7.2: the Hartley–Ross bound on the Hájek bias. -/
@[paper_result "§7.2 Hájek: finite sample" (verdict := asStated)]
alias sec_7_2_bias_le := abs_hajekMean_bias_le
/-- §7.2: the bias of the Hájek contrast. -/
@[paper_result "§7.2 Hájek: finite sample" (verdict := asStated)]
alias sec_7_2_effect_bias := hajekEffect_bias
/-- §7.2: the Hájek mean is the WLS fit on an intercept. -/
@[paper_result "§7.2 Hájek: finite sample" (verdict := asStated)]
alias sec_7_2_wls := hajekMean_wls_le
/-- §7.2: the Hájek mean is location invariant. -/
@[paper_result "§7.2 Hájek: finite sample" (verdict := asStated)]
alias sec_7_2_hajek_shift := hajekMean_add_const
/-- §7.2: the HT mean is not location invariant: it shifts by `c Ŵ/N`. -/
@[paper_result "§7.2 Hájek: finite sample" (verdict := asStated)]
alias sec_7_2_ht_shift := htMean_add_const
/-- §7.2: the Hájek mean is consistent. -/
@[paper_result "§7.2 Hájek: consistency" (verdict := asStated)]
alias sec_7_2_consistent := hajekMean_consistent
/-- §7.2: the Hájek contrast is consistent. -/
@[paper_result "§7.2 Hájek: consistency" (verdict := asStated)]
alias sec_7_2_effect_consistent := hajekEffect_consistent
/-- §7.2: `Var(Ŵ/N) → 0`. -/
@[paper_result "§7.2 Hájek: consistency" (verdict := asStated)]
alias sec_7_2_var_weight := Var_htWeight_tendsto_zero
/-- §7.2: `Var μ̂_H → 0`. -/
@[paper_result "§7.2 Hájek: consistency" (verdict := asStated)]
alias sec_7_2_var_hajek := Var_hajekMean_tendsto_zero
/-- §7.2: the bias of the Hájek mean is negligible relative to its standard deviation. -/
@[paper_result "§7.2 Hájek: consistency" (verdict := asStated)]
alias sec_7_2_bias_ratio := hajek_bias_ratio_tendsto_zero
/-- §7.2: the Hájek mean is the regression estimator on an intercept with `ξ̂ = μ̂_H`. -/
@[paper_result "§7.2 Hájek: linearization" (verdict := conditional) (severity := remark)]
alias sec_7_2_card_mul_regTotal := card_mul_hajekMean_eq_regTotal
/-- §7.2: the Taylor linearization `√N(μ̂_H − μ − ū) → 0`, under a bounded dependency degree. -/
@[paper_result "§7.2 Hájek: linearization" (verdict := conditional) (severity := remark)]
alias sec_7_2_linearization := hajek_linearization
/-- §7: the Young-corrected estimator is invariant to the residual shift up to `o_p(N)`. -/
@[paper_result "§7 linearized variance estimators" (verdict := corrected) (severity := moderate)]
alias sec_7_varEst_shift := htVarEstA_shift
/-- §7: the Young-corrected estimator is `O(N)` when `1/πᵢⱼ` is bounded on positive pairs. -/
@[paper_result "§7 linearized variance estimators" (verdict := corrected) (severity := moderate)]
alias sec_7_varEst_bound := abs_htVarEstA_le
/-- §7: the linearized estimator is asymptotically equivalent to the fixed-residual one, which is
conservative, not consistent. -/
@[paper_result "§7 linearized variance estimators" (verdict := corrected) (severity := moderate)]
alias sec_7_varEst_equiv := linearized_varEst_equiv
/-- §7: the Hájek linearized variance estimator, asymptotically equivalent to the fixed-residual
one. -/
@[paper_result "§7 linearized variance estimators" (verdict := corrected) (severity := moderate)]
alias sec_7_hajek_varEst := hajek_linearized_varEst

/-! ### §8: misspecification -/

/-- Proposition 8.1: the expectation of `ŷᵀ(d)` under any randomization potential outcomes. -/
@[paper_result "Proposition 8.1" (verdict := asStated)]
alias prop_8_1 := E_htTotalObs
/-- Proposition 8.1: the weights `p_z/πᵢ(d)` sum to one. -/
@[paper_result "Proposition 8.1" (verdict := asStated)]
alias prop_8_1_weights := sum_misspecWeight
/-- Corollary 8.1: the expectation of the contrast under any randomization potential outcomes. -/
@[paper_result "Corollary 8.1" (verdict := asStated)]
alias cor_8_1 := E_htEffectObs

/-! ### Witnesses -/

/-- The hypotheses of `ae_tendsto_simSame_and_simCross` are satisfiable. -/
@[paper_witness "Proposition 3.1"]
alias witness_prop_3_1_applied := ExperimentLib.AronowSamii.WitnessApplied.prop_3_1_model
/-- The repaired Proposition 6.2 along the coin experiments. -/
@[paper_witness "Proposition 6.2"]
alias witness_prop_6_2 := ExperimentLib.Witness.AronowSamii.htEffect_wald_coverage_coinExp
/-- The repaired Proposition 6.2 on disjoint pairs whose exposures depend on the partner. -/
@[paper_witness "Proposition 6.2"]
alias witness_prop_6_2_pairs := ExperimentLib.Witness.AronowSamii.htEffect_wald_coverage_pairExp
/-- Proposition 6.1 along the coin experiments. -/
@[paper_witness "Proposition 6.1"]
alias witness_prop_6_1 := ExperimentLib.Witness.AronowSamii.htEffect_consistent_coinExp
/-- The sharpened Proposition 5.4 for `n` coin units. -/
@[paper_witness "Proposition 5.4"]
alias witness_prop_5_4 := ExperimentLib.Witness.AronowSamii.E_htCovEst_eq_iff_witness
/-- Hájek consistency along the coin experiments. -/
@[paper_witness "§7.2 Hájek: consistency"]
alias witness_hajek_consistent := hajekEffect_consistent_witness
/-- Hájek linearization along the coin experiments. -/
@[paper_witness "§7.2 Hájek: linearization"]
alias witness_hajek_linearization := hajek_linearization_witness
/-- Regression-estimator consistency along the coin experiments. -/
@[paper_witness "§7.1 regression estimator"]
alias witness_reg_consistent := regTotal_consistent_witness
/-- The linearized variance estimator along the coin experiments. -/
@[paper_witness "§7 linearized variance estimators"]
alias witness_linearized_varEst := hajek_linearized_varEst_witness

/-! ### Not formalized -/

/-- The linearized estimator of the contrast's variance (`Ĉov_A` pairs residuals from two
exposures with different estimated shifts), the regression estimator with several covariates or a
nonlinear `g`, and convergence of the WLS `ξ̂` beyond the intercept model. -/
paper_not_formalized "§7 remaining asymptotics"

/-- The simulation and the field experiment. -/
paper_not_formalized "§9–10 simulation and field experiment" (scope := noClaim)

end Paper
end AronowSamii
end ExperimentLib
