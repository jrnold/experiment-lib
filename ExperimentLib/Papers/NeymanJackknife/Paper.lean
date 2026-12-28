/-
Index of Park & Wager, "Neyman Jackknife: Design-Based Variance Estimation for Causal Inference
under Interference" (arXiv:2604.24017v2), by the paper's numbering. Theorems, lemmas,
corollaries and propositions share one counter in the main text; the appendix restarts at S1.
Each alias points to the Lean result that formalizes the numbered result, its corrected form or
its counterexample. `docs/notes/park-wager-neyman-jackknife-proof-check.md` gives the verdicts and
lists what is not formalized (Lemmas S1–S2, the Prop 7 and Prop 8 lower bounds on the gap, the
time-series model of Proposition S7). The results of §5 are proved for arbitrary measurable spaces
(`General.lean`, `BiasGeneral.lean`, `IPWGeneral.lean`, `Coverage.lean`).

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`).
-/
module

public import ExperimentLib.Papers.NeymanJackknife.Main
public import ExperimentLib.Papers.NeymanJackknife.Independent
public import ExperimentLib.Papers.NeymanJackknife.Spectral
public import ExperimentLib.Papers.NeymanJackknife.CRD
public import ExperimentLib.Papers.NeymanJackknife.Neyman
public import ExperimentLib.Papers.NeymanJackknife.MHop
public import ExperimentLib.Papers.NeymanJackknife.NeweyWest
public import ExperimentLib.Papers.NeymanJackknife.BiasVariance
public import ExperimentLib.Papers.NeymanJackknife.Covariates
public import ExperimentLib.Papers.NeymanJackknife.Robust
public import ExperimentLib.Papers.NeymanJackknife.General
public import ExperimentLib.Papers.NeymanJackknife.BiasGeneral
public import ExperimentLib.Papers.NeymanJackknife.IPWGeneral
public import ExperimentLib.Papers.NeymanJackknife.Coverage
public import ExperimentLib.Papers.NeymanJackknife.Witness
public import ExperimentLib.Papers.NeymanJackknife.WitnessApplied
public import ExperimentLib.Papers.NeymanJackknife.WitnessGeneral
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace NeymanJackknife
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Neyman Jackknife: Design-Based Variance Estimation for Causal Inference under \
    Interference"
  authors := ["Bryan Park", "Stefan Wager"]
  arxiv := "2604.24017"
  arxivVersion := 2
  source := .latex
  review := .rederivation
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-649"]
  note := "docs/notes/park-wager-neyman-jackknife-proof-check.md"
  folders := ["ExperimentLib/Papers/NeymanJackknife"]

/-! ### §2–§3: the estimator and the main theorem -/

/-- Def 4 agrees with the variational spectral gap used throughout, given an orthonormal
eigenbasis. -/
@[paper_result "Definition 4" (verdict := asStated) (scope := definition)]
alias def_4 := poincareGap_eq_of_eigen
/-- Def 6: `s_eff = m · λ`. -/
@[paper_result "Definition 6" (verdict := asStated) (scope := definition)]
alias definition6 := sEff
/-- Thm 1 (binary treatments), with `s_eff > 0`, which the estimator `m/s_eff` presupposes. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1 := var_le_E_njVar_bool
/-- Degenerate case `s_eff = 0` of Thm 1: under Lean's `m/0 = 0`, `V̂ = 0 < Var f = 1/4`. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_counterexample := nj_seff_zero_counterexample
/-- Lemma 2 (Poincaré inequality from the spectrum). -/
@[paper_result "Lemma 2" (verdict := asStated) (scope := cited)]
alias lemma_2 := poincare_of_eigen
/-- Lemma 3 (exchangeability of Gibbs rerandomization). -/
@[paper_result "Lemma 3" (verdict := asStated)]
alias lemma_3 := gibbs_exchangeable
/-- Lemma 4 (`λ Var f ≤ E(f − E[f | S, W_{−S}])²`). -/
@[paper_result "Lemma 4" (verdict := asStated)]
alias lemma_4 := var_le_fibre_residual
/-- Lemma 4, the Dirichlet-form step. -/
@[paper_result "Lemma 4" (verdict := asStated)]
alias lemma_4_dirichlet := dirichlet_gibbsKernel
/-- Eq. (decomp): `E V̂ = (m/s_eff)(oracle term) + (m/s_eff)(proxy error)`, for any value in
the place of `s_eff`. -/
@[paper_result "Equation (decomp)" (verdict := asStated)]
alias eq_decomp := E_njVar_decomp
/-- Thm 5 (finite alphabets, as in the paper), with `s_eff > 0` (see Theorem 1). -/
@[paper_result "Theorem 5" (verdict := asStated) (severity := remark)]
alias thm_5 := nj_conservative
/-- Degenerate case `s_eff = 0` of Thm 5: the same example as for Theorem 1. -/
@[paper_result "Theorem 5" (verdict := asStated) (severity := remark)]
alias thm_5_counterexample := nj_seff_zero_counterexample
/-- Lemma 6: `s_eff = m · min_j Pr(j ∈ S)` for any product design with nondegenerate coordinates
and `S ⊥ W` (the paper states it for Bernoulli designs). -/
@[paper_result "Lemma 6" (verdict := asStated) (severity := remark)]
alias lemma_6 := sEff_indepRule
/-- Lemma 6, the gap itself. -/
@[paper_result "Lemma 6" (verdict := asStated) (severity := remark)]
alias lemma_6_gap := poincareGap_gibbs_prod

/-! ### §4: classical designs -/

/-- Prop 7, eq. (crd_est), with the paper's value of `s_eff`. The gap is proved only from above,
so the conservativeness of the CRD Neyman Jackknife rests on the unproved lower bound. -/
@[paper_result "Proposition 7" (verdict := partialProof) (severity := remark)]
alias prop_7 := njVar_crdRule
/-- Prop 7, the factor `m/s_eff` of eq. (CRD_est_MC), as algebra. -/
@[paper_result "Proposition 7" (verdict := partialProof) (severity := remark)]
alias prop_7_mc := mc_factor_crd
/-- Prop 7, the proportional case `s_eff = s₁ + s₀`. -/
@[paper_result "Proposition 7" (verdict := partialProof) (severity := remark)]
alias prop_7_prop := sEffCRD_of_prop
/-- Prop 7, the gap: upper bound only. -/
@[paper_result "Proposition 7" (verdict := partialProof) (severity := remark)]
alias prop_7_gap_le := poincareGap_crdRule_le
/-- Prop 8, only the weights in eqs. (stratified_est) and (stratified_est_MC), as algebra from
`s_eff = m/c`. That the gap is `1/c` is not formalized. -/
@[paper_result "Proposition 8" (verdict := partialProof)]
alias prop_8 := strat_coef
/-- Prop 9: the estimator of eq. (crd_est) is `α Ŝ²_T/n₁ + β Ŝ²_C/n₀`. Stated at Prop 7's
closed-form `s_eff`, which gives eq. (crd_est) by `njVar_crdRule`. -/
@[paper_result "Proposition 9" (verdict := asStated)]
alias prop_9 := neyman_connection
/-- Prop 9, the proportional case `V̂ = n/(n − s₁ − s₀) V̂_Neyman`. -/
@[paper_result "Proposition 9" (verdict := asStated)]
alias prop_9_prop := neyman_connection_prop
/-- Prop 10, eq. (NW_relation), as stated (`s + 2M ≤ n/2`), with circular Bartlett weights
`max(0, 1 − d/L)`. -/
@[paper_result "Proposition 10" (verdict := asStated) (severity := remark)]
alias prop_10 := nw_relation
/-- Prop 10 needs some bandwidth condition: at `n = 4`, `s = M = 1` the identity fails. -/
@[paper_result "Proposition 10" (verdict := asStated) (severity := remark)]
alias prop_10_counterexample := nw_relation_counterexample
/-- Prop 10's remark: the factor tends to `1` when `M ≪ s ≪ n`. -/
@[paper_result "Proposition 10" (verdict := asStated) (severity := remark)]
alias prop_10_asymptotic := nwFactor_tendsto_one
/-- Eq. (NW_start). -/
@[paper_result "Equation (NW_start)" (verdict := asStated)]
alias eq_NW_start := nw_start

/-! ### §5: independent designs and networks -/

/-- Thm 11 on arbitrary measurable spaces, with `s_eff = m · min_j Pr(j ∈ S) > 0`, for
square-integrable `f`. -/
@[paper_result "Theorem 11" (verdict := asStated) (severity := remark)]
alias thm_11 := nj_conservative_meas_min
/-- Thm 11 with any positive `λ ≤ min_j Pr(j ∈ S)`. -/
@[paper_result "Theorem 11" (verdict := asStated) (severity := remark)]
alias thm_11_lam := nj_conservative_meas
/-- Degenerate case `s_eff = 0`: the example of Theorem 1, stated with the spectral `s_eff`; there
`S = ∅`, so `m · min_j Pr(j ∈ S)` is `0` as well. -/
@[paper_result "Theorem 11" (verdict := asStated) (severity := remark)]
alias thm_11_counterexample := nj_seff_zero_counterexample
/-- Eq. (two_stage_NJ) is the Neyman Jackknife of a uniformly random part, for any `f` and any
proxies. -/
@[paper_result "Equation (two_stage_NJ)" (verdict := asStated)]
alias eq_two_stage_NJ := njSum_qParts_gen
/-- Eq. (two_stage_NJ) is conservative, on arbitrary measurable spaces. -/
@[paper_result "Equation (two_stage_NJ)" (verdict := asStated)]
alias eq_two_stage_NJ_conservative := nj_conservative_parts_meas
/-- Lemma 12, bias, for local bounded `ψᵢ` with `Nᵢ ≠ ∅` (automatic in the paper's IPW setting). -/
@[paper_result "Lemma 12" (verdict := asStated) (severity := remark)]
alias lemma_12_bias := bias_var_delete_bias_paper_meas
/-- Lemma 12, bias, with `(νᵢ − 1)⁺` (no extra hypothesis). -/
@[paper_result "Lemma 12" (verdict := asStated) (severity := remark)]
alias lemma_12_bias_corrected := bias_var_delete_bias_meas
/-- Lemma 12, bias: read for general bounded local `ψᵢ`, the bound fails when some `Nᵢ = ∅`. -/
@[paper_result "Lemma 12" (verdict := asStated) (severity := remark)]
alias lemma_12_counterexample := bias_bound_counterexample
/-- Lemma 12, the two forms of `H_P`. -/
@[paper_result "Lemma 12" (verdict := asStated) (severity := remark)]
alias lemma_12_heteroP := heteroM_eq
/-- Lemma 12, variance, with the implicit `|D_k| < n`. -/
@[paper_result "Lemma 12" (verdict := asStated) (severity := remark)]
alias lemma_12_var := bias_var_delete_var_meas
/-- Cor 13 with explicit constants. -/
@[paper_result "Corollary 13" (verdict := asStated)]
alias cor_13 := bounded_deg_bv_meas
/-- Cor 13, the graph case `N_⋆, h_⋆ ≤ 1 + Δ + Δ²`. -/
@[paper_result "Corollary 13" (verdict := asStated)]
alias cor_13_graph := NStar_hStar_le_ball2
/-- Prop 14: the Wald interval for the GATE has limiting coverage at least `1 − α`, for sequences
of IPW estimators on arbitrary measurable spaces with constants free of `n`. -/
@[paper_result "Proposition 14" (verdict := asStated)]
alias prop_14 := IPWM.wald_coverage
/-- Prop 14 for any bounded local `ψᵢ`, covering `E τ̂`. -/
@[paper_result "Proposition 14" (verdict := asStated)]
alias prop_14_general := wald_coverage
/-- The unit statistics `ψᵢ = (Tᵢ/pᵢ) Yᵢ(1) − (Cᵢ/qᵢ) Yᵢ(0)` of the IPW estimator. -/
@[paper_result "Section 5.2 IPW estimator" (verdict := asStated) (scope := definition)]
alias ipw_psi := IPWM.psi
/-- IPW unbiasedness `E ψᵢ = Yᵢ(1) − Yᵢ(0)`, a fact Section 5.2 uses without stating. -/
@[paper_result "Section 5.2 IPW estimator" (verdict := asStated) (scope := definition)]
alias ipw_unbiased := IPWM.integral_psi
/-- `Nᵢ ≠ ∅` in the IPW setting, a fact Section 5.2 uses without stating. -/
@[paper_result "Section 5.2 IPW estimator" (verdict := asStated) (scope := definition)]
alias ipw_N_nonempty := IPWM.N_nonempty
/-- Eq. (CE_form). -/
@[paper_result "Equation (CE_form)" (verdict := asStated)]
alias eq_CE_form := IPWM.CE_form
/-- Prop 15 in the IPW setting, as printed. -/
@[paper_result "Proposition 15" (verdict := asStated) (severity := remark)]
alias prop_15 := IPWM.oracle_bias_prop
/-- Prop 15 for general bounded local `ψᵢ` with `Nᵢ ≠ ∅`. -/
@[paper_result "Proposition 15" (verdict := asStated) (severity := remark)]
alias prop_15_general := oracle_bias_meas
/-- Prop 15 for general bounded local `ψᵢ`, with `(νᵢ − 1)⁺`. -/
@[paper_result "Proposition 15" (verdict := asStated) (severity := remark)]
alias prop_15_corrected := oracle_bias_trunc_meas
/-- Prop 15's bound fails for general bounded local `ψᵢ` with some `Nᵢ = ∅`. -/
@[paper_result "Proposition 15" (verdict := asStated) (severity := remark)]
alias prop_15_counterexample := oracle_bias_literal_false
/-- Prop 16 (deterministic imputations). -/
@[paper_result "Proposition 16" (verdict := asStated)]
alias prop_16 := IPWM.proxy_error_prop
/-- The drop-and-recompute display after eq. (proxy_form). -/
@[paper_result "Equation (proxy_form)" (verdict := asStated)]
alias eq_proxy_form_drop := IPWM.dropProxy_eq_proxyForm_one

/-! ### Appendix -/

/-- Prop S3 (i): conservative for all tables iff `p₀/a + p₁/b ≤ 1`. -/
@[paper_result "Proposition S3" (verdict := asStated)]
alias prop_S3 := linear_conservative_iff
/-- Prop S3 (ii): admissible iff `p₀/a + p₁/b = 1`. -/
@[paper_result "Proposition S3" (verdict := asStated)]
alias prop_S3_admissible := linear_admissible_iff
/-- The remark after Prop S3: `p₀/α + p₁/β = 1 − s_eff/n`, with `s_eff` the closed form of Prop 7,
as in the paper. -/
@[paper_result "Remark after Proposition S3" (verdict := asStated)]
alias remark_prop_S3 := remark_factor
/-- The remark after Prop S3: `(1 − s_eff/n) V̂` is admissible. -/
@[paper_result "Remark after Proposition S3" (verdict := asStated)]
alias prop_S3_corollary := corrected_nj_admissible
/-- The remark after Prop S3, the proportional case: `(1 − s_eff/n) V̂ = V̂_Neyman`. -/
@[paper_result "Remark after Proposition S3" (verdict := asStated)]
alias remark_prop_S3_neyman := neyman_prop_corrected
/-- Prop S4, eq. (NJ_network_weights), with the implicit `|B_{r+M}(ℓ)| < n`. -/
@[paper_result "Proposition S4" (verdict := asStated) (severity := remark)]
alias prop_S4 := mhop_njVar
/-- Prop S4, the halo `B_{r+M}(ℓ)`. -/
@[paper_result "Proposition S4" (verdict := asStated) (severity := remark)]
alias prop_S4_halo := halo_ball
/-- Prop S4, `s_eff = min_ℓ |B_r(ℓ)|`. -/
@[paper_result "Proposition S4" (verdict := asStated) (severity := remark)]
alias prop_S4_seff := sEff_ball
/-- The remark after Prop S4 (common ball size). -/
@[paper_result "Remark after Proposition S4" (verdict := asStated)]
alias prop_S4_remark := mhop_kernel_const
/-- Lemma S5, finite form, for any Poincaré constant. -/
@[paper_result "Lemma S5" (verdict := asStated)]
alias lemma_S5 := robust_finite
/-- Lemma S5 as printed, for a sequence of problems: if the measurability error is
`o(λ Var f)`, then `λ⁻¹ E(f − f^{(−S)})² ≥ (1 − o(1)) Var f`. -/
@[paper_result "Lemma S5" (verdict := asStated)]
alias lemma_S5_asymptotic := robust_asymptotic
/-- Lemma S6. -/
@[paper_result "Lemma S6" (verdict := asStated)]
alias lemma_S6 := robust_identity
/-- Prop S7, finite core (product design, parts, approximately computable proxy); the
time-series model is not formalized. -/
@[paper_result "Proposition S7" (verdict := partialProof)]
alias prop_S7 := robust_parts

/-! ### Witnesses -/

/-- Lemma 6 on a concrete rule: `s_eff = 1`. -/
@[paper_witness "Lemma 6" "Definition 6"]
alias witness_seff := Witness.witness_seff_pos
/-- Two coins, two IPW units, singleton parts: Theorem 5 with `s_eff = 1` and a computable proxy
(and the finite forms of Lemma 12 and Prop 15). -/
@[paper_witness "Theorem 1" "Theorem 5"]
alias witness_joint := Witness.witness_joint
/-- Theorem 11 for two uniform draws on `[0, 1]`, a random coordinate, and the IPW estimator. -/
@[paper_witness "Theorem 11"]
alias witness_thm_11 := WitnessGeneral.nj_conservative_meas_min_model
/-- Eq. (two_stage_NJ) on the same model, singleton parts. -/
@[paper_witness "Equation (two_stage_NJ)"]
alias witness_two_stage_NJ := WitnessGeneral.nj_conservative_parts_meas_model
/-- Lemma 12 on the same model. -/
@[paper_witness "Lemma 12"]
alias witness_lemma_12 := WitnessGeneral.bias_var_delete_model
/-- Cor 13 on `r + 2` uniform draws, constants free of `r`. -/
@[paper_witness "Corollary 13"]
alias witness_cor_13 := WitnessGeneral.bounded_deg_bv_meas_model
/-- Prop 14 on `r + 2` uniform draws, `r → ∞`: every hypothesis holds. -/
@[paper_witness "Proposition 14"]
alias witness_prop_14 := WitnessGeneral.wald_coverage_model
/-- Prop 15 and unbiasedness on two uniform draws. -/
@[paper_witness "Proposition 15" "Section 5.2 IPW estimator"]
alias witness_prop15 := WitnessGeneral.oracle_bias_model
/-- Prop 16 on the same model with zero imputations. -/
@[paper_witness "Proposition 16"]
alias witness_prop16 := WitnessGeneral.proxy_error_model
/-- Prop 10 on the 6-cycle with `s = M = 1`. -/
@[paper_witness "Proposition 10"]
alias witness_prop10 := Witness.njVar_eq_nwFactor_mul_vNW_cycle
/-- Prop S4 on the edgeless graph on two vertices. -/
@[paper_witness "Proposition S4"]
alias witness_propS4 := Witness.njVar_eq_halo_edgeless
/-- The hypotheses of `var_le_E_njVar_bool` are satisfiable. -/
@[paper_witness "Theorem 1"]
alias witness_var_le_E_njVar_bool_applied := WitnessApplied.var_le_E_njVar_bool_model
/-- Lemma S5, asymptotic form, on `m + 1` fair coins, `m → ∞`. -/
@[paper_witness "Lemma S5"]
alias witness_robust_asymptotic_applied := WitnessApplied.robust_asymptotic_model

/-! ### Not formalized -/

/-- The gap of permutation-invariant rules on the CRD: needs the eigenvalues of
the Gibbs kernel on every level of the Johnson scheme. The step from `χ_d` to `χ_1` in its proof is
correct. -/
paper_not_formalized "Lemma S1" (severity := remark)

/-- The gap of stratified rules: needs the Johnson-scheme spectrum within strata; checked
numerically in Python. -/
paper_not_formalized "Lemma S2"

/-- Examples 1–3 (RGCR, CGD, requester designs): each states the exposure sets of a design. Correct
by hand, and for Examples 2 and 3 by an exhaustive check on small graphs. -/
paper_not_formalized "Examples 1–3"

end Paper
end NeymanJackknife
end ExperimentLib
