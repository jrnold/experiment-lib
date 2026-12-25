/-
Index of Zigler & Papadogeorgou, "Bipartite causal inference with interference"
(arXiv:1807.08660v1; Statistical Science 2021), by the paper's numbering. The paper numbers its
displayed equations (1)–(16) and two assumptions (Assumption 1, positivity; Assumption 2,
ignorability); it states no numbered theorems. Structured SUTVA and the unbiasedness claim of
§5.2 are unnumbered. `docs/notes/zigler-papadogeorgou-proof-check.md` gives the verdicts.

Consistency and asymptotic normality of eq. (16) with a known propensity (§5.2, asserted with a
citation and no proof) are in `Superpopulation.lean` (finitely many cluster
types, the generic layer and the counterexample), `SuperpopulationGeneral.lean` (general covariates,
under the assumptions of the paper it cites) and `DesignCLT.lean` (a fixed population of `K`
clusters, finite-`K` Kolmogorov bound).

The estimated-propensity claim (§5.2, l. 321) is in `EstimatedPropensity.lean` (a stacked smooth
Z-estimator in general; an intercept-only logistic instance, correctly specified only for a
constant propensity) and `EstimatedSaturated.lean` (a saturated logistic model with one parameter
per size class and covariate value, correctly specified when every cell has both treatments),
both with one interventional unit per cluster, finitely many cluster types and every hypothesis
discharged; the general claim is not proved (`partialProof`). Witnesses in `WitnessEstimated.lean`.

The findings are about arXiv v1. The published version was not read.

Not formalized: the simplifications of §3.1 (prose); §6's data analysis; and the
text after `\end{document}` (dead draft text on `𝒫`-indexed effects and interference functions
`g`).
-/
module

public import ExperimentLib.Papers.ZiglerPapadogeorgou.Witness
public import ExperimentLib.Papers.ZiglerPapadogeorgou.WitnessApplied
public import ExperimentLib.Papers.ZiglerPapadogeorgou.WitnessAsym
public import ExperimentLib.Papers.ZiglerPapadogeorgou.WitnessEstimated
public import ExperimentLib.Papers.ZiglerPapadogeorgou.WitnessGeneral
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace ZP
namespace Paper

open ExperimentLib.ResultsIndex

@[paper_metadata] def metadata : PaperMeta where
  title := "Bipartite causal inference with interference"
  authors := ["Corwin M. Zigler", "Georgia Papadogeorgou"]
  arxiv := "1807.08660"
  arxivVersion := 1
  venue := some "Statistical Science 36(1), 109–123 (2021)"
  doi := some "10.1214/19-STS749"
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-642", "JRN-647"]
  source := .latex
  review := .rederivation
  note := "docs/notes/zigler-papadogeorgou-proof-check.md"
  folders := ["ExperimentLib/Papers/ZiglerPapadogeorgou"]

/-! ### §3: potential outcomes and interference mappings -/

/-- Structured SUTVA (§3.2): the 2025 follow-up's B-SUTVA. -/
@[paper_result "§3.2 Structured SUTVA" (verdict := asStated) (scope := definition)]
alias structured_sutva := StructuredSUTVA
/-- Structured SUTVA, "or equivalently": outcomes are functions of `A_{T_j = 1}`. -/
@[paper_result "§3.2 Structured SUTVA" (verdict := asStated) (scope := definition)]
alias structured_sutva_iff := structuredSUTVA_iff
/-- Under structured SUTVA a unit outside `T_j` has no effect on `m_j`. -/
@[paper_result "§3.2 Structured SUTVA" (verdict := asStated) (scope := definition)]
alias structured_sutva_off_set := indCE_update_not_mem
/-- Partial interference: the block mapping, `t_{ji} = 1` iff `p_i` and `m_j` share a cluster. -/
@[paper_result "§3.2 Partial interference" (verdict := asStated) (scope := definition)]
alias partial_interference_def := blockMap
/-- Under a block mapping, `T_j = T_{j'}` in the same cluster and `T_j`, `T_{j'}` are disjoint in
different clusters. -/
@[paper_result "§3.2 Partial interference" (verdict := asStated) (scope := definition)]
alias partial_interference := blockMap_same_diff
/-- Not stated in the paper: nonempty, pairwise equal-or-disjoint interference sets come from a
block mapping. -/
@[paper_result "§3.2 Partial interference" (verdict := asStated) (scope := definition)]
alias partial_interference_iff := partial_iff
/-- Figure 1(a): one interventional unit per outcome unit, a block mapping. -/
@[paper_result "Figure 1" (verdict := asStated)]
alias fig_1a := ZP.Ta_eq_blockMap
/-- Figure 1(b): the partial-interference block mapping. -/
@[paper_result "Figure 1" (verdict := asStated)]
alias fig_1b := ZP.Tb_eq_blockMap
/-- Figure 1(c): not partial interference; `T₁ = (1,1,0)`, `T^⊤₂ = (1,1,1,1)`. -/
@[paper_result "Figure 1" (verdict := asStated)]
alias fig_1c := ZP.not_eqOrDisjoint_Tc
/-- Figure 1(c) is not a block mapping for any clustering. -/
@[paper_result "Figure 1" (verdict := asStated)]
alias fig_1c_not_block := ZP.Tc_ne_blockMap
/-- Figure 1(a) and `T = diag`: `Ȳ_j(A_i = a, α) = Y_j(a)`. -/
@[paper_result "§3.2 No interference (T = diag)" (verdict := asStated)]
alias single_unit := Yi_single
/-- Figure 1(a) and `T = diag`: `DE_{(i,j)} = Y_j(1) − Y_j(0)`. -/
@[paper_result "§3.2 No interference (T = diag)" (verdict := asStated)]
alias single_unit_DE := DEij_single
/-- Figure 1(a) and `T = diag`: indirect effects vanish. -/
@[paper_result "§3.2 No interference (T = diag)" (verdict := asStated)]
alias single_unit_IE := IEij_single

/-! ### §4: estimands, eqs. (1)–(9) -/

/-- Eq. (1): the primitive individual-level effect. The text after it has `a` and `a'` reversed:
`a = 0`, `a' = 1` gives not treating minus treating, not "treating (vs. not treating)". -/
@[paper_result "Equation (1)" (verdict := asStated) (severity := nit) (scope := definition)]
alias eq_1 := indCE
/-- Eq. (2): the individual average potential outcome. -/
@[paper_result "Equation (2)" (verdict := asStated) (scope := definition)]
alias eq_2 := Yi
/-- Eq. (3): the individual-level direct effect. -/
@[paper_result "Equation (3)" (verdict := asStated) (scope := definition)]
alias eq_3 := DEij
/-- Eq. (4): the individual-level indirect effect, `α` minus `α'`. §6 reads it the other way round
(see §6 Data analysis). -/
@[paper_result "Equation (4)" (verdict := asStated) (scope := definition)]
alias eq_4 := IEij
/-- Eq. (5): the `ℳ`-indexed average potential outcome. -/
@[paper_result "Equation (5)" (verdict := asStated) (scope := definition)]
alias eq_5 := YM
/-- Eq. (6): `DE_j(α) = |T_j|⁻¹ ∑_i DE_{(i,j)}(α)`. -/
@[paper_result "Equation (6)" (verdict := asStated) (scope := definition)]
alias eq_6 := DEj_eq
/-- Eq. (7): `IE^a_j = |T_j|⁻¹ ∑_i IE^a_{(i,j)}`. -/
@[paper_result "Equation (7)" (verdict := asStated) (scope := definition)]
alias eq_7 := IEj_eq
/-- Eq. (8): the population key-associated direct effect `D̄E^*(α)`. -/
@[paper_result "Equation (8)" (verdict := asStated) (scope := definition)]
alias eq_8 := DEstar
/-- Eq. (9): the population key-associated indirect effect. -/
@[paper_result "Equation (9)" (verdict := asStated) (scope := definition)]
alias eq_9 := IEstar
/-- §4.3: the `𝒫`-indexed direct effect, the average of `DE_{(i,j)}` over the downwind set. -/
@[paper_result "§4.3 Intervention-indexed effects" (verdict := asStated) (scope := definition)]
alias sec_4_3_DEi := DEi
/-- Not stated in the paper: `ℳ`- and `𝒫`-indexed effects count the same edges. -/
@[paper_result "§4.3 Intervention-indexed effects" (verdict := asStated) (scope := definition)]
alias sec_4_3_double_count := sum_card_DEj_eq
/-- Not stated in the paper: on biregular mappings `D̄E_ℳ = D̄E_𝒫`. -/
@[paper_result "§4.3 Intervention-indexed effects" (verdict := asStated) (scope := definition)]
alias sec_4_3_biregular := DEbarM_eq_DEbarP

/-! ### §5: cluster estimands and the IPTW estimator, eqs. (10)–(16) -/

/-- Eq. (10): the cluster-level average potential outcome. -/
@[paper_result "Equation (10)" (verdict := asStated) (scope := definition)]
alias eq_10 := Ybark
/-- Eq. (11): `DE^{k*}(α) = |M^k|⁻¹ ∑_{j ∈ M^k} DE_{(i*,j)}(α)`. -/
@[paper_result "Equation (11)" (verdict := asStated) (scope := definition)]
alias eq_11 := DEk_eq
/-- Eq. (12), with the `α'` the printed right side drops. -/
@[paper_result "Equation (12)" (verdict := asStated) (severity := nit) (scope := definition)]
alias eq_12 := IEk_eq
/-- Eq. (13): `DE^*(α) = K⁻¹ ∑_k DE^{k*}(α)`. -/
@[paper_result "Equation (13)" (verdict := corrected) (severity := moderate)]
alias eq_13 := DEstarK
/-- Eq. (14): `IE^{a*}(α, α') = K⁻¹ ∑_k IE^{k*a}(α, α')`. -/
@[paper_result "Equation (14)" (verdict := corrected) (severity := moderate)]
alias eq_14 := IEstarK
/-- Eq. (13) is a cluster-averaged estimand; eq. (8) is `∑_k (|M^k|/M) DE^{k*}`, so the text's
"can be constructed" fails in general with unequal cluster sizes (`eq_13_counterexample`). -/
@[paper_result "Equation (13)" (verdict := corrected) (severity := moderate)]
alias eq_13_weighted := DEstar_eq_weighted
/-- Eq. (14) is cluster-averaged; eq. (9) is `∑_k (|M^k|/M) IE^{k*a}`, so the text's "can be
constructed" fails in general with unequal cluster sizes (`eq_14_counterexample`). -/
@[paper_result "Equation (14)" (verdict := corrected) (severity := moderate)]
alias eq_14_weighted := IEstar_eq_weighted
/-- Eq. (13) constructs eq. (8) when the clusters have equal size. -/
@[paper_result "Equation (13)" (verdict := corrected) (severity := moderate)]
alias eq_13_equal_sizes := DEstar_eq_DEstarK
/-- Eq. (14) constructs eq. (9) when the clusters have equal size. -/
@[paper_result "Equation (14)" (verdict := corrected) (severity := moderate)]
alias eq_14_equal_sizes := IEstar_eq_IEstarK
/-- The per-unit eq. (8) and the cluster-averaged eq. (13) differ with unequal cluster sizes:
`2/3` against `1/2` on clusters of sizes 2 and 1. -/
@[paper_result "Equation (13)" (verdict := corrected) (severity := moderate)]
alias eq_13_counterexample := Clustered.DEstar_ne_DEstarK
/-- The per-unit eq. (9) and the cluster-averaged eq. (14) differ with unequal cluster sizes:
`1/6` against `1/8` on clusters of sizes 2 and 1. -/
@[paper_result "Equation (14)" (verdict := corrected) (severity := moderate)]
alias eq_14_counterexample := Clustered.IEstar_ne_IEstarK
/-- Eq. (15): the cluster IPTW estimator; it is the paper's estimator when `S` is the cluster
block mapping (`T_j = P^k`, so `pi1` is the cluster propensity). -/
@[paper_result "Equation (15)" (verdict := asStated) (scope := definition)]
alias eq_15 := hatYk
/-- Eq. (16): the population IPTW estimator. -/
@[paper_result "Equation (16)" (verdict := asStated) (scope := definition)]
alias eq_16 := hatYpop
/-- Assumption 1 (positivity), design form. -/
@[paper_result "Assumption 1" (verdict := asStated) (scope := definition)]
alias assumption_1 := FullPos
/-- Assumption 1 (positivity), observational form. -/
@[paper_result "Assumption 1" (verdict := asStated) (scope := definition)]
alias assumption_1_obs := Positivity
/-- Assumption 2 (ignorability) as conditional independence on a finite joint law. -/
@[paper_result "Assumption 2" (verdict := asStated) (scope := definition)]
alias assumption_2 := Ignorable
/-- §5.2: eq. (15) is unbiased for eq. (10) with a known propensity score. -/
@[paper_result "§5.2 Unbiasedness" (verdict := asStated) (scope := cited)]
alias sec_5_2_unbiased := E_hatYk
/-- §5.2: eq. (16) is unbiased ("follows trivially"). -/
@[paper_result "§5.2 Unbiasedness" (verdict := asStated) (scope := cited)]
alias sec_5_2_unbiased_pop := E_hatYpop
/-- §5.2: the direct-effect estimator is unbiased for eq. (13). -/
@[paper_result "§5.2 Unbiasedness" (verdict := asStated) (scope := cited)]
alias sec_5_2_DE := E_hatDEstarK
/-- §5.2: the indirect-effect estimator is unbiased for eq. (14). -/
@[paper_result "§5.2 Unbiasedness" (verdict := asStated) (scope := cited)]
alias sec_5_2_IE := E_hatIEstarK
/-- §5.2 under Assumptions 1–2: eq. (15) identifies `E[Ȳ^k]`, for one cluster shape and finitely
many cluster types. -/
@[paper_result "§5.2 Unbiasedness" (verdict := asStated) (scope := cited)]
alias sec_5_2_identification := obs_hatYk
/-- §5.2 under Assumptions 1–2: inverse propensity weighting identifies, for any weights. -/
@[paper_result "§5.2 Unbiasedness" (verdict := asStated) (scope := cited)]
alias sec_5_2_ipw := obs_ipw
/-- Eq. (8) is estimated without bias by the 2025 estimator `Ŷ_h`. -/
@[paper_result "Equation (8)" (verdict := asStated) (scope := definition)]
alias eq_8_estimator := E_hatY_DEstar
/-- Eq. (9) is estimated without bias by the 2025 estimator. -/
@[paper_result "Equation (9)" (verdict := asStated) (scope := definition)]
alias eq_9_estimator := E_hatY_IEstar
/-- §4.2: the population-average `ℳ`-indexed direct effect. -/
@[paper_result "§4.2 Outcome-indexed effects" (verdict := asStated) (scope := definition)]
alias sec_4_2_DEbarM := DEbarM
/-- §4.2: the population-average `ℳ`-indexed indirect effect, with the `a` and `α'` the text
drops. -/
@[paper_result "§4.2 Outcome-indexed effects" (verdict := asStated) (scope := definition)]
alias sec_4_2_IEbarM := IEbarM
/-- Not stated in the paper: `D̄E_ℳ` is estimated without bias by the 2025 estimator. -/
@[paper_result "§4.2 Outcome-indexed effects" (verdict := asStated) (scope := definition)]
alias sec_4_2_estimator := E_hatY_DEbarM

/-! ### §5.2: consistency and asymptotic normality with a known propensity -/

/-- §5.2, general covariates: eq. (16) is strongly consistent for `E[Ȳ^k(A_{i*} = a, α)]`, for iid
clusters under ignorability, a known propensity at least `ρ > 0`, and bounded outcomes. The paper
defers to the cited paper for these assumptions; the bounded outcome is in its theorem only. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_general_consistent := GeneralSuper.consistent
/-- §5.2, general covariates: `√K (Ŷ − E[Ȳ^k]) → N(0, Var Ŷ^k)`, under the same hypotheses. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_general_asymp_normal := GeneralSuper.asymp_normal
/-- §5.2, general covariates: strong consistency for the direct and indirect effects. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_general_contrast_consistent := GeneralSuper.contrast_consistent
/-- §5.2, general covariates: `√K` asymptotic normality for the direct and indirect effects. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_general_contrast_asymp_normal := GeneralSuper.contrast_asymp_normal
/-- §5.2, general covariates: eq. (15) has mean `E[Ȳ^k(A_{i*} = a, α)]`. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_general_identification := GeneralSuper.integral_gIPW
/-- §5.2, iid clusters of several sizes: eq. (15) with the known propensity has mean
`E[Ȳ^k(A_{i*} = a, α)]` under Assumptions 1–2 in every size class. Finitely many size classes and
cluster types. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_superpop_mean := E_clusterIPW
/-- §5.2, finitely many size classes and cluster types: eq. (16) is strongly consistent for
`E[Ȳ^k(A_{i*} = a, α)]` under Assumptions 1–2 as printed. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_consistent := ZP.ae_tendsto_clusterIPW
/-- §5.2, finitely many size classes and cluster types: `√K (Ŷ − E[Ȳ^k]) → N(0, Var Ŷ^k)` in
distribution under Assumptions 1–2 as printed. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_asymp_normal := ZP.clusterIPW_asymp_normal
/-- §5.2, finitely many size classes and cluster types: the direct-effect estimator (eq. (13)) is
strongly consistent. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_DE_consistent := ZP.ae_tendsto_clusterIPW_DE
/-- §5.2, finitely many size classes and cluster types: the direct-effect estimator (eq. (13)) is
`√K`-asymptotically normal. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_DE_asymp_normal := ZP.clusterIPW_DE_asymp_normal
/-- §5.2, finitely many size classes and cluster types: the indirect-effect estimator (eq. (14)) is
strongly consistent. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_IE_consistent := ZP.ae_tendsto_clusterIPW_IE
/-- §5.2, finitely many size classes and cluster types: the indirect-effect estimator (eq. (14)) is
`√K`-asymptotically normal. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_IE_asymp_normal := ZP.clusterIPW_IE_asymp_normal
/-- Generic strong law for the sample mean of iid cluster statistics. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_slln := sampleMean_ae_tendsto
/-- Generic CLT for the sample mean of iid cluster statistics in `L²`. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_clt := sampleMean_clt
/-- Finitely many cluster types: every statistic is in `L²` (no positivity needed). -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_finite_variance := memLp_of_fintype
/-- Overlap `e ≥ ρ > 0` with a bounded numerator gives a finite variance in any space. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_overlap_variance := memLp_ipw_of_overlap
/-- The CLT under overlap `e ≥ ρ > 0`, any observation space. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_overlap_clt := ipw_clt_of_overlap
/-- The floor `e ≥ ρ > 0` for eq. (15) on the discrete σ-algebra: strong consistency for the
estimator's own mean `E Ŷ^k`, for any `e`; no identification. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_cluster_overlap_consistent := clusterIPW_consistent_of_overlap
/-- The floor `e ≥ ρ > 0` for eq. (15) on the discrete σ-algebra: `√K` CLT around the estimator's
own mean `E Ŷ^k`, for any `e`; no identification. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_cluster_overlap_clt := clusterIPW_clt_of_overlap
/-- Counterexample: Assumption 1 as printed (propensity `> 0`, no floor) allows an infinite
variance. The super-population assumption that l. 321 cites adds a floor `ρ`, so the claim itself
stands. This alias gives the law and its positive propensity. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_counterexample_law := Counterexample.ν_singleton
/-- The same counterexample: IPW is integrable with mean `E Y(1) = 1`. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_counterexample_mean := Counterexample.integral_ipw
/-- The same counterexample: the IPW statistic is not in `L²`. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_counterexample := Counterexample.not_memLp_ipw
/-- §5.2, fixed population: finite-`K` Kolmogorov bound for independent cluster estimates. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_design_kolmogorov_generic := indep_kolmogorov
/-- §5.2, fixed population: the IPTW form with bounded weights and outcomes, propensity `≥ ρ` and
`Var Ŷ ≥ c/K`. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_design_kolmogorov_ipw := design_kolmogorov
/-- §5.2, fixed population: eq. (16)'s finite-`K` Kolmogorov bound, with bounded outcomes,
propensity `≥ ρ` and `Var Ŷ ≥ c/K`. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_design_kolmogorov := ZP.ipwAvg_kolmogorov_le
/-- §5.2, fixed population: the direct-effect contrast's finite-`K` Kolmogorov bound, under the
same floors. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_design_DE_kolmogorov := ZP.ipwAvgDE_kolmogorov_le
/-- §5.2, fixed population: the CLT, uniform over populations with bounded outcomes, propensity
`≥ ρ` and `Var Ŷ ≥ c/K`. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_design_clt := design_clt
/-- `Var Ŷ = K⁻² ∑_k Var Ŷ^k` under independent cluster designs. -/
@[paper_result "§5.2 Asymptotics, known propensity" (verdict := conditional) (severity := remark)
  (scope := cited)]
alias sec_5_2_design_variance := Var_clusterAvg

/-! ### §6: the Bernoulli allocation -/

/-- §6: the Bernoulli numerator `∏ α^{A_k}(1 − α)^{1 − A_k}`. -/
@[paper_result "§6 Bernoulli allocation" (verdict := asStated) (scope := definition)]
alias sec_6_allocation := bernAlloc
/-- §6: the Bernoulli weights sum to one. -/
@[paper_result "§6 Bernoulli allocation" (verdict := asStated) (scope := definition)]
alias sec_6_allocation_prob := bernAlloc_isProb
/-- §5.1: the average that the gloss describes, a per-unit average of key-associated quantities. -/
@[paper_result "§5.1 Cluster average gloss" (verdict := asStated) (severity := remark)
  (scope := definition)]
alias sec_5_1_average := Ybark
/-- Remark on the §5.1 prose gloss: key-associated laws with different keys in a cluster are not
implementable as one allocation program (eq. (10) itself is a per-unit average). -/
@[paper_result "§5.1 Cluster average gloss" (verdict := asStated) (severity := remark)
  (scope := definition)]
alias sec_5_1_not_implementable := not_implementable_key
/-- §5.1 prose under §6's allocation with `0 < α < 1`. -/
@[paper_result "§5.1 Cluster average gloss" (verdict := asStated) (severity := remark)
  (scope := definition)]
alias sec_5_1_not_implementable_bern := not_implementable_bern

/-! ### Witnesses -/

/-- Partial interference with two plants per zip code: eqs. (15)–(16) unbiased. -/
@[paper_witness "§5.2 Unbiasedness"]
alias witness_unbiased := Clustered.unbiased
/-- The same clusters: the direct-effect estimator is unbiased for eq. (13). -/
@[paper_witness "§5.2 Unbiasedness" "Equation (13)"]
alias witness_DE := Clustered.unbiased_DE
/-- The same clusters: the structure (real interference, different keys). -/
@[paper_witness "§3.2 Partial interference"]
alias witness_structure := Clustered.structure_
/-- The same clusters: the key-associated laws are not implementable. -/
@[paper_witness "§5.1 Cluster average gloss"]
alias witness_not_implementable := Clustered.not_implementable
/-- Figure 1(c): the 2025 estimator is unbiased for eq. (8). -/
@[paper_witness "Equation (8)" "Figure 1"]
alias witness_general_DEstar := General.unbiased_DEstar
/-- Figure 1 evaluated on its three mappings. -/
@[paper_witness "Figure 1"]
alias witness_fig_1_applied := WitnessApplied.fig_1_model
/-- Figure 1(c): the 2025 estimator is unbiased for `D̄E_ℳ`. -/
@[paper_witness "§4.2 Outcome-indexed effects"]
alias witness_general_DEbarM := General.unbiased_DEbarM
/-- An observational cluster with a covariate-dependent propensity: Assumptions 1–2 hold. -/
@[paper_witness "Assumption 1" "Assumption 2"]
alias witness_obs_assumptions := Obs.assumptions
/-- The same cluster: eq. (15) identifies `E[Ȳ^k]`. -/
@[paper_witness "§5.2 Unbiasedness"]
alias witness_obs := Obs.identified
/-- Iid clusters of two sizes with a covariate-dependent propensity: Assumptions 1–2 hold. -/
@[paper_witness "§5.2 Asymptotics, known propensity"]
alias witness_superpop_assumptions := Asym.Super.assumptions
/-- The same clusters: an iid sequence with this law exists. -/
@[paper_witness "§5.2 Asymptotics, known propensity"]
alias witness_superpop_iid := Asym.Super.iid
/-- The same clusters: eq. (16) is consistent. -/
@[paper_witness "§5.2 Asymptotics, known propensity"]
alias witness_superpop_consistent := Asym.Super.consistent
/-- The same clusters: eq. (16) is asymptotically normal. -/
@[paper_witness "§5.2 Asymptotics, known propensity"]
alias witness_superpop_asymp_normal := Asym.Super.asymp_normal
/-- The same clusters: the limiting variance is positive. -/
@[paper_witness "§5.2 Asymptotics, known propensity"]
alias witness_superpop_var_pos := Asym.Super.var_pos
/-- Iid clusters with a covariate uniform on `[0, 1]`: an iid sequence with ignorability and a known
propensity at least `1/9`. -/
@[paper_witness "§5.2 Asymptotics, known propensity"]
alias witness_general_iid := GeneralSuper.Wit.iid
/-- The same clusters: eq. (16) is consistent. -/
@[paper_witness "§5.2 Asymptotics, known propensity"]
alias witness_general_consistent := GeneralSuper.Wit.consistent
/-- The same clusters: eq. (16) is asymptotically normal. -/
@[paper_witness "§5.2 Asymptotics, known propensity"]
alias witness_general_asymp_normal := GeneralSuper.Wit.asymp_normal
/-- The same clusters: the direct-effect estimator is asymptotically normal. -/
@[paper_witness "§5.2 Asymptotics, known propensity"]
alias witness_general_DE_asymp_normal := GeneralSuper.Wit.DE_asymp_normal
/-- Two fixed clusters of different sizes: a propensity floor `ρ > 0` exists. -/
@[paper_witness "§5.2 Asymptotics, known propensity"]
alias witness_design_prop_floor := Asym.Design.prop_floor
/-- The same clusters: `Var Ŷ > 0` and the Kolmogorov bound holds. -/
@[paper_witness "§5.2 Asymptotics, known propensity"]
alias witness_design_kolmogorov := Asym.Design.kolmogorov

/-! ### §5.2 (l. 321): estimated parametric propensity -/

/-- General: a linear functional of a smooth stacked Z-estimator is asymptotically linear, given
consistency of `θ̂` and a negligible residual. -/
@[paper_result "§5.2 Asymptotics, estimated propensity" (verdict := partialProof)
    (severity := remark) (scope := cited)]
alias sec_5_2_estimated_asymLinear := Estimated.component_asymLinear
/-- General: `√n(ℓ(θ̂) − ℓ(θ₀)) → N(0, E[ℓ(V⁻¹ψ)²])`, given consistency of `θ̂` and a negligible
residual. -/
@[paper_result "§5.2 Asymptotics, estimated propensity" (verdict := partialProof)
    (severity := remark) (scope := cited)]
alias sec_5_2_estimated_asymp_normal_general := Estimated.component_tendsto_normal
/-- General: the sandwich form `v M vᵀ`, `v = ℓ V⁻¹`, of the limiting variance. -/
@[paper_result "§5.2 Asymptotics, estimated propensity" (verdict := partialProof)
    (severity := remark) (scope := cited)]
alias sec_5_2_sandwich := Estimated.sandwich_variance
/-- General: `IF_τ = (g_{β₀} − τ₀) + Ḡ(IF_θ)` for a stacked score. -/
@[paper_result "§5.2 Asymptotics, estimated propensity" (verdict := partialProof)
    (severity := remark) (scope := cited)]
alias sec_5_2_estimated_influence := Estimated.component_influence
/-- Eq. (16) with an estimated saturated logistic propensity (covariate-dependent) is consistent in
probability for the super-population estimand. One plant per cluster, finitely many cluster
types. -/
@[paper_result "§5.2 Asymptotics, estimated propensity" (verdict := partialProof)
    (severity := remark) (scope := cited)]
alias sec_5_2_estimated_consistent := Estimated.Sat.sat_estimated_consistent
/-- Eq. (16) with an estimated saturated logistic propensity is `√K`-asymptotically normal. One
plant per cluster, finitely many cluster types. -/
@[paper_result "§5.2 Asymptotics, estimated propensity" (verdict := partialProof)
    (severity := remark) (scope := cited)]
alias sec_5_2_estimated_asymp_normal := Estimated.Sat.sat_estimated_asymp_normal
/-- The saturated model is correctly specified when every size class is possible and every cell has
both treatments possible. -/
@[paper_result "§5.2 Asymptotics, estimated propensity" (verdict := partialProof)
    (severity := remark) (scope := cited)]
alias sec_5_2_estimated_spec := Estimated.Sat.sat_spec
/-- The saturated sandwich variance in closed form: `Var g − ∑_c Ḡ_c²/(q_c p_c(1 − p_c))`. -/
@[paper_result "§5.2 Asymptotics, estimated propensity" (verdict := partialProof)
    (severity := remark) (scope := cited)]
alias sec_5_2_estimated_variance := Estimated.Sat.sat_variance_reduction
/-- Estimating the saturated propensity does not increase the asymptotic variance (one plant per
cluster, finitely many cluster types). -/
@[paper_result "§5.2 Asymptotics, estimated propensity" (verdict := partialProof)
    (severity := remark) (scope := cited)]
alias sec_5_2_estimated_variance_le := Estimated.Sat.sat_estimated_variance_le
/-- The saturated stacked score satisfies the smooth Z-estimator regularity. -/
@[paper_result "§5.2 Asymptotics, estimated propensity" (verdict := partialProof)
    (severity := remark) (scope := cited)]
alias sec_5_2_estimated_regularity := Estimated.Sat.regS
/-- Intercept-only model (constant propensity, one plant per cluster, finitely many cluster types):
consistency in probability. -/
@[paper_result "§5.2 Asymptotics, estimated propensity" (verdict := partialProof)
    (severity := remark) (scope := cited)]
alias sec_5_2_estimated_intercept_consistent := Estimated.estimated_consistent
/-- Intercept-only model (constant propensity, one plant per cluster, finitely many cluster types):
asymptotic normality. -/
@[paper_result "§5.2 Asymptotics, estimated propensity" (verdict := partialProof)
    (severity := remark) (scope := cited)]
alias sec_5_2_estimated_intercept_asymp_normal := Estimated.estimated_asymp_normal
/-- Intercept-only model: the sandwich variance `Var g − Ḡ²/(p̄(1 − p̄))`. -/
@[paper_result "§5.2 Asymptotics, estimated propensity" (verdict := partialProof)
    (severity := remark) (scope := cited)]
alias sec_5_2_estimated_intercept_variance := Estimated.logit_variance_reduction
/-- Intercept-only model: the regularity package. -/
@[paper_result "§5.2 Asymptotics, estimated propensity" (verdict := partialProof)
    (severity := remark) (scope := cited)]
alias sec_5_2_estimated_intercept_regularity := Estimated.reg
/-- Witness, covariate-dependent propensity: the saturated estimator's CLT applies. -/
@[paper_witness "§5.2 Asymptotics, estimated propensity"]
alias witness_estimated_asymp_normal := Estimated.SatWit.asymp_normal
/-- Witness, covariate-dependent propensity: consistency. -/
@[paper_witness "§5.2 Asymptotics, estimated propensity"]
alias witness_estimated_consistent := Estimated.SatWit.consistent
/-- Witness, constant propensity: the intercept-only CLT, with a strictly smaller variance. -/
@[paper_witness "§5.2 Asymptotics, estimated propensity"]
alias witness_estimated_intercept_asymp_normal := Estimated.Wit.asymp_normal
/-- Witness, constant propensity: estimating the propensity strictly reduces the variance. -/
@[paper_witness "§5.2 Asymptotics, estimated propensity"]
alias witness_estimated_strict_reduction := Estimated.Wit.var_lt

/-- §3.1's projections to one level and exposure mappings are prose and modelling choices. -/
paper_not_formalized "§3.1" (scope := definition)

/-- Empirical: §2 and §6's power-plant application. Two slips in arXiv v1. The text and Figure 4
read `IE(α₁, α₂)` as the mean at `α₂` minus the mean at `α₁`, the reverse of eq. (4), under which
"56.4 fewer" is `IE(0.1, 0.458) = 56.4`, not the plotted `−56.4`. The direct effect is called
significant for all `α ≥ 0.1`, but the plotted 95% band contains zero above about `α = 0.42`. -/
paper_not_formalized "§6 Data analysis" (severity := minor) (scope := noClaim)

end Paper
end ZP
end ExperimentLib
