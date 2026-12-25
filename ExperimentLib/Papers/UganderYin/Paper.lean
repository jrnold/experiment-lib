/-
Index of Ugander & Yin, "Randomized graph cluster randomization" (J. Causal Inference 11(1),
2023, arXiv:2009.02297v1), by the paper's numbering. Theorems 4.1–4.17 and 5.1 run through §§4–5,
Lemma 4.1 is in §4.1.4 and Appendix B has Lemmas B.1–B.7. Each result with Lean content has aliases
pointing to the Lean results that formalize it, in this directory or in `Core/Design/`. Where the
printed statement is wrong, the alias names the counterexample and the repair.
`docs/notes/ugander-yin-proof-check.md` gives the verdicts and the severities.

The design matters. The paper's complete randomization pairs clusters by size; Lemma B.6 and
Theorems 4.6–4.9 and 4.14–4.15 are false for it (the counterexamples are in
`UganderYinComplete.lean` and `UganderYinPairedParity.lean`). For plain complete randomization
(a uniformly random half of the clusters) Lemma B.6 is false too, but weaker far-pair bounds hold
and give Theorems 4.6–4.9 with an extra term (`UganderYinPlainComplete.lean`), which can be taken
of the paper's own order (`UganderYinPlainSharp.lean`). Aliases tagged with one of
those theorems cover the independent-randomization statement, the plain-complete repair, or the
counterexample.

Each alias carries a `paper_result` or `paper_witness` tag for the results index
(`lake exe results_index`, `docs/notes/results-index.md`).

Not formalized: Theorem 4.1 (parallel work and depth), Theorem 4.4 and Lemmas B.1–B.5
(NP-hardness), the §6 simulations, and the open cases listed below.
-/
module

public import ExperimentLib.Core.Design.MixtureDesign
public import ExperimentLib.Papers.UganderYin.UganderYin
public import ExperimentLib.Papers.UganderYin.UganderYinVariance
public import ExperimentLib.Papers.UganderYin.UganderYinThreeNet
public import ExperimentLib.Papers.UganderYin.UganderYinBias
public import ExperimentLib.Papers.UganderYin.UganderYinMixing
public import ExperimentLib.Papers.UganderYin.UganderYinComplete
public import ExperimentLib.Papers.UganderYin.UganderYinPairedParity
public import ExperimentLib.Papers.UganderYin.UganderYinPlainComplete
public import ExperimentLib.Papers.UganderYin.UganderYinPlainSharp
public import ExperimentLib.Papers.UganderYin.UganderYinBeta
public import ExperimentLib.Papers.UganderYin.UganderYinAsymptotic
public import ExperimentLib.Papers.UganderYin.UganderYinRing
public import ExperimentLib.Papers.UganderYin.Witness
public import ExperimentLib.Papers.UganderYin.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace UganderYin
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Randomized graph cluster randomization"
  authors := ["Johan Ugander", "Hao Yin"]
  arxiv := "2009.02297"
  arxivVersion := 1
  venue := some "Journal of Causal Inference 11(1) (2023)"
  doi := some "10.1515/jci-2022-0014"
  license := "arXiv-1.0"
  source := .latex
  review := .rederivation
  formalPapers := .ineligible
  linear := ["JRN-559"]
  note := "docs/notes/ugander-yin-proof-check.md"
  folders := ["ExperimentLib/Papers/UganderYin", "ExperimentLib/Core/Design"]


/-! ### §3: exposure probabilities and the RGCR estimator -/

/-- The exposure probability under a mixture design is the average of the conditional probabilities:
`P[Eᵢ] = E_c P[Eᵢ | c]`. -/
@[paper_result "Equation (3.1)" (verdict := asStated)]
alias eq_3_1_mix := expProb_mixDesign

/-- The joint exposure probability under a mixture design. -/
@[paper_result "Equation (3.1)" (verdict := asStated)]
alias eq_3_1_joint := jointProb_mixDesign

/-- The RGCR exposure probability. -/
@[paper_result "Equation (3.1)" (verdict := asStated)]
alias eq_3_1_rgcr := rgcr_expProb

/-- The RGCR joint exposure probability. -/
@[paper_result "Equation (3.1)" (verdict := asStated)]
alias eq_3_1_rgcr_joint := rgcr_jointProb

/-- The Horvitz–Thompson estimator is unbiased under RGCR. -/
@[paper_result "Equation (3.1)" (verdict := asStated)]
alias eq_3_1_unbiased := rgcr_unbiased

/-- Mixing lowers the `∑ᵢ 1/πᵢ` terms of the variance, by Jensen; the cross terms and the full
variance need not fall. -/
@[paper_result "Figure 1" (verdict := asStated) (severity := remark)]
alias fig_1_sum_inv := sum_div_expProb_mixDesign_le

/-- Jensen for the inverse of an expectation. -/
@[paper_result "Figure 1" (verdict := asStated) (severity := remark)]
alias fig_1_inv_E := inv_E_le_E_inv

/-- The law of total variance for a mixture design adds a between-clustering term. -/
@[paper_result "Figure 1" (verdict := asStated) (severity := remark)]
alias fig_1_var_mix := var_mixDesign

/-- The conditional mean of the estimator given the clustering. -/
@[paper_result "Figure 1" (verdict := asStated) (severity := remark)]
alias fig_1_cond_mean := E_hatY_mixDesign_cond

/-- Mixing two clusterings of `m` disjoint edges gives `Var Ŷ¹ ≥ 1/9` for every `m`. -/
@[paper_result "Figure 1" (verdict := asStated) (severity := remark)]
alias fig_1_mixing_counterexample := Mixing.mixing_counterexample

/-- The mixture variance exceeds the average of the two GCR variances for `m ≥ 19`. -/
@[paper_result "Figure 1" (verdict := asStated) (severity := remark)]
alias fig_1_mixing_worse_average := Mixing.mixing_worse_than_average

/-- The mixture variance exceeds both GCR variances for `m ≥ 28`. -/
@[paper_result "Figure 1" (verdict := asStated) (severity := remark)]
alias fig_1_mixing_worse_both := Mixing.mixing_worse_than_both


/-! ### §4: exposure probabilities and variance of 1-hop-max and the 3-net -/

/-- The 1-hop-max cluster of a unit near `i` depends only on the ranking of `B₂(i)`. -/
@[paper_result "Lemma 4.1" (verdict := asStated)]
alias lemma_4_1_hopMax := hopMax_local

/-- The cluster set `Sᵢ` is local in the ranking. -/
@[paper_result "Lemma 4.1" (verdict := asStated)]
alias lemma_4_1_clusSet := clusSet_local

/-- Functions of disjoint sets of the ranking are independent in the sense of expectations of
products. -/
@[paper_result "Lemma 4.1" (verdict := asStated)]
alias lemma_4_1_indep := E_mul_of_orderLocal

/-- `P[Eᵢ] ≥ q/|B₂(i)| ≥ q/((1 + d_max)κ)` for 1-hop-max (the proof conditions on `𝒢` where it means
the clustering distribution `𝒫`). -/
@[paper_result "Theorem 4.2" (verdict := asStated) (severity := nit)]
alias thm_4_2 := expProb_rgcr_unit_ge

/-- Theorem 4.2 for any design where each cluster gets each arm with probability at least `q`. -/
@[paper_result "Theorem 4.2" (verdict := asStated) (severity := nit)]
alias thm_4_2_marginal := expProb_rgcr_unit_ge_of_marginal

/-- Theorem 4.2 for the randomized 3-net. -/
@[paper_result "Theorem 4.2" (verdict := asStated) (severity := nit)]
alias thm_4_2_threeNet := expProb_rgcr3_unit_ge

/-- Treatment half of Theorem 4.3 under `|B₂(i)| − dᵢ ≥ 1/(1 − p)`. -/
@[paper_result "Theorem 4.3" (verdict := corrected) (severity := minor)]
alias thm_4_3_treat := expProb_rgcr_treat_ge

/-- Control half of Theorem 4.3, corrected: the condition must be `|B₂(i)| − dᵢ ≥ 1/p`. -/
@[paper_result "Theorem 4.3" (verdict := corrected) (severity := minor)]
alias thm_4_3_control := expProb_rgcr_control_ge

/-- The last display of the proof of Theorem 4.3, for any `q`. -/
@[paper_result "Theorem 4.3" (verdict := corrected) (severity := minor)]
alias thm_4_3_general := expProb_rgcr_unit_ge_geom

/-- The sum form of Theorem 4.3. -/
@[paper_result "Theorem 4.3" (verdict := corrected) (severity := minor)]
alias thm_4_3_sum := expProb_rgcr_unit_ge_sum

/-- The algebraic step: the bracket is at least `1/(1 − p)` when `m − d ≥ 1/(1 − p)`. -/
@[paper_result "Theorem 4.3" (verdict := corrected) (severity := minor)]
alias thm_4_3_step := div_le_geom_bound_of_le

/-- On the path `0 — 1 — 2` at `p = 1/10` the printed control bound is `3 > 1`. -/
@[paper_result "Theorem 4.3" (verdict := corrected) (severity := minor)]
alias thm_4_3_control_counterexample := rgcr_control_bound_counterexample

/-- The conditional variance of the Monte Carlo probability estimate. -/
@[paper_result "Theorem 4.5" (verdict := asStated) (severity := nit)]
alias thm_4_5_var_cond := var_condProb_le

/-- The Monte Carlo probability estimate is unbiased for any mixture. -/
@[paper_result "Theorem 4.5" (verdict := asStated) (severity := nit)]
alias thm_4_5_E := E_mcProb

/-- The variance of the Monte Carlo probability estimate. -/
@[paper_result "Theorem 4.5" (verdict := asStated) (severity := nit)]
alias thm_4_5_var := var_mcProb

/-- The relative MSE is at most `(1 − π)/(Kπ)`, tighter than printed. -/
@[paper_result "Theorem 4.5" (verdict := asStated) (severity := nit)]
alias thm_4_5_mse_rel := mse_rel_mcProb_le

/-- The Monte Carlo relative MSE is at most `|B₂(i)|/(Kp)` (the paper prints the square outside the
expectation). -/
@[paper_result "Theorem 4.5" (verdict := asStated) (severity := nit)]
alias thm_4_5 := E_mcProb_relErr_sq_le_unit


/-! ### Lemma B.6 and Theorems 4.6 to 4.9: variance -/

/-- Lemma B.6 for independent randomization: `P[Eᵢ ∩ Eⱼ] = P[Eᵢ]P[Eⱼ]` for `dist(i, j) > 4`. -/
@[paper_result "Lemma B.6" (verdict := corrected) (severity := major)]
alias lemma_B_6 := jointProb_rgcr_eq_mul_of_far

/-- False for the paper's complete randomization: a 22-unit graph with `π_ij/(πᵢπⱼ) = 11/6`, for
both arms and any tie-breaking rule. -/
@[paper_result "Lemma B.6" (verdict := corrected) (severity := major)]
alias lemma_B_6_complete_counterexample := jointProb_cr_far_counterexample

/-- Each cluster is treated with probability `1/2` under the paper's paired design. -/
@[paper_result "Lemma B.6" (verdict := corrected) (severity := major)]
alias lemma_B_6_paired_arm := Pr_pairedArm

/-- The two clusters of a pair get opposite arms. -/
@[paper_result "Lemma B.6" (verdict := corrected) (severity := major)]
alias lemma_B_6_pair_ne := pairedArm_pair_ne

/-- For plain complete randomization far pairs satisfy
`π_ij ≤ (n/(n − 4(d_max + 1)²))^{2(d_max + 1)} πᵢπⱼ`, a multiplicative repair. -/
@[paper_result "Lemma B.6" (verdict := corrected) (severity := major)]
alias lemma_B_6_pcr_far_pair := PlainCR.pcr_far_pair

/-- `Var Ŷ ≤ (Ȳ²/n²) ∑ᵢ |B₄(i)|/πᵢ` for independent randomization and any weights. -/
@[paper_result "Theorem 4.6" (verdict := corrected) (severity := major)]
alias thm_4_6 := var_hatY_rgcr_le

/-- Theorem 4.6 under plain complete randomization with an extra term `γȲ²`. -/
@[paper_result "Theorem 4.6" (verdict := corrected) (severity := major)]
alias thm_4_6_pcr := PlainCR.var_hatY_pcr_le

/-- Theorem 4.6 under plain complete randomization with the smaller extra term `((1 + u)² − 1)Ȳ²`,
`u = (1/n) ∑ᵢ δ/πᵢ`, `δ = 3(d_max + 1)/(4n)`, for every `n`. -/
@[paper_result "Theorem 4.6" (verdict := corrected) (severity := major)]
alias thm_4_6_pcr_sharp := PlainCR.var_hatY_pcr_le_sharp

/-- Theorem 4.6's argument for any design whose far pairs satisfy `π_ij ≤ (1 + γ)πᵢπⱼ`. -/
@[paper_result "Theorem 4.6" (verdict := corrected) (severity := major)]
alias thm_4_6_far := PlainCR.var_hatY_le_far

/-- For the paired design with index tie-breaking, `Var Ŷ ≥ (Cov(u_b, V)/π_b)²`, from one parity bit
shared by every component. -/
@[paper_result "Theorem 4.6" (verdict := corrected) (severity := major)]
alias thm_4_6_exact := PairedParity.var_hatY_ge_exact

/-- For the paired design with index tie-breaking Theorem 4.6's bound fails for `m ≥ 11201`. -/
@[paper_result "Theorem 4.6" (verdict := corrected) (severity := major)]
alias thm_4_6_fails := PairedParity.var_hatY_bound_counterexample

/-- The `O(1/n)` variance bound of Theorem 4.7, with the paper's constants, for independent
randomization. -/
@[paper_result "Theorem 4.7" (verdict := corrected) (severity := major)]
alias thm_4_7 := var_hatY_rgcr_le_growth

/-- Theorem 4.7 under plain complete randomization with an extra `γȲ²`. -/
@[paper_result "Theorem 4.7" (verdict := corrected) (severity := major)]
alias thm_4_7_pcr := PlainCR.var_hatY_pcr_le_growth

/-- Theorem 4.7 under plain complete randomization at the paper's rate: the extra term is
`((1 + u)² − 1)Ȳ²` with `u = 3κ(d_max + 1)²/(2n)`. -/
@[paper_result "Theorem 4.7" (verdict := corrected) (severity := major)]
alias thm_4_7_pcr_sharp := PlainCR.var_hatY_pcr_le_growth_sharp

/-- On the paired design with index tie-breaking `Var Ŷ ≥ 1/4000` for every `m`, which contradicts
an `O(1/n)` bound. -/
@[paper_result "Theorem 4.7" (verdict := corrected) (severity := major)]
alias thm_4_7_fails := PairedParity.var_hatY_ge

/-- The `O(1/n)` variance bound of the effect estimator, for independent randomization. -/
@[paper_result "Theorem 4.8" (verdict := corrected) (severity := major)]
alias thm_4_8 := var_htExp_rgcr_le

/-- Theorem 4.8 under plain complete randomization: `Var τ̂ ≤ 8Ȳ²(d_max + 1)²κ⁴/n + 4γȲ²`. -/
@[paper_result "Theorem 4.8" (verdict := corrected) (severity := major)]
alias thm_4_8_pcr := PlainCR.var_htExp_pcr_le

/-- Theorem 4.8 under plain complete randomization at the paper's rate: the extra term is
`4((1 + u)² − 1)Ȳ²` with `u = 3κ(d_max + 1)²/(2n)`. -/
@[paper_result "Theorem 4.8" (verdict := corrected) (severity := major)]
alias thm_4_8_pcr_sharp := PlainCR.var_htExp_pcr_le_sharp

/-- The variance of a difference is at most twice the sum of the variances. -/
@[paper_result "Theorem 4.8" (verdict := corrected) (severity := major)]
alias thm_4_8_sub := var_sub_le

/-- `Var τ̂ → 0` under independent randomization. -/
@[paper_result "Theorem 4.9" (verdict := corrected) (severity := major)]
alias thm_4_9_general := tendsto_var_htExp_rgcr

/-- Theorem 4.9, case (i): `κ` fixed, `d_max = o(n^{1/2})`, for independent randomization. -/
@[paper_result "Theorem 4.9" (verdict := corrected) (severity := major)]
alias thm_4_9_i := tendsto_var_htExp_rgcr_of_const_kappa

/-- Theorem 4.9, case (ii): `κ, d_max = o(n^{1/6})`, for independent randomization. -/
@[paper_result "Theorem 4.9" (verdict := corrected) (severity := major)]
alias thm_4_9_ii := tendsto_var_htExp_rgcr_of_small_kappa

/-- Theorem 4.9 under plain complete randomization, with the extra condition `(d_max + 1)³/n → 0`.
-/
@[paper_result "Theorem 4.9" (verdict := corrected) (severity := major)]
alias thm_4_9_pcr := PlainCR.tendsto_var_htExp_pcr

/-- Case (i) under plain complete randomization, proved for `d_max = o(n^{1/3})`. -/
@[paper_result "Theorem 4.9" (verdict := corrected) (severity := major)]
alias thm_4_9_pcr_i := PlainCR.tendsto_var_htExp_pcr_of_const_kappa

/-- Case (ii) under plain complete randomization at `p = 1/2`, with the printed rates. -/
@[paper_result "Theorem 4.9" (verdict := corrected) (severity := major)]
alias thm_4_9_pcr_ii := PlainCR.tendsto_var_htExp_pcr_of_small_kappa

/-- Theorem 4.9 under plain complete randomization at `p = 1/2`, with only the condition
`(d_max + 1)²κ⁴/n → 0`. -/
@[paper_result "Theorem 4.9" (verdict := corrected) (severity := major)]
alias thm_4_9_pcr_sharp := PlainCR.tendsto_var_htExp_pcr_sharp

/-- Case (i) under plain complete randomization at `p = 1/2`, with the printed
`d_max = o(n^{1/2})`. -/
@[paper_result "Theorem 4.9" (verdict := corrected) (severity := major)]
alias thm_4_9_pcr_i_sharp := PlainCR.tendsto_var_htExp_pcr_of_const_kappa_sharp

/-- For the paired design with index tie-breaking, `Var τ̂ ≥ 1/4000` under Theorem 4.9's hypotheses.
-/
@[paper_result "Theorem 4.9" (verdict := corrected) (severity := major)]
alias thm_4_9_fails := PairedParity.var_htExp_consistency_counterexample


/-! ### Theorems 4.10 to 4.17: weights, spectral weights and the Hájek estimator -/

/-- Beta facts, part (a), for real weights `w > 0`. -/
@[paper_result "Theorem 4.10" (verdict := asStated)]
alias thm_4_10_a := UYBeta.prod_betaMeasure_snd_lt_fst

/-- Beta facts, the inequality in part (a). -/
@[paper_result "Theorem 4.10" (verdict := asStated)]
alias thm_4_10_a_le := UYBeta.prod_betaMeasure_snd_le_fst

/-- Beta facts, part (b). -/
@[paper_result "Theorem 4.10" (verdict := asStated)]
alias thm_4_10_b := UYBeta.map_max_prod_betaMeasure

/-- Lemma B.7 for real weights. -/
@[paper_result "Lemma B.7" (verdict := asStated)]
alias lemma_B_7 := UYBeta.pi_betaMeasure_argmax_eq

/-- The product form of Lemma B.7. -/
@[paper_result "Lemma B.7" (verdict := asStated)]
alias lemma_B_7_prod := UYBeta.prod_pi_betaMeasure_lt_eq

/-- The probability that a unit holds the top token of its ball. -/
@[paper_result "Lemma B.7" (verdict := asStated)]
alias lemma_B_7_owner := Pr_top_owner

/-- Weighted lower bound on the exposure probability for 1-hop-max, for integer (equivalently
rational) weights `w : U → ℕ`; real weights are not covered. -/
@[paper_result "Theorem 4.11" (verdict := conditional)]
alias thm_4_11 := expProb_rgcr_ge

/-- Theorem 4.11 from the marginal arm probabilities (integer weights). -/
@[paper_result "Theorem 4.11" (verdict := conditional)]
alias thm_4_11_marginal := expProb_rgcr_ge_of_marginal

/-- Theorem 4.11 for the randomized 3-net (integer weights). -/
@[paper_result "Theorem 4.11" (verdict := conditional)]
alias thm_4_11_threeNet := expProb_rgcr3_ge_of_marginal

/-- The weighted Monte Carlo relative MSE (integer weights). -/
@[paper_result "Theorem 4.12" (verdict := conditional)]
alias thm_4_12 := E_mcProb_relErr_sq_le

/-- Spectral weights give the stated exposure lower bound, for any integer weights with
`∑_{j∈B₂(i)} wⱼ ≤ λwᵢ`. The spectral weights `w*` are irrational in general, so the printed case
is not covered. -/
@[paper_result "Theorem 4.13" (verdict := conditional)]
alias thm_4_13 := expProb_rgcr_ge_of_ball_sum_le

/-- The weighted variance bound for independent randomization, for any weights with
`∑_{j∈B₂(i)} wⱼ ≤ λwᵢ`. -/
@[paper_result "Theorem 4.14" (verdict := partialProof) (severity := moderate)]
alias thm_4_14 := var_hatY_rgcr_le_of_ball_sum_le

/-- For the paired design with index tie-breaking, the library's form of Theorem 4.14 (any weights
with `∑_{j∈B₂(i)} wⱼ ≤ λwᵢ`) fails for `m ≥ 716801` on the parity family. That graph is
disconnected, which the paper's Perron weights exclude, so this does not refute the printed
theorem. -/
@[paper_result "Theorem 4.14" (verdict := partialProof) (severity := moderate)]
alias thm_4_14_fails := PairedParity.var_hatY_spectral_counterexample

/-- The weighted `O(1/n)` variance bound of the effect estimator for independent randomization. -/
@[paper_result "Theorem 4.15" (verdict := partialProof) (severity := moderate)]
alias thm_4_15 := var_htExp_rgcr_le_of_ball_sum_le

/-- For the paired design with index tie-breaking, the library's form of Theorem 4.15 fails for
`m ≥ 2867201` on the disconnected parity family; not a refutation of the printed theorem. -/
@[paper_result "Theorem 4.15" (verdict := partialProof) (severity := moderate)]
alias thm_4_15_fails := PairedParity.var_htExp_spectral_counterexample

/-- For plain complete randomization (not the paper's design): Theorem 4.14 with the extra term
`γȲ²` of Theorem 4.6's plain-complete version. -/
@[paper_result "Theorem 4.14" (verdict := partialProof) (severity := moderate)]
alias thm_4_14_pcr := PlainCR.var_hatY_pcr_le_of_ball_sum_le

/-- For plain complete randomization (not the paper's design): Theorem 4.14 with the extra term
`((1 + u)² − 1)Ȳ²`, `u = 3λ(d_max + 1)/(2n)`. -/
@[paper_result "Theorem 4.14" (verdict := partialProof) (severity := moderate)]
alias thm_4_14_pcr_sharp := PlainCR.var_hatY_pcr_le_of_ball_sum_le_sharp

/-- For plain complete randomization (not the paper's design):
`Var τ̂ ≤ 8Ȳ²λ(d_max + 1)κ³/n + 4γȲ²`. -/
@[paper_result "Theorem 4.15" (verdict := partialProof) (severity := moderate)]
alias thm_4_15_pcr := PlainCR.var_htExp_pcr_le_of_ball_sum_le

/-- For plain complete randomization (not the paper's design): Theorem 4.15 with the extra term
`4((1 + u)² − 1)Ȳ²`, `u = 3λ(d_max + 1)/(2n)`. -/
@[paper_result "Theorem 4.15" (verdict := partialProof) (severity := moderate)]
alias thm_4_15_pcr_sharp := PlainCR.var_htExp_pcr_le_of_ball_sum_le_sharp

/-- Uniform weights minimize `H̄`. The printed proof is off by a factor of 2 in one line. -/
@[paper_result "Theorem 4.16" (verdict := asStated) (severity := nit)]
alias thm_4_16 := sum_card_ball_le_sum_weight_ratio

/-- Conditionally on both arms having an exposed unit, the Hájek estimator is unbiased for a
constant effect. -/
@[paper_result "Theorem 4.17" (verdict := corrected) (severity := minor)]
alias thm_4_17_cond := hajek_constant_effect_cond

/-- Unconditionally `E[τ̃] = τ Pr(Ŵ¹ ≠ 0)`, a bias of `−τ Pr(Ŵ¹ = 0)`. -/
@[paper_result "Theorem 4.17" (verdict := corrected) (severity := minor)]
alias thm_4_17 := hajek_constant_effect

/-- Under RGCR at `p = 1/2` the Hájek estimator is biased for every `τ ≠ 0`. -/
@[paper_result "Theorem 4.17" (verdict := corrected) (severity := minor)]
alias thm_4_17_bias := rgcr_hajek_bias

/-- The probability that no unit is exposed to treatment is at least `2⁻ⁿ`. -/
@[paper_result "Theorem 4.17" (verdict := corrected) (severity := minor)]
alias thm_4_17_no_exposure := rgcr_Pr_noExposure_pos

/-- Flipping every cluster's arm swaps the two exposure conditions under RGCR at `p = 1/2`. -/
@[paper_result "Theorem 4.17" (verdict := corrected) (severity := minor)]
alias thm_4_17_swaps := rgcr_swapsConditions

/-- The Hájek estimator of the paper is the Hájek mean of the exposure mapping. -/
@[paper_result "Theorem 4.17" (verdict := corrected) (severity := minor)]
alias thm_4_17_hajek_eq := hajekY_eq_hajekMean


/-! ### Theorem 5.1: the curse of large clusters -/

/-- The exact finite-`n` variance on the cycle. -/
@[paper_result "Theorem 5.1" (verdict := partialProof) (severity := moderate)]
alias thm_5_1_exact := UYCycle.var_htExp_oDesign_eq

/-- The limit of `n Var` under independent randomization, for fixed `k ≥ 3`. -/
@[paper_result "Theorem 5.1" (verdict := partialProof) (severity := moderate)]
alias thm_5_1_indep := UYCycle.tendsto_var_htExp_oDesign

/-- A finite-`n` bound for complete randomization, with exactly `k/2` treated arcs. -/
@[paper_result "Theorem 5.1" (verdict := partialProof) (severity := moderate)]
alias thm_5_1_complete_bound := UYCycle.abs_var_htExp_ocDesign_sub_le

/-- The limit under complete randomization, for even `k ≥ 4`. -/
@[paper_result "Theorem 5.1" (verdict := partialProof) (severity := moderate)]
alias thm_5_1_complete := UYCycle.tendsto_var_htExp_ocDesign

/-- Every unit's exposure probability under complete randomization is `1/2 − k/(2(k − 1)m)`. -/
@[paper_result "Theorem 5.1" (verdict := partialProof) (severity := moderate)]
alias thm_5_1_complete_expProb := UYCycle.ocDesign_expProb

/-- Theorem 5.1 under independent randomization applies with `k = 3` and `a = b = τ = 1`. -/
@[paper_witness "Theorem 5.1"]
alias witness_thm_5_1_indep := WitnessApplied.tendsto_indep_model

/-- Theorem 5.1 under complete randomization applies with `k = 4` and `a = b = τ = 1`. -/
@[paper_witness "Theorem 5.1"]
alias witness_thm_5_1_complete := WitnessApplied.tendsto_complete_model


/-! ### Witnesses -/

/-- The side condition of the treatment half has a model (the path `0 — 1 — 2`). -/
@[paper_witness "Theorem 4.3"]
alias wit_thm_4_3_treat := _root_.ExperimentLib.Witness.UganderYin.expProb_rgcr_treat_ge_path3

/-- The side condition of the corrected control half has a model. -/
@[paper_witness "Theorem 4.3"]
alias wit_thm_4_3_control := _root_.ExperimentLib.Witness.UganderYin.expProb_rgcr_control_ge_path3

/-- The graph hypotheses of Theorem 4.7 have a model (single edge, `d_max = 1`, `κ = 1`). -/
@[paper_witness "Theorem 4.7"]
alias wit_thm_4_7 := _root_.ExperimentLib.Witness.UganderYin.var_hatY_rgcr_le_growth_pair

/-- The graph hypotheses of Theorem 4.8 have a model. -/
@[paper_witness "Theorem 4.8"]
alias wit_thm_4_8 := _root_.ExperimentLib.Witness.UganderYin.var_htExp_rgcr_le_pair

/-- Theorem 4.9 case (i) has a model (disjoint cliques). -/
@[paper_witness "Theorem 4.9"]
alias wit_thm_4_9_i := tendsto_var_htExp_rgcr_cliques_pow4

/-- Theorem 4.9 case (ii) has a model (disjoint cliques with growing degree). -/
@[paper_witness "Theorem 4.9"]
alias wit_thm_4_9_ii := tendsto_var_htExp_rgcr_cliques_pow12

/-- The plain-complete far-pair bound has a model (nine disjoint edges). -/
@[paper_witness "Lemma B.6"]
alias wit_lemma_B_6_pcr := PlainCR.pcr_far_pair_witness

/-- The plain-complete Theorem 4.8 has a model (nine disjoint edges, `n = 18 > 16`). -/
@[paper_witness "Theorem 4.8"]
alias wit_thm_4_8_pcr := PlainCR.var_htExp_pcr_cliques_le

/-- The plain-complete Theorem 4.15 has a model (nine disjoint edges, unit weights, `λ = 2`). -/
@[paper_witness "Theorem 4.15"]
alias wit_thm_4_15_pcr := PlainCR.var_htExp_pcr_le_of_ball_sum_le_cliques

/-- The plain-complete Theorem 4.9, case (i), has a model. -/
@[paper_witness "Theorem 4.9"]
alias wit_thm_4_9_pcr_i := PlainCR.tendsto_var_htExp_pcr_cliques_pow6

/-- The plain-complete Theorem 4.9, case (i) with `d_max = o(n^{1/2})`, has a model (`(t + 1)²`
disjoint cliques of `t + 1` units). -/
@[paper_witness "Theorem 4.9"]
alias wit_thm_4_9_pcr_i_sharp := PlainCR.tendsto_var_htExp_pcr_cliques_pow3

/-- The plain-complete Theorem 4.9, case (ii), has a model. -/
@[paper_witness "Theorem 4.9"]
alias wit_thm_4_9_pcr_ii := PlainCR.tendsto_var_htExp_pcr_cliques_pow12

/-- Theorem 4.10(a) has a model. -/
@[paper_witness "Theorem 4.10"]
alias wit_thm_4_10_a := UYBeta.prod_betaMeasure_snd_lt_fst_two_three

/-- Theorem 4.10(b) has a model. -/
@[paper_witness "Theorem 4.10"]
alias wit_thm_4_10_b := UYBeta.map_max_prod_betaMeasure_two_three

/-- Lemma B.7 has a model. -/
@[paper_witness "Lemma B.7"]
alias wit_lemma_B_7 := UYBeta.pi_betaMeasure_argmax_one_two_three

/-- Theorem 4.1 (parallel work and depth of the clustering algorithms): a complexity result. -/
paper_not_formalized "Theorem 4.1"

/-- Theorem 4.4 (NP-hardness of the 3-net objective) and Lemmas B.1–B.5, its proof: complexity
results, out of scope. -/
paper_not_formalized "Theorem 4.4"

/-- Lemma B.6 for plain complete randomization (`π_ij ≤ πᵢπⱼ`) is false: a 561-unit graph with
integer weights has `π_ij > 1.05 πᵢπⱼ` for units in different components (exact arithmetic in the
Python mirror, not in Lean). Repairs are proved: the multiplicative `(1 + γ)` version and, in
`UganderYinPlainSharp.lean`, `π_ij ≤ (πᵢ + δ)(πⱼ + δ)` with `δ = 3(d_max + 1)/(4n)`, which gives
Theorems 4.6–4.8 at the paper's rate and Theorem 4.9 case (i) at `d_max = o(n^{1/2})`, all at
`p = 1/2` (`thm_4_9_pcr_i_sharp`). Whether
Theorems 4.6–4.8 hold with the printed constants for this design is open. -/
paper_not_formalized "Lemma B.6 for plain complete randomization"

/-- Theorems 4.6–4.9 for the paper's paired design with random tie-breaking. Theorem 4.6 fails for
every tie rule on a family with no ties in size (two cliques sharing a vertex, of distinct sizes;
`d_max = Θ(n^{1/2})`, `κ = 2`): `Var Ŷ ≥ D²/4 → 1/25` while the bound is `O(n^{-1/2})`, first
exceeded at `m = 91` (proof in the note, finding 3d, exact checks in Python; not in Lean).
Theorems 4.7–4.9 are unsettled: their bounds are of order one on that family, and on
bounded-degree families random ties give `n Var Ŷ ≈ 0.44` against a bound of `10.4/n`
(simulation). The paper does not specify a tie rule. -/
paper_not_formalized "Theorems 4.6–4.9 with random tie-breaking"

/-- Theorems 4.14–4.15 as printed under plain complete randomization (proved only with an extra
term: `γȲ²` in `thm_4_14_pcr` and `thm_4_15_pcr`, or one of the paper's order in
`UganderYinPlainSharp.lean`) and under the paired design with random tie-breaking:
their proofs use Lemma B.6. With index tie-breaking they fail
(`PairedParity.var_hatY_spectral_counterexample`, `var_htExp_spectral_counterexample`). -/
paper_not_formalized "Theorems 4.14–4.15 under complete randomization"

/-- The §6 simulations. -/
paper_not_formalized "§6" (scope := noClaim)

/-- Theorem 5.1 with `k` growing (the paper writes `k = o(n)`, but its limits depend on `k`, so
the formalized reading is `k` fixed), and complete randomization with odd `k`, which the paper does
not define. -/
paper_not_formalized "Theorem 5.1 with growing k"

/-- The corrected appendix covariances of Theorem 5.1: the printed `Cov(μ̂(1), μ̂(0))` limits have
the wrong sign, and the values consistent with the printed variances and the correct limits are
their negatives. Stated in the note, not formalized (the Lean proofs bypass the covariance split).
-/
paper_not_formalized "Theorem 5.1 appendix covariances"

end Paper
end UganderYin
end ExperimentLib
