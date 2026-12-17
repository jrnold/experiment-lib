/-
Index of Hu & Wager, "Switchback Experiments under Geometric Mixing" (arXiv:2209.00197v5): the
paper's results, by its numbering (theorems, corollaries and lemmas share one counter). Each alias
points to a Lean result in this directory and carries a `paper_result` tag (label, verdict,
severity of the finding) for the results index (`lake exe results_index`,
`docs/notes/results-index.md`). `docs/notes/hu-wager-proof-check.md` gives the verdicts and
findings in prose.
-/
module

public import ExperimentLib.Papers.HuWager.Sharpness
public import ExperimentLib.Papers.HuWager.Rates
public import ExperimentLib.Papers.HuWager.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace HuWager
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Switchback Experiments under Geometric Mixing"
  authors := ["Yuchen Hu", "Stefan Wager"]
  arxiv := "2209.00197"
  arxivVersion := 5
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := ["JRN-644"]
  note := "docs/notes/hu-wager-proof-check.md"
  folders := ["ExperimentLib/Papers/HuWager"]

/-! ### §2: setting -/

/-- Definition 1, the stable effect `τ_t = μ_t^{(1)} − μ_t^{(0)}` under always-treat and
always-control histories. -/
@[paper_result "Definition 1" (verdict := asStated)]
alias definition1 := HuWager.Chain.tau

/-- Definition 2, the regular switchback design `W_t = Z_{⌊t/l⌋}`. -/
@[paper_result "Definition 2" (verdict := asStated)]
alias definition2 := HuWager.path

/-- Assumption 2, geometric mixing: every kernel contracts total variation by
`ρ = e^{−1/t_mix}`. -/
@[paper_result "Assumption 2" (verdict := asStated)]
alias assumption2 := HuWager.Chain.Contraction

/-- The estimand `τ_FATE` (eq. lbfate). -/
@[paper_result "§2 estimands" (verdict := asStated)]
alias fateEstimand := HuWager.fate
/-- The estimand `τ_GATE` (eq. estimand_gape). -/
@[paper_result "§2 estimands" (verdict := asStated)]
alias gateEstimand := HuWager.gate

/-! ### Mixing steps in the proofs of Lemmas 11 and 16 -/

/-- Under Assumption 2, the state laws of two paths that use the same kernels in the last `m`
periods are within `ρ^m` in total variation, for any initial laws. -/
@[paper_result "Proofs of Lemmas 11 and 16, mixing step" (verdict := asStated)]
alias mixing_tv := HuWager.Chain.tv_law_le
/-- Paths agreeing on `t − m, …, t` give means within `2Λρ^m`. -/
@[paper_result "Proofs of Lemmas 11 and 16, mixing step" (verdict := asStated)]
alias mixing_mean := HuWager.Chain.abs_mean_sub_le

/-- The per-period step in the proof of Lemma 11: at 1-indexed position `t` of a block the
carryover gap is at most `2Λ e^{−(t−1)/t_mix}`. -/
@[paper_result "Proof of Lemma 11, per-period step" (verdict := asStated)]
alias lemma_11_per_period := HuWager.abs_mAct_sub_mPure_block
/-- The per-period bound is attained with equality at every position of a block by a copy
chain. -/
@[paper_result "Proof of Lemma 11, per-period step" (verdict := asStated)]
alias lemma_11_per_period_attained := HuWager.per_period_bound_attained
/-- The copy chain satisfies Assumption 2 with rate `ρ`. -/
@[paper_result "Proof of Lemma 11, per-period step" (verdict := asStated)]
alias lemma_11_copy_chain_contraction := HuWager.copyChain_contraction

/-- The burn-in step in the proof of Lemma 16: with no switch, the gap at burn-in position `t` is
at most `2Λ e^{−(l+t−1)/t_mix}`. -/
@[paper_result "Proof of Lemma 16, burn-in step" (verdict := asStated)]
alias lemma_16_burnin := HuWager.abs_mAct_sub_mPure_burnin

/-- The Hájek weights: `E[Z_i k/k_1; k_1 ≥ 1] = 1 − 2^{−k}`. -/
@[paper_result "Proof of Lemma 11, Hájek weights" (verdict := asStated)]
alias lemma_11_hajek_treated := HuWager.sum_ind_div_k1
/-- The control-arm Hájek weights: `E[(1 − Z_i) k/k_0; k_0 ≥ 1] = 1 − 2^{−k}`. -/
@[paper_result "Proof of Lemma 11, Hájek weights" (verdict := asStated)]
alias lemma_11_hajek_control := HuWager.sum_ind_div_k0

/-! ### Theorem 1 and Lemma 11: bias of the switchback estimator -/

/-- With no carryover, `E[τ̂_DM] = (1 − 2^{−k}) τ_FATE` exactly. -/
@[paper_result "Theorem 1, mixing bias" (verdict := asStated) (severity := remark)]
alias thm_1_no_carryover := HuWager.Ez_dm_pure
/-- The carryover part of the bias is at most `(1 − 2^{−k}) 4Λ Σ_{s=b}^{l−1} ρ^s/(l − b)`. -/
@[paper_result "Theorem 1, mixing bias" (verdict := asStated) (severity := remark)]
alias thm_1_carry := HuWager.dm_carry_le
/-- Theorem 1's mixing bias, sharper than printed:
`(1 − 2^{−k}) 4Λρ^b(1 − ρ^{l−b})/((1 − ρ)(l − b)) + 2^{−k}|τ_FATE|`. -/
@[paper_result "Theorem 1, mixing bias" (verdict := asStated) (severity := remark)]
alias thm_1_bias := HuWager.dm_bias_le
/-- Theorem 1's mixing bias in the paper's form, `4Λρ^b/((1 − ρ)(l − b)) + 2Λ 2^{−k}`: the
`O(2^{−k})` term is at most `2Λ 2^{−k}`. -/
@[paper_result "Theorem 1, mixing bias" (verdict := asStated) (severity := remark)]
alias thm_1_bias_paper := HuWager.dm_bias_le_paper

/-- The exact double-sum form of `τ_GATE`. -/
@[paper_result "Theorem 1, burn-in bias" (verdict := asStated)]
alias thm_1_gate_eq := HuWager.gate_eq
/-- The exact identity for `τ_FATE − τ_GATE`. -/
@[paper_result "Theorem 1, burn-in bias" (verdict := asStated)]
alias thm_1_fate_sub_gate := HuWager.fate_sub_gate
/-- Theorem 1's burn-in bias: `|τ_FATE − τ_GATE| ≤ Ψ b/l`. -/
@[paper_result "Theorem 1, burn-in bias" (verdict := asStated)]
alias thm_1_burnin := HuWager.abs_fate_sub_gate_le

/-! ### Corollaries 2, 3, 7 and 8: rates -/

/-- Corollary 2's rate: with `b = 0` and `c² l³ = 2T` (so `l ≍ T^{1/3}`), Theorem 1's leading
terms equal `24Λ² l/T`, of order `T^{−2/3}`. Only the leading terms are formalized; Theorem 1's
variance bound is not. -/
@[paper_result "Corollary 2" (verdict := partialProof)]
alias cor_2_rate := HuWager.lead_cube_eq_of_opt

/-- At Corollary 7's `l = (4/3)^{1/3} c^{−2/3} T^{1/3}`, Theorem 1's leading terms sum to
`28Λ² l/T`. -/
@[paper_result "Corollary 7" (verdict := partialProof) (severity := moderate)]
alias cor_7_at_paper_l := HuWager.bias_lead_eq_of_four_thirds
/-- At Corollary 7's `l`, Theorem 1's leading terms are about `30.82 Λ² c^{−2/3} T^{−2/3}`. -/
@[paper_result "Corollary 7" (verdict := partialProof) (severity := moderate)]
alias cor_7_at_paper_l_cube := HuWager.lead_cube_eq_of_four_thirds
/-- Corollary 7's `48^{2/3}` is the squared-bias term alone at the stated `l`: the variance term
appears to have been dropped. -/
@[paper_result "Corollary 7" (verdict := partialProof) (severity := moderate)]
alias cor_7_bias_only := HuWager.bias_cube_eq_of_four_thirds
/-- For every block length, Theorem 1's leading terms are at least
`24 · 2^{1/3} Λ² c^{−2/3} T^{−2/3} ≈ 30.24`. -/
@[paper_result "Corollary 7" (verdict := partialProof) (severity := moderate)]
alias cor_7_lead_ge := HuWager.lead_cube_ge
/-- The minimum `24 · 2^{1/3}` is attained at `c² l³ = 2T`, where the leading terms are
`24Λ² l/T`. -/
@[paper_result "Corollary 7" (verdict := partialProof) (severity := moderate)]
alias cor_7_lead_opt := HuWager.lead_cube_eq_of_opt
/-- Theorem 1 gives Corollary 7's constant `48^{2/3}` at no block length. -/
@[paper_result "Corollary 7" (verdict := partialProof) (severity := moderate)]
alias cor_7_constant_below := HuWager.mse_constant_lt_lead

/-- Corollary 3's rate: with `l = b + C` and `ρ^{2b} T ≤ 1`, Theorem 1's leading terms are
`O(l/T)`. The passage to `t_mix log T/T` and the `o(·)` remainders are informal. -/
@[paper_result "Corollary 3" (verdict := partialProof)]
alias cor_3_bound := HuWager.leadTerms_le_of_mixing

/-- Corollary 8 from Theorem 1: with `l = b + C` and `ρ^{2b} T ≤ 1`, the leading terms are at most
`(16Λ² + 4σ²/C) l/T` plus `O(1/T)` terms, which gives `8Λ²`, not the printed `6Λ²`. -/
@[paper_result "Corollary 8" (verdict := partialProof) (severity := moderate)]
alias cor_8_bound := HuWager.leadTerms_le_of_mixing
/-- A variance term `aΛ² l/T` at `l = (t_mix/2) log T + C` has coefficient `a/2` on
`Λ² t_mix log T/T`: `16 → 8` for Corollary 8 (a ring identity). -/
@[paper_result "Corollary 8" (verdict := partialProof) (severity := moderate)]
alias cor_8_coefficient := HuWager.leading_at_log_block

/-! ### Theorem 5 and Lemma 16: bias of the bias-corrected estimator -/

/-- The carryover part of the bias-corrected estimator's bias is at most
`4Λρ^b(1 − ρ^l)/((1 − ρ) l)`. -/
@[paper_result "Theorem 5, mixing bias" (verdict := asStated)]
alias thm_5_carry := HuWager.bc_carry_le
/-- Theorem 5's mixing part, relative to the no-carryover bias. -/
@[paper_result "Theorem 5, mixing bias" (verdict := asStated)]
alias thm_5_bias := HuWager.bc_bias_le
/-- `|(E τ̂_BC − τ_GATE) − design| ≤ 4Λρ^b(1 − ρ^l)/((1 − ρ) l)`. -/
@[paper_result "Theorem 5, mixing bias" (verdict := asStated)]
alias thm_5_bias_design := HuWager.bc_bias_le_design

/-- The bias-corrected estimator's expectation with no carryover. -/
@[paper_result "Theorem 5, O(1/k) bias" (verdict := partialProof)]
alias thm_5_no_carryover := HuWager.Ez_bc_pure
/-- The exact no-carryover bias of the bias-corrected estimator,
`−((l − b)/l) 2^{−k} τ_FATE + (1/l) Σ_i (A_i − 1/k) Σ_{s<b} τ_{il+s}`. Its `O(1/k)` rate is
checked numerically for `k ≤ 12` only. -/
@[paper_result "Theorem 5, O(1/k) bias" (verdict := partialProof)]
alias thm_5_design_eq := HuWager.bc_design_eq
/-- The burn-in weights `A_i` sum to at most one. -/
@[paper_result "Theorem 5, O(1/k) bias" (verdict := partialProof)]
alias thm_5_weights_le := HuWager.sum_wb_le
/-- Treated and control burn-in weights have the same design average (label symmetry). -/
@[paper_result "Theorem 5, O(1/k) bias" (verdict := partialProof)]
alias thm_5_weights_flip := HuWager.sum_wb_flip
/-- The first block has no predecessor, so its burn-in weight is zero. -/
@[paper_result "Theorem 5, O(1/k) bias" (verdict := partialProof)]
alias thm_5_weight_zero := HuWager.wb_zero

/-! ### Witnesses -/

/-- The copy chain satisfies Assumption 2 and `|μ| ≤ 1`, and attains the per-period bound: the
hypotheses of Theorem 1's mixing bias and of the per-period step are satisfiable. -/
@[paper_witness "Theorem 1, mixing bias" "Proof of Lemma 11, per-period step"]
alias witness_copy_chain := HuWager.per_period_bound_attained
/-- `τ_FATE = τ_GATE = 1` for the constant effect `τ ≡ 1` on one block of length 2 with
burn-in 1. -/
@[paper_witness "§2 estimands"]
alias witness_fate_applied := HuWager.WitnessApplied.fate_const
/-- The hypotheses of `Chain.tv_law_le` are satisfiable. -/
@[paper_witness "Proofs of Lemmas 11 and 16, mixing step"]
alias witness_tv_law_le_applied := HuWager.WitnessApplied.tv_law_le_model
/-- The hypotheses of `abs_fate_sub_gate_le` are satisfiable. -/
@[paper_witness "Theorem 1, burn-in bias"]
alias witness_abs_fate_sub_gate_le_applied := HuWager.WitnessApplied.abs_fate_sub_gate_le_model
/-- The hypotheses of `dm_bias_le` are satisfiable. -/
@[paper_witness "Theorem 1, mixing bias"]
alias witness_dm_bias_le_applied := HuWager.WitnessApplied.dm_bias_le_model

/-! ### Not formalized -/

/-- Theorem 1's variance bound (Lemma 12) needs the joint law of states, the noise and second
moments of the self-normalized weights. The proof was read and its design-only inputs checked
exactly in Python; no gap was found. -/
paper_not_formalized "Theorem 1, variance (Lemma 12)"

/-- Theorem 5's variance bound (Lemma 17) and the resulting `44Λ² t_mix log T/T`. The proof was
read and its design-only inputs checked exactly in Python; no gap was found. -/
paper_not_formalized "Theorem 5, variance (Lemma 17)"

/-- The lower bound of Corollaries 2 and 7 (no regular switchback beats `T^{−2/3}`) is unproved in
the paper: the "A Lower Bound" appendix comes after `\end{document}` and is an unfinished Le Cam
sketch. -/
paper_not_formalized "Corollaries 2 and 7, lower bound" (severity := moderate)

/-- The CLTs (Theorems 4 and 6) and their lemmas (13 to 15, 18 to 20) are asymptotic. The
design-only input of Lemma 19, `Var Σ Z_i Z_{i−1} = (5k − 2)/16`, is checked in Python. -/
paper_not_formalized "Theorems 4 and 6 (CLTs)"

/-- Jackknife variance estimation (Lemma 9, Theorem 10). -/
paper_not_formalized "Lemma 9 and Theorem 10 (jackknife)"

/-- Section 5's numerical experiments. -/
paper_not_formalized "§5 numerical experiments"

end Paper
end HuWager
