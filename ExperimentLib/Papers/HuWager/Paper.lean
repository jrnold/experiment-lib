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
public import ExperimentLib.Papers.HuWager.Weights
public import ExperimentLib.Papers.HuWager.Corollaries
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
  source := .latex
  review := .rederivation
  note := "docs/notes/hu-wager-proof-check.md"
  folders := ["ExperimentLib/Papers/HuWager"]

/-! ### §2: setting -/

/-- Definition 1, the stable effect `τ_t = μ_t^{(1)} − μ_t^{(0)}` for Markov kernels on any
measurable state space. The always-treat and always-control pasts enter through arbitrary laws
`D1`, `D0` of the state at the first period. -/
@[paper_result "Definition 1" (verdict := asStated) (scope := definition)]
alias definition1 := HuWager.Chain.tau

/-- Definition 2, the treatment path of the regular switchback design, `W_t = Z_{⌊t/l⌋}`. -/
@[paper_result "Definition 2" (verdict := asStated) (scope := definition)]
alias definition2 := HuWager.path
/-- Definition 2, the randomization: the expectation over i.i.d. Bernoulli(1/2) block
assignments. -/
@[paper_result "Definition 2" (verdict := asStated) (scope := definition)]
alias definition2_design := HuWager.Ez
/-- Definition 2, the regular switchback estimator (eq. DM) as a function of the outcomes, with
`0/0 = 0`. -/
@[paper_result "Definition 2" (verdict := asStated) (scope := definition)]
alias definition2_estimator := HuWager.dmGiven

/-- Assumption 2, geometric mixing: every kernel of the experiment contracts total variation by
`ρ`. The theorems take `0 ≤ ρ < 1`, the paper's `ρ = e^{−1/t_mix}`. -/
@[paper_result "Assumption 2" (verdict := asStated) (scope := definition)]
alias assumption2 := HuWager.Chain.Contraction

/-- The estimand `τ_FATE` (eq. lbfate). -/
@[paper_result "§2 estimands" (verdict := asStated) (scope := definition)]
alias fateEstimand := HuWager.fate
/-- The estimand `τ_GATE` (eq. estimand_gape). -/
@[paper_result "§2 estimands" (verdict := asStated) (scope := definition)]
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
carryover gap is at most `2Λ e^{−(t−1)/t_mix}`. The printed list of common kernels starts one
period early, at `P_{(i−1)l}`, which runs under the previous block's treatment. -/
@[paper_result "Proof of Lemma 11, per-period step" (verdict := asStated) (severity := nit)]
alias lemma_11_per_period := HuWager.abs_mAct_sub_mPure_block
/-- The per-period bound is attained with equality at every position of the first block by a copy
chain. -/
@[paper_result "Proof of Lemma 11, per-period step" (verdict := asStated) (severity := nit)]
alias lemma_11_per_period_attained := HuWager.per_period_bound_attained
/-- The copy chain satisfies Assumption 2 with rate `ρ`. -/
@[paper_result "Proof of Lemma 11, per-period step" (verdict := asStated) (severity := nit)]
alias lemma_11_copy_chain_contraction := HuWager.copyChain_contraction

/-- The burn-in step in the proof of Lemma 16: with no switch, the gap at burn-in position `t` is
at most `2Λ e^{−(l+t−1)/t_mix}` in both arms. The printed control-arm display carries an extra
`O(1/k)` that is not needed. -/
@[paper_result "Proof of Lemma 16, burn-in step" (verdict := asStated) (severity := nit)]
alias lemma_16_burnin := HuWager.abs_mAct_sub_mPure_burnin

/-- The Hájek weights: `E[Z_i k/k_1; k_1 ≥ 1] = 1 − 2^{−k}`. The paper does not print this
identity; it says only that the `O(2^{−k})` term comes from `k_1 = 0` or `k_0 = 0`. -/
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

/-- `τ_GATE` split into `τ_FATE` and the burn-in sum. -/
@[paper_result "Theorem 1, burn-in bias" (verdict := asStated)]
alias thm_1_gate_eq := HuWager.gate_eq
/-- `τ_FATE − τ_GATE` as an exact double sum that compares each burn-in period with each focal
period of its block. -/
@[paper_result "Theorem 1, burn-in bias" (verdict := asStated)]
alias thm_1_fate_sub_gate := HuWager.fate_sub_gate
/-- Theorem 1's burn-in bias: `|τ_FATE − τ_GATE| ≤ Ψ b/l`. -/
@[paper_result "Theorem 1, burn-in bias" (verdict := asStated)]
alias thm_1_burnin := HuWager.abs_fate_sub_gate_le

/-! ### Corollaries 2, 3, 7 and 8: rates -/

/-- Corollary 2, squared-bias part: with `b = 0` and `a T^{1/3} ≤ l ≤ A T^{1/3}`, the squared bias
for `τ_GATE` is at most a constant times `T^{−2/3}`. The variance part of the mean squared error
is not formalized. -/
@[paper_result "Corollary 2" (verdict := partialProof)]
alias cor_2_sq_bias := HuWager.sq_bias_gate_le_rate
/-- Rate arithmetic for Corollary 2: at `c² l³ = 2T` the leading terms of Theorem 1's bias and
variance bounds, transcribed as an expression, equal `24Λ² l/T`, of order `T^{−2/3}`. -/
@[paper_result "Corollary 2" (verdict := partialProof)]
alias cor_2_rate := HuWager.lead_cube_eq_of_opt

/-- Corollary 7, squared-bias part: with `b = 0` and `l` at least the printed value, the squared
bias for `τ_GATE` alone meets the printed constant `48^{2/3}`, up to `2Λ 2^{−k}` inside the square.
The variance part is not formalized. The printed constant does not follow from Theorem 1, but the
corollary is true by a sharper hand argument (note). -/
@[paper_result "Corollary 7" (verdict := partialProof) (severity := minor)]
alias cor_7_sq_bias := HuWager.sq_bias_gate_le_printed
/-- At Corollary 7's `l = (4/3)^{1/3} c^{−2/3} T^{1/3}`, the leading terms of Theorem 1's bounds sum
to `28Λ² l/T`. -/
@[paper_result "Corollary 7" (verdict := partialProof) (severity := minor)]
alias cor_7_at_paper_l := HuWager.bias_lead_eq_of_four_thirds
/-- At Corollary 7's `l`, the leading terms of Theorem 1's bounds are about
`30.82 Λ² c^{−2/3} T^{−2/3}`. -/
@[paper_result "Corollary 7" (verdict := partialProof) (severity := minor)]
alias cor_7_at_paper_l_cube := HuWager.lead_cube_eq_of_four_thirds
/-- Corollary 7's `48^{2/3}` equals the squared-bias term alone at the stated `l`: the variance term
appears to have been dropped. -/
@[paper_result "Corollary 7" (verdict := partialProof) (severity := minor)]
alias cor_7_bias_only := HuWager.bias_cube_eq_of_four_thirds
/-- For every block length, the leading terms of Theorem 1's bounds are at least
`24 · 2^{1/3} Λ² c^{−2/3} T^{−2/3} ≈ 30.24`. -/
@[paper_result "Corollary 7" (verdict := partialProof) (severity := minor)]
alias cor_7_lead_ge := HuWager.lead_cube_ge
/-- The minimum `24 · 2^{1/3}` is attained at `c² l³ = 2T`, where the leading terms are
`24Λ² l/T`. -/
@[paper_result "Corollary 7" (verdict := partialProof) (severity := minor)]
alias cor_7_lead_opt := HuWager.lead_cube_eq_of_opt
/-- The leading terms of Theorem 1's bounds exceed Corollary 7's `48^{2/3}` at every block length,
so the constant does not follow from Theorem 1. This does not show that the corollary is false. -/
@[paper_result "Corollary 7" (verdict := partialProof) (severity := minor)]
alias cor_7_constant_below := HuWager.mse_constant_lt_lead

/-- Corollary 3, squared-bias part: with `l = b + C₁` and `b = (t_mix/2) log T` rounded up, the
squared bias for `τ_GATE` is at most `(K/√T + |τ_FATE − τ_GATE|)²`, with `K` explicit. The variance
part is not formalized. -/
@[paper_result "Corollary 3" (verdict := partialProof)]
alias cor_3_sq_bias := HuWager.sq_bias_gate_le_log_block
/-- Rate arithmetic for Corollary 3: with `l = b + C` and `ρ^{2b} T ≤ 1`, the leading terms of
Theorem 1's bounds, transcribed as an expression, are `O(l/T)`. -/
@[paper_result "Corollary 3" (verdict := partialProof)]
alias cor_3_bound := HuWager.leadTerms_le_of_mixing

/-- Corollary 8, squared-bias part: at the corollary's design the squared bias for `τ_FATE` is at
most `K²/T`, with `K` explicit, so it is of smaller order than `log T/T`. The variance part, which
carries the printed constant, is not formalized. The printed `6Λ²` does not follow from Theorem 1,
which gives `8Λ²`, but the corollary is true by a sharper hand argument (note). -/
@[paper_result "Corollary 8" (verdict := partialProof) (severity := minor)]
alias cor_8_sq_bias := HuWager.sq_bias_fate_le_log_block
/-- With `l = b + C` and `ρ^{2b} T ≤ 1`, the leading terms of Theorem 1's bounds are at most
`(16Λ² + 4σ²/C) l/T` plus smaller terms. Theorem 1 therefore gives `8Λ²` where `6Λ²` is printed;
this does not show that `6Λ²` is false. -/
@[paper_result "Corollary 8" (verdict := partialProof) (severity := minor)]
alias cor_8_bound := HuWager.leadTerms_le_of_mixing
/-- A variance term `aΛ² l/T` at `l = (t_mix/2) log T + C` has coefficient `a/2` on
`Λ² t_mix log T/T`: `16 → 8` for Corollary 8 (a ring identity). -/
@[paper_result "Corollary 8" (verdict := partialProof) (severity := minor)]
alias cor_8_coefficient := HuWager.leading_at_log_block

/-! ### Theorem 5 and Lemma 16: bias of the bias-corrected estimator -/

/-- Theorem 5's bias bound with an explicit remainder:
`|E τ̂_BC − τ_GATE| ≤ 4Λρ^b/((1 − ρ) l) + 78Λ/k`. -/
@[paper_result "Theorem 5, mixing bias" (verdict := asStated)]
alias thm_5_bias_paper := HuWager.bc_bias_le_paper
/-- The carryover part of the bias-corrected estimator's bias is at most
`4Λ(Σ_{s=b}^{l−1} ρ^s + Σ_{s<b} ρ^{l+s})/l`. -/
@[paper_result "Theorem 5, mixing bias" (verdict := asStated)]
alias thm_5_carry := HuWager.bc_carry_le
/-- `|(E τ̂_BC − τ_GATE) − design| ≤ 4Λρ^b(1 − ρ^l)/((1 − ρ) l)`, where `design` is the bias
without carryover. -/
@[paper_result "Theorem 5, mixing bias" (verdict := asStated)]
alias thm_5_bias := HuWager.bc_bias_le
/-- `|E τ̂_BC − τ_GATE| ≤ 4Λρ^b/((1 − ρ) l) + |design|`. -/
@[paper_result "Theorem 5, mixing bias" (verdict := asStated)]
alias thm_5_bias_design := HuWager.bc_bias_le_design

/-- Theorem 5's `O(1/k)` term: the bias without carryover is at most `78Λ/k`. The term is needed,
since in an exact example it is of order `1/k` and not `2^{−k}`. -/
@[paper_result "Theorem 5, O(1/k) bias" (verdict := asStated) (severity := remark)]
alias thm_5_design_le := HuWager.abs_bc_design_le
/-- The average burn-in weights `A_i = E[1{Z_i = Z_{i−1} = 1}/k_{11}]` satisfy
`Σ_i |A_i − 1/k| ≤ 38/k`. -/
@[paper_result "Theorem 5, O(1/k) bias" (verdict := asStated) (severity := remark)]
alias thm_5_weights_sum := HuWager.sum_abs_bcWeight_sub_le
/-- The bias-corrected estimator's expectation with no carryover. -/
@[paper_result "Theorem 5, O(1/k) bias" (verdict := asStated) (severity := remark)]
alias thm_5_no_carryover := HuWager.Ez_bc_pure
/-- The exact no-carryover bias of the bias-corrected estimator,
`−((l − b)/l) 2^{−k} τ_FATE + (1/l) Σ_i (A_i − 1/k) Σ_{s<b} τ_{il+s}`. -/
@[paper_result "Theorem 5, O(1/k) bias" (verdict := asStated) (severity := remark)]
alias thm_5_design_eq := HuWager.bc_design_eq
/-- For every assignment, the burn-in weights of an arm sum to at most one. -/
@[paper_result "Theorem 5, O(1/k) bias" (verdict := asStated) (severity := remark)]
alias thm_5_weights_le := HuWager.sum_wb_le
/-- Treated and control burn-in weights have the same design average (label symmetry). -/
@[paper_result "Theorem 5, O(1/k) bias" (verdict := asStated) (severity := remark)]
alias thm_5_weights_flip := HuWager.sum_wb_flip
/-- The first block has no predecessor, so its burn-in weight is zero. -/
@[paper_result "Theorem 5, O(1/k) bias" (verdict := asStated) (severity := remark)]
alias thm_5_weight_zero := HuWager.wb_zero

/-! ### Witnesses -/

/-- The copy chain satisfies Assumption 2 and `|μ| ≤ 1`, and attains the per-period bound: the
hypotheses of Theorem 1's mixing bias and of the per-period step are satisfiable. -/
@[paper_witness "Theorem 1, mixing bias" "Proof of Lemma 11, per-period step" "Assumption 2"]
alias witness_copy_chain := HuWager.per_period_bound_attained
/-- `τ_FATE = τ_GATE = 1` for the constant effect `τ ≡ 1` on one block of length 2 with
burn-in 1. -/
@[paper_witness "§2 estimands"]
alias witness_fate_applied := HuWager.WitnessApplied.fate_const
/-- The hypotheses of `Chain.tv_law_le` are satisfiable. -/
@[paper_witness "Proofs of Lemmas 11 and 16, mixing step"]
alias witness_tv_law_le_applied := HuWager.WitnessApplied.tv_law_le_model
/-- The burn-in step applied to two treated blocks of the copy chain. -/
@[paper_witness "Proof of Lemma 16, burn-in step"]
alias witness_burnin_applied := HuWager.WitnessApplied.burnin_model
/-- The hypotheses of `abs_fate_sub_gate_le` are satisfiable. -/
@[paper_witness "Theorem 1, burn-in bias"]
alias witness_abs_fate_sub_gate_le_applied := HuWager.WitnessApplied.abs_fate_sub_gate_le_model
/-- The hypotheses of `dm_bias_le` are satisfiable. -/
@[paper_witness "Theorem 1, mixing bias"]
alias witness_dm_bias_le_applied := HuWager.WitnessApplied.dm_bias_le_model
/-- Theorem 5's bias bound applied to the copy chain with two blocks of length 2. -/
@[paper_witness "Theorem 5, mixing bias" "Theorem 5, O(1/k) bias"]
alias witness_bc_bias_applied := HuWager.WitnessApplied.bc_bias_le_paper_model
/-- Corollary 2's squared-bias bound applied to the copy chain. -/
@[paper_witness "Corollary 2"]
alias witness_cor_2_applied := HuWager.WitnessApplied.sq_bias_gate_le_rate_model
/-- Corollary 7's squared-bias bound applied at the printed `l` (`ρ = 1/2`, `k = 3`, `l = 4`). -/
@[paper_witness "Corollary 7"]
alias witness_cor_7_applied := HuWager.WitnessApplied.sq_bias_gate_le_printed_model
/-- Corollary 8's squared-bias bound applied with `t_mix = 1`, `k = 1`, and `b = C₁ = 1`. -/
@[paper_witness "Corollary 8"]
alias witness_cor_8_applied := HuWager.WitnessApplied.sq_bias_fate_le_log_block_model
/-- Corollary 3's squared-bias bound applied to the same chain and design. -/
@[paper_witness "Corollary 3"]
alias witness_cor_3_applied := HuWager.WitnessApplied.sq_bias_gate_le_log_block_model

/-! ### Not formalized -/

/-- Theorem 1's variance bound (Lemma 12) needs the joint law of states, the noise and second
moments of the self-normalized weights. The proof was read and its design-only inputs checked
exactly in Python; no gap was found. -/
paper_not_formalized "Theorem 1, variance (Lemma 12)"

/-- Theorem 5's variance bound (Lemma 17) and the resulting `44Λ² t_mix log T/T`. The proof was
read and its design-only inputs checked exactly in Python; no gap was found. -/
paper_not_formalized "Theorem 5, variance (Lemma 17)"

/-- The lower bound of Corollaries 2 and 7 (no regular switchback beats `T^{−2/3}`) has no proof in
the paper: the "A Lower Bound" appendix comes after `\end{document}` and is an unfinished Le Cam
sketch. The claim is true for `Λ, Ψ > 0` and `0 < ρ < 1` by a hand argument with three finite chains
(note). -/
paper_not_formalized "Corollaries 2 and 7, lower bound" (severity := minor)

/-- The CLTs (Theorems 4 and 6) and their lemmas (13 to 15, 18 to 20) are asymptotic. The
design-only input of Lemma 19, `Var Σ Z_i Z_{i−1} = (5k − 2)/16`, is checked in Python. -/
paper_not_formalized "Theorems 4 and 6 (CLTs)"

/-- Jackknife variance estimation (Lemma 9, Theorem 10). -/
paper_not_formalized "Lemma 9 and Theorem 10 (jackknife)"

/-- Section 5's numerical experiments. The random-walk chain of Section 5.1 does not contract total
variation in one step, as Assumption 2 asks, only over 4 steps (exact check); the paper does not
claim the assumption for it. -/
paper_not_formalized "§5 numerical experiments" (severity := remark) (scope := noClaim)

end Paper
end HuWager
