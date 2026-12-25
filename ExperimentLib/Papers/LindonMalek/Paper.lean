/-
Index of Lindon & Malek, "Anytime-Valid Inference for Multinomial Count Data"
(arXiv:2011.03567v2, NeurIPS 2022), by the paper's numbering. Theorems, corollaries and lemmas
share one counter per section (Theorems 2.1–2.4 and Corollary 2.5, Theorem 3.1 and Corollary
3.2, Theorem 4.1, Lemmas A.1–A.3 in the appendix); equations run (1)–(16) in the main text and
(17)–(39) in the appendix. `docs/notes/lindon-malek-proof-check.md` gives the verdicts.

Not formalized:
* Eq. (2), the model under the alternative, as a joint law: the Dirichlet prior enters through the
  marginal likelihood in eq. (3).
* The claim that the marks of successive points of §4 are independent. Theorem 4.1 and Lemmas
  A.2–A.3 are stated for Poisson processes and the next point after a fixed time.
* The simulations and case studies of §§3–4 (three slips checked in the Python mirror).
-/
module

public import ExperimentLib.Papers.LindonMalek.Asymptotic
public import ExperimentLib.Papers.LindonMalek.Programs
public import ExperimentLib.Papers.LindonMalek.Poisson
public import ExperimentLib.Papers.LindonMalek.PoissonProcess
public import ExperimentLib.Papers.LindonMalek.SuccessArms
public import ExperimentLib.Papers.LindonMalek.DirichletIntegral
public import ExperimentLib.Papers.LindonMalek.Witness
public import ExperimentLib.Papers.LindonMalek.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace LindonMalek
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Anytime-Valid Inference for Multinomial Count Data"
  authors := ["Michael Lindon", "Alan Malek"]
  arxiv := "2011.03567"
  arxivVersion := 2
  venue := some "NeurIPS 2022"
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  source := .latex
  review := .rederivation
  linear := ["JRN-686"]
  note := "docs/notes/lindon-malek-proof-check.md"
  folders := ["ExperimentLib/Papers/LindonMalek"]

/-! ### §2: the sequential multinomial test -/

/-- Eq. (1): independent `Multinomial(1, θ₀)` observations, as categorical `X n` with
`P(X n = j) = θ₀ⱼ`. -/
@[paper_result "Equation (1)" (verdict := asStated) (scope := definition)]
alias eq_1 := IsIIDCat

/-- Eq. (3): `BF₁₀`, with `p(x_{1:n} | M₁) = ∫ ∏ₖ θ(xₖ) dDirichlet(α₀)`, is
`B(α₀+S_n)/B(α₀) · 1/θ₀^{S_n}`. Appendix A.4 calls it `BF₀₁` and keeps a multinomial coefficient
that cancels. -/
@[paper_result "Equation (3)" (verdict := asStated) (severity := nit)]
alias eq_3_marginal := bfProc_eq_marginal_div
/-- Eq. (3): the closed form `B(α+S)/B(α) / θ₀^S`, the definition of `BF₁₀` used below. -/
@[paper_result "Equation (3)" (verdict := asStated) (severity := nit)]
alias eq_3 := bayesFactor
/-- Eq. (3) in rising factorials, `∏ᵢ (αᵢ)_{Sᵢ} / (|α|)_n / θ₀^S`, for the Bayes factor. -/
@[paper_result "Equation (3)" (verdict := asStated) (severity := nit)]
alias eq_3_poch := bayesFactor_eq_poch
/-- Eq. (3) in rising factorials, for the ratio of Dirichlet normalizing constants. -/
@[paper_result "Equation (3)" (verdict := asStated) (severity := nit)]
alias eq_3_dirRatio_poch := dirRatio_eq_poch
/-- Eq. (3): the Bayes factor is positive when `α > 0` and `θ₀ > 0`. -/
@[paper_result "Equation (3)" (verdict := asStated) (severity := nit)]
alias eq_3_pos := bayesFactor_pos

/-- Eq. (4): `O_n = O_{n−1} · B(α_{n−1} + x_n)/B(α_{n−1}) / θ₀^{x_n}`, the conjugate update.
Appendix A.5 has notation slips (`p(θ, M₁)` for `p(θ | M₁)`, `p(xᵢ | x_{1:i−1} | M₁)`). -/
@[paper_result "Equation (4)" (verdict := asStated) (severity := nit)]
alias eq_4 := bayesFactor_succ
/-- Eq. (4) for a block of data: `B(α+s+t)/B(α) = B(α+s)/B(α) · B(α+s+t)/B(α+s)`. -/
@[paper_result "Equation (4)" (verdict := asStated) (severity := nit)]
alias eq_4_block := dirRatio_add
/-- Eq. (4) for a block of data, for the Bayes factor. -/
@[paper_result "Equation (4)" (verdict := asStated) (severity := nit)]
alias eq_4_bayesFactor_block := bayesFactor_add
/-- Eq. (4): the factor is the Dirichlet posterior predictive `α_{n−1,j}/|α_{n−1}|`. -/
@[paper_result "Equation (4)" (verdict := asStated) (severity := nit)]
alias eq_4_predictive := mvBeta_add_single
/-- Eq. (4) unrolled: `O_n` is the product of predictive ratios `p_k(x_{k+1})/θ₀(x_{k+1})`. -/
@[paper_result "Equation (4)" (verdict := asStated) (severity := nit)]
alias eq_4_unrolled := bfProc_eq_predLR

/-- Theorem 2.1 needs `θ₀` in the open simplex: then `O_n(θ₀)` is a martingale under the null.
On the boundary it need not be a martingale (it is a supermartingale). Also `F_{t−1}` for
`F_{n−1}`, and data drawn from `θ` while the expectation is under `M₀`. -/
@[paper_result "Theorem 2.1" (verdict := corrected) (severity := minor)]
alias thm_2_1 := martingale_bfProc
/-- Theorem 2.1 repaired on the closed simplex: `O_n(θ₀)` is a supermartingale, all that Theorem 2.2
uses besides `O_n ≥ 0`. -/
@[paper_result "Theorem 2.1" (verdict := corrected) (severity := minor)]
alias thm_2_1_supermartingale := supermartingale_bfProc
/-- Theorem 2.1 fails on the boundary: `θ₀ = (1, 0)`, `α = (1, 1)` give `E[O_1] = 1/2 ≠ 1`. -/
@[paper_result "Theorem 2.1" (verdict := corrected) (severity := minor)]
alias thm_2_1_boundary_counterexample := not_martingale_bfProc_boundary
/-- Theorem 2.1, general form: the likelihood ratio of any predictive forecast against the true
pmf is a supermartingale (a martingale when the pmf is positive and the forecasts sum to one,
`predLR_martingale`). -/
@[paper_result "Theorem 2.1" (verdict := corrected) (severity := minor)]
alias thm_2_1_predLR := predLR_supermartingale

/-- Lemma A.1 (Ville) bounds by `E[Z_0]/u`, not the random `Z_0/u`, and needs `u > 0`. -/
@[paper_result "Lemma A.1" (verdict := corrected) (severity := nit) (scope := cited)]
alias lemma_A_1 := ville_maximal
/-- Lemma A.1 as printed when `Z_0 = c` is a constant, the case the paper uses. -/
@[paper_result "Lemma A.1" (verdict := corrected) (severity := nit) (scope := cited)]
alias lemma_A_1_const := ville_maximal_of_const

/-- Theorem 2.2: `P_{θ₀}(∃ n, O_n(θ₀) ≥ 1/u) ≤ u` for every `θ₀` in the closed simplex. On the
boundary the printed proof's appeal to Theorem 2.1 must go through the supermartingale. -/
@[paper_result "Theorem 2.2" (verdict := asStated) (severity := remark)]
alias thm_2_2 := measure_exists_le_bfProc_le
/-- Theorem 2.2 at `u = 0`, with `1/0 = ∞`: `O_n(θ₀) = ∞` has probability `0`. -/
@[paper_result "Theorem 2.2" (verdict := asStated) (severity := remark)]
alias thm_2_2_zero := measure_exists_prod_pow_eq_zero

/-- Eq. (7): the sequential p-value `p_n = min(p_{n−1}, 1/O_n)` has `P(∃ n, p_n ≤ u) ≤ u`. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7 := isAnytimeValid_seqP
/-- Eq. (7): for `θ₀ > 0` it is an always valid p-value at stopping times. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7_isAlwaysValid := isAlwaysValidPValue_seqP
/-- Eq. (7): `p_n` is the inverse running supremum `1/max(1, max_{k ≤ n} O_k)`. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7_running_sup := seqP_eq_mPValue

/-- Theorem 2.3 holds when `D_KL(θ ‖ θ₀) < ∞`, without `θ ≠ θ₀`. The proof's Stirling step
`log Γ(z) = z log z − z + o(log z)` is false (the remainder is `−½ log z + O(1)`), but an
`O(log n)` error still vanishes after dividing by `n`. -/
@[paper_result "Theorem 2.3" (verdict := conditional) (severity := moderate)]
alias thm_2_3 := tendsto_log_bfProc_div

/-- Remark after Theorem 2.3: for `θ ≠ θ₀` (with `θ ≪ θ₀`) the test has power one. -/
@[paper_result "Remark after Theorem 2.3" (verdict := conditional) (severity := remark)]
alias thm_2_3_power_one := ae_exists_le_bfProc
/-- Remark after Theorem 2.3: power one as a probability. -/
@[paper_result "Remark after Theorem 2.3" (verdict := conditional) (severity := remark)]
alias thm_2_3_power_one_measure := measure_exists_le_bfProc_eq_one
/-- Remark after Theorem 2.3: for `θ ≠ θ₀` (with `θ ≪ θ₀`) the Bayes factor diverges a.s. -/
@[paper_result "Remark after Theorem 2.3" (verdict := conditional) (severity := remark)]
alias thm_2_3_diverges := ae_tendsto_bfProc_atTop
/-- Remark after Theorem 2.3: for `θ ≠ θ₀` (with `θ ≪ θ₀`) the sequential p-value of eq. (7)
converges to zero a.s. -/
@[paper_result "Remark after Theorem 2.3" (verdict := conditional) (severity := remark)]
alias thm_2_3_seqP_zero := ae_tendsto_seqP_zero
/-- Remark after Theorem 2.3: Gibbs' inequality, `D_KL(θ ‖ θ₀) > 0` for `θ ≠ θ₀`. -/
@[paper_result "Remark after Theorem 2.3" (verdict := conditional) (severity := remark)]
alias catKL_pos := catKL_pos

/-- Theorem 2.4: `P_θ(θ ∈ C_n(u) for all n) ≥ 1 − u` for every `u ∈ [0, 1]`. -/
@[paper_result "Theorem 2.4" (verdict := asStated)]
alias thm_2_4 := confSet_coverage_of_nonneg
/-- Theorem 2.4 for `u > 0`. -/
@[paper_result "Theorem 2.4" (verdict := asStated)]
alias thm_2_4_pos := LindonMalek.confSet_coverage_of_pos
/-- Theorem 2.4 at `u = 0`: `C_n(0) = {θ : O_n(θ) < ∞}` covers `θ` almost surely. -/
@[paper_result "Theorem 2.4" (verdict := asStated)]
alias thm_2_4_zero := measure_exists_notMem_confSet_zero
/-- Theorem 2.4: for `u > 0` and `θ^{S_n} > 0`, `θ ∈ C_n(u)` iff `O_n(θ) < 1/u`. (Where
`θ^{S_n} = 0` the paper's `O_n(θ)` is infinite, and `θ ∉ C_n(u)`.) -/
@[paper_result "Theorem 2.4" (verdict := asStated)]
alias thm_2_4_confSet := mem_confSet_iff

/-- Remark after Theorem 2.4: `C_n(u)` is convex. -/
@[paper_result "Remark after Theorem 2.4" (verdict := asStated)]
alias convex_confSet := convex_confSet

/-- Corollary 2.5: the projections `[j⁻_{n,i}(u), j⁺_{n,i}(u)]` are simultaneous confidence
sequences. -/
@[paper_result "Corollary 2.5" (verdict := asStated)]
alias cor_2_5 := jInterval_coverage

/-- Eq. (11) maximizes over `C_n(u)` with `<` relaxed to `≤`; when `C_n(u)` is nonempty the
supremum is still `j⁺_{n,i}(u)`. -/
@[paper_result "Equation (11)" (verdict := asStated) (severity := remark)]
alias eq_11 := sSup_closedConfSet_eq_jUpper
/-- Eq. (11): its log constraint is `u · B(α+S)/B(α) ≤ θ^S`. -/
@[paper_result "Equation (11)" (verdict := asStated) (severity := remark)]
alias eq_11_constraint := confSet_constraint_iff
/-- Eq. (11), lower bound: minimizing `θᵢ` over the same set gives `j⁻_{n,i}(u)`. -/
@[paper_result "Equation (11)" (verdict := asStated) (severity := remark)]
alias eq_11_lower := sInf_closedConfSet_eq_jLower
/-- Eq. (11): the feasible set is convex (and the objective is linear). -/
@[paper_result "Equation (11)" (verdict := asStated) (severity := remark)]
alias eq_11_convex := convex_closedConfSet

/-! ### §3: inhomogeneous Bernoulli processes -/

/-- Eq. (12): given a next success, it comes from arm `i` with probability `σ_ρ(δ)ᵢ`, whatever the
time effects of the independent units before it. -/
@[paper_result "Equation (12)" (verdict := asStated)]
alias eq_12_next_success := IsBernoulliArms.cond_firstSuccess_arm
/-- Eq. (12) for a success at a given unit. -/
@[paper_result "Equation (12)" (verdict := asStated)]
alias eq_12_unit := IsBernoulliArms.cond_success_arm
/-- Eq. (12), ancillarity: given which units succeed, the arms of the successes are independent with
law `σ_ρ(δ)`, so the law of their counts is free of `μ(t)`. -/
@[paper_result "Equation (12)" (verdict := asStated)]
alias eq_12_success_arms := IsBernoulliArms.success_arms_prob_eq
/-- Eq. (12), algebra: the common factor `e^{μ(t)}` cancels. -/
@[paper_result "Equation (12)" (verdict := asStated)]
alias eq_12 := arm_prob_eq_softmaxρ
/-- Eq. (12), algebra: the sum over the unit of the first success. -/
@[paper_result "Equation (12)" (verdict := asStated)]
alias eq_12_first_success := first_success_arm_prob_eq

/-- §3: `σ_ρ(δ)` determines `δ` up to an additive constant. -/
@[paper_result "Section 3, identifiability" (verdict := asStated)]
alias softmax_eq_iff := softmaxρ_eq_iff
/-- §3: contrasts `∑ aᵢ δᵢ` with `∑ aᵢ = 0` are identified. -/
@[paper_result "Section 3, identifiability" (verdict := asStated)]
alias contrast_identified := contrast_eq_of_softmaxρ_eq
/-- §3: equal success probabilities iff `σ_ρ(δ) = ρ`. -/
@[paper_result "Section 3, identifiability" (verdict := asStated)]
alias softmax_eq_self_iff := softmaxρ_eq_self_iff

/-- Theorem 3.1: `P(δ ∈ K_n(u) for all n) ≥ 1 − u`, `K_n(u) = σ_ρ⁻¹(C_n(u))`. -/
@[paper_result "Theorem 3.1" (verdict := asStated)]
alias thm_3_1 := contrastSet_coverage

/-- Corollary 3.2, with the bounds in the extended reals: they can be infinite. -/
@[paper_result "Corollary 3.2" (verdict := asStated) (severity := remark)]
alias cor_3_2 := contrast_interval_coverage
/-- Corollary 3.2 is stated for contrasts because other `a` give `l⁺ = +∞` when `K_n(u)` is
nonempty. -/
@[paper_result "Corollary 3.2" (verdict := asStated) (severity := remark)]
alias cor_3_2_noncontrast := lUpper_eq_top

/-- §3: rejecting `H` once `H ∩ K_n(u) = ∅` has size at most `u`. -/
@[paper_result "Section 3, composite hypotheses" (verdict := asStated)]
alias composite_test := composite_test
/-- §3: `K_n(u₁) ⊆ K_n(u₂)` for `u₁ ≥ u₂`. -/
@[paper_result "Section 3, composite hypotheses" (verdict := asStated)]
alias contrastSet_anti := contrastSet_anti

/-- Eq. (14): when `K_n(u)` is nonempty, the value of the program is `l⁺_{n,a}(u)`, although its
constraint relaxes `<` to `≤`. -/
@[paper_result "Equation (14)" (verdict := asStated) (severity := remark)]
alias eq_14_value := sSup_closedContrastSet_eq_lUpper
/-- Eq. (14), lower bound: the corresponding minimization has value `l⁻_{n,a}(u)`. -/
@[paper_result "Equation (14)" (verdict := asStated) (severity := remark)]
alias eq_14_lower := sInf_closedContrastSet_eq_lLower
/-- Eq. (14): the feasible set is convex, by the log-sum-exponential function. -/
@[paper_result "Equation (14)" (verdict := asStated) (severity := remark)]
alias eq_14_convex := convex_closedContrastSet
/-- Eq. (14): its constraint is `K_n(u)` with `<` relaxed to `≤`. -/
@[paper_result "Equation (14)" (verdict := asStated) (severity := remark)]
alias eq_14 := contrastSet_constraint_iff

/-- Eq. (15) maximizes `q`, which is unbounded: the constraint holds iff `q ≥ O_n(σ_ρ(δ))`. -/
@[paper_result "Equation (15)" (verdict := corrected) (severity := minor)]
alias eq_15_unbounded := exists_feasible_q_ge
/-- Eq. (15): the constraint in closed form. -/
@[paper_result "Equation (15)" (verdict := corrected) (severity := minor)]
alias eq_15_constraint := bayesFactor_softmaxρ_le_iff
/-- Eq. (15) repaired: the infimum of the feasible `q` is `inf_{δ ∈ H} O_n(σ_ρ(δ))`. -/
@[paper_result "Equation (15)" (verdict := corrected) (severity := minor)]
alias eq_15_min := sInf_feasible_q_eq
/-- Eq. (15) repaired: the p-value `1/max(1, inf q)` is valid for the composite null. -/
@[paper_result "Equation (15)" (verdict := corrected) (severity := minor)]
alias eq_15_pvalue := pComp_valid

/-! ### §4: inhomogeneous Poisson processes -/

/-- §4 background: the next point after `T` has density `λ(s) e^{−∫_T^s λ}`. In the paper
`∫_B λ ≤ ∞` should read `< ∞`, and in `g(s) = λ(t+s) exp(−∫_0^s λ(t+s) ds)` the variable of
integration clashes with `s`. -/
@[paper_result "Section 4, Poisson processes" (verdict := asStated) (severity := nit)]
alias poisson_waiting_time := measureReal_nextTime_le_eq_integral
/-- §4 background, the memoryless property: the next point after `T` and the count in `(T, t]` are
independent of the points up to `T`. -/
@[paper_result "Section 4, Poisson processes" (verdict := asStated) (severity := nit)]
alias poisson_memoryless := indepFun_history_nextTime

/-- Theorem 4.1 needs `Λ(t, ∞) = ∞` (or conditioning on a next point) and independent processes. -/
@[paper_result "Theorem 4.1" (verdict := corrected) (severity := minor)]
alias thm_4_1 := poisson_nextMark_eq
/-- Theorem 4.1 for any `Λ`: the next point exists and has mark `j` with probability `σ_ρ(δ)_j`
times the probability that there is a next point. -/
@[paper_result "Theorem 4.1" (verdict := corrected) (severity := minor)]
alias thm_4_1_general := poisson_nextMark
/-- Theorem 4.1 conditional on a next point: it has mark `j` with probability `σ_ρ(δ)_j`. -/
@[paper_result "Theorem 4.1" (verdict := corrected) (severity := minor)]
alias thm_4_1_conditional := poisson_cond_nextMark
/-- Theorem 4.1 when `Λ(T, ∞) = L < ∞`: probability `σ_ρ(δ)_j (1 − e^{−AL})`. -/
@[paper_result "Theorem 4.1" (verdict := corrected) (severity := minor)]
alias thm_4_1_finite := poisson_nextMark_of_tendsto
/-- Theorem 4.1 fails for two independent Poisson processes with intensity `e^{−t}`: the next point
has mark 1 with probability `(1 − e^{−2})/2 < 1/2`. -/
@[paper_result "Theorem 4.1" (verdict := corrected) (severity := minor)]
alias thm_4_1_counterexample := poisson_thm_4_1_counterexample

/-- Lemma A.2: given no point in `(t_{i−1}, T]`, the next point has density `λ(t) e^{−∫_T^t λ}`. -/
@[paper_result "Lemma A.2" (verdict := asStated)]
alias lemma_A_2 := poisson_cond_nextTime_eq_integral

/-- Lemma A.3 fails without `Λ(T, ∞) = ∞`: two independent Poisson processes with intensity `e^{−t}`
give `(1 − e^{−2})/2`, not `1/2`. Its proof uses `∫_T^∞ λ₀ e^{−Λ₀} = 1`. Also `λ₁ = e^{δ₁} λ(t)`
lacks `(t)`. -/
@[paper_result "Lemma A.3" (verdict := corrected) (severity := minor)]
alias lemma_A_3_counterexample := poisson_finite_mass_counterexample
/-- Lemma A.3 repaired: for independent processes with `Λ(T, ∞) = ∞` the next point comes from
process 1 with probability `e^{δ₁}/(e^{δ₀} + e^{δ₁})`. -/
@[paper_result "Lemma A.3" (verdict := corrected) (severity := minor)]
alias lemma_A_3 := poisson_two_nextMark_eq
/-- Lemma A.3, the integral in its proof: `∫_T^t a_j λ e^{−AΛ} = (a_j/A)(1 − e^{−AΛ(t)})`. -/
@[paper_result "Lemma A.3" (verdict := corrected) (severity := minor)]
alias lemma_A_3_race := race_integral

/-! ### Witnesses -/

/-- Independent `Multinomial(1, θ)` observations exist for every `θ` in the closed simplex. -/
@[paper_witness "Equation (1)" "Theorem 2.1" "Theorem 2.2" "Equation (7)" "Theorem 2.3"
  "Remark after Theorem 2.3" "Theorem 2.4" "Corollary 2.5"]
alias witness_iid_cat := exists_isIIDCat
/-- Independent observations with law `σ_ρ(δ)` exist. -/
@[paper_witness "Theorem 3.1" "Corollary 3.2" "Section 3, composite hypotheses"
  "Equation (15)"]
alias witness_iid_softmax := exists_isIIDCat_softmax
/-- `C_0(u)` is the whole simplex for `u < 1`, so the hypothesis of the Eq. (11) result holds. -/
@[paper_witness "Equation (11)"]
alias witness_confSet_nonempty := mem_confSet_zero
/-- The hypotheses of `bfProc_eq_predLR` are satisfiable. -/
@[paper_witness "Equation (4)"]
alias witness_bfProc_eq_predLR_applied := WitnessApplied.bfProc_eq_predLR_model
/-- The hypotheses of `martingale_bfProc` are satisfiable. -/
@[paper_witness "Theorem 2.1"]
alias witness_martingale_bfProc_applied := WitnessApplied.martingale_bfProc_model
/-- The hypotheses of `ville_maximal` are satisfiable. -/
@[paper_witness "Lemma A.1"]
alias witness_ville_maximal_applied := WitnessApplied.ville_maximal_model
/-- The hypotheses of `ville_maximal_of_const` are satisfiable. -/
@[paper_witness "Lemma A.1"]
alias witness_ville_maximal_of_const_applied := WitnessApplied.ville_maximal_of_const_model
/-- The hypotheses of `measure_exists_le_bfProc_le` are satisfiable. -/
@[paper_witness "Theorem 2.2"]
alias witness_measure_exists_le_bfProc_le_applied :=
  WitnessApplied.measure_exists_le_bfProc_le_model
/-- The hypotheses of `isAnytimeValid_seqP` are satisfiable. -/
@[paper_witness "Equation (7)"]
alias witness_isAnytimeValid_seqP_applied := WitnessApplied.isAnytimeValid_seqP_model
/-- The hypotheses of `tendsto_log_bfProc_div` are satisfiable. -/
@[paper_witness "Theorem 2.3"]
alias witness_tendsto_log_bfProc_div_applied := WitnessApplied.tendsto_log_bfProc_div_model
/-- The hypotheses of `ae_exists_le_bfProc` are satisfiable. -/
@[paper_witness "Remark after Theorem 2.3"]
alias witness_ae_exists_le_bfProc_applied := WitnessApplied.ae_exists_le_bfProc_model
/-- The hypotheses of `confSet_coverage_of_nonneg` are satisfiable. -/
@[paper_witness "Theorem 2.4"]
alias witness_confSet_coverage_of_nonneg_applied := WitnessApplied.confSet_coverage_of_nonneg_model
/-- The hypotheses of `jInterval_coverage` are satisfiable. -/
@[paper_witness "Corollary 2.5"]
alias witness_jInterval_coverage_applied := WitnessApplied.jInterval_coverage_model
/-- The hypotheses of `sSup_closedConfSet_eq_jUpper` are satisfiable. -/
@[paper_witness "Equation (11)"]
alias witness_sSup_closedConfSet_eq_jUpper_applied :=
  WitnessApplied.sSup_closedConfSet_eq_jUpper_model
/-- The hypotheses of `IsBernoulliArms.cond_firstSuccess_arm` are satisfiable. -/
@[paper_witness "Equation (12)"]
alias witness_cond_firstSuccess_arm_applied := WitnessApplied.cond_firstSuccess_arm_model
/-- The hypotheses of `bfProc_eq_marginal_div` are satisfiable. -/
@[paper_witness "Equation (3)"]
alias witness_bfProc_eq_marginal_div_applied := WitnessApplied.bfProc_eq_marginal_div_model
/-- The hypotheses of `ae_tendsto_bfProc_atTop` are satisfiable. -/
@[paper_witness "Remark after Theorem 2.3"]
alias witness_ae_tendsto_bfProc_atTop_applied := WitnessApplied.ae_tendsto_bfProc_atTop_model
/-- The hypotheses of `sSup_closedContrastSet_eq_lUpper` are satisfiable. -/
@[paper_witness "Equation (14)"]
alias witness_sSup_closedContrastSet_eq_lUpper_applied :=
  WitnessApplied.sSup_closedContrastSet_eq_lUpper_model
/-- The hypotheses of `poisson_nextMark_eq` are satisfiable. -/
@[paper_witness "Theorem 4.1"]
alias witness_poisson_nextMark_eq_applied := WitnessApplied.poisson_nextMark_eq_model
/-- The hypotheses of `poisson_two_nextMark_eq` are satisfiable. -/
@[paper_witness "Lemma A.3"]
alias witness_poisson_two_nextMark_eq_applied := WitnessApplied.poisson_two_nextMark_eq_model
/-- The hypotheses of `poisson_cond_nextTime_eq_integral` are satisfiable. -/
@[paper_witness "Lemma A.2"]
alias witness_poisson_cond_nextTime_eq_integral_applied :=
  WitnessApplied.poisson_cond_nextTime_eq_integral_model
/-- The hypotheses of `contrastSet_coverage` are satisfiable. -/
@[paper_witness "Theorem 3.1"]
alias witness_contrastSet_coverage_applied := WitnessApplied.contrastSet_coverage_model
/-- The hypotheses of `contrast_interval_coverage` are satisfiable. -/
@[paper_witness "Corollary 3.2"]
alias witness_contrast_interval_coverage_applied := WitnessApplied.contrast_interval_coverage_model
/-- The hypotheses of `composite_test` are satisfiable. -/
@[paper_witness "Section 3, composite hypotheses"]
alias witness_composite_test_applied := WitnessApplied.composite_test_model
/-- The hypotheses of `pComp_valid` are satisfiable. -/
@[paper_witness "Equation (15)"]
alias witness_pComp_valid_applied := WitnessApplied.pComp_valid_model

/-! ### Not formalized -/

/-- The model under the alternative, a definition. Its joint law of `θ` and the data is not built;
the Dirichlet prior enters through the marginal likelihood of eq. (3)
(`TauCeti.Probability.dirichletMeasure`). -/
paper_not_formalized "Equation (2)" (scope := definition)

/-- Simulation. With `μ(i) = ½ sin(7πi/n) + ½` the success probability `e^{μ(i)} · 0.4` of arm
2 reaches `0.4e ≈ 1.087`, and exceeds 1 for about 21.4% of the units (Python mirror), so the stated
model does not exist; `n` is not defined. The caption of the confidence set figure gives the
contrast `(0, −1, 1)` for lines that bound `δ₁ − δ₀`, contrast `(−1, 1, 0)` (nit). -/
paper_not_formalized "Section 3.1, simulation" (severity := minor) (scope := noClaim)

/-- Simulation. `λ₁ = (ρ₁/ρ₀) e^{1.5} λ₀ ≈ 1.12 λ₀` exceeds the thinning rate 2000 on about 23.9% of
`[0, 1]` (first at `t ≈ 0.643`, up to about 2200.5 at `t = 1`), so thinning a rate-2000 process
cannot produce it (Python mirror). -/
paper_not_formalized "Section 4.1, simulation" (severity := minor) (scope := noClaim)

/-- Case study. The caption reads `λ₁(t)/λ₀(t) = e^{δ₁−δ₀}`, but `λᵢ = ρᵢ e^{δᵢ} λ` gives
`(ρ₁/ρ₀) e^{δ₁−δ₀}`: for `ρ = (.8, .2)` and `δ₀ = δ₁`, `1/4` against `1` (Python mirror). Harmless
under equal allocation, which the paper does not state. -/
paper_not_formalized "Section 4.2, case study" (severity := minor) (scope := noClaim)

end Paper
end LindonMalek
end ExperimentLib
