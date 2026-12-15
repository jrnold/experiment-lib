/-
Index of Deng, Li & Lu, "On Post-Selection Inference in A/B Tests" (arXiv:1910.03788v2), by the
paper's numbering. The paper has no numbered theorems; its mathematical content is in Equations
(1)–(14), Remark 1 and displayed claims in §1.2, §2.2, §3.2 and §4.1–§4.3. Each has an alias
pointing to the Lean result that formalizes it; where the printed statement is wrong, the alias
names the counterexample and the repair. `docs/notes/deng-li-lu-proof-check.md` gives the
verdicts.

Prékopa's step in §4.2 (a log-concave prior gives a log-concave marginal) is proved in
`Prekopa.lean` from TauCeti's Prékopa–Leindler inequality, so the variance-reduction claim holds
for every prior with a log-concave density.

Not formalized:
* Eq. (5) (Laplace posterior variance) and the claim that Eq. (4) is the Laplace posterior mean:
  checked by hand (via Tweedie's formula) and by quadrature in `tests/test_exact_deng_li_lu.py`.
  Lean proves the cancellation identity behind Eq. (4) and its bounded-correction property.
* Eq. (8) (the auxiliary `f(Δ)`, used only in Eq. (5)).
* The Sellke–Bayarri–Berger bound itself (Eq. (14) in its correct direction), cited.
* TARwES, Ghidorah fitting (SURE, EM), §5–§6 (simulations and data).
-/
module

public import ExperimentLib.Papers.DengLiLu.ColdStart
public import ExperimentLib.Papers.DengLiLu.WinnersCurse
public import ExperimentLib.Papers.DengLiLu.Laplace
public import ExperimentLib.Papers.DengLiLu.Prekopa
public import ExperimentLib.Papers.DengLiLu.Splitting
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace DengLiLu
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "On Post-Selection Inference in A/B Tests"
  authors := ["Alex Deng", "Yicheng Li", "Jiannan Lu"]
  arxiv := "1910.03788"
  arxivVersion := 2
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := ["JRN-681"]
  note := "docs/notes/deng-li-lu-proof-check.md"
  folders := ["ExperimentLib/Papers/DengLiLu"]

/-! ### §1.2 and §2: the winner's curse and existing corrections -/

/-- §1.2: reporting only `Δ > μ + 1.65σ/√N` overestimates `μ`, draw by draw and on average. -/
@[paper_result "Section 1.2, selection bias" (verdict := asStated)]
alias sec_1_2_illustration := selBias_illustration
/-- §1.2, general threshold: `E(Δ − μ | Δ > c) = v φ(c)/P(Δ > c) > 0` for every `c`. -/
@[paper_result "Section 1.2, selection bias" (verdict := asStated)]
alias sec_1_2_threshold := selBias_Ioi
/-- §1.2, winner's curse for a maximum: `E[maxⱼ Δⱼ] ≥ maxⱼ E Δⱼ`. -/
@[paper_result "Section 1.2, selection bias" (verdict := asStated)]
alias sec_1_2_max := integral_sup'_ge

/-- Eq. (1): the right side is `E(Δ − μ | |Δ| > K)`, with `σ` the standard deviation of `Δ`
(the paper's `σ/√N`; a notational slip). -/
@[paper_result "Equation (1)" (verdict := asStated) (severity := nit)]
alias eq_1_cmle := selBias_abs_gt_eq
/-- Eq. (1): the selection bias under `|Δ| > K` is positive exactly when `μ > 0`. -/
@[paper_result "Equation (1)" (verdict := asStated) (severity := nit)]
alias eq_1_sign := selBias_abs_gt_pos_iff

/-- Remark 1: Lee & Shen's marginal bias `E[(Δ − μ) 1{|Δ| > K}] = v {φ(K) − φ(−K)}`. -/
@[paper_result "Remark 1" (verdict := asStated)]
alias remark_1_marginal := selBiasMarg_abs_gt_eq

/-- §2.2: with split-B noise independent of `Δ_A` and mean zero, `E(Δ_B | Δ_A) = E(μ | Δ_A)`. -/
@[paper_result "Section 2.2, experiment splitting" (verdict := asStated)]
alias sec_2_2_split := split_mean

/-- Eq. (2), Tweedie's formula, mean: `E(μ | Δ) = Δ + v l'(Δ)`, for any finite prior. -/
@[paper_result "Equation (2)" (verdict := asStated)]
alias eq_2_mean := tweedie_mean
/-- Eq. (2), Tweedie's formula, variance: `Var(μ | Δ) = v {1 + v l''(Δ)}`. -/
@[paper_result "Equation (2)" (verdict := asStated)]
alias eq_2_var := tweedie_var

/-- Eq. (3): under `μ ~ Normal(0, τ)`, `E(μ | Δ) = τ/(v + τ) ⋅ Δ`. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3_js := postMean_gaussianReal
/-- Eq. (3), the full conjugate posterior: mean `(τΔ + v m₀)/(τ + v)`. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3_mean := postMean_gauss
/-- Eq. (3), the full conjugate posterior: variance `τv/(τ + v)`. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3_var := postVar_gauss

/-! ### §3: the Laplace prior and Ghidorah -/

/-- Eq. (4): the two Mills-ratio terms of the truncated-normal posterior cancel,
`e^{λΔ} φ((Δ + b)/s) = e^{−λΔ} φ((Δ − b)/s)`; the closed form itself is checked numerically. -/
@[paper_result "Equation (4)" (verdict := partialProof)]
alias eq_4_cancel := lap_cancel
/-- Eq. (4): the printed formula is odd in `Δ`. -/
@[paper_result "Equation (4)" (verdict := partialProof)]
alias eq_4_odd := lapMean_odd

/-- Eqs. (6)–(7): the weight `w(Δ) = F(Δ)/(F(Δ) + F(−Δ))`. -/
@[paper_result "Equation (6)" (verdict := asStated)]
alias eq_6 := lapW
/-- Eq. (7): `F(Δ) = e^{√2Δ/ν} Φ((−Δ − b)√N/σ)`. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7 := lapF

/-- §3.2, bounded bias correction: `|E(μ | Δ) − Δ| ≤ b` for the Laplace formula (the limit
`Δ − b` is checked numerically only). -/
@[paper_result "Section 3.2, bounded bias correction" (verdict := partialProof)]
alias sec_3_2_bounded := lapMean_bounded
/-- §3.2, the Gaussian contrast: `Δ − E(μ | Δ) = v/(τ + v) ⋅ Δ` is unbounded. -/
@[paper_result "Section 3.2, bounded bias correction" (verdict := partialProof)]
alias sec_3_2_gauss_unbounded := gauss_correction_unbounded

/-- Eqs. (9)–(10): the Ghidorah posterior mean is `p_G μ̂_G + p_L μ̂_L`. -/
@[paper_result "Equation (9)" (verdict := asStated)]
alias eq_9 := postMean_and_postVar_ghidorah
/-- Eq. (10): the Ghidorah posterior variance
`p_G V_G + p_L V_L + p_G μ̂_G² + p_L μ̂_L² − E(μ | Δ)²`. -/
@[paper_result "Equation (10)" (verdict := asStated)]
alias eq_10 := postMean_and_postVar_ghidorah

/-! ### §4: variance, splitting and the cold start -/

/-- Eq. (11): the adjusted p-value `2 min{P(μ ≥ 0 | Δ), P(μ ≤ 0 | Δ)}`. -/
@[paper_result "Equation (11)" (verdict := asStated) (severity := remark)]
alias eq_11 := adjP
/-- Eq. (11) under a zero-inflated prior (Ghidorah, the cold start): the atom at zero is counted
twice, so the adjusted p-value is at least `2 P(H₀ | Δ)`. -/
@[paper_result "Equation (11)" (verdict := asStated) (severity := remark)]
alias eq_11_lower := adjP_ge
/-- Eq. (11) can exceed one: at least `4/3` for the prior `½ δ₀ + ½ Normal(0, 3)`, `v = 1`,
`Δ = 0`. -/
@[paper_result "Equation (11)" (verdict := asStated) (severity := remark)]
alias eq_11_exceeds_one := adjP_gt_one

/-- §4.1: `E(Δ_B² | Δ_A) = E(μ² | Δ_A) + E ε_B²` when the split-B noise is independent of
`(μ, Δ_A)` with mean zero. -/
@[paper_result "Section 4.1, second moment" (verdict := asStated)]
alias sec_4_1_second_moment := split_second_moment

/-- §4.2: if the marginal is log-concave at `Δ`, `Var(μ | Δ) ≤ σ²/N`. -/
@[paper_result "Section 4.2, variance reduction" (verdict := asStated)]
alias sec_4_2 := postVar_le_of_logConcave
/-- §4.2, Prékopa's step: a prior with the Prékopa–Leindler property, such as one with a
log-concave density, gives a log-concave marginal. -/
@[paper_result "Section 4.2, variance reduction" (verdict := asStated)]
alias sec_4_2_prekopa := logConcave_marg
/-- §4.2 as stated: a prior with a log-concave density gives `Var(μ | Δ) ≤ σ²/N` at every `Δ`. -/
@[paper_result "Section 4.2, variance reduction" (verdict := asStated)]
alias sec_4_2_logConcavePrior := postVar_le_of_logConcavePrior
/-- §4.2 for PaperLib's log-concave probability measures: `Var(μ | Δ) ≤ σ²/N` at every `Δ`. -/
@[paper_result "Section 4.2, variance reduction" (verdict := asStated)]
alias sec_4_2_isLogConcaveMeasure := postVar_le_of_isLogConcaveMeasure

/-- §4.3: "because of log-concavity, `E(μ | Δ, H₁) ≤ Δ`" needs the alternative centred at zero;
`Normal(2, 1)` with `v = 1`, `Δ = 1` gives `3/2`. -/
@[paper_result "Section 4.3, log-concave mean bound" (verdict := corrected) (severity := minor)]
alias sec_4_3_counterexample := postMean_gt_of_shifted
/-- §4.3, repair: `E(μ | Δ) ≤ Δ` exactly when the marginal log-likelihood is non-increasing at
`Δ`, `l'(Δ) ≤ 0` (true at `Δ > 0` for an alternative symmetric and unimodal about zero). -/
@[paper_result "Section 4.3, log-concave mean bound" (verdict := corrected) (severity := minor)]
alias sec_4_3_repair := postMean_le_iff_deriv_nonpos
/-- §4.3: for a centred Gaussian alternative the bound holds, `0 ≤ E(μ | Δ, H₁) ≤ Δ`. -/
@[paper_result "Section 4.3, log-concave mean bound" (verdict := corrected) (severity := minor)]
alias sec_4_3_centred := postMean_le_of_centred

/-- Eq. (12): `E(μ | Δ) = P(H₁ | Δ) E(μ | Δ, H₁)`. -/
@[paper_result "Equation (12)" (verdict := asStated)]
alias eq_12_identity := postMean_null_mixture
/-- Eq. (12): `E(μ | Δ) ≤ P(H₁ | Δ) Δ` when `E(μ | Δ, H₁) ≤ Δ`. -/
@[paper_result "Equation (12)" (verdict := asStated)]
alias eq_12_upper := postMean_null_mixture_le

/-- Eq. (13), first line: `Var(μ | Δ) = w V₁ + w(1 − w) m₁²`. -/
@[paper_result "Equation (13)" (verdict := corrected) (severity := minor)]
alias eq_13_identity := postVar_null_mixture
/-- Eq. (13), repaired bound `w v + w(1 − w) Δ²` (what the authors' R code computes,
`methods/BFBound/bfbound.R`). -/
@[paper_result "Equation (13)" (verdict := corrected) (severity := minor)]
alias eq_13_repair := postVar_null_mixture_le
/-- Eq. (13): the printed `w v + w³(1 − w) Δ²` is `3/2` but `Var(μ | Δ) = 21/8` for the
alternative `Normal(0, 3)`, `v = 1`, `Δ = 4`, `w = 1/2`. -/
@[paper_result "Equation (13)" (verdict := corrected) (severity := minor)]
alias eq_13_printed_fails := printedVarBound_counterexample

/-- Eq. (14) is inverted: printed, posterior odds of `H₁` are at most prior odds times
`−e z log z ≤ 1`; for the alternative `Normal(0, 3)`, `v = 1`, `Δ = 4` they are `e⁶/2`. The
authors' R code divides by `−e z log z`. -/
@[paper_result "Equation (14)" (verdict := falseCounterexample) (severity := minor)]
alias eq_14_counterexample := postOdds_gt_printed_sbb_bound

/-- §4.3, the sentence after Eq. (14) ("we then use this to bound both posterior mean and
variance"): an upper bound for `P(H₁ | Δ)` plugged into Eq. (13) does not bound the variance,
since `w v + w(1 − w) Δ²` is not monotone in `w`. Here `w = 1/2 ≤ w̄ = 1` and the plug-in value
`1` is below `Var(μ | Δ) = 21/8`; the case with the Sellke–Bayarri–Berger value of `w̄`
(`Var = 3.76` against `1.02`) is checked numerically in the Python mirror. The mean bound,
Eq. (12), is monotone in `w` and unaffected. -/
@[paper_result "Section 4.3, plug-in of the odds bound" (verdict := falseCounterexample)
  (severity := minor)]
alias sec_4_3_plug_in := varBound_not_mono

/-- Eq. (5), the Laplace posterior variance: checked by hand through Tweedie's formula and by
quadrature in the Python mirror; the truncated Gaussian integrals are not formalized. -/
paper_not_formalized "Equation (5)"

/-- Eq. (8) defines the auxiliary `f(Δ)` used only in Eq. (5). -/
paper_not_formalized "Equation (8)"

end Paper
end DengLiLu
end ExperimentLib
