/-
Index of Deng, Li & Lu, "On Post-Selection Inference in A/B Tests" (arXiv:1910.03788v2), by the
paper's numbering. The paper has no numbered theorems; its mathematical content is in Equations
(1)–(14), Remark 1 and displayed claims in §1.2, §2.2, §3.2 and §4.1–§4.3. Each has an alias
pointing to the Lean result that formalizes it; where the printed statement is wrong, the alias
names the counterexample and the repair. `docs/notes/deng-li-lu-proof-check.md` gives the
verdicts.

Prékopa's step in §4.2 (a log-concave prior gives a log-concave marginal) is proved in
`Prekopa.lean` from TauCeti's Prékopa–Leindler inequality, so the variance-reduction claim holds
for every prior with a log-concave density. The Laplace posterior (Eqs. (4)–(8) and the asymptotes
of §3.2) is in `LaplacePosterior.lean`, the CMLE equation in `Cmle.lean`, the repairs of §4.3 for
symmetric log-concave alternatives in `Symmetric.lean`, the plug-in counterexample in `PlugIn.lean`,
and the §3.4 claim about related metrics in `RelatedMetrics.lean`.

Not formalized:
* The Sellke–Bayarri–Berger bound itself (Eq. (14) in its correct direction), cited.
* Existence and uniqueness of the CMLE.
* TARwES, Ghidorah fitting (SURE, EM), §5–§6 (simulations and data).
-/
module

public import ExperimentLib.Papers.DengLiLu.ColdStart
public import ExperimentLib.Papers.DengLiLu.WinnersCurse
public import ExperimentLib.Papers.DengLiLu.Cmle
public import ExperimentLib.Papers.DengLiLu.Laplace
public import ExperimentLib.Papers.DengLiLu.LaplacePosterior
public import ExperimentLib.Papers.DengLiLu.PlugIn
public import ExperimentLib.Papers.DengLiLu.Prekopa
public import ExperimentLib.Papers.DengLiLu.RelatedMetrics
public import ExperimentLib.Papers.DengLiLu.Splitting
public import ExperimentLib.Papers.DengLiLu.Symmetric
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
  source := .latex
  review := .rederivation

/-! ### §1.2 and §2: the winner's curse and existing corrections -/

/-- §1.2: `Δ > μ + 1.65σ/√N` has probability between `0.0494` and `0.0495` (the paper's 5%), and
every such draw, and their mean, overestimates `μ`. -/
@[paper_result "Section 1.2, selection bias" (verdict := asStated)]
alias sec_1_2_illustration := selection_illustration
/-- §1.2, general threshold: `E(Δ − μ | Δ > c) = v φ(c; μ, v)/P(Δ > c) > 0` for every `c`,
with `φ(·; μ, v)` the `Normal(μ, v)` density. -/
@[paper_result "Section 1.2, selection bias" (verdict := asStated)]
alias sec_1_2_threshold := selBias_Ioi
/-- §1.2, winner's curse for a maximum: `E[maxⱼ Δⱼ] ≥ maxⱼ E Δⱼ`. -/
@[paper_result "Section 1.2, selection bias" (verdict := asStated)]
alias sec_1_2_max := integral_sup'_ge

/-- Eq. (1): the CMLE solves it (more generally, any local maximizer of the likelihood given
`|Δ| > K`, and `μ` solves it exactly when the conditional score is zero), and its right side is
`E(Δ − μ | |Δ| > K)`. Here `σ` is the standard deviation of `Δ`, which the rest of the paper writes
`σ/√N`; a notational slip. -/
@[paper_result "Equation (1)" (verdict := asStated) (severity := nit)]
alias eq_1_cmle := cmle_equation
/-- Eq. (1): the selection bias under `|Δ| > K` is positive exactly when `μ > 0`. -/
@[paper_result "Equation (1)" (verdict := asStated) (severity := nit)]
alias eq_1_sign := selBias_abs_gt_pos_iff

/-- Remark 1: Lee & Shen's marginal bias is
`E[(Δ − μ) 1{|Δ| > K}] = v {φ(K; μ, v) − φ(−K; μ, v)}`, with `φ(·; μ, v)` the `Normal(μ, v)`
density. The paper names the quantity and gives no formula. -/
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

/-- Eq. (4): under the Laplace prior with mean `0` and variance `ν²`,
`E(μ | Δ) = w(Δ)(Δ + b) + (1 − w(Δ))(Δ − b)`, with the paper's `b`, `w` and `F`. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4 := postMean_laplace
/-- Eq. (4), a proof step: `e^{λΔ} e^{−((Δ + b)/s)²/2} = e^{−λΔ} e^{−((Δ − b)/s)²/2}` with
`b = λs²`, which cancels the density terms. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_cancel := lap_cancel
/-- Eq. (4): the printed right side is odd in `Δ`, for any positive `F`. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_odd := lapMean_odd

/-- Eq. (5): the posterior variance under the Laplace prior, as printed, with the paper's `F` and
`f`. -/
@[paper_result "Equation (5)" (verdict := asStated)]
alias eq_5 := postVar_laplace

/-- Eq. (6): the weight `w(Δ) = F(Δ)/(F(Δ) + F(−Δ))`, with `F` of Eq. (7). -/
@[paper_result "Equation (6)" (verdict := asStated) (scope := definition)]
alias eq_6 := lapWeight
/-- Eq. (6): `b = √2 σ²/(Nν)`. -/
@[paper_result "Equation (6)" (verdict := asStated) (scope := definition)]
alias eq_6_b := lapB
/-- Eq. (7): `F(Δ) = e^{√2Δ/ν} Φ((−Δ − b)√N/σ)`, with `Φ` the standard Gaussian distribution
function. -/
@[paper_result "Equation (7)" (verdict := asStated) (scope := definition)]
alias eq_7 := lapCdfF
/-- Eq. (8): `f(Δ) = (ν√N/(σ√2)) e^{√2Δ/ν} φ((−Δ − b)√N/σ)`, with `φ` the standard Gaussian
density. -/
@[paper_result "Equation (8)" (verdict := asStated) (scope := definition)]
alias eq_8 := lapDensF

/-- §3.2, bounded bias correction: under the Laplace prior `|E(μ | Δ) − Δ| ≤ b` for every `Δ`, and
`E(μ | Δ)` approaches `Δ − b` as `Δ → ∞` and `Δ + b` as `Δ → −∞`, with `b = √2 σ²/(Nν)`. -/
@[paper_result "Section 3.2, bounded bias correction" (verdict := asStated)]
alias sec_3_2_bounded := postMean_laplace_correction
/-- §3.2, the Gaussian contrast: under `μ ~ Normal(0, τ)`,
`|E(μ | Δ) − Δ| = v/(v + τ) ⋅ |Δ|`, which grows without bound in `|Δ|`. -/
@[paper_result "Section 3.2, bounded bias correction" (verdict := asStated)]
alias sec_3_2_gauss_linear := abs_gauss_correction
/-- §3.2, the Gaussian contrast: the correction `Δ − E(μ | Δ)` exceeds any bound at some `Δ`. -/
@[paper_result "Section 3.2, bounded bias correction" (verdict := asStated)]
alias sec_3_2_gauss_unbounded := gauss_correction_unbounded

/-- Eqs. (9)–(10): the Ghidorah posterior mean is `p_G μ̂_G + p_L μ̂_L`. -/
@[paper_result "Equation (9)" (verdict := asStated)]
alias eq_9 := postMean_and_postVar_ghidorah
/-- Eq. (10): the Ghidorah posterior variance
`p_G V_G + p_L V_L + p_G μ̂_G² + p_L μ̂_L² − E(μ | Δ)²`. -/
@[paper_result "Equation (10)" (verdict := asStated)]
alias eq_10 := postMean_and_postVar_ghidorah

/-- §3.4: the information `Δ₂` adds about `μ₁` need not rise with the movement correlation `r` or
fall with the noise correlation `ρ`. With unit variances the reduction in `Var(μ₁ | Δ₁)` falls from
`1/30` to `0` as `r` goes from `0` to `1/2` at `ρ = 1/2`, and rises from `0` to `81/638` as `ρ` goes
from `0` to `9/10` at `r = 0`. The conditional variance is the jointly normal formula, taken as the
definition. -/
@[paper_result "Section 3.4, related metrics" (verdict := falseCounterexample) (severity := minor)]
alias sec_3_4_counterexample := relatedMetrics_counterexample
/-- §3.4: with unit variances the information gain is `(r − ρ)²/(8 − 2(r + ρ)²)`. -/
@[paper_result "Section 3.4, related metrics" (verdict := falseCounterexample) (severity := minor)]
alias sec_3_4_gain := infoGain_eq

/-! ### §4: variance, splitting and the cold start -/

/-- Eq. (11): the adjusted p-value `2 min{P(μ ≥ 0 | Δ), P(μ ≤ 0 | Δ)}`. -/
@[paper_result "Equation (11)" (verdict := asStated) (severity := remark) (scope := definition)]
alias eq_11 := adjP
/-- Eq. (11) under a zero-inflated prior (Ghidorah, the cold start): the atom at zero is counted
twice, so the adjusted p-value is at least `2 P(H₀ | Δ)`. -/
@[paper_result "Equation (11)" (verdict := asStated) (severity := remark) (scope := definition)]
alias eq_11_lower := adjP_ge
/-- Eq. (11) can exceed one: at least `4/3` for the prior `½ δ₀ + ½ Normal(0, 3)`, `v = 1`,
`Δ = 0`. -/
@[paper_result "Equation (11)" (verdict := asStated) (severity := remark) (scope := definition)]
alias eq_11_exceeds_one := adjP_gt_one

/-- §4.1: `E(Δ_B² | Δ_A) = E(μ² | Δ_A) + E ε_B²` when the split-B noise is independent of
`(μ, Δ_A)` with mean zero. -/
@[paper_result "Section 4.1, second moment" (verdict := asStated)]
alias sec_4_1_second_moment := split_second_moment

/-- §4.2: if the marginal is log-concave at `Δ`, `Var(μ | Δ) ≤ σ²/N`. -/
@[paper_result "Section 4.2, variance reduction" (verdict := asStated)]
alias sec_4_2 := postVar_le_of_logConcave
/-- §4.2: if `l''(Δ) < 0`, then `Var(μ | Δ) < σ²/N`. -/
@[paper_result "Section 4.2, variance reduction" (verdict := asStated)]
alias sec_4_2_strict := postVar_lt_of_deriv2_neg
/-- §4.2, Prékopa's step: a prior with the Prékopa–Leindler property, such as one with a
log-concave density, gives a log-concave marginal. -/
@[paper_result "Section 4.2, variance reduction" (verdict := asStated)]
alias sec_4_2_prekopa := logConcave_marg
/-- §4.2: a prior with a log-concave density gives `Var(μ | Δ) ≤ σ²/N` at every `Δ`. The paper says
"narrower"; the inequality proved is not strict. -/
@[paper_result "Section 4.2, variance reduction" (verdict := asStated)]
alias sec_4_2_logConcavePrior := postVar_le_of_logConcavePrior
/-- §4.2 for PaperLib's log-concave probability measures: `Var(μ | Δ) ≤ σ²/N` at every `Δ`. -/
@[paper_result "Section 4.2, variance reduction" (verdict := asStated)]
alias sec_4_2_isLogConcaveMeasure := postVar_le_of_isLogConcaveMeasure

/-- §4.3: log-concavity does not give `E(μ | Δ, H₁) ≤ Δ`: the log-concave alternative
`Normal(2, 1)` with `v = 1`, `Δ = 1` has posterior mean `3/2`. -/
@[paper_result "Section 4.3, log-concave mean bound" (verdict := corrected) (severity := minor)]
alias sec_4_3_counterexample := logConcave_mean_counterexample
/-- §4.3, repaired: for an alternative that is log-concave and symmetric about zero,
`0 ≤ E(μ | Δ, H₁) ≤ Δ` and `Var(μ | Δ, H₁) ≤ σ²/N` at every `Δ ≥ 0`. -/
@[paper_result "Section 4.3, log-concave mean bound" (verdict := corrected) (severity := minor)]
alias sec_4_3_symmetric := postMean_mem_of_symmetric
/-- §4.3, the exact condition: `E(μ | Δ) ≤ Δ` exactly when the marginal log-likelihood is
non-increasing at `Δ`, `l'(Δ) ≤ 0`. -/
@[paper_result "Section 4.3, log-concave mean bound" (verdict := corrected) (severity := minor)]
alias sec_4_3_repair := postMean_le_iff_deriv_nonpos
/-- §4.3, the variance half, true as printed: `Var(μ | Δ, H₁) ≤ σ²/N` for every log-concave
alternative. -/
@[paper_result "Section 4.3, log-concave mean bound" (verdict := corrected) (severity := minor)]
alias sec_4_3_variance := postVar_le_of_isLogConcaveMeasure
/-- §4.3: for a centred Gaussian alternative, `0 ≤ E(μ | Δ, H₁) ≤ Δ`. -/
@[paper_result "Section 4.3, log-concave mean bound" (verdict := corrected) (severity := minor)]
alias sec_4_3_centred := postMean_le_of_centred

/-- Eq. (12), the equality, true as printed: `E(μ | Δ) = P(H₁ | Δ) E(μ | Δ, H₁)`. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := minor)]
alias eq_12_identity := postMean_null_mixture
/-- Eq. (12), the inequality, is false for the log-concave alternative `Normal(2, 1)` with `v = 1`
and `Δ = 1`: `E(μ | Δ) = (3/2) P(H₁ | Δ) > P(H₁ | Δ) Δ`, whatever the prior weights. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := minor)]
alias eq_12_counterexample := eq12_counterexample
/-- Eq. (12), repaired: `E(μ | Δ) ≤ P(H₁ | Δ) Δ` at every `Δ ≥ 0` for an alternative that is
log-concave and symmetric about zero. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := minor)]
alias eq_12_symmetric := postMean_symmetric_mixture_le
/-- Eq. (12), repaired for any alternative with `E(μ | Δ, H₁) ≤ Δ`, a hypothesis that log-concavity
does not give. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := minor)]
alias eq_12_upper := postMean_null_mixture_le

/-- Eq. (13), first line: `Var(μ | Δ) = w V₁ + w(1 − w) m₁²`. -/
@[paper_result "Equation (13)" (verdict := corrected) (severity := minor)]
alias eq_13_identity := postVar_null_mixture
/-- Eq. (13), repaired: `Var(μ | Δ) ≤ w v + w(1 − w) Δ²` at every `Δ ≥ 0` for an alternative that is
log-concave and symmetric about zero. The authors' R code computes this expression
(`methods/BFBound/bfbound.R`). -/
@[paper_result "Equation (13)" (verdict := corrected) (severity := minor)]
alias eq_13_symmetric := postVar_symmetric_mixture_le
/-- Eq. (13), repaired for any alternative with `Var(μ | Δ, H₁) ≤ v` and `E(μ | Δ, H₁)² ≤ Δ²`:
`Var(μ | Δ) ≤ w v + w(1 − w) Δ²`. -/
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
variance"): the bound on `P(H₁ | Δ)` plugged into Eq. (13) does not bound the variance. For the
alternative `Normal(0, 999999)`, equal prior odds, `v = 1`, and `Δ = 4`, with `z` the two-sided
p-value, `Var(μ | Δ) > 2.8` while the plug-in value is below `1.3`, with Eq. (14) the right way up
or as printed and with Eq. (13) repaired or as printed. -/
@[paper_result "Section 4.3, plug-in of the odds bound" (verdict := falseCounterexample)
  (severity := minor)]
alias sec_4_3_plug_in := plugIn_counterexample

end Paper
end DengLiLu
end ExperimentLib
