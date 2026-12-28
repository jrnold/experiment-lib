/-
Index of Wald, "Sequential tests of statistical hypotheses" (Annals of Mathematical Statistics
16(2), 117–186, 1945), by the paper's numbering: equations (1.1), (3.1)–(3.77), (4.1)–(4.89),
(5.1)–(5.37) and (6.1)–(6.26), Lemmas 1 and 2 and the Theorem of §4.7, and Tables 1–3, grouped
into the blocks the paper argues in. `docs/notes/wald-1945-proof-check.md` gives the verdicts.

Setting: observations `X 0, X 1, …` on a measurable space with two laws `P₀`, `P₁`. A
log-likelihood-ratio process `L` (`IsLogLRProcess`) gives `dP₁ = e^{L n} dP₀` on events decided
by the first `n` observations, so the joint densities vanish together; the i.i.d.
case is `isLogLRProcess_walk` / `iid_isLogLRProcess`. The SPRT continues while `L n ∈ (a, b)`
with `a = log B < 0 < b = log A`.

Wald lets either density vanish (p. 127). The error bounds of §3.2, §3.3 and §6.1 are therefore
proved for joint densities that may be zero (`DensitySPRT.lean`, `Densities.lean`); those aliases
carry the verdicts. The forms with a log-likelihood ratio cover densities that vanish together, and
are Wald's test when `B < 1 < A`.

Not formalized: the approximations that neglect the excess over the boundaries ((3.35)-type
approximations, (4.8), (4.36)–(4.52), (5.11), (5.14), (5.23)–(5.25), (5.34)–(5.36)); the normal
approximations of §4.5–§4.6 ((4.59)–(4.62), (4.67)–(4.70)) and Tables 1–3, checked numerically
in `tests/test_exact_wald_1945.py`; and the outline of §6 beyond the mixture
test of §6.1 ((6.1)–(6.5)) and the one-coordinate example (6.15).
-/
module

public import ExperimentLib.Papers.Wald1945.Model
public import ExperimentLib.Papers.Wald1945.Counterexamples
public import ExperimentLib.Papers.Wald1945.Examples
public import ExperimentLib.Papers.Wald1945.Mixture
public import ExperimentLib.Papers.Wald1945.Densities
public import ExperimentLib.Papers.Wald1945.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex
public import PaperLib.Statistics.Sequential.LikelihoodRatioTest
public import PaperLib.Statistics.Sequential.InformationBound

@[expose] public section

namespace ExperimentLib
namespace Wald1945
namespace Paper

open ExperimentLib.ResultsIndex
open ExperimentLib.Probability.StoppingRule
open ExperimentLib.Statistics.Sequential

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Sequential tests of statistical hypotheses"
  authors := ["Abraham Wald"]
  arxiv := ""
  arxivVersion := 0
  venue := some "Annals of Mathematical Statistics 16(2), 117–186 (1945)"
  doi := some "10.1214/aoms/1177731118"
  license := "IMS copyright (free to read on Project Euclid; no open licence)"
  formalPapers := .ineligible
  linear := ["JRN-707"]
  note := "docs/notes/wald-1945-proof-check.md"
  folders := ["ExperimentLib/Papers/Wald1945"]
  source := .ocr
  review := .rederivation

/-! ### §1–§2: the current test and sequential tests in general -/

/-- Eq. (1.1) and §2: the current (fixed-sample) test and the general notion of a sequential
test (a stopping rule with a decision), with error probabilities and expected sample size.
Definitions only; a sequential test here is a `StoppingRule` with a decision event. -/
paper_not_formalized "Equation (1.1)" (scope := definition)

/-! ### §3.1–§3.3: the SPRT and Wald's error bounds -/

/-- Eqs. (3.8)–(3.10): Wald's test on the ratio itself. It looks at `m = 1, 2, …`, continues while
the ratio is in `(B, A)`, and accepts `H₁` on this event (`densityAcceptZero` for `H₀`). The ratio
is `densityRatio`, with the convention that it is `1` when both densities vanish (p. 127). -/
@[paper_result "Equations (3.1)–(3.10)" (verdict := asStated) (scope := definition)]
alias eq_3_8_10_density := densityAcceptOne
/-- Eqs. (3.1)–(3.10): the SPRT with thresholds `B < 1 < A`, on the log scale
`a = log B < 0 < b = log A`. -/
@[paper_result "Equations (3.1)–(3.10)" (verdict := asStated) (scope := definition)]
alias eq_3_1_10 := sprt
/-- Eqs. (3.1)–(3.3): for i.i.d. observations, `log(p₁ₙ/p₀ₙ) = ∑ zᵢ`. -/
@[paper_result "Equations (3.1)–(3.10)" (verdict := asStated) (scope := definition)]
alias eq_3_1_10_iid := isLogLRProcess_walk

/-- Eq. (3.11): the SPRT terminates with probability one (Wald cites his 1944 Lemma 1). It needs
`P(z ≠ 0) > 0`, that is `f₀ ≠ f₁`, which is implicit in testing two distinct hypotheses; Wald
states `var z ≠ 0` only in §3.4. -/
@[paper_result "Equation (3.11)" (verdict := asStated) (severity := remark) (scope := cited)]
alias eq_3_11 := measure_exit_eq_top
/-- Eq. (3.11) in the strong form behind Wald's citation (Stein's lemma): every moment of `N` is
finite. -/
@[paper_result "Equation (3.11)" (verdict := asStated) (severity := remark) (scope := cited)]
alias eq_3_11_moments := lintegral_exit_pow_ne_top
/-- Eq. (3.11), strongest form: `N` has a finite exponential moment. -/
@[paper_result "Equation (3.11)" (verdict := asStated) (severity := remark) (scope := cited)]
alias eq_3_11_exp := exists_lintegral_exit_exp_ne_top
/-- Eq. (3.11) in PaperLib's form (Stein's block argument) for the log-SPRT on a partial-sum
process of real i.i.d. increments; `eq_3_11` and its moment forms are derived from it. -/
@[paper_result "Equation (3.11)" (verdict := asStated) (severity := remark) (scope := cited)]
alias eq_3_11_paperlib := ProbabilityTheory.measure_logSprtStoppingTime_lt_top_eq_one
/-- Eq. (3.11) fails when `f₀ = f₁`: the walk is identically `0` and `P(N = ∞) = 1`. -/
@[paper_result "Equation (3.11)" (verdict := asStated) (severity := remark) (scope := cited)]
alias eq_3_11_counterexample := bernoulli_sprt_eq_never_stops

/-- Eq. (3.12): `P₁(accept H₁) ≥ A · P₀(accept H₁)`, for joint densities that may vanish. For
independent observations the joint densities are products (`iid_hasJointDensities`). -/
@[paper_result "Equation (3.12)" (verdict := asStated)]
alias eq_3_12_density := density_accept_one_le
/-- Eq. (3.12) for a real log-likelihood ratio (densities that vanish together). -/
@[paper_result "Equation (3.12)" (verdict := asStated)]
alias eq_3_12 := sprt_accept_one_le

/-- Eq. (3.13): `P₁(accept H₀) ≤ B · P₀(accept H₀)`, for joint densities that may vanish. -/
@[paper_result "Equation (3.13)" (verdict := asStated)]
alias eq_3_13_density := density_accept_zero_le
/-- Eq. (3.13) for a real log-likelihood ratio (densities that vanish together). -/
@[paper_result "Equation (3.13)" (verdict := asStated)]
alias eq_3_13 := sprt_accept_zero_le

/-- Eqs. (3.14)–(3.21): `A α ≤ 1 - β` and `β ≤ B(1 - α)`, for joint densities that may vanish;
(3.18)–(3.21) are rearrangements. Wald assumes termination; it is not needed. -/
@[paper_result "Equations (3.14)–(3.21)" (verdict := asStated)]
alias eq_3_14_21_density := density_error_bounds
/-- Eq. (3.15): if the test terminates almost surely, the two decisions have total probability one,
for joint densities that may vanish. -/
@[paper_result "Equations (3.14)–(3.21)" (verdict := asStated)]
alias eq_3_15_density := measureReal_densityAccept_add_eq_one
/-- Eqs. (3.14)–(3.21) for a real log-likelihood ratio (densities that vanish together). Derived
from PaperLib's `wald_sprt_reject_bounds` and `wald_sprt_accept_bounds`, which show that
termination is not needed. -/
@[paper_result "Equations (3.14)–(3.21)" (verdict := asStated)]
alias eq_3_14_21 := sprt_error_bounds
/-- Eq. (3.15) for a real log-likelihood ratio. -/
@[paper_result "Equations (3.14)–(3.21)" (verdict := asStated)]
alias eq_3_15 := measureReal_acceptZero_add_acceptOne

/-- Eqs. (3.18), (3.20) in PaperLib's form, for a likelihood-ratio process `L` (not its log):
`P₀(reject) ≤ (1 - P₁(accept))/B ≤ 1/B`. PaperLib's thresholds are named the other way round from
Wald's: it requires `A < B`, with its `A` Wald's `B` and its `B` Wald's `A`. -/
@[paper_result "Equations (3.14)–(3.21)" (verdict := asStated)]
alias eq_3_12_paperlib := ProbabilityTheory.wald_sprt_reject_bounds
/-- Eqs. (3.19), (3.21) in PaperLib's form: `P₁(accept) ≤ A (1 - P₀(reject)) ≤ A`. PaperLib's
`A < B` are Wald's `B < A`: its `A` is Wald's `B`. -/
@[paper_result "Equations (3.14)–(3.21)" (verdict := asStated)]
alias eq_3_13_paperlib := ProbabilityTheory.wald_sprt_accept_bounds

/-- §3.2, dependent observations: the bounds (3.18), (3.19) for any joint densities, which may
vanish, without independence. Wald assumes termination (3.11); it is not needed. His claim that
(3.11) holds for dependent observations "under very general conditions" is not a theorem. -/
@[paper_result "Section 3.2, dependent observations" (verdict := asStated) (severity := remark)]
alias sec_3_2_density := density_error_bounds
/-- §3.2, dependent observations, for a real log-likelihood ratio (densities that vanish
together). -/
@[paper_result "Section 3.2, dependent observations" (verdict := asStated) (severity := remark)]
alias sec_3_2_dependent := sprt_error_bounds'
/-- §3.2, the step behind the bounds: the change of measure at the stopping time, for any
log-likelihood-ratio process and any decision event. -/
@[paper_result "Section 3.2, dependent observations" (verdict := asStated) (severity := remark)]
alias sec_3_2_change_of_measure := IsLogLRProcess.measure_stoppedEvent

/-- Eqs. (3.22)–(3.23): the lines `Aα = 1 - β` and `β = B(1 - α)` bounding the feasible
`(α, β)` region of Fig. 1. Elementary plane geometry, equivalent to (3.18)–(3.19). -/
paper_not_formalized "Equations (3.22)–(3.23)"

/-- Eqs. (3.24)–(3.25) presuppose thresholds `A(α, β)`, `B(α, β)` giving errors exactly
`α`, `β`. For discrete `z` the error probabilities move in jumps as `A`, `B` vary, so exact
thresholds need not exist (checked in the Python mirror for a Bernoulli SPRT); the inequalities
hold for any thresholds that do attain `(α, β)`. -/
paper_not_formalized "Equations (3.24)–(3.25)" (severity := remark)

/-- Eqs. (3.26)–(3.30): the SPRT with `A = (1-β)/α`, `B = β/(1-α)` has error probabilities
`α'`, `β'` with `α'/(1-β') ≤ α/(1-β)`, `β'/(1-α') ≤ β/(1-α)`, `α' ≤ α/(1-β)`, `β' ≤ β/(1-α)` and
`α' + β' ≤ α + β`; hence at most one error can exceed its nominal value. The joint densities may
vanish. -/
@[paper_result "Equations (3.26)–(3.30)" (verdict := asStated)]
alias eq_3_26_30_density := density_errors_le_of_wald_thresholds
/-- Eqs. (3.26)–(3.30) for a real log-likelihood ratio (densities that vanish together). -/
@[paper_result "Equations (3.26)–(3.30)" (verdict := asStated)]
alias eq_3_26_30 := sprt_errors_le_of_wald_thresholds
/-- Eqs. (3.26)–(3.30), the algebra: if numbers `α'`, `β'` satisfy (3.18), (3.19) at
`A = (1-β)/α`, `B = β/(1-α)`, then `α' ≤ α/(1-β)`, `β' ≤ β/(1-α)`, and `α' + β' ≤ α + β`. -/
@[paper_result "Equations (3.26)–(3.30)" (verdict := asStated)]
alias eq_3_26_30_algebra := errors_le_of_wald_thresholds
/-- §3.3: `α + β < 1` gives `log B < 0 < log A`. -/
@[paper_result "Equations (3.26)–(3.30)" (verdict := asStated)]
alias eq_3_26_30_thresholds := wald_thresholds_log
/-- §3.3: wider thresholds only lengthen the test (pointwise), the monotonicity behind Wald's
remarks on using `a(α, β)`, `b(α, β)` in place of the exact thresholds (§3.3, §4.3). -/
@[paper_result "Equations (3.26)–(3.30)" (verdict := asStated)]
alias eq_3_26_30_mono := exitRule_stopTime_mono

/-- §3.3, practical claims: that `α'`, `β'` are "very nearly" `α`, `β` when `f₁` is near `f₀`,
and that the inequalities (3.24)–(3.25) are strict only through the discreteness of `n`.
Heuristic; no precise statement. -/
paper_not_formalized "Section 3.3, practical claims" (severity := remark) (scope := imprecise)

/-! ### §3.4–§3.5: the operating characteristic -/

/-- Eqs. (3.31)–(3.34): the fundamental identity `E[e^{h Z_N}] = 1` at the root `h` of
`E e^{hz} = 1`, split over the two decisions (the OC equation (3.33)). -/
@[paper_result "Equations (3.31)–(3.34)" (verdict := asStated)]
alias eq_3_31_34 := oc_identity
/-- Eq. (3.32) at the stopping time: `E[e^{tZ_N}/φ(t)^N] = 1` for `φ(t) ≥ 1`; at `φ(t) = 1` this
is `E e^{Z_N t} = 1`. -/
@[paper_result "Equations (3.31)–(3.34)" (verdict := asStated)]
alias eq_3_32 := lintegral_exp_walk_stopped

/-- Eqs. (3.35)–(3.44), partly. `oc_bounds_of_identity` is the algebra from the brackets
`ηB^h ≤ E* ≤ B^h` and `A^h ≤ E** ≤ δA^h` ((3.40), (3.41)) to the bound (3.42) on `γ`, for
`h > 0`; the brackets are hypotheses there. `oc_identity` proves the SPRT-level identity (3.33)
and the outer halves `E* ≤ B^h`, `E** ≥ A^h`. Missing: the inner halves of (3.40)–(3.41), through
the `δ`, `η` of (3.38)–(3.39) (the bounds of `deltaValues`, `etaValues`), so (3.42) is not proved
for the SPRT itself, and the `h < 0` case (3.44) is not stated (it is checked in the Python mirror
against exact dynamic programming). -/
@[paper_result "Equations (3.35)–(3.44)" (verdict := partialProof)]
alias eq_3_35_44 := oc_bounds_of_identity

/-- Eqs. (3.36)–(3.37), cited from Wald (1944), partly: the outer halves `E* ≤ B^h` and
`A^h ≤ E**` for `h ≥ 0`, unnormalized (integrals over the two decision events). The inner halves,
through `η` and `δ`, are not proved; (3.35)–(3.44) takes them as hypotheses. -/
@[paper_result "Equations (3.36)–(3.37)" (verdict := partialProof) (scope := cited)]
alias eq_3_36_37 := oc_identity

/-- Eqs. (3.45)–(3.48): the exact OC when `z` lives on a lattice `{kd}` and `log A`, `log B`
are multiples of `d`. Checked in Python against dynamic programming for a Bernoulli SPRT. -/
paper_not_formalized "Equations (3.45)–(3.48)"

/-- Eqs. (3.49)–(3.50): for the binomial and `h > 0`, the least upper bound `δ` (3.39) is
`(p₁/p₀)^h` and the greatest lower bound `η` (3.38) is `(q₁/q₀)^h`, under any true `p` in
`(0, 1)`. -/
@[paper_result "Equations (3.49)–(3.52)" (verdict := asStated)]
alias eq_3_49_50 := bernoulli_delta_eta_of_pos
/-- Eqs. (3.51)–(3.52): for `h < 0` the two values change places. -/
@[paper_result "Equations (3.49)–(3.52)" (verdict := asStated)]
alias eq_3_51_52 := bernoulli_delta_eta_of_neg
/-- Eqs. (3.49)–(3.52), the first step: `z > 0` exactly on a success. -/
@[paper_result "Equations (3.49)–(3.52)" (verdict := asStated)]
alias eq_3_49_52_sign := bernoulliLLR_pos_iff

/-- Eqs. (3.53)–(3.57): for normal observations the mgf of `z` is (3.56) and its root is
`h = -θ/Δ` (3.57). -/
@[paper_result "Equations (3.53)–(3.57)" (verdict := asStated)]
alias eq_3_56 := integral_exp_normalLLR
/-- Eq. (3.57) (and (5.37)): the root `h = (θ₁ + θ₀ - 2θ)/(θ₁ - θ₀)`. -/
@[paper_result "Equations (3.53)–(3.57)" (verdict := asStated)]
alias eq_3_57 := integral_exp_normalLLR_root

/-- Eqs. (3.58)–(3.77): `δ`, `η` for the normal case via Mills' ratio and Birnbaum's
inequality. The monotonicity (3.70) and the bound (3.71)–(3.72) are checked numerically in
Python; (3.77) `δ = G(-λ)/G(λ)` reproduces. -/
paper_not_formalized "Equations (3.58)–(3.77)"

/-! ### §4.1–§4.2: the expected sample size -/

/-- Eqs. (4.1)–(4.5): Wald's identity `E Z_N = E N · E z`. The conclusion (4.4) is right, but the
proof of (4.3) uses `|Z'_N| < 2(log A + |log B|)` for `n > N`, which fails: the stopped walk
overshoots by an unbounded amount (`overshoot_counterexample`). The Lean proof is PaperLib's
optional stopping argument with a uniform conditional `L¹` bound on the increments
(`integral_stoppedValue_partialSumProcess_of_indep`). Needs `E N < ∞` (Stein's lemma). -/
@[paper_result "Equations (4.1)–(4.5)" (verdict := asStated) (severity := moderate)]
alias eq_4_4 := integral_stoppedSum
/-- Eq. (4.4) in PaperLib's i.i.d. form, for real observations stopped on their own prefix
filtration; `eq_4_4` applies its general-filtration form to `z(X k)`. -/
@[paper_result "Equations (4.1)–(4.5)" (verdict := asStated) (severity := moderate)]
alias eq_4_4_paperlib := ProbabilityTheory.integral_stoppedValue_partialSumProcess_of_iIndepFun
/-- The bound `|Z'_n| < 2(log A + |log B|)` used to prove (4.3) fails on a path. A step of the
proof, not (4.3) or (4.4). -/
@[paper_result "Equations (4.1)–(4.5)" (verdict := asStated) (severity := moderate)]
alias eq_4_3_counterexample := overshoot_counterexample

/-- Eqs. (4.6)–(4.7): `E N · E z = E[Z_N; accept H₀] + E[Z_N; accept H₁]`, with the
one-sided bounds `E*Z_N ≤ log B` and `E**Z_N ≥ log A`. -/
@[paper_result "Equations (4.6)–(4.7)" (verdict := asStated)]
alias eq_4_6_7 := asn_identity

/-- Eq. (4.8): the ASN approximation that neglects the excess. An approximation, not a
theorem. -/
paper_not_formalized "Equation (4.8)" (scope := imprecise)

/-- Eqs. (4.9)–(4.14): bounds on `E*Z_N`, `E**Z_N` via the largest expected overshoots `ξ`,
`ξ'`. Proved for bounded increments (`ξ ≤ sup z`, `ξ' ≥ inf z`), which covers the binomial
case where `ξ = log(p₁/p₀)` exactly; the general conditional-overshoot form (4.11)–(4.12) is
not formalized. -/
@[paper_result "Equations (4.9)–(4.14)" (verdict := partialProof)]
alias eq_4_9_14 := asn_bounds
/-- (4.11): with increments at most `M`, `Z_N < log A + M` on acceptance of `H₁`. -/
@[paper_result "Equations (4.9)–(4.14)" (verdict := partialProof)]
alias eq_4_11 := walk_stopIndex_lt_add

/-- Eqs. (4.15)–(4.16): for the binomial, `ξ = max_r E(z - r | z ≥ r) = log(p₁/p₀)` and
`ξ' = min_r E(z + r | z + r ≤ 0) = log(q₁/q₀)`, both attained at `r = 0`, under any true `p` in
`(0, 1)`. -/
@[paper_result "Equations (4.15)–(4.16)" (verdict := asStated)]
alias eq_4_15_16 := bernoulli_xi_eq
/-- Eqs. (4.15)–(4.16), the first step: `z > 0` exactly on a success. -/
@[paper_result "Equations (4.15)–(4.16)" (verdict := asStated)]
alias eq_4_15_16_sign := bernoulliLLR_pos_iff

/-- Eqs. (4.17)–(4.24): `ξ`, `ξ'` for the normal case. The closed forms (4.18), (4.22) are
checked numerically in Python; the monotonicity in `r` rests on (3.70). -/
paper_not_formalized "Equations (4.17)–(4.24)"

/-! ### §4.3: comparison with the current test -/

/-- Eqs. (4.25)–(4.34): the sample size `n(α, β) = ((λ₁ - λ₀)/(θ₁ - θ₀))²` of the current
normal test and the approximate ASN (4.31)–(4.32) of the SPRT. (4.30), (4.33), (4.34) are
checked in Python; (4.31)–(4.32) are approximations. -/
paper_not_formalized "Equations (4.25)–(4.34)"

/-- Table 1: average percentage saving of the SPRT over the current test. Reproduced in Python
from (4.30)–(4.32) (all 25 cells of panel A to the printed integer). -/
paper_not_formalized "Table 1" (scope := numerical)

/-! ### §4.4: the distribution of `n` -/

/-- Eq. (4.35), real `t` only: the fundamental identity for real `t` with `φ(t) ≥ 1`. The paper
states it for complex `t` with `|φ(t)| ≥ 1`, and (4.36)–(4.38) use the complex form. -/
@[paper_result "Equation (4.35)" (verdict := partialProof) (scope := cited)]
alias eq_4_35 := lintegral_exp_walk_stopped

/-- Eq. (4.39): for normal `z` the root is `h = -2 E z / σ²`. -/
@[paper_result "Equation (4.39)" (verdict := asStated)]
alias eq_4_39 := normal_mgf_root

/-- Eqs. (4.36)–(4.52) other than (4.39): the characteristic function and distribution of `n`
neglecting the excess, from Wald (1944). Approximations; the linear-system solutions
(4.41)–(4.43) are checked in Python. -/
paper_not_formalized "Equations (4.36)–(4.52)"

/-! ### §4.5–§4.6: termination within `n₀` and truncation -/

/-- Eqs. (4.53)–(4.55): `P(Z_{n₀} ∉ (log B, log A)) ≤ P(n ≤ n₀)`. -/
@[paper_result "Equations (4.53)–(4.55)" (verdict := asStated)]
alias eq_4_55 := measure_walk_not_mem_le
/-- Eq. (4.55), pointwise. -/
@[paper_result "Equations (4.53)–(4.55)" (verdict := asStated)]
alias eq_4_55_pointwise := stopTime_le_of_walk_not_mem

/-- Eqs. (4.56)–(4.62) and Table 2: normal approximations to `P̄ᵢ(n₀)`. (4.61), (4.62) are
labelled lower bounds but rest on the approximations (4.59), (4.60), so they are approximate
bounds. Table 2 is spot-checked in Python from (4.57)–(4.60) (three cells at `n₀ = 1000`). -/
paper_not_formalized "Equations (4.56)–(4.62)" (severity := minor) (scope := imprecise)

/-- Table 2: approximate lower bounds on the probability of termination within `n₀`. -/
paper_not_formalized "Table 2" (severity := minor) (scope := numerical)

/-- Eq. (4.63): `α(n₀) ≤ α + ρ₀(n₀)`, as a set inclusion off `{n = ∞}`. -/
@[paper_result "Equations (4.63)–(4.66)" (verdict := asStated)]
alias eq_4_63 := truncatedRejectOne_subset_of_terminates
/-- Eq. (4.63): `α(n₀) ≤ α + ρ₀(n₀)` for probabilities, when the SPRT terminates almost surely. -/
@[paper_result "Equations (4.63)–(4.66)" (verdict := asStated)]
alias eq_4_63_measure := measure_truncatedRejectOne_le_of_terminates
/-- Eq. (4.64): `α(n₀) ≤ α + P₀(0 < Z_{n₀} < log A)`. -/
@[paper_result "Equations (4.63)–(4.66)" (verdict := asStated)]
alias eq_4_64 := measure_truncatedRejectOne_le
/-- Eq. (4.65): `β(n₀) ≤ β + ρ₁(n₀)`, as a set inclusion off `{n = ∞}`. -/
@[paper_result "Equations (4.63)–(4.66)" (verdict := asStated)]
alias eq_4_65 := truncatedAcceptZero_subset_of_terminates
/-- Eq. (4.65): `β(n₀) ≤ β + ρ₁(n₀)` for probabilities, when the SPRT terminates almost surely. -/
@[paper_result "Equations (4.63)–(4.66)" (verdict := asStated)]
alias eq_4_65_measure := measure_truncatedAcceptZero_le_of_terminates
/-- Eq. (4.66): `β(n₀) ≤ β + P₁(log B < Z_{n₀} ≤ 0)`. -/
@[paper_result "Equations (4.63)–(4.66)" (verdict := asStated)]
alias eq_4_66 := measure_truncatedAcceptZero_le

/-- Eqs. (4.67)–(4.70) and Table 3: normal approximations to `ρ₀(n₀)`, `ρ₁(n₀)`. As with
(4.61), the "upper bounds" (4.69), (4.70) are exact bounds only with the exact `ρᵢ(n₀)`.
Table 3 is spot-checked in Python (the `n₀ = 1000` row). -/
paper_not_formalized "Equations (4.67)–(4.70)" (severity := minor) (scope := imprecise)

/-- Table 3: approximate upper bounds on the truncated error probabilities. -/
paper_not_formalized "Table 3" (severity := minor) (scope := numerical)

/-! ### §4.7: efficiency -/

/-- Eqs. (4.71)–(4.74): change of measure on the acceptance regions,
`E₀[p₁ₙ/p₀ₙ | accept Hᵢ] = P₁(accept Hᵢ)/P₀(accept Hᵢ)`. Exact as stated when `P₁ ≪ P₀`; in
general the left side of (4.71)–(4.72) can be smaller (Lean's density hypothesis gives
equality). -/
@[paper_result "Equations (4.71)–(4.74)" (verdict := asStated) (severity := remark)]
alias eq_4_71_74 := IsLogLRProcess.measure_stoppedEvent

/-- Lemma 1 (4.75): `e^{E u} ≤ E e^u`. True; the proof's Taylor remainder writes
`0 ≤ ξ(u') ≤ u'`, which is wrong for `u' < 0` (`ξ` lies between `0` and `u'`). -/
@[paper_result "Lemma 1" (verdict := asStated) (severity := nit)]
alias lemma_1 := exp_integral_le_integral_exp
/-- Lemma 1 in the form used in (4.84)–(4.87): `∫_D Y ≤ P(D) log(∫_D e^Y / P(D))`. -/
@[paper_result "Lemma 1" (verdict := asStated) (severity := nit)]
alias lemma_1_set := setIntegral_le_mul_log_div

/-- Lemma 2: `E_i(log p₁ₙ/p₀ₙ | S) = E_i(n | S) E_i z` for a bounded sequential test. Proof
omitted in the paper; it is Wald's identity, here for any test with `E n < ∞`. -/
@[paper_result "Lemma 2" (verdict := asStated)]
alias lemma_2 := integral_stoppedSum

/-- Theorem (4.80): `E₀(n | S) ≥ [(1-α) log(β/(1-α)) + α log((1-β)/α)] / E₀ z` for any test
with errors `(α, β)`. Proved directly (no truncation (4.88)) for `E₀ n < ∞`; when `E₀ n = ∞`
the bound is trivial. Needs `E₀ z < 0` finite, implicit in the paper. -/
@[paper_result "Theorem" (verdict := asStated) (severity := remark)]
alias theorem_4_80 := div_le_expected_stopTime
/-- Theorem, the inequality before dividing by `E₀ z`, with (4.82), (4.84), (4.85). -/
@[paper_result "Theorem" (verdict := asStated) (severity := remark)]
alias theorem_4_82 := integral_stoppedWalk_le
/-- Theorem (4.80) in PaperLib's Wald–Hoeffding form: with `D` = accept `H₁`,
`kl(α ‖ 1 - β) ≤ E₀ n · E₀ log(f₀/f₁)`, which is (4.80) multiplied out. Needs `0 < P₁(D) < 1`
and `f₀ ≪ f₁`. -/
@[paper_result "Theorem" (verdict := asStated) (severity := remark)]
alias theorem_4_80_paperlib := ProbabilityTheory.binaryKLDiv_le_toReal_lintegral_mul_integral_llr
/-- Theorem (4.81): the bound under `H₁`. -/
@[paper_result "Theorem" (verdict := asStated) (severity := remark)]
alias theorem_4_81 := le_integral_stoppedWalk
/-- Theorem, the dependent-observation core: `E₀ L_N ≤ ∑ P₀(Dᵢ) log(P₁(Dᵢ)/P₀(Dᵢ))`. -/
@[paper_result "Theorem" (verdict := asStated) (severity := remark)]
alias theorem_core := IsLogLRProcess.integral_stopped_le

/-- §4.7 and footnote 12: the SPRT attains (4.80)–(4.81) when there is no excess over the
boundaries, and Wald conjectures exact optimality in general (proved by Wald and Wolfowitz,
1948). The attainment follows from `asn_identity` with equalities; not stated separately. -/
paper_not_formalized "Section 4.7, optimality of the SPRT" (severity := remark)

/-! ### §5: one-sided alternatives -/

/-- Eqs. (5.1)–(5.5): the likelihood ratio of i.i.d. observations with one-step density `e^z`;
the binomial case (5.2) is the instance with Bernoulli laws. -/
@[paper_result "Equations (5.1)–(5.5)" (verdict := specialization) (scope := definition)]
alias eq_5_1_5 := iid_isLogLRProcess
/-- Eqs. (5.2)–(5.5): the binomial SPRT in terms of the number `d_m` of defectives, with
`A = (1-β)/α`, `B = β/(1-α)`. The binomial probability (5.1) of `d_m` is not stated. -/
@[paper_result "Equations (5.1)–(5.5)" (verdict := specialization) (scope := definition)]
alias eq_5_2_5 := binomial_sprt

/-- Eqs. (5.6)–(5.10): acceptance and rejection numbers. -/
@[paper_result "Equations (5.6)–(5.10)" (verdict := asStated)]
alias eq_5_6_10_reject := binomial_reject_iff
/-- Eqs. (5.7), (5.9): the acceptance side. -/
@[paper_result "Equations (5.6)–(5.10)" (verdict := asStated)]
alias eq_5_6_10_accept := binomial_accept_iff

/-- Eq. (5.11): the approximate OC curve; an approximation. Eqs. (5.12)–(5.13): the parametric
form is exact algebra. -/
@[paper_result "Equations (5.12)–(5.13)" (verdict := asStated)]
alias eq_5_12_13 := binomial_oc_param
/-- Eqs. (5.12)–(5.13): for `h ≠ 0`, `h` solves (5.12) at `p` if and only if `p` is given by
(5.13). -/
@[paper_result "Equations (5.12)–(5.13)" (verdict := asStated)]
alias eq_5_12_13_iff := binomial_root_iff

/-- Eqs. (5.11) and (5.14): approximate OC and ASN of the binomial test (from (3.35) and (4.8)).
Approximations. -/
paper_not_formalized "Equations (5.11), (5.14)" (scope := imprecise)

/-- Eqs. (5.15)–(5.16): the classical normal approximation for two proportions and the
pairing of observations. Definitions and an approximation. -/
paper_not_formalized "Equations (5.15)–(5.16)" (scope := imprecise)

/-- Eqs. (5.17)–(5.18): the discordant-pair probability `p`; `p < 1/2` iff `p₁ > p₂`. -/
@[paper_result "Equations (5.17)–(5.18)" (verdict := asStated)]
alias eq_5_17 := doubleDichotomy_lt_half_iff
/-- Eq. (5.17): `p = 1/2` iff `p₁ = p₂`. -/
@[paper_result "Equations (5.17)–(5.18)" (verdict := asStated)]
alias eq_5_17_half := doubleDichotomy_eq_half_iff

/-- Eqs. (5.19)–(5.25): the double-dichotomy test in terms of `u = p₂q₁/(p₁q₂)`: substitution
of `u/(1+u)` into (5.9)–(5.14). Checked in Python; (5.23)–(5.25) inherit the approximations of
(5.11) and (5.14). Footnote 13 (small loss of efficiency for small `N`) is a belief. -/
paper_not_formalized "Equations (5.19)–(5.25)"

/-- Eqs. (5.26)–(5.33): the normal-mean test; the boundaries are linear in the running sum, an
instance of (5.6)–(5.10). Checked in Python. -/
paper_not_formalized "Equations (5.26)–(5.33)"

/-- Eqs. (5.34)–(5.37): OC and ASN of the normal-mean test; (5.37) `h = (θ₁+θ₀-2θ)/(θ₁-θ₀)`
is exact. -/
@[paper_result "Equations (5.34)–(5.37)" (verdict := partialProof)]
alias eq_5_37 := integral_exp_normalLLR_root

/-! ### §6: outline of a general theory -/

/-- Eqs. (6.1)–(6.5): the test of `f₀` against a weighted mixture of alternatives, for densities
that may vanish. `∫ w(θ)β(θ) dθ` is the mixture probability `β` of accepting `H₀` (6.5), and the
bounds (3.18), (3.19) hold for `α` and this `β`; no termination hypothesis is needed. With
`A = (1-β)/α`, `B = β/(1-α)` the nominal `β` is attained only approximately, as Wald says. -/
@[paper_result "Equations (6.1)–(6.5)" (verdict := asStated) (severity := remark)]
alias eq_6_1_5_density := mixture_density_sprt
/-- Eq. (6.1): `∫ f(x₁, θ) ⋯ f(x_n, θ) dw(θ)` is the joint density of the mixture. -/
@[paper_result "Equations (6.1)–(6.5)" (verdict := asStated) (severity := remark)]
alias eq_6_1_density := mixture_hasJointDensities
/-- Eqs. (6.1)–(6.5) for a real log-likelihood ratio: the SPRT against a weighted mixture of
alternatives. `∫ β(θ) dw(θ) = β` (6.5), where `β` is the probability under the mixture that the
test accepts `H₀`, and the error bounds (3.18), (3.19) hold for `α` and this `β`; no termination
hypothesis is needed. With `A = (1-β)/α`, `B = β/(1-α)` in place of exact thresholds, the weighted
average equals the nominal `β` only approximately. -/
@[paper_result "Equations (6.1)–(6.5)" (verdict := asStated) (severity := remark)]
alias eq_6_1_5 := mixture_sprt
/-- Eq. (6.1): the ratio `∫ ∏ₖ e^{z θ (xₖ)} dw(θ)` is the likelihood ratio of the mixture, so
the mixture is a case of §3.2, dependent observations. -/
@[paper_result "Equations (6.1)–(6.5)" (verdict := asStated) (severity := remark)]
alias eq_6_1 := isLogLRProcess_mixtureWalk

/-- Eqs. (6.6)–(6.9): the class of mixture tests and the choice of weights; a programme, not a
theorem. -/
paper_not_formalized "Equations (6.6)–(6.9)" (scope := definition)

/-- Eqs. (6.10)–(6.14) for `k = 1`, i.e. (6.15): the two-point mixture ratio. -/
@[paper_result "Equation (6.15)" (verdict := asStated)]
alias eq_6_15 := twoPoint_ratio_eq
/-- (6.12) for `k = 1`: the ratio is strictly increasing in `|x̄|`. -/
@[paper_result "Equation (6.15)" (verdict := asStated)]
alias eq_6_12_k1 := twoPoint_ratio_lt_iff

/-- Eqs. (6.10)–(6.14) for general `k`: the spherical average depends only on `|x̄|` and
increases in it. The derivative argument (6.13)–(6.14) is sound; the conclusion that `β(θ)`
decreases in `|θ|` is asserted ("it can be shown"). Not formalized. -/
paper_not_formalized "Equations (6.10)–(6.14)" (severity := remark)

/-- Eqs. (6.16)–(6.26): composite hypotheses and the sequential `t`-test as a limit of uniform
weights. Outline; the homogeneity argument for (6.25) is checked numerically in Python, and
property (3) (monotone `β`) is asserted. -/
paper_not_formalized "Equations (6.16)–(6.26)" (severity := remark)

/-! ### Witnesses -/

/-- The Bernoulli model with `p₀ = 1/4`, `p₁ = 3/4` satisfies the hypotheses of the error
bounds, Wald's identity and the lower bound: a log-likelihood-ratio process, termination under
both laws and `E₀ N < ∞`. -/
@[paper_witness "Equations (3.14)–(3.21)" "Equation (3.12)" "Equation (3.13)" "Theorem"
  "Equations (4.1)–(4.5)"]
alias witness_bernoulli := bernoulli_sprt_witness

/-- The error bounds applied to a coin that always shows `true` against a fair coin: the null
density vanishes after a `false`. -/
@[paper_witness "Equation (3.12)" "Equation (3.13)" "Equations (3.14)–(3.21)"
  "Section 3.2, dependent observations"]
alias witness_density := density_model
/-- (3.15) applied to the same two coins, for which the test always stops by `m = 2`. -/
@[paper_witness "Equations (3.14)–(3.21)" "Equations (3.1)–(3.10)"]
alias witness_density_total := density_total_model
/-- The bounds (3.26)–(3.30) applied to the same two coins. -/
@[paper_witness "Equations (3.26)–(3.30)"]
alias witness_density_thresholds := density_thresholds_model
/-- The mixture test applied to a fair coin against "every toss shows the same face", whose joint
density vanishes on mixed sequences. -/
@[paper_witness "Equations (6.1)–(6.5)" "Section 3.2, dependent observations"]
alias witness_mixture_density := mixture_density_model

/-! #### Satisfiability: each theorem applied to the Bernoulli SPRT (`WitnessApplied.lean`) -/

/-- The hypotheses of Equations (3.1)–(3.10) (`eq_3_1_10_iid`) are satisfiable. -/
@[paper_witness "Equations (3.1)–(3.10)"]
alias witness_eq_3_1_10_iid_applied := WitnessApplied.isLogLRProcess_model

/-- The hypotheses of Equation (3.11) (under `H₀`) are satisfiable. -/
@[paper_witness "Equation (3.11)"]
alias witness_eq_3_11_applied := WitnessApplied.measure_exit_eq_top_model

/-- The hypotheses of Equation (3.11) (under `H₁`) are satisfiable. -/
@[paper_witness "Equation (3.11)"]
alias witness_eq_3_11_h1_applied := WitnessApplied.measure_exit_eq_top_model₁

/-- The hypotheses of Equation (3.12) are satisfiable. -/
@[paper_witness "Equation (3.12)"]
alias witness_eq_3_12_applied := WitnessApplied.sprt_accept_one_le_model

/-- The hypotheses of Equation (3.13) are satisfiable. -/
@[paper_witness "Equation (3.13)"]
alias witness_eq_3_13_applied := WitnessApplied.sprt_accept_zero_le_model

/-- The hypotheses of Equations (3.14)–(3.21) and (3.1)–(3.10) (`sprt`) are satisfiable. -/
@[paper_witness "Equations (3.14)–(3.21)" "Equations (3.1)–(3.10)"]
alias witness_eq_3_14_21_applied := WitnessApplied.sprt_error_bounds_model

/-- The hypotheses of Section 3.2, dependent observations (`sec_3_2_dependent`) are
satisfiable. -/
@[paper_witness "Section 3.2, dependent observations"]
alias witness_sec_3_2_dependent_applied := WitnessApplied.sprt_error_bounds'_model

/-- The hypotheses of Equations (3.26)–(3.30) (`eq_3_26_30`) are satisfiable. -/
@[paper_witness "Equations (3.26)–(3.30)"]
alias witness_eq_3_26_30_applied := WitnessApplied.sprt_errors_le_of_wald_thresholds_model

/-- The hypotheses of Equations (3.26)–(3.30) (`eq_3_26_30_mono`) are satisfiable. -/
@[paper_witness "Equations (3.26)–(3.30)"]
alias witness_eq_3_26_30_mono_applied := WitnessApplied.exitRule_stopTime_mono_model

/-- The hypotheses of Equations (4.71)–(4.74), and of Section 3.2, dependent observations
(`sec_3_2_change_of_measure`), are satisfiable. -/
@[paper_witness "Section 3.2, dependent observations" "Equations (4.71)–(4.74)"]
alias witness_eq_4_71_74_applied := WitnessApplied.measure_stoppedEvent_model

/-- The hypotheses of Equations (3.49)–(3.52) (`eq_3_49_50`) are satisfiable. -/
@[paper_witness "Equations (3.49)–(3.52)"]
alias witness_eq_3_49_50_applied := WitnessApplied.bernoulli_delta_eta_of_pos_model

/-- The hypotheses of Equations (3.49)–(3.52) (`eq_3_51_52`) are satisfiable. -/
@[paper_witness "Equations (3.49)–(3.52)"]
alias witness_eq_3_51_52_applied := WitnessApplied.bernoulli_delta_eta_of_neg_model

/-- The hypotheses of Equations (4.15)–(4.16) (`eq_4_15_16`) are satisfiable. -/
@[paper_witness "Equations (4.15)–(4.16)"]
alias witness_eq_4_15_16_applied := WitnessApplied.bernoulli_xi_eq_model

/-- The hypotheses of Equations (5.1)–(5.5) (`eq_5_2_5`, `eq_5_1_5`) are satisfiable. -/
@[paper_witness "Equations (5.1)–(5.5)"]
alias witness_eq_5_2_5_applied := WitnessApplied.binomial_sprt_model

/-- The hypotheses of Equations (6.1)–(6.5) (`eq_6_1_5`) and of Section 3.2 are satisfiable, by a
mixture under which the observations are dependent. -/
@[paper_witness "Equations (6.1)–(6.5)" "Section 3.2, dependent observations"]
alias witness_eq_6_1_5_applied := WitnessApplied.mixture_sprt_model

/-- The hypotheses of Equations (6.1)–(6.5) (`eq_6_1`) are satisfiable. -/
@[paper_witness "Equations (6.1)–(6.5)"]
alias witness_eq_6_1_applied := WitnessApplied.isLogLRProcess_mixtureWalk_model

/-- The hypotheses of Equations (3.31)–(3.34) and (3.36)–(3.37) are satisfiable. -/
@[paper_witness "Equations (3.31)–(3.34)" "Equations (3.36)–(3.37)"]
alias witness_eq_3_31_34_applied := WitnessApplied.oc_identity_model

/-- The hypotheses of Equations (3.31)–(3.34) (`eq_3_32`) and Equation (4.35) are satisfiable. -/
@[paper_witness "Equations (3.31)–(3.34)" "Equation (4.35)"]
alias witness_eq_3_32_applied := WitnessApplied.lintegral_exp_walk_stopped_model

/-- The hypotheses of Equations (4.1)–(4.5) and Lemma 2 are satisfiable. -/
@[paper_witness "Equations (4.1)–(4.5)" "Lemma 2"]
alias witness_eq_4_4_applied := WitnessApplied.integral_stoppedSum_model

/-- The hypotheses of Equations (4.6)–(4.7) are satisfiable. -/
@[paper_witness "Equations (4.6)–(4.7)"]
alias witness_eq_4_6_7_applied := WitnessApplied.asn_identity_model

/-- The hypotheses of Equations (4.9)–(4.14) (`eq_4_9_14`) are satisfiable. -/
@[paper_witness "Equations (4.9)–(4.14)"]
alias witness_eq_4_9_14_applied := WitnessApplied.asn_bounds_model

/-- The hypotheses of Equations (4.9)–(4.14) (`eq_4_11`) are satisfiable. -/
@[paper_witness "Equations (4.9)–(4.14)"]
alias witness_eq_4_11_applied := WitnessApplied.walk_stopIndex_lt_add_model

/-- The hypotheses of Equations (4.53)–(4.55) (`eq_4_55`) are satisfiable. -/
@[paper_witness "Equations (4.53)–(4.55)"]
alias witness_eq_4_55_applied := WitnessApplied.measure_walk_not_mem_le_model

/-- The hypotheses of Equations (4.53)–(4.55) (`eq_4_55_pointwise`) are satisfiable. -/
@[paper_witness "Equations (4.53)–(4.55)"]
alias witness_eq_4_55_pointwise_applied := WitnessApplied.stopTime_le_of_walk_not_mem_model

/-- The hypotheses of Equations (4.63)–(4.66) (`eq_4_63`) are satisfiable. -/
@[paper_witness "Equations (4.63)–(4.66)"]
alias witness_eq_4_63_applied := WitnessApplied.truncatedRejectOne_subset_model

/-- The hypotheses of Equations (4.63)–(4.66) (`eq_4_63_measure`) are satisfiable. -/
@[paper_witness "Equations (4.63)–(4.66)"]
alias witness_eq_4_63_measure_applied :=
  WitnessApplied.measure_truncatedRejectOne_le_of_terminates_model

/-- The hypotheses of Equations (4.63)–(4.66) (`eq_4_64`) are satisfiable. -/
@[paper_witness "Equations (4.63)–(4.66)"]
alias witness_eq_4_64_applied := WitnessApplied.measure_truncatedRejectOne_le_model

/-- The hypotheses of Equations (4.63)–(4.66) (`eq_4_65`) are satisfiable. -/
@[paper_witness "Equations (4.63)–(4.66)"]
alias witness_eq_4_65_applied := WitnessApplied.truncatedAcceptZero_subset_model

/-- The hypotheses of Equations (4.63)–(4.66) (`eq_4_65_measure`) are satisfiable. -/
@[paper_witness "Equations (4.63)–(4.66)"]
alias witness_eq_4_65_measure_applied :=
  WitnessApplied.measure_truncatedAcceptZero_le_of_terminates_model

/-- The hypotheses of Equations (4.63)–(4.66) (`eq_4_66`) are satisfiable. -/
@[paper_witness "Equations (4.63)–(4.66)"]
alias witness_eq_4_66_applied := WitnessApplied.measure_truncatedAcceptZero_le_model

/-- The hypotheses of the Theorem of §4.7 (`theorem_4_80`) are satisfiable. -/
@[paper_witness "Theorem"]
alias witness_theorem_4_80_applied := WitnessApplied.div_le_expected_stopTime_model

/-- The hypotheses of the Theorem of §4.7 (`theorem_4_82`) are satisfiable. -/
@[paper_witness "Theorem"]
alias witness_theorem_4_82_applied := WitnessApplied.integral_stoppedWalk_le_model

end Paper
end Wald1945
end ExperimentLib
