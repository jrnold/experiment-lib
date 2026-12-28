/-
Index of Johari, Koomen, Pekelis & Walsh, "Always Valid Inference: Continuous Monitoring of A/B
Tests" (arXiv:1512.04922v3), by the paper's numbering. The arXiv listing keeps the v1 title,
"Always Valid Inference: Bringing Sequential Analysis to A/B Testing", and three authors; Koomen
is an author of the published version (Operations Research 70(3), 2022). In v3 theorems,
propositions, lemmas and definitions are each numbered through the whole paper (Theorems 1–6,
Propositions 1–8, Lemmas 1–4, Definitions 1–5) and equations run (1)–(22).
`docs/notes/johari-koomen-pekelis-walsh-proof-check.md` gives the verdicts.

Not formalized:
* Theorem 2 with Definition 3, Theorem 3, Propositions 4–6 and Lemmas 1–3: the first-order
  efficiency results. They rest on cited limit theorems (Pollak & Siegmund 1975,
  Lai & Siegmund 1977 and 1979, Hoeffding 1960) that the library does not have. The exact pieces
  are in `Efficiency.lean`, and the note records the errors found by hand.
* Eq. (10) as a limit, and eq. (20) (both cited). Proposition 2 is proved from eq. (10), and
  Proposition 3 in full (`Conservative.lean`).
* Power one for a general exponential family (only the normal mixture is proved).
* The binary-data approximation of §6.1 and the empirical Sections 5.6 and 6.2.
* The q-values of Appendix C.2 (checked in the Python mirror).
-/
module

public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.Counterexamples
public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.MultipleCounterexamples
public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.FCR
public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.Efficiency
public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.PowerOne
public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.Witness
public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Always Valid Inference: Continuous Monitoring of A/B Tests"
  authors := ["Ramesh Johari", "Pete Koomen", "Leonid Pekelis", "David Walsh"]
  arxiv := "1512.04922"
  arxivVersion := 3
  venue := some "Operations Research 70(3), 2022"
  doi := some "10.1287/opre.2021.2135"
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-673"]
  source := .latex
  review := .rederivation
  note := "docs/notes/johari-koomen-pekelis-walsh-proof-check.md"
  folders := ["ExperimentLib/Papers/JohariKoomenPekelisWalsh"]

/-! ### §3–4: sequential tests, always valid p-values and confidence intervals -/

/-- §3: a sequential test is a family `(T(α), δ(α))`, `α ∈ (0,1)`, of stopping times and
decisions measurable at `T(α)`, with `δ(α) = 0` a.s. where `T(α) = ∞`, nested in `α` and of size at
most `α`. Nesting is asked at every sample point (the paper: almost surely). -/
@[paper_result "Section 3, sequential test" (verdict := asStated) (scope := definition)]
alias sec_3_sequential_test := IsSequentialTest

/-- Definition 1: `p_n ∈ [0,1]`, adapted, and `P(T < ∞, p_T ≤ s) ≤ s` at every stopping time. The
paper allows `T = ∞` without defining `p_∞`. -/
@[paper_result "Definition 1" (verdict := asStated) (severity := remark) (scope := definition)]
alias def_1 := Statistics.Sequential.IsAlwaysValidPValue
/-- Definition 1 is equivalent to the uniform-in-time bound `P(∃ n, p_n ≤ s) ≤ s`. -/
@[paper_result "Definition 1" (verdict := asStated) (severity := remark) (scope := definition)]
alias def_1_iff := Statistics.Sequential.isAlwaysValidPValue_iff
/-- Definition 1: the bound then holds at every random time, a stopping time or not. -/
@[paper_result "Definition 1" (verdict := asStated) (severity := remark) (scope := definition)]
alias def_1_random_time := Statistics.Sequential.IsAnytimeValid.at_randomTime
/-- Definition 1 at `T = ∞`: the bound also holds for `p_∞ = inf_n p_n`. -/
@[paper_result "Definition 1" (verdict := asStated) (severity := remark) (scope := definition)]
alias def_1_limit := Statistics.Sequential.IsAnytimeValid.iInf_le

/-- Theorem 1(1): `p_n = inf {α : T(α) ≤ n, δ(α) = 1}` is an always valid p-value process. -/
@[paper_result "Theorem 1(1)" (verdict := asStated) (severity := remark)]
alias thm_1_1 := seqPValue_isAlwaysValid
/-- Theorem 1(1), validity: `P(∃ n, p_n ≤ s) ≤ s`. -/
@[paper_result "Theorem 1(1)" (verdict := asStated) (severity := remark)]
alias thm_1_1_anytime := seqPValue_anytime
/-- Theorem 1(1), the bound `P(∃ n, p_n ≤ s) ≤ s` alone, with almost-sure nesting read as nesting
of the whole family off one null set. Only `δ` needs to be nested. Adaptedness of `p_n` is not
claimed here. -/
@[paper_result "Theorem 1(1)" (verdict := asStated) (severity := remark)]
alias thm_1_1_ae := seqPValue_anytime_ae
/-- The bound of Theorem 1(1) fails for a family whose pairs `α ≤ β` are each nested off their own
null set: the p-value of the family with `T(α) = 1`, `δ(α) = 1` iff `ω = 100α` on Lebesgue `[0,1]`
is not anytime valid. -/
@[paper_result "Theorem 1(1)" (verdict := asStated) (severity := remark)]
alias thm_1_1_pairwise_ae := Counterexamples.not_isAnytimeValid_of_ae_nesting

/-- Theorem 1(2): `T̃(α) = inf {n : p_n ≤ α}`, `δ̃(α) = 1{T̃(α) < ∞}` is a sequential test. -/
@[paper_result "Theorem 1(2)" (verdict := corrected) (severity := minor)]
alias thm_1_2 := pTest_isSequentialTest
/-- Theorem 1(2), last sentence, is false: on a fair coin with `T(α) = 1` on heads iff
`α > 1/2`, the recovered test stops at `α = 1/2` and the original never does. -/
@[paper_result "Theorem 1(2)" (verdict := corrected) (severity := minor)]
alias thm_1_2_counterexample := Counterexamples.seqPValue_roundtrip_ne
/-- Theorem 1(2), repaired: `δ(α) = 1` gives `T̃(α) ≤ T(α)`. -/
@[paper_result "Theorem 1(2)" (verdict := corrected) (severity := minor)]
alias thm_1_2_le := pTest_seqPValue_le
/-- Theorem 1(2), repaired: `T(α') ≤ T̃(α)` for `α < α' < 1`. -/
@[paper_result "Theorem 1(2)" (verdict := corrected) (severity := minor)]
alias thm_1_2_ge := le_pTest_seqPValue
/-- Theorem 1(2), repaired: for a test that never gives up, `T̃(α) = T(α)` where `T(·)` is
right-continuous at `α`. -/
@[paper_result "Theorem 1(2)" (verdict := corrected) (severity := minor)]
alias thm_1_2_right_continuous := pTest_seqPValue_eq
/-- Theorem 1(2) for the mSPRT: the round trip is exact, because the threshold is not strict. -/
@[paper_result "Theorem 1(2)" (verdict := corrected) (severity := minor)]
alias thm_1_2_msprt := pTest_mPValue

/-- Remark after Theorem 1: the Theorem 1(1) p-value is nonincreasing in `n`. -/
@[paper_result "Remark after Theorem 1" (verdict := corrected) (severity := minor)]
alias remark_thm_1_monotone := seqPValue_anti
/-- Remark after Theorem 1, minimality: if a test comes from a `[0,1]`-valued process `p` by eqs.
(4) and (5), its Theorem 1(1) p-value is at most `p`. -/
@[paper_result "Remark after Theorem 1" (verdict := corrected) (severity := minor)]
alias remark_thm_1_minimal := seqPValue_pTest_le
/-- Remark after Theorem 1: p-value to test to p-value is the identity on nonincreasing
processes, so the map to tests is one-to-one. -/
@[paper_result "Remark after Theorem 1" (verdict := corrected) (severity := minor)]
alias remark_thm_1_correspondence := seqPValue_pTest
/-- Remark after Theorem 1: the map is not onto the tests that never give up. No process
nonincreasing in `n` gives the coin test of Theorem 1(2)'s counterexample. -/
@[paper_result "Remark after Theorem 1" (verdict := corrected) (severity := minor)]
alias remark_thm_1_not_onto := Counterexamples.rt_not_represented
/-- Remark after Theorem 1, repaired: a one-to-one correspondence between nonincreasing
`[0,1]`-valued processes and nested tests that never give up and have `T(·)` right-continuous. -/
@[paper_result "Remark after Theorem 1" (verdict := corrected) (severity := minor)]
alias remark_thm_1_repaired := pTest_seqPValue_correspondence

/-- Definition 2: `P_θ(T < ∞, θ ∉ CI_T) ≤ α` for every `θ` and stopping time `T`. -/
@[paper_result "Definition 2" (verdict := asStated) (scope := definition)]
alias def_2 := IsAlwaysValidCI
/-- Proposition 1: `CI_n = {θ : p_n^θ > α}` is an always valid `(1 − α)`-level interval. -/
@[paper_result "Proposition 1" (verdict := asStated)]
alias prop_1 := confSeq_isAlwaysValidCI
/-- Proposition 1 at one stopping time. -/
@[paper_result "Proposition 1" (verdict := asStated)]
alias prop_1_stopping := confSeq_coverage_stopping
/-- Proposition 1, uniform in time: `P_θ(∃ n, θ ∉ CI_n) ≤ α`. -/
@[paper_result "Proposition 1" (verdict := asStated)]
alias prop_1_uniform := confSeq_coverage_uniform
/-- Proposition 1 for nonnegative supermartingales `M^θ` with `E M^θ_0 ≤ 1`: the probability that
the running maximum of `M^θ` ever reaches `1/α` is at most `α`. -/
@[paper_result "Proposition 1" (verdict := asStated)]
alias prop_1_supermartingale := supermartingale_confSeq

/-! ### §5.2: the mSPRT -/

/-- "Standard martingale techniques": Ville's inequality, `ε P(∃ n, f_n ≥ ε) ≤ E f_0` for a
nonnegative supermartingale. -/
@[paper_result "Section 5.2, martingale inequality" (verdict := asStated) (scope := cited)]
alias sec_5_2_ville := Probability.Martingale.ville
/-- Ville's inequality at a finite horizon. -/
@[paper_result "Section 5.2, martingale inequality" (verdict := asStated) (scope := cited)]
alias sec_5_2_ville_finite := Probability.Martingale.ville_finite
/-- Ville's inequality in the form used for tests: `P(∃ n, f_n ≥ c) ≤ 1/c` when `E f_0 ≤ 1`. -/
@[paper_result "Section 5.2, martingale inequality" (verdict := asStated) (scope := cited)]
alias sec_5_2_ville_prob := Probability.Martingale.ville_prob

/-- Eq. (7): the likelihood ratio of `n` exponential-family observations is
`(f_θ(s_n)/f_θ₀(s_n))^n`, when `f₀(s_n) ≠ 0`. -/
@[paper_result "Equation (7)" (verdict := asStated) (severity := nit)]
alias eq_7_lr := expFam_lr_prod
/-- Eq. (7): the printed form reads `0/0` when the sample mean is outside the support. Shown for
a base function `1{x ∈ {0, 1}}` with `ψ = 0`, which is not a normalized Bernoulli family. -/
@[paper_result "Equation (7)" (verdict := asStated) (severity := nit)]
alias eq_7_support := expFam_lr_prod_support
/-- Eq. (7): off that case the integrand is `exp(n((θ − θ₀)s − (ψ(θ) − ψ(θ₀))))`. -/
@[paper_result "Equation (7)" (verdict := asStated) (severity := nit)]
alias eq_7_exp_form := expFam_ratio_pow
/-- Eq. (7): the likelihood ratio is a martingale under the null. -/
@[paper_result "Equation (7)" (verdict := asStated) (severity := nit)]
alias eq_7_lr_martingale := expLR_martingale
/-- Eq. (7): the mixture likelihood ratio `Λ_n^H` is a nonnegative martingale with mean one
under the null, for any exponential family and any mixing distribution `H`. -/
@[paper_result "Equation (7)" (verdict := asStated) (severity := nit)]
alias eq_7_martingale := expFam_mixture_martingale
/-- Eq. (7), general form: a mixture of nonnegative mean-one martingales is one. -/
@[paper_result "Equation (7)" (verdict := asStated) (severity := nit)]
alias eq_7_mixture := Probability.Martingale.mixture_martingale
/-- Eq. (7), general form: a product of independent mean-one factors is a martingale. -/
@[paper_result "Equation (7)" (verdict := asStated) (severity := nit)]
alias eq_7_product := Probability.Martingale.prodProc_martingale

/-- Eq. (8): the mSPRT stopping rule `T^H(α) = inf {n : Λ_n ≥ 1/α}`. -/
@[paper_result "Equation (8)" (verdict := asStated)]
alias eq_8 := thresholdT
/-- Eqs. (8)–(9): the mSPRT is a sequential test (nested, size at most `α`). -/
@[paper_result "Equation (8)" (verdict := asStated)]
alias eq_8_test := threshold_isSequentialTest
/-- Eqs. (8)–(9): the threshold `1/α` gives type I error at most `α`, for any exponential family
and mixing distribution. -/
@[paper_result "Equation (8)" (verdict := asStated)]
alias eq_8_size := expFam_msprt_typeI
/-- Eqs. (8)–(9): the same for any mixture of nonnegative mean-one martingales. -/
@[paper_result "Equation (8)" (verdict := asStated)]
alias eq_8_size_abstract := Probability.Martingale.mixture_typeI
/-- Eqs. (8)–(9): the Theorem 1(1) p-value of the mSPRT is `1/max(1, max_{k ≤ n} Λ_k)`. -/
@[paper_result "Equation (8)" (verdict := asStated)]
alias eq_8_pvalue := seqPValue_threshold
/-- Eqs. (8)–(9): that p-value is always valid. -/
@[paper_result "Equation (8)" (verdict := asStated)]
alias eq_8_pvalue_valid := expFam_pValue_isAlwaysValid
/-- Eqs. (8)–(9): `1/max(1, max_{k ≤ n} f_k)` is always valid for any nonnegative
supermartingale `f` with `E f_0 ≤ 1`. -/
@[paper_result "Equation (8)" (verdict := asStated)]
alias eq_8_mpvalue := Statistics.Sequential.mPValue_isAlwaysValid
/-- Eq. (9): `δ^H(α) = 1{T^H(α) < ∞}`. -/
@[paper_result "Equation (9)" (verdict := asStated) (scope := definition)]
alias eq_9 := thresholdδ

/-- Power one, normal mixture only: for `N(θ, σ²)` data with `θ ≠ θ₀` the statistic reaches
`1/α` almost surely (strong law of large numbers). -/
@[paper_result "Section 5.2, power one" (verdict := partialProof) (scope := cited)]
alias sec_5_2_power_one := normalMixLR_power_one
/-- Power one as a probability, `P_θ(T(α) < ∞) = 1`. -/
@[paper_result "Section 5.2, power one" (verdict := partialProof) (scope := cited)]
alias sec_5_2_power_one_measure := normalMixLR_power_one_measure
/-- Power one, the deterministic step: for `d > 0` some `N` has `Λ_n ≥ 1/α` for every `n ≥ N` at
which the sample mean is at least `d` away from `θ₀`. -/
@[paper_result "Section 5.2, power one" (verdict := partialProof) (scope := cited)]
alias sec_5_2_power_one_growth := exists_nat_normalMixLR_ge

/-- Eq. (10): the information number `I(θ, θ₀) = (θ − θ₀)ψ'(θ) − (ψ(θ) − ψ(θ₀))`, with `ψ'`
supplied as an argument. The limit `T^H(α)/log(1/α) → I⁻¹`, which is what eq. (10) asserts, is cited
from Pollak & Siegmund (1975) and not formalized. -/
@[paper_result "Equation (10)" (verdict := notFormalized) (scope := cited)]
alias eq_10_info := expFamInfo
/-- Eq. (10): `I = (m − m₀)²/(2v)` for `N(·, v)` data. -/
@[paper_result "Equation (10)" (verdict := notFormalized) (scope := cited)]
alias eq_10_info_normal := expFamInfo_normal_mean
/-- Eq. (10): `I(θ, θ₀)` is the expected log likelihood ratio, for normal data. -/
@[paper_result "Equation (10)" (verdict := notFormalized) (scope := cited)]
alias eq_10_kl := normal_kl

/-! ### §5.4–5.5 and §6: the normal mixture -/

/-- Normal data: the likelihood ratio is `exp(n((θ − θ₀)s_n − (θ² − θ₀²)/2)/σ²)`. -/
@[paper_result "Section 5.4, normal mixture mSPRT" (verdict := asStated) (severity := remark)
  (scope := definition)]
alias normal_lr := Statistics.Sequential.normal_lr_prod
/-- Normal mixture in closed form:
`Λ_n = √(σ²/(σ² + nτ²)) exp(n²τ²(s_n − θ₀)²/(2σ²(σ² + nτ²)))`. arXiv v3 does not print it. -/
@[paper_result "Section 5.4, normal mixture mSPRT" (verdict := asStated) (severity := remark)
  (scope := definition)]
alias normal_closed_form := Statistics.Sequential.normal_mixture_closed_form
/-- Completing the square: likelihood ratio times prior density is `Λ_n` times the posterior
density. -/
@[paper_result "Section 5.4, normal mixture mSPRT" (verdict := asStated) (severity := remark)
  (scope := definition)]
alias normal_complete_square := Statistics.Sequential.normalLR_mul_pdf
/-- For iid `N(θ₀, σ²)` data the normal likelihood ratio is a martingale. -/
@[paper_result "Section 5.4, normal mixture mSPRT" (verdict := asStated) (severity := remark)
  (scope := definition)]
alias normal_lr_martingale := Statistics.Sequential.normalLR_martingale
/-- For iid `N(θ₀, σ²)` data the closed-form statistic is a nonnegative martingale with mean
one. -/
@[paper_result "Section 5.4, normal mixture mSPRT" (verdict := asStated) (severity := remark)
  (scope := definition)]
alias normal_martingale := Statistics.Sequential.normalMixLR_martingale
/-- The normal mSPRT has size at most `α`. -/
@[paper_result "Section 5.4, normal mixture mSPRT" (verdict := asStated) (severity := remark)
  (scope := definition)]
alias normal_size := normalMixLR_typeI
/-- The normal mSPRT p-value is always valid. -/
@[paper_result "Section 5.4, normal mixture mSPRT" (verdict := asStated) (severity := remark)
  (scope := definition)]
alias normal_pvalue := normalPValue_isAlwaysValid
/-- The rejection boundary: `Λ_n ≥ 1/α` iff
`(s_n − θ₀)² ≥ (2σ²(σ² + nτ²)/(n²τ²)) log(√((σ² + nτ²)/σ²)/α)`. -/
@[paper_result "Section 5.4, normal mixture mSPRT" (verdict := asStated) (severity := remark)
  (scope := definition)]
alias normal_boundary := one_div_le_normalMixLR_iff
/-- The confidence sequence in closed form: with probability at least `1 − α` the squared error
of the sample mean stays below that radius for all `n ≥ 1`. -/
@[paper_result "Section 5.4, normal mixture mSPRT" (verdict := asStated) (severity := remark)
  (scope := definition)]
alias normal_conf_seq := normal_confSeq_closedForm
/-- The same as intervals `|S_n − θ| < √(radius)`. -/
@[paper_result "Section 5.4, normal mixture mSPRT" (verdict := asStated) (severity := remark)
  (scope := definition)]
alias normal_conf_seq_interval := normal_confSeq_interval
/-- The Proposition 1 interval of the normal mSPRT is the running intersection of the
closed-form intervals. -/
@[paper_result "Section 5.4, normal mixture mSPRT" (verdict := asStated) (severity := remark)
  (scope := definition)]
alias normal_conf_seq_set := mem_normal_confSeq_iff
/-- That interval covers the true mean at every stopping time. -/
@[paper_result "Section 5.4, normal mixture mSPRT" (verdict := asStated) (severity := remark)
  (scope := definition)]
alias normal_conf_seq_valid := normal_confSeq_alwaysValid

/-- §6.1: for pairs `X ~ N(μ − θ/2, σ²)`, `Y ~ N(μ + θ/2, σ²)` the likelihood ratio is that of
`Y − X ~ N(θ, 2σ²)`; `μ` drops out. -/
@[paper_result "Section 6.1, two-stream normal p-values" (verdict := asStated)]
alias sec_6_1_lr := twoSample_lr
/-- §6.1: the differences of two independent normal streams are iid `N(μ₁ − μ₀, 2σ²)`. -/
@[paper_result "Section 6.1, two-stream normal p-values" (verdict := asStated)]
alias sec_6_1_diff := IsTwoStreamNormal.diff
/-- §6.1: the two-stream mSPRT has size at most `α` under the composite null, for every common
mean. -/
@[paper_result "Section 6.1, two-stream normal p-values" (verdict := asStated)]
alias sec_6_1_size := twoStream_typeI
/-- §6.1: the two-stream confidence sequence for `μ₁ − μ₀`. -/
@[paper_result "Section 6.1, two-stream normal p-values" (verdict := asStated)]
alias sec_6_1_conf_seq := twoStream_confSeq
/-- Eq. (22): the likelihood ratio of `n` pairs is the printed ratio of normal densities of the
mean difference with variance `2σ²`, for each `θ` (the integrand of the mixture). The text says the
test rejects when the statistic "exceeds `α`"; `α⁻¹` is meant. -/
@[paper_result "Equation (22)" (verdict := asStated) (severity := nit) (scope := definition)]
alias eq_22 := twoSample_lr_prod

/-! ### §5.3–5.4 and Appendices A–B: efficiency -/

/-- Proposition 2, from eq. (10): if `E T/L → c`, `T/L → c` in probability and `M/L → ∞`, the
relative run-length tends to `0` and the power to `1`. -/
@[paper_result "Proposition 2" (verdict := conditional)]
alias prop_2 := tendsto_runLength_power

/-- Proposition 3: for decision rules with `T ≤ M` and size at most `α`, if `α → 0`, `M → ∞` and
`M/log(1/α) → 0` then the power at each `θ` tends to `0`, for iid data from an exponential family
with finite mean under `θ` (the paper assumes a fourth moment). -/
@[paper_result "Proposition 3" (verdict := asStated)]
alias prop_3 := tendsto_power_zero_of_rules
/-- Proposition 3 for rejection events that depend on the first `M` observations. -/
@[paper_result "Proposition 3" (verdict := asStated)]
alias prop_3_events := tendsto_power_zero
/-- Proposition 3: on such events the law under `θ` has the product likelihood ratio as its
density against the law under `θ₀`. -/
@[paper_result "Proposition 3" (verdict := asStated)]
alias prop_3_likelihood_ratio := IsIIDExpFam.measure_eq_withDensity
/-- Proposition 3, the inequality its proof here uses: if `P₁` has density `ℓ` against `P₀` then
`P₁(A) ≤ c P₀(A) + P₁(ℓ > c)`. -/
@[paper_result "Proposition 3" (verdict := asStated)]
alias prop_3_change_of_measure := withDensity_le_mul_add

/-- Theorem 3, conjugate display: the first-order conditions give
`∂q/∂γ₁ · E[wψ] = −∂q/∂γ₂ · E[wθ]`. The theorem itself is asymptotic and not formalized; its
proof needs Lemma 2 to `o(1)`, which Lemma 2's proof does not give. -/
@[paper_result "Theorem 3" (verdict := notFormalized) (severity := moderate)]
alias thm_3_first_order := conjugate_firstOrder
/-- Theorem 3, conjugate display: the printed sign is the opposite one, which is consistent
only when `∂q/∂γ₂ · E[wθ] = 0`. -/
@[paper_result "Theorem 3" (verdict := notFormalized) (severity := moderate)]
alias thm_3_printed_sign := conjugate_printed_sign

/-- Eq. (12): for normal data and a `N(0, γ²)` mixture the integrand of eq. (11) is
`θ⁻² log γ² + 1/γ²` plus a term free of `γ`. -/
@[paper_result "Equation (12)" (verdict := partialProof)]
alias eq_12_integrand := neg_inv_info_mul_log_pdf
/-- Eq. (12): `a log γ² + p/γ²` is minimized at `γ² = p/a`. -/
@[paper_result "Equation (12)" (verdict := partialProof)]
alias eq_12_min := mixObjective_min
/-- Eq. (12): with `p = 2Φ(−b)` and `a = (2/τ²)(φ(b)/b − Φ(−b))` this is the printed
`τ² Φ(−b)/(φ(b)/b − Φ(−b))`. The two Gaussian integrals are checked numerically. -/
@[paper_result "Equation (12)" (verdict := partialProof)]
alias eq_12 := mixture_ratio_eq

/-- Proposition 4, one exact step of the hand proof that it is false as printed: a truncated test
that stops early only to reject has relative run-length at least its type II error. By hand, the
ratio then cannot tend to `0` when `M = c log(1/α)`, where the average power stays below one. The
refutation itself is not formalized. -/
@[paper_result "Proposition 4" (verdict := notFormalized) (severity := moderate)]
alias prop_4_run_length := relRunLength_ge_typeII

/-- Proposition 6, the information number only: `N(θ, 2σ²)` differences have
`I(θ, 0) = θ²/(4σ²)`. By hand, `b` should then be `(4σ² log(1/α)/(Mτ²))^{1/2}`; the paper prints
`2σ²`. The proposition is not formalized. -/
@[paper_result "Proposition 6" (verdict := notFormalized) (severity := minor)]
alias prop_6_info := twoStream_info

/-! ### §7 and Appendix C: multiple testing -/

/-- §7.1: the false discovery proportion `|S ∩ N₀|/max(|S|, 1)`. The paper prints `∧ 1` in the
denominator. -/
@[paper_result "Section 7.1, FDR" (verdict := asStated) (severity := nit) (scope := definition)]
alias sec_7_1_fdp := fdp
/-- §7.1: the FDR of a step-up procedure applied at a stopping time, `E[FDP; T < ∞]`. -/
@[paper_result "Section 7.1, FDR" (verdict := asStated) (severity := nit) (scope := definition)]
alias sec_7_1_fdr := stepUpFDR

/-- §7.2: the step-up count `R = max {k : #{i : p_i ≤ c_k} ≥ k}`; BH-I is `c_k = αk/m`, BH-G is
`c_k = αk/(m H_m)`. -/
@[paper_result "Section 7.2, BH procedures" (verdict := asStated) (scope := definition)]
alias sec_7_2_count := stepUpR
/-- §7.2: the rejection set `{i : p_i ≤ c_R}`. -/
@[paper_result "Section 7.2, BH procedures" (verdict := asStated) (scope := definition)]
alias sec_7_2_rejections := stepUpRej
/-- §7.2: it has exactly `R` elements. -/
@[paper_result "Section 7.2, BH procedures" (verdict := asStated) (scope := definition)]
alias sec_7_2_card := stepUp_card

/-- Theorem 4: with fixed-horizon p-values and nested intervals whose non-coverage events are
independent of the other experiments' p-values, the corrected intervals under the selection rule
`J ∪ S^BH` have `FCR ≤ α(1 + j/m)`. True; the proof's claim that `max_ρ P(|J ∪ S| = r | p^i = ρ)`
is attained at `ρ = 0` or `ρ = 1` is false, even for independent p-values (Python mirror). -/
@[paper_result "Theorem 4" (verdict := conditional) (severity := moderate)]
alias thm_4 := fcr_fixed_horizon
/-- Theorem 4, the deterministic step:
`FCP ≤ ∑_{i ∉ J} t₀(i) + ∑_{i ∈ J} (t₀(i) + t₁(i))`. -/
@[paper_result "Theorem 4" (verdict := conditional) (severity := moderate)]
alias thm_4_deterministic := fcp_le
/-- Theorem 4: a rejected hypothesis can be moved to `p = 0` without changing the rejection
set. -/
@[paper_result "Theorem 4" (verdict := conditional) (severity := moderate)]
alias thm_4_leave_out_zero := stepUpRej_update_zero
/-- Theorem 4: a non-rejected one can be moved to `p = 1`. These two facts give the bound the
proof needs, `1{|J ∪ S| = r} ≤ 1{count at p^i = 0 is r} + 1{count at p^i = 1 is r}`, in place of
its false step about the maximum over `ρ`. -/
@[paper_result "Theorem 4" (verdict := conditional) (severity := moderate)]
alias thm_4_leave_out_one := stepUpRej_update_one
/-- Theorem 4: the false coverage proportion of the corrected intervals. -/
@[paper_result "Theorem 4" (verdict := conditional) (severity := moderate)]
alias thm_4_fcp := fcp

/-- Definition 4: the event `(T_r)_0^{−i} ≤ T < (T_r^+)_0^{−i}`, `T < ∞`, with the first times
that the modified procedure on the hypotheses other than `i` rejects exactly `r` and more than `r`
of them. The text defines `(S^BH)^{−i}_0` as the BH-I rejections with `p^i = 0`, which include `i`;
the proof and the example after Theorem 5 count only the others, as here. -/
@[paper_result "Definition 4" (verdict := corrected) (severity := nit) (scope := definition)]
alias def_4 := looWindow
/-- Definition 4: `T_r`, the first time that a count equals `r`. -/
@[paper_result "Definition 4" (verdict := corrected) (severity := nit) (scope := definition)]
alias def_4_first_eq := firstEq
/-- Definition 4: `T_r^+`, the first time that a count exceeds `r`. -/
@[paper_result "Definition 4" (verdict := corrected) (severity := nit) (scope := definition)]
alias def_4_first_gt := firstGt
/-- Definition 4: the event `{T_r^i ≤ T < ∞}`, with `T_r^i` the first time that `p^i ≤ αr/m`. -/
@[paper_result "Definition 4" (verdict := corrected) (severity := nit) (scope := definition)]
alias def_4_hit := hitBy
/-- Definition 4: for p-values nonincreasing in `n` the event with `r − 1` is the event, read at
`T`, that `r` hypotheses are rejected when `p^i` is set to `0`. -/
@[paper_result "Definition 4" (verdict := corrected) (severity := nit) (scope := definition)]
alias def_4_at_T := looWindow_eq_hitCountZero

/-- Theorem 5, repaired by reading its events at `T`: `FDR ≤ α(m₀/m + |I| ∑_{k=2}^m k⁻¹/m)`, where
the true nulls outside `I` satisfy `∑_r P((R_T)_0^{−i} = r − 1 | T < ∞, p^i_T ≤ αr/m) ≤ 1`. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := minor)]
alias thm_5 := bhi_fdr_sequential'
/-- Theorem 5 is false with the first hitting times of Definition 4: two independent
p-values, of which the true null's is always valid, `α = 1/2`, the condition holds for the one true
null, the printed bound is `1/4`, and the FDR is `3/8`. The other p-value is not monotone in `n`. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := minor)]
alias thm_5_counterexample := Counterexamples.thm5_hitting_fails
/-- Theorem 5 with the printed hitting-time events, for p-values nonincreasing in `n`. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := minor)]
alias thm_5_monotone := bhi_fdr_hitting
/-- Theorem 5 with events at `T`, for any set `I`:
`FDR ≤ |N₀ \ I| α/m + |N₀ ∩ I| α H_m/m`. No independence is used. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := minor)]
alias thm_5_general := bhi_fdr_sequential
/-- Theorem 5, last sentence, with events at `T`: with `I = ∅`, BH-I controls the FDR at `α`. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := minor)]
alias thm_5_empty := bhi_fdr_of_cond
/-- Theorem 5, the example after it: at a stopping time at which the number of rejections is
always the same `x`, BH-I controls the FDR at `α`. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := minor)]
alias thm_5_fixed_count := bhi_fdr_fixed_count
/-- Theorem 5, leave one out: if `p_i ≤ c_r`, the count is `r` iff it is `r` with `p_i := 0`. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := minor)]
alias thm_5_leave_one_out := stepUpR_update_zero_iff

/-- Definition 5: the event `(T_r)_v^{−i,J} ≤ T < (T_r^+)_v^{−i,J}`, `T < ∞`, with the first times
that exactly `r` and more than `r` experiments other than `i` are selected when `p^i` is set to
`v ∈ {0, 1}`. (The paper's gloss says "at least `r`" for the first; its formula has `= r`.) -/
@[paper_result "Definition 5" (verdict := asStated) (scope := definition)]
alias def_5 := othersWindow
/-- Definition 5: `|((S_n)_v^{−i} ∪ J) \ i|`. -/
@[paper_result "Definition 5" (verdict := asStated) (scope := definition)]
alias def_5_count := othersCount
/-- Definition 5: for p-values nonincreasing in `n`, and `v = 0` or `i ∈ J`, the event with `r − 1`
is the event, read at `T`, that `r` experiments are selected, `i` included. -/
@[paper_result "Definition 5" (verdict := asStated) (scope := definition)]
alias def_5_at_T := othersWindow_eq_selCountEvent

/-- Theorem 6, repaired: at a stopping time satisfying the conditional-sum conditions, the
corrected intervals have `FCR ≤ α(1 + j/m)`. Conditions (16)–(17) are taken with their events read
at `T` and with `r − 1` other experiments selected, as in the proof and in (14); the paper prints
`r`. The proof repeats Theorem 4's false step about the maximum over `ρ`. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6 := fcr_sequential
/-- Theorem 6 is false with the printed `r`: `m = 2`, `J = ∅`, `α = 1/2`, independent experiments,
p-values nonincreasing in `n`, conditions (16)–(17) hold, and the FCR is `9/16`. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6_counterexample := Counterexamples.thm6_printed_fails
/-- Theorem 6 with hitting-time events and `r − 1`, for p-values nonincreasing in `n`. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6_monotone := fcr_hitting
/-- Theorem 6 on a general event, from which Theorem 4 also follows. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6_cond := fcr_le_of_cond

/-- Proposition 7: Bonferroni on always valid p-values at any stopping time has FWER at most
`α`. -/
@[paper_result "Proposition 7" (verdict := asStated)]
alias prop_7 := bonferroni_fwer_le
/-- Proposition 7 with the count of true nulls: FWER at most `m₀α/m`. -/
@[paper_result "Proposition 7" (verdict := asStated)]
alias prop_7_count := bonferroni_fwer

/-- Proposition 8: BH-G on always valid p-values at any stopping time has `FDR ≤ α`, under
arbitrary dependence. In the proof, `T ≤ ∞` should be `T < ∞`, and the display uses the BH-I
thresholds `kα/m`; BH-G follows with `α/H_m` in place of `α`. -/
@[paper_result "Proposition 8" (verdict := asStated) (severity := nit)]
alias prop_8 := bhg_fdr
/-- Proposition 8 for any thresholds `βk` with `βm ≤ 1`: `FDR ≤ |N₀| β H_m`. -/
@[paper_result "Proposition 8" (verdict := asStated) (severity := nit)]
alias prop_8_step_up := stepUp_fdr
/-- Proposition 8, the key inequality: a rejected `i` has `1/R ≤ ∑_j 1{p_i ∈ (c_j, c_{j+1}]}/(j+1)`.
-/
@[paper_result "Proposition 8" (verdict := asStated) (severity := nit)]
alias prop_8_bucket := stepUp_bucket_bound
/-- Proposition 8, per hypothesis: `∑_j P(T < ∞, p_T ∈ bucket j)/(j+1) ≤ β H_m`. -/
@[paper_result "Proposition 8" (verdict := asStated) (severity := nit)]
alias prop_8_per_hypothesis := hitBucket_sum_le

/-- Lemma 4 in the discrete form its proof uses: `F_0 = 0` and `F_k ≤ βk` give
`∑_k (F_k − F_{k−1})/k ≤ β ∑_k 1/k`. -/
@[paper_result "Lemma 4" (verdict := asStated) (severity := remark)]
alias lemma_4 := sum_sub_div_le_harmonic
/-- Lemma 4, the Abel summation in its proof. -/
@[paper_result "Lemma 4" (verdict := asStated) (severity := remark)]
alias lemma_4_abel := sum_sub_div_eq_abel
/-- Lemma 4: equality at `F_k = βk`, the uniform distribution. -/
@[paper_result "Lemma 4" (verdict := asStated) (severity := remark)]
alias lemma_4_attained := sum_linear_sub_div_eq_harmonic

/-- Example 1: the printed FDR `α + (α/16)(2 − 9α + 45α²)` is false at `α = 9/10`. It exceeds `1`
there, so it is not the FDR of BH-I for any p-values and any stopping rule. -/
@[paper_result "Example 1" (verdict := falseCounterexample) (severity := minor)]
alias example_1_not_fdr := printed_example_ne_fdr
/-- Example 1, arithmetic only: the printed value at `α = 9/10` exceeds `1`. -/
@[paper_result "Example 1" (verdict := falseCounterexample) (severity := minor)]
alias example_1_printed := printed_example_fdr_gt_one
/-- Example 1, arithmetic only: `9α/8 − 3α²/16 > α` iff `α < 2/3`. That this is the example's FDR
comes from exact enumeration in the Python mirror, not from Lean. -/
@[paper_result "Example 1" (verdict := falseCounterexample) (severity := minor)]
alias example_1_fdr := lt_example_fdr_iff
/-- Example 1, arithmetic only: the sum of the cell contributions found by hand is that value. -/
@[paper_result "Example 1" (verdict := falseCounterexample) (severity := minor)]
alias example_1_cells := example_fdr_cell_sum

/-! ### Non-vacuity -/

/-- The coin test of the Theorem 1(2) counterexample is a sequential test that never gives up. -/
@[paper_witness "Theorem 1(2)"]
alias witness_coin := Counterexamples.rt_isSequentialTest
/-- In the Theorem 1(1) counterexample every pair is nested off a null set. -/
@[paper_witness "Theorem 1(1)"]
alias witness_pairwise_nested := Counterexamples.ae_nested
/-- Independent `N(θ, σ²)` observations exist. -/
@[paper_witness "Section 5.4, normal mixture mSPRT" "Section 5.2, power one"]
alias witness_iid_normal := exists_isIIDNormal
/-- Two independent normal streams exist. -/
@[paper_witness "Section 6.1, two-stream normal p-values"]
alias witness_two_stream := exists_isTwoStreamNormal
/-- The hypotheses of the exponential-family mSPRT hold for unit-variance normal data. -/
@[paper_witness "Equation (7)" "Equation (8)"]
alias witness_exp_fam := exists_isIIDExpFam
/-- The normal exponential family is normalized at every `θ`, so `Θ = ℝ` is allowed. -/
@[paper_witness "Equation (7)" "Equation (8)"]
alias witness_exp_fam_norm := expFam_normal_norm

/-! #### Satisfiability: each theorem applied to a concrete model (`WitnessApplied.lean`) -/

/-- The hypotheses of Definition 1 and Section 5.4 (`def_1`, `normal_pvalue`) are satisfiable. -/
@[paper_witness "Definition 1" "Section 5.4, normal mixture mSPRT"]
alias witness_normal_pvalue_applied := WitnessApplied.normalPValue_model

/-- The hypotheses of Definition 1 (`def_1_iff`) are satisfiable. -/
@[paper_witness "Definition 1"]
alias witness_def_1_iff_applied := WitnessApplied.isAlwaysValidPValue_iff_model

/-- The hypotheses of Definition 1 (`def_1_random_time`) are satisfiable. -/
@[paper_witness "Definition 1"]
alias witness_def_1_random_time_applied := WitnessApplied.at_randomTime_model

/-- The hypotheses of Definition 1 (`def_1_limit`) are satisfiable. -/
@[paper_witness "Definition 1"]
alias witness_def_1_limit_applied := WitnessApplied.iInf_le_model

/-- The hypotheses of Theorem 1(1) are satisfiable. -/
@[paper_witness "Theorem 1(1)" "Section 3, sequential test"]
alias witness_thm_1_1_applied := WitnessApplied.seqPValue_isAlwaysValid_model

/-- The hypotheses of Theorem 1(2) are satisfiable. -/
@[paper_witness "Theorem 1(2)"]
alias witness_thm_1_2_applied := WitnessApplied.pTest_isSequentialTest_model

/-- The hypotheses of Remark after Theorem 1 (`remark_thm_1_minimal`) are satisfiable. -/
@[paper_witness "Remark after Theorem 1"]
alias witness_remark_thm_1_minimal_applied := WitnessApplied.seqPValue_pTest_le_model

/-- The hypotheses of Remark after Theorem 1 (`remark_thm_1_correspondence`) are satisfiable. -/
@[paper_witness "Remark after Theorem 1"]
alias witness_remark_thm_1_correspondence_applied := WitnessApplied.seqPValue_pTest_model

/-- The hypotheses of Definition 2 are satisfiable. -/
@[paper_witness "Definition 2"]
alias witness_def_2_applied := WitnessApplied.confSeq_isAlwaysValidCI_model

/-- The hypotheses of Section 5.2, martingale inequality (`sec_5_2_ville`) are satisfiable. -/
@[paper_witness "Section 5.2, martingale inequality"]
alias witness_sec_5_2_ville_applied := WitnessApplied.ville_model

/-- The hypotheses of Section 5.2, martingale inequality (`sec_5_2_ville_finite`) are
satisfiable. -/
@[paper_witness "Section 5.2, martingale inequality"]
alias witness_sec_5_2_ville_finite_applied := WitnessApplied.ville_finite_model

/-- The hypotheses of Section 5.2, martingale inequality (`sec_5_2_ville_prob`) are satisfiable. -/
@[paper_witness "Section 5.2, martingale inequality"]
alias witness_sec_5_2_ville_prob_applied := WitnessApplied.ville_prob_model

/-- The hypotheses of Equation (7) are satisfiable. -/
@[paper_witness "Equation (7)"]
alias witness_eq_7_martingale_applied := WitnessApplied.expFam_mixture_martingale_model

/-- The hypotheses of Equation (8) (`eq_8_size`) are satisfiable. -/
@[paper_witness "Equation (8)"]
alias witness_eq_8_size_applied := WitnessApplied.expFam_msprt_typeI_model

/-- The hypotheses of Equation (8) (`eq_8_pvalue_valid`) are satisfiable. -/
@[paper_witness "Equation (8)"]
alias witness_eq_8_pvalue_valid_applied := WitnessApplied.expFam_pValue_isAlwaysValid_model

/-- The hypotheses of Equations (8) and (9) (`eq_8_test`, `eq_9`) are satisfiable. -/
@[paper_witness "Equation (8)" "Equation (9)"]
alias witness_eq_8_test_applied := WitnessApplied.threshold_isSequentialTest_model

/-- The hypotheses of Section 5.2, power one are satisfiable. -/
@[paper_witness "Section 5.2, power one"]
alias witness_sec_5_2_power_one_applied := WitnessApplied.normalMixLR_power_one_model

/-- The hypotheses of Section 5.4, normal mixture mSPRT (`normal_size`) are satisfiable. -/
@[paper_witness "Section 5.4, normal mixture mSPRT"]
alias witness_normal_size_applied := WitnessApplied.normalMixLR_typeI_model

/-- The hypotheses of Section 6.1, two-stream normal p-values are satisfiable. -/
@[paper_witness "Section 6.1, two-stream normal p-values"]
alias witness_sec_6_1_size_applied := WitnessApplied.twoStream_typeI_model

/-- The hypotheses of Equation (22) are satisfiable. -/
@[paper_witness "Equation (22)"]
alias witness_eq_22_applied := WitnessApplied.twoSample_lr_prod_model

/-- The hypotheses of Proposition 2 are satisfiable. -/
@[paper_witness "Proposition 2"]
alias witness_prop_2_applied := WitnessApplied.tendsto_runLength_power_model

/-- The hypotheses of Section 7.2, BH procedures are satisfiable. -/
@[paper_witness "Section 7.2, BH procedures"]
alias witness_sec_7_2_card_applied := WitnessApplied.stepUp_card_model

/-- The hypotheses of Proposition 8 and Section 7.1, FDR are satisfiable. -/
@[paper_witness "Proposition 8" "Section 7.1, FDR"]
alias witness_prop_8_applied := WitnessApplied.bhg_fdr_model

/-- The hypotheses of Proposition 8 (`prop_8_per_hypothesis`) are satisfiable. -/
@[paper_witness "Proposition 8"]
alias witness_prop_8_per_hypothesis_applied := WitnessApplied.hitBucket_sum_le_model

/-- The hypotheses of Theorem 4 (`thm_4_deterministic`, `thm_4_fcp`) are satisfiable. -/
@[paper_witness "Theorem 4"]
alias witness_thm_4_deterministic_applied := WitnessApplied.fcp_le_model

/-- The hypotheses of Theorem 4 (`thm_4_leave_out_zero`) are satisfiable. -/
@[paper_witness "Theorem 4"]
alias witness_thm_4_leave_out_zero_applied := WitnessApplied.stepUpRej_update_zero_model

/-- The hypotheses of Theorem 4 (`thm_4_leave_out_one`) are satisfiable. -/
@[paper_witness "Theorem 4"]
alias witness_thm_4_leave_out_one_applied := WitnessApplied.stepUpRej_update_one_model

/-- The hypotheses of Theorem 5 (`thm_5_leave_one_out`) are satisfiable. -/
@[paper_witness "Theorem 5"]
alias witness_thm_5_leave_one_out_applied := WitnessApplied.stepUpR_update_zero_iff_model

/-- The hypotheses of Theorem 5 (`thm_5_empty`, `thm_5_monotone`) are satisfiable. -/
@[paper_witness "Theorem 5"]
alias witness_thm_5_applied := WitnessApplied.bhi_fdr_model

/-- The hypotheses of Theorem 6 (`thm_6_monotone`) are satisfiable. -/
@[paper_witness "Theorem 6"]
alias witness_thm_6_applied := WitnessApplied.fcr_hitting_model

/-- The hypotheses of Definition 4 (`def_4_at_T`) are satisfiable. -/
@[paper_witness "Definition 4"]
alias witness_def_4_applied := WitnessApplied.looWindow_model

/-- The hypotheses of Definition 5 (`def_5_at_T`) are satisfiable. -/
@[paper_witness "Definition 5"]
alias witness_def_5_applied := WitnessApplied.othersWindow_model

/-- The hypotheses of Proposition 3 are satisfiable: likelihood-ratio tests for normal data. -/
@[paper_witness "Proposition 3"]
alias witness_prop_3_applied := WitnessApplied.tendsto_power_zero_model

/-- The hypotheses of Lemma 4 (`lemma_4`) are satisfiable. -/
@[paper_witness "Lemma 4"]
alias witness_lemma_4_applied := WitnessApplied.sum_sub_div_le_harmonic_model

/-- The hypotheses of Lemma 4 (`lemma_4_abel`) are satisfiable. -/
@[paper_witness "Lemma 4"]
alias witness_lemma_4_abel_applied := WitnessApplied.sum_sub_div_eq_abel_model

/-! ### Not formalized -/

/-- The definition of a fixed-horizon p-value; Definition 1 at a deterministic time. -/
paper_not_formalized "Equation (1)" (scope := definition)

/-- The definition of a fixed-horizon confidence interval; Definition 2 at a deterministic
time. -/
paper_not_formalized "Equation (2)" (scope := definition)

/-- Relative efficiency. It takes the infimum over `θ`; see Theorem 2. -/
paper_not_formalized "Definition 3" (scope := definition)

/-- Asymptotic, on cited results. False as printed: Definition 3 takes the infimum over `θ`,
but for Bernoulli data with `M = (4/log 2) log(1/α)` the rule that also stops once rejection by
`M` is impossible has the same power everywhere and about half the run-length near the null
(hand proof and exact enumeration). For normal data a competitor with an extra early boundary is
about twice as fast at an effect size `θ` that grows as `α → 0`, `θ²` of order `log(1/α)` (hand
derivation and numerical check). Definition 3 allows that because its infimum over `θ` is inside
the limit; nothing is claimed for normal data at a fixed `θ`. The proof bounds the ratio at one
`θ₁`, which gives the supremum over `θ`. -/
paper_not_formalized "Theorem 2" (severity := major)

/-- The objective minimized by the optimal mixture; eq. (12) is its normal case. -/
paper_not_formalized "Equation (11)" (scope := definition)

/-- Exponential convergence of `T^H(α)`, assembled from cited lemmas. As printed one `λ` serves
every `ε`, which is false: for normal data `P(T^H(α) < (1 − ε) log(1/α)/I)` is
`α^{(1 − √(1 − ε))² + o(1)}`, so `λ` must shrink with `ε` (hand proof, Python mirror). Lemma 2's
proof fixes `ε` first, so it needs only `λ(ε)`. -/
paper_not_formalized "Lemma 1" (severity := minor)

/-- Asymptotic. The proof gives an error of order `εM`, not `o(1)`: enough for Proposition 4,
not for Theorem 3. For unit normal data an asymptotic derivation, not a rigorous proof, gives a
true error of order one, tending to `−2g(a)/a` with `a² = 2 log(1/α)/M` and `g` the prior density
(numerical check). -/
paper_not_formalized "Lemma 2" (severity := moderate)

/-- Asymptotic, and false in its stated regime. With `n = log(1/α)` the average type II error of
the fixed-horizon test tends to `2Φ(√2) − 1 ≈ 0.84`, while the printed right side tends to `0`
and the corrected one is about `1.13`; the asymptotic needs `n/log(1/α) → ∞`, and likewise
`M/log(1/α) → ∞` for the mSPRT, which `M = O(log(1/α))` excludes. Also the quantities called
average power are average type II errors, `Φ` should be `1 − Φ`, and the constant lacks `φ(0)`
(numerical checks). -/
paper_not_formalized "Lemma 3" (severity := moderate)

/-- Cited from Lai & Siegmund (1979). -/
paper_not_formalized "Equation (20)" (scope := cited)

/-- The two-stream version of Theorem 2, proved by reduction to it. False with the printed
infimum over `θ`: the normal-data competitor of Theorem 2, applied to the differences `Y − X`, is
about twice as fast at an effect size that grows as `α → 0`, `θ²` of order `log(1/α)` (hand
derivation and numerical check). Nothing is claimed at a fixed `θ`. -/
paper_not_formalized "Proposition 5" (severity := moderate)

/-- Binary data: a normal approximation with plug-in variance, said to be approximately always
valid for small `α`. It is not for normal mixing and equal success probabilities `1/2` as `α → 0`:
paths whose two sample means are near `0` and `1` have a tiny plug-in variance, and at
`α_n = 1/Λ_n` their probability divided by `α_n` tends to infinity (hand derivation and exact
computation). At `n = 1` the variance can be `0`, where the paper states no convention. -/
paper_not_formalized "Section 6.1, binary data" (severity := moderate)

/-- Bonferroni and BH q-values; thresholding them at `α` reproduces the rejections (Python
mirror). -/
paper_not_formalized "Appendix C.2, q-values" (scope := definition)

end Paper
end JohariKoomenPekelisWalsh
end ExperimentLib
