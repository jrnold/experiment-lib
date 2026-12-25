/-
Index of Lindon, Ham, Tingley & Bojinov, "Anytime-Valid Inference in Linear Models and
Regression-Adjusted Causal Inference" (arXiv:2210.08589v5), by the paper's numbering (Lemma 3.1
to Lemma C.3; equations (1)–(52)). `docs/notes/lindon-ham-tingley-proof-check.md` gives the
verdicts.

Lemma 3.1 is proved from the group action, for general sequence laws. For the linear model the
Bayes factor of eq. (9) is proved to be a test martingale under every null distribution for one
tested coefficient (`d = 1`, any number `p` of nuisance coefficients), with a direct right-Haar
argument in place of the cited Wijsman representation and Stein theorem; Corollary 4.4 is refuted
and repaired for one contrast of any number of coefficients. The closed forms are for `d = 1`,
Proposition 4.7 is for `d₁ = d₂ = 1`, and Lemmas 6.1 and 6.2 are for one covariate and a finitely
supported population. Theorem 5.5 is proved in full. Proposition 5.3 (strong consistency of OLS and
the sandwich) is proved for i.i.d. data and any number of regressors, from Mathlib's strong law.
The GROW/REGROW optimality of Pérez-Ortiz et al. (2022), Einmahl's strong approximation, and the
asymptotic theorems that use it (5.4 and C.2) are not proved.
-/
module

public import ExperimentLib.Papers.LindonHamTingley.InvariantLR
public import ExperimentLib.Papers.LindonHamTingley.BetaIntegral
public import ExperimentLib.Papers.LindonHamTingley.ConfSeq
public import ExperimentLib.Papers.LindonHamTingley.ClassicalF
public import ExperimentLib.Papers.LindonHamTingley.GaussianMixture
public import ExperimentLib.Papers.LindonHamTingley.Elementary
public import ExperimentLib.Papers.LindonHamTingley.PopulationLS
public import ExperimentLib.Papers.LindonHamTingley.StrongConsistency
public import ExperimentLib.Papers.LindonHamTingley.WitnessApplied
public import ExperimentLib.Papers.LindonHamTingley.InvariantStatistic
public import ExperimentLib.Papers.LindonHamTingley.TestMartingale
public import ExperimentLib.Papers.LindonHamTingley.PrintedContrast
public import ExperimentLib.Papers.LindonHamTingley.ContrastNull
public import ExperimentLib.Papers.LindonHamTingley.Radii
public import ExperimentLib.Papers.LindonHamTingley.FTest
public import ExperimentLib.Papers.LindonHamTingley.Instances
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace LindonHamTingley
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Anytime-Valid Inference in Linear Models and Regression-Adjusted Causal Inference"
  authors := ["Michael Lindon", "Dae Woong Ham", "Martin Tingley", "Iavor Bojinov"]
  arxiv := "2210.08589"
  arxivVersion := 5
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-675"]
  source := .latex
  review := .rederivation
  note := "docs/notes/lindon-ham-tingley-proof-check.md"
  folders := ["ExperimentLib/Papers/LindonHamTingley"]

/-! ### §3: invariance and safe testing -/

/-- Lemma 3.1, eq. (1): when a group moves the null laws into one another and the statistics are
invariant, the likelihood ratio of `(m_1, …, m_n)` is the same for every null law, and it is a
nonnegative supermartingale with mean at most one (a test martingale) under each of them. -/
@[paper_result "Lemma 3.1" (verdict := asStated)]
alias lemma_3_1_invariant := invariant_lr_testMartingale

/-- Lemma 3.1, eq. (2): for maximal invariants on standard Borel spaces, the likelihood ratio of
`(m_1, …, m_n)` equals that of `m_n` alone, almost surely under every null law. -/
@[paper_result "Lemma 3.1" (verdict := asStated)]
alias lemma_3_1_maximal := invariant_lr_eq_maximal

/-- Lemma 3.1, abstract form used for the linear model: if every null law agrees with `P₀` on a
filtration, a likelihood-ratio process against `P₀` is a test martingale under each. The agreement
is a hypothesis here; `lemma_3_1_invariant` derives it from invariance. -/
@[paper_result "Lemma 3.1" (verdict := asStated)]
alias lemma_3_1' := martingale_lr_of_invariant

/-- Lemma 3.1, core: a likelihood-ratio process is a martingale. -/
@[paper_result "Lemma 3.1" (verdict := asStated)]
alias lemma_3_1_martingale := IsLRProcess.martingale

/-- Lemma 3.1, Ville's bound for a likelihood-ratio process. -/
@[paper_result "Lemma 3.1" (verdict := asStated)]
alias lemma_3_1_ville := IsLRProcess.ville

/-- Lemma 3.1 applied to i.i.d. Gaussian outcomes under translations: `N(ρ, 1)` against `N(0, 4)`,
with the differences from the first outcome as the maximal invariant. -/
@[paper_witness "Lemma 3.1"]
alias lemma_3_1_instance := invariant_lr_translation_instance

/-- The hypotheses of Lemma 3.1's abstract form are satisfiable (the constant process `1`). -/
@[paper_witness "Lemma 3.1"]
alias lemma_3_1_witness := isLRProcess_one
/-- The hypotheses of `martingale_lr_of_invariant` are satisfiable. -/
@[paper_witness "Lemma 3.1"]
alias witness_martingale_lr_of_invariant_applied := WitnessApplied.martingale_lr_of_invariant_model

/-- Definition 3.2 (GROW/REGROW e-variables, from Grünwald, de Heide & Koolen 2021) is used only
through the optimality claim of Theorem 4.1, which is cited from Pérez-Ortiz et al. 2022. -/
paper_not_formalized "Definition 3.2" (scope := definition)

/-- Lemma 3.3 (Wijsman's representation, cited from Andersson 1982) is not proved in general. The
instance the paper uses, for the linear model with `d = 1`, is proved directly in
`lintegral_mul_dirStat` (see Theorem 4.1). -/
paper_not_formalized "Lemma 3.3" (scope := cited)

/-- Theorem 3.4 (Stein's theorem, cited from Hall, Wijsman & Ghosh 1965) is not proved. -/
paper_not_formalized "Theorem 3.4" (scope := cited)

/-! ### §4: the linear model -/

/-- Theorem 4.1, eq. (9), `d = 1`: from the Gaussian likelihood with the right-Haar prior, the
ratio of marginal likelihoods is the closed form. Not proved for this theorem: `d > 1`, the
GROW/REGROW optimality (cited), and the invariant sufficiency of `ξ̂` (Stein, cited). Nits: the
maximal-invariance counterexample needs the orthogonal map to preserve `C(W)^⊥`, and Appendix B
writes `q` for `p` in a denominator. -/
@[paper_result "Theorem 4.1" (verdict := partialProof) (severity := nit)]
alias thm_4_1 := margAlt_div_margNull_eq_bayesFactor

/-- Theorem 4.1, eq. (9), `d = 1`, after the `β`-integral: the `δ`- and `σ²`-integrals. -/
@[paper_result "Theorem 4.1" (verdict := partialProof) (severity := nit)]
alias thm_4_1_kernel := bf_closedForm

/-- Theorem 4.1, eq. (10), `d = 1`: the closed form is a ratio of Student-t densities. -/
@[paper_result "Theorem 4.1" (verdict := partialProof) (severity := nit)]
alias thm_4_1_eq_10 := bayesFactor_eq_tDens_ratio

/-- Theorem 4.1, `d = 1`: on the events of the first `n` outcomes that are invariant under
`y ↦ c y + X b`, eq. (9) is the likelihood ratio of the mixture alternative `δ/σ ~ N(0, 1/φ)`,
under every null distribution. -/
@[paper_result "Theorem 4.1" (verdict := partialProof) (severity := nit)]
alias thm_4_1_lr := isLRProcess_olsBF

/-- Theorem 4.1, `d = 1`, the test martingale: under every null distribution `(β, σ)` eq. (9) is a
nonnegative martingale with mean one from the first time the design has full rank with a positive
residual degree of freedom, and it ever reaches `1/α` with probability at most `α`. -/
@[paper_result "Theorem 4.1" (verdict := partialProof) (severity := nit)]
alias thm_4_1_testMartingale := olsBF_testMartingale

/-- Theorem 4.1 applied to an intercept and one tested column. -/
@[paper_witness "Theorem 4.1"]
alias thm_4_1_instance := olsBF_testMartingale_instance

/-- Theorem 4.2 (almost-sure growth rate `½ log(1 + ξ'Ωξ)`): not formalized; it composes strong
laws for the OLS quantities (Lemma B.3) with the closed form. Checked by hand. Nit: the proof
writes `ξ_n` for `ξ̂_n`. -/
paper_not_formalized "Theorem 4.2" (severity := nit)

/-- Corollary 4.3, `d = 1`: the confidence set `{δ : E^δ_n ≤ 1/α}` in closed form. Nits: the
printed type-I bound reads `p_n ≤ α^{-1}` for `p_n ≤ α`, and `{E ≤ 1/α}` and `{p > α}` differ on
the boundary `E = 1/α`. -/
@[paper_result "Corollary 4.3" (verdict := partialProof) (severity := nit)]
alias cor_4_3 := bayesFactor_le_inv_iff

/-- Corollary 4.3, `d = 1`: for every `(β, δ, σ)`, the set of `d` whose shifted Bayes factor
`E_n(Y - d Z)` is at most `1/α` contains `δ` at all times simultaneously with probability at least
`1 - α`. -/
@[paper_result "Corollary 4.3" (verdict := partialProof) (severity := nit)]
alias cor_4_3_cs := olsBF_cs_coverage

/-- Corollary 4.3, `d = 1`, applied to an intercept and one tested column. -/
@[paper_witness "Corollary 4.3"]
alias cor_4_3_cs_instance := olsBF_cs_coverage_instance

/-- Corollary 4.3: the p-value `1/E_n` of a positive likelihood-ratio process is anytime valid
(`thm_4_1_lr` supplies the process). -/
@[paper_result "Corollary 4.3" (verdict := partialProof) (severity := nit)]
alias cor_4_3_pValue := IsLRProcess.pValue_typeI

/-- Corollary 4.3, abstract form: the set `{δ : E^δ_n ≤ 1/α}` covers with probability at least
`1 - α` when `E^θ` is a likelihood-ratio process at the true value. -/
@[paper_result "Corollary 4.3" (verdict := partialProof) (severity := nit)]
alias cor_4_3_coverage := confSet_coverage

/-- Corollary 4.4 is false as printed. For any full-rank design in which the residuals of `Z e` and
of a null direction `Z δ₀` are not orthogonal, some `δ` with `e'δ = 0` gives the printed statistic a
mean above one that grows from `n` to `n + 1`, so it is not a supermartingale for any filtration. -/
@[paper_result "Corollary 4.4" (verdict := corrected) (severity := major)]
alias cor_4_4_not_supermartingale := printed_not_supermartingale

/-- Corollary 4.4, an explicit failure: an intercept, the columns `(1, -1, 0, 0, …)` and
`(1, 0, -1, 0, …)`, the contrast `δ₁ = 0`, and `n = 4, 5`. -/
@[paper_result "Corollary 4.4" (verdict := corrected) (severity := major)]
alias cor_4_4_explicit := printed_counterexample

/-- The hypotheses of `printed_not_supermartingale` hold for that design. -/
@[paper_witness "Corollary 4.4"]
alias cor_4_4_printed_instance := printed_counterexample

/-- Corollary 4.4, corrected (`k = 1`, any `d`): with the nuisance design `[X, Z N]`, the column
`Z e`, and the outcomes shifted by `(e₀/e'e) Z e`, eq. (9) is a martingale with mean one under every
`δ` with `e'δ = e₀`, and it reaches `1/α` with probability at most `α`. -/
@[paper_result "Corollary 4.4" (verdict := corrected) (severity := major)]
alias cor_4_4_repair_martingale := contrast_testMartingale

/-- The corrected Corollary 4.4 applied to the contrast `δ₁ = 2`. -/
@[paper_witness "Corollary 4.4"]
alias cor_4_4_repair_instance := contrast_testMartingale_instance

/-- Corollary 4.4, the arithmetic of the failure: at `Z̃'Z̃ = [[2, 1], [1, 1]]`, `E = (1, 0)`, and
`δ̂ = (0, 1)`, the printed quadratic form is `1/2` and the classical `F` numerator is `0`. -/
@[paper_result "Corollary 4.4" (verdict := corrected) (severity := major)]
alias cor_4_4_counterexample := printedQuad_counterexample

/-- Corollary 4.4: the proof's step `(I - P_{X†})ZE' = (I - P_X)ZE'` fails when `EMN ≠ 0`. -/
@[paper_result "Corollary 4.4" (verdict := corrected) (severity := major)]
alias cor_4_4_step_fails := printed_not_residual

/-- Corollary 4.4, corrected (`k = 1`, `d = 2`): with the true residual design the statistic is
the classical `F` numerator. -/
@[paper_result "Corollary 4.4" (verdict := corrected) (severity := major)]
alias cor_4_4_repair := sq_mul_correctedGram_eq_classicalQuad

/-- Corollary 4.4, corrected: the corrected Gram is the Frisch–Waugh–Lovell residual norm. -/
@[paper_result "Corollary 4.4" (verdict := corrected) (severity := major)]
alias cor_4_4_repair_gram := correctedGram_eq_residual

/-- The point null `Eδ = e₀` (Section 4, the sentence after Corollary 4.4): replacing `Y` by
`Y - Z E' e₀` leaves a true null exactly when `E E' e₀ = e₀`. -/
@[paper_result "Contrast point null" (verdict := corrected) (severity := moderate)]
alias contrast_null_iff := shift_eq_iff

/-- The point null, counterexample: with `E = 2`, `e₀ = 1`, and the true value `δ = 1/2`,
the shifted outcomes have coefficient `-3/2`, so a true null is turned into a false one. -/
@[paper_result "Contrast point null" (verdict := corrected) (severity := moderate)]
alias contrast_null_counterexample := printed_shift_counterexample

/-- The point null, corrected: for every `E` of full row rank, `Y - Z E'(E E')⁻¹ e₀` reduces
`Eδ = e₀` to a zero contrast. -/
@[paper_result "Contrast point null" (verdict := corrected) (severity := moderate)]
alias contrast_null_repair := corrected_shift

/-- Theorem 4.5 (optimal `Φ → ξ*⁻²`): not formalized. The proof maximizes a leading-order
approximation of `E[log E_n]` without showing that its maximizer tracks the exact one; the
proof-check note gives a hand argument from the exact first-order condition. Nit: the second moment
in the proof has `+4` for `+3`. -/
paper_not_formalized "Theorem 4.5" (severity := minor)

/-- Theorem 4.6, exact part: `G_n` of eq. (17) is the Bayes factor with the data-dependent prior
`Φ_n = (g/n)Z̃'Z̃` (`d = 1`). An identity; it says nothing about the approximation error, whose
printed bound is discussed at `thm_4_6_remainder`. -/
@[paper_result "Theorem 4.6" (verdict := partialProof) (severity := moderate)]
alias thm_4_6 := gPriorBF_eq_bayesFactor

/-- Theorem 4.6 at `ξ̂ = 0`, `d = 1`: with `Φ = gω`, `Z̃'Z̃ = n(ω - R)`, and `x = nR/((g+n)ω)`, the
error is exactly `-½ log(1 - x)`, at least `½x + x²/4`. By hand from this identity, the error minus
the printed leading term is of order `R²`, not the printed `O(R/n)`. -/
@[paper_result "Theorem 4.6" (verdict := partialProof) (severity := moderate)]
alias thm_4_6_remainder := log_bayesFactor_sub_gPriorBF_zero

/-- Eq. (18), `d = 1`: `G_n ≤ 1/α` iff `F_n ≤ R(g, n, α)` when the radius is finite. -/
@[paper_result "Equation (18)" (verdict := partialProof)]
alias eq_18 := gPrior_cs_iff

/-- Eq. (18), `d = 1`: the delayed start, where the confidence set is the whole line. -/
@[paper_result "Equation (18)" (verdict := partialProof)]
alias eq_18_delayed := gPrior_cs_all

/-- Proposition 4.7 (`d₁ = d₂ = 1`): `((Z̃'Z̃)⁻¹)₁₁ = (Z̃₁*'Z̃₁*)⁻¹`. Nits: the statement writes
`(I - P_{X*})Z` for `(I - P_{X*})Z₁`, and the following text writes `Φ = (g/n)(Z̃'Z̃)⁻¹` for
`Φ = (g/n)Z̃'Z̃`. -/
@[paper_result "Proposition 4.7" (verdict := partialProof) (severity := nit)]
alias prop_4_7' := gram_inv_zero_zero_eq_inv_norm_sq

/-! ### §5: heteroskedasticity-robust asymptotic e-processes -/

/-- Lemma 5.1, `k = 1`: eq. (20) is the normal-mixture likelihood ratio, a nonnegative
martingale. Nits: `Q_n` lacks a transpose and the proof drops a `½`. -/
@[paper_result "Lemma 5.1" (verdict := partialProof) (severity := nit)]
alias lemma_5_1' := martingale_gaussMixE

/-- Lemma 5.1, `k = 1`: eq. (20) as the normal-mixture closed form. -/
@[paper_result "Lemma 5.1" (verdict := partialProof) (severity := nit)]
alias lemma_5_1_closedForm := gaussMixE_eq_normalMixLR

/-- Proposition 5.2 (Einmahl's strong approximation, cited): not formalized. Nits: the moment
condition reads `≤ ∞` for `< ∞`, and its proof (and the opening of §5) writes
`Σ = E[εᵢwᵢwᵢ']` for `E[εᵢ²wᵢwᵢ']`. -/
paper_not_formalized "Proposition 5.2" (severity := nit) (scope := cited)

/-- Proposition 5.3, OLS: for i.i.d. `(wᵢ, yᵢ)` with invertible `Ω_W` and `E[wε] = 0`,
`γ̂_n → γ` almost surely (Mathlib's strong law and continuity of the matrix inverse). Nits: the
proof says the inverse sample Gram tends to `Ω_W` (for `Ω_W⁻¹`) and normalizes `Σ̂_n` by `1/n`,
the statement by `1/(n - p - d)`. The Lean statements assume pairwise independent, identically
distributed rows, weaker than the paper's i.i.d. sampling. -/
@[paper_result "Proposition 5.3" (verdict := asStated) (severity := nit)]
alias prop_5_3_ols := StrongConsistency.ae_tendsto_olsHat
/-- Proposition 5.3, sandwich meat: `Σ̂_n → Σ = E[ε²ww']` almost surely, for any normalizer
`n - c` (so both the statement's `n - p - d` and the proof's `n`), under entrywise moment
conditions implied by the printed ones. -/
@[paper_result "Proposition 5.3" (verdict := asStated) (severity := nit)]
alias prop_5_3_meat := StrongConsistency.ae_tendsto_meatHat
/-- Proposition 5.3, sandwich: `E Ω̂_n⁻¹ Σ̂_n Ω̂_n⁻¹ E' → Σ_E` almost surely. -/
@[paper_result "Proposition 5.3" (verdict := asStated) (severity := nit)]
alias prop_5_3_sandwich := StrongConsistency.ae_tendsto_sandwich

/-! ### Witnesses for Corollary 4.3, Lemma 5.1 and Proposition 5.3 -/

/-- The hypotheses of `IsLRProcess.pValue_typeI` are satisfiable. -/
@[paper_witness "Corollary 4.3"]
alias witness_pValue_typeI_applied := WitnessApplied.pValue_typeI_model
/-- The hypotheses of `martingale_gaussMixE` are satisfiable. -/
@[paper_witness "Lemma 5.1"]
alias witness_martingale_gaussMixE_applied := WitnessApplied.martingale_gaussMixE_model
/-- The hypotheses of `StrongConsistency.ae_tendsto_olsHat` are satisfiable. -/
@[paper_witness "Proposition 5.3"]
alias witness_ae_tendsto_olsHat_applied := WitnessApplied.ae_tendsto_olsHat_model
/-- The hypotheses of `StrongConsistency.ae_tendsto_meatHat` are satisfiable. -/
@[paper_witness "Proposition 5.3"]
alias witness_ae_tendsto_meatHat_applied := WitnessApplied.ae_tendsto_meatHat_model
/-- The hypotheses of `StrongConsistency.ae_tendsto_sandwich` are satisfiable. -/
@[paper_witness "Proposition 5.3"]
alias witness_ae_tendsto_sandwich_applied := WitnessApplied.ae_tendsto_sandwich_model

/-- Theorem 5.4 (robust asymptotic e-process): not formalized (strong approximation and the law
of the iterated logarithm). Slips around it: `Q_n` omits `- γ` in its first factor; the
homoskedastic plug-in `n s² Ω̂` should be `s² Ω̂`; and the standard errors of Section 7 lack a
square root (`se`) and multiply matrices that do not conform (`rse`). -/
paper_not_formalized "Theorem 5.4" (severity := minor)

/-- Theorem 5.5, first claim: `R(g, n, α) > R^G(g, n, α)` for every `n` with `ν = n - k > 0`
(`R = ∞` before the delayed start). The printed proof asserts its key step without argument. -/
@[paper_result "Theorem 5.5" (verdict := asStated) (severity := minor)]
alias thm_5_5 := gaussRadius_lt_tRadius

/-- Theorem 5.5, second claim: `R` is eventually finite and `R/R^G → 1`. -/
@[paper_result "Theorem 5.5" (verdict := asStated) (severity := minor)]
alias thm_5_5_ratio := tendsto_tRadius_div_gaussRadius

/-- Theorem 5.5, the step the paper asserts: `F(1) > 0`, from `x < sinh x` and the convexity of
`sinh`. -/
@[paper_result "Theorem 5.5" (verdict := asStated) (severity := minor)]
alias thm_5_5_step := radius_gap_endpoint_pos

/-- Theorem 5.5 at `g = 1`, `α = 1/2`, `r = k = 1`. -/
@[paper_witness "Theorem 5.5"]
alias thm_5_5_instance := radii_instance

/-! ### §6: randomized experiments -/

/-- Lemma 6.1, one covariate and a finitely supported population: the explicit `γ*` minimizes
the population risk and `α* = E[y]`. The covariate is centered at its population mean, as the
paper assumes; see the note for what sample centering changes. Nit: `Ω_W = E[w_i w_i]'`
for `E[w_i w_i']`. -/
@[paper_result "Lemma 6.1" (verdict := partialProof) (severity := nit)]
alias lemma_6_1' := popEx_lsResStar_sq_le

/-- Lemma 6.1: the population risk splits as `E[ε²] + E[(w'(γ* - γ))²]`. -/
@[paper_result "Lemma 6.1" (verdict := partialProof) (severity := nit)]
alias lemma_6_1_risk := popEx_lsRes_sq_eq

/-- Lemma 6.2, one covariate and a finitely supported population: `E[wε] = 0` for every
regressor. -/
@[paper_result "Lemma 6.2" (verdict := partialProof)]
alias lemma_6_2' := lsResStar_orthogonal

/-! ### Appendices -/

/-- Theorem A.1 is false as printed: `Λ = 1 + (d/ν) f` fails (`Λ = 4`, `1 + (d/ν) f = 2`). -/
@[paper_result "Theorem A.1" (verdict := corrected) (severity := minor)]
alias thm_A_1_false := printed_lrStat_counterexample

/-- Theorem A.1, corrected: `Λ = (1 + (d/ν) f)^{n/2}`. -/
@[paper_result "Theorem A.1" (verdict := corrected) (severity := minor)]
alias thm_A_1 := lrStat_eq_one_add_fStat_pow

/-- Theorem A.1: the likelihood ratio is `(‖(I - P_X)Y‖²/‖(I - P_W)Y‖²)^{n/2}`. -/
@[paper_result "Theorem A.1" (verdict := corrected) (severity := minor)]
alias thm_A_1_lr := lrStat_eq

/-- Theorem A.1, the test equivalence: `Λ > (1 + (d/ν) f_α)^{n/2}` exactly when `f > f_α`. -/
@[paper_result "Theorem A.1" (verdict := corrected) (severity := minor)]
alias thm_A_1_equiv := lt_lrStat_iff

/-- Theorem A.1, the null law, any `d`: `f ~ F(d, n - p - d)`. -/
@[paper_result "Theorem A.1" (verdict := corrected) (severity := minor)]
alias thm_A_1_null := hasLaw_fStat_null

/-- Theorem A.1, the law under `H₁`, any `d`: `f` is noncentral `F(d, n - p - d, λ)` with
`λ = ‖(I - P_X) Z δ‖²/σ² = δ'Z̃'Z̃δ/σ²`. -/
@[paper_result "Theorem A.1" (verdict := corrected) (severity := minor)]
alias thm_A_1_alt := hasLaw_fStat_alt

/-- Theorem A.1, the size, any `d`: rejecting when `f` exceeds the `1 - α` quantile of
`F(d, n - p - d)` has type-I error exactly `α`. -/
@[paper_result "Theorem A.1" (verdict := corrected) (severity := minor)]
alias thm_A_1_size := fTest_size

/-- Corollary A.2, any `d`: the classical confidence set has coverage exactly `1 - α`. -/
@[paper_result "Corollary A.2" (verdict := asStated)]
alias cor_A_2 := fConfSet_coverage

/-- Lemma B.1, `d = 1`: the residual sum of squares splits into three squares. -/
@[paper_result "Lemma B.1" (verdict := partialProof)]
alias lemma_B_1' := norm_sub_sub_smul_sq_eq

/-- Lemma B.2: the block inverse with the Schur complement `Z̃'Z̃ = Z'Z - Z'X(X'X)⁻¹X'Z` of
`X'X` is Mathlib's `Matrix.invOf_fromBlocks₁₁_eq`. Nit: `Z̃'Z̃⁻¹` lacks parentheses. -/
@[paper_result "Lemma B.2" (verdict := specialization) (severity := nit)]
alias lemma_B_2 := Matrix.invOf_fromBlocks₁₁_eq

/-- Lemma B.3 (strong consistency of the OLS quantities): not formalized. By hand it follows from
the Gaussian tail bound and Borel–Cantelli under the stated hypotheses. -/
paper_not_formalized "Lemma B.3"

/-- Lemma B.4: the Neumann series, from Mathlib's `NormedRing.inverse_one_sub`. -/
@[paper_result "Lemma B.4" (verdict := specialization) (scope := cited)]
alias lemma_B_4' := inverse_one_sub_eq_tsum

/-- Lemma B.5, `d = 1`: `log(1 - t) = -Σ_{k ≥ 1} t^k/k` for `|t| < 1`. The matrix version
(`log det(I - T)` as a trace series) is not formalized; the paper states it without proof. -/
@[paper_result "Lemma B.5" (verdict := partialProof)]
alias lemma_B_5 := hasSum_neg_log_one_sub

/-- Lemma C.1 (Einmahl 1989, cited): not formalized. -/
paper_not_formalized "Lemma C.1" (scope := cited)

/-- Lemma C.2 (the robust statistic is an asymptotic e-process): not formalized (asymptotic).
Nits: the proof divides by `E^G_n` where it means `log E^G_n` and writes `d/2` for `r/2`. -/
paper_not_formalized "Lemma C.2" (severity := nit)

/-- Lemma C.3 holds as stated (proved by Bernoulli's inequality). The printed proof swaps
"convex" and "concave" and writes `2λ - 1 > 0` for `λ < 1/2`; in that case the function
is concave and the curvature argument does not give the bound. Theorem 5.5 has `λ = r/(ν + r)`,
which is below `1/2` exactly when `ν > r`. -/
@[paper_result "Lemma C.3" (verdict := asStated) (severity := minor)]
alias lemma_C_3' := rpow_sub_rpow_one_sub_le

end Paper
end LindonHamTingley
end ExperimentLib
