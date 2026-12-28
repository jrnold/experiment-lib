/-
Index of Faridani & Leung, "Designing Spatial Treatments" (arXiv 2609.08335 v1), by the paper's
numbering. Assumptions 1–5, Theorems 1–4, Remarks 1–3 and Examples 1–2 have their own counters;
the appendix numbers by section: Definition A.1 and Lemma A.1 (§A, proof of Theorem 2), and
Lemmas B.1 (`ldt`), B.2 (`lNm`), B.3 (`lprod`), B.4 (`lovar`), B.5 (`lstein`), B.6
(`lballprob`) and Definitions B.1–B.2 (§B).

The design results are proved conditional on the proto-sites: the Matérn marks are a uniformly
random ranking and the coins are Bernoulli(`p`). Units are distributed by a general measure `η`, and
outcomes are indexed by finite sets of treated points, as in the paper. Proved: `ρᵢ`, eq. `Se2`,
the unbiasedness of `θ̂*` for `θ₀`, Lemma B.3 for every `|S|`, eq. `s2e`, the exact mean of the
oracle variance estimator, the corrected bias bound and its `O_p(r^{−γ})` rate, Lemma B.5, and the
Rademacher and Paley–Zygmund steps of Theorem 2. Examples 1 and 2 are refuted as printed and
repaired. The CLT (Theorem 1), the minimax rate (Theorem 2), the variance limit (Theorem 3), the
consistency in Theorem 4, and the local-volume lemmas are statements about random proto-sites or
packings and are not formalized.
`docs/notes/faridani-leung-proof-check.md` gives the verdicts.

Each alias carries a `paper_result` or `paper_witness` tag for the results index
(`lake exe results_index`, `docs/notes/results-index.md`); the results without Lean content are
recorded with `paper_not_formalized`.
-/
module

public import ExperimentLib.Papers.FaridaniLeung.Witness
public import ExperimentLib.Papers.FaridaniLeung.Product
public import ExperimentLib.Papers.FaridaniLeung.Stein
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace FaridaniLeung
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Designing Spatial Treatments"
  authors := ["Stefan Faridani", "Michael P. Leung"]
  arxiv := "2609.08335"
  arxivVersion := 1
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-666"]
  note := "docs/notes/faridani-leung-proof-check.md"
  folders := ["ExperimentLib/Papers/FaridaniLeung"]
  source := .latex
  review := .rederivation

/-! ### §2: setup, design and estimators -/

/-- Assumption 1 for given constants `c` and `γ`: outcomes under two finite treatment sets that
agree on `B(x, s)` differ by at most `c·s^{−γ}`. -/
@[paper_result "Assumption 1" (verdict := asStated) (scope := definition)]
alias assumption_1 := PtSpillover

/-- Assumption 2 as printed, for given `c₀` and `M`. The bound `M` is uniform over every bounded
`B`, which fails in the paper's own simulation and, by a hand argument in the note, makes Theorem 2
false as printed; the proofs need only sets `B` of bounded diameter. -/
@[paper_result "Assumption 2" (verdict := asStated) (severity := minor) (scope := definition)]
alias assumption_2 := BoundedResponse

/-- Assumption 5: `μ(λₙX̃₁, {λₙX̃₁})` and `μ(λₙX̃₁, ∅)` are continuous functions of `X̃₁` that do
not depend on `n`. -/
@[paper_result "Assumption 5" (verdict := asStated) (scope := definition)]
alias assumption_5 := ScaledSiteMeans

/-- §2.2: two potential sites are more than `r` apart (the paper says "at least `r`"). -/
@[paper_result "§2.2" (verdict := asStated)]
alias sec_2_2_separation := not_isPotential_pair

/-- §2.3: `ρᵢ = P(i ∈ ℳ_r | 𝒳ₙ) = 1/Nᵢ`. -/
@[paper_result "§2.3" (verdict := asStated)]
alias sec_2_3_rho := Pr_isPotential

/-! ### §3.1: normal approximation -/

/-- §3.1: `θ̂*` is unbiased for `θ₀`, averaging over the proto-sites, the marks and the coins. The
paper's display writes `μ(Xᵢ, {∅})` for `μ(Xᵢ, ∅)`. -/
@[paper_result "§3.1" (verdict := asStated) (severity := nit)]
alias sec_3_1_unbiased := integral_E_thetaStar
/-- §3.1: given the proto-sites, `θ̂*` has mean `n⁻¹∑τ(Xᵢ)`. -/
@[paper_result "§3.1" (verdict := asStated) (severity := nit)]
alias sec_3_1_conditional_mean := E_thetaStar
/-- Non-vacuity: `E θ̂* = θ₀` with one uniform proto-site. -/
@[paper_witness "§3.1"]
alias sec_3_1_witness := FaridaniLeungWitness.witness_unbiased

/-- Eq. `Zbias` with `r^{−γ}` is false under Assumptions 1 and 2: with `c = γ = r = 1` and
`Δ = [0, 1/2]` the difference is `5/4 > 1` for an open set of proto-site positions. -/
@[paper_result "Eq. Zbias" (verdict := corrected) (severity := minor)]
alias eq_zbias_counterexample := FaridaniLeungWitness.zbias_counterexample
/-- Eq. `Zbias` corrected, site by site: `|μ(Xᵢ, 𝐒) − μ(Xᵢ, {Xᵢ})| ≤ c(r − sup Δ)^{−γ}` for a
treated potential site, and the same for an untreated one with `μ(Xᵢ, ∅)`. -/
@[paper_result "Eq. Zbias" (verdict := corrected) (severity := minor)]
alias eq_zbias_site := abs_siteMean_treated_sub_le
/-- Eq. `Zbias` corrected, summed: `|θ̂ − θ̂*| ≤ c(r − sup Δ)^{−γ}·W` for every draw. -/
@[paper_result "Eq. Zbias" (verdict := corrected) (severity := minor)]
alias eq_zbias_corrected := abs_thetaHat_sub_le
/-- Eq. `Zbias`: the corrected geometric step (agreement on `B(x, r − sup Δ)`). -/
@[paper_result "Eq. Zbias" (verdict := corrected) (severity := minor)]
alias eq_zbias_geometry := treated_agree

/-- Theorem 1, bias claim: `E W = 2` exactly. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := moderate)]
alias thm_1_EW := E_wBound
/-- Theorem 1, bias claim: `E|θ̂ − θ̂*| ≤ 2c(r − sup Δ)^{−γ}`. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := moderate)]
alias thm_1_bias := abs_bias_thetaHat_le
/-- Theorem 1, bias claim: `E|θ̂ − θ̂*| ≤ 2^{γ+1}c·r^{−γ}` once `sup Δ ≤ r/2`. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := moderate)]
alias thm_1_bias_rate := abs_bias_le_rpow
/-- Theorem 1, bias claim: given any proto-sites, `P(|θ̂ − θ̂*| ≥ K·r^{−γ}) ≤ 2^{γ+1}c/K` once
`sup Δ ≤ r/2`, a bound free of `n`, which is the claimed `O_p(r^{−γ})`. The CLT claim is not
formalized; its proof uses eq. `Norder`, which is false when `nβₙᵈ = o(log n)`. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := moderate)]
alias thm_1_Op := Pr_abs_thetaHat_sub_ge_le
/-- Non-vacuity: the corrected Theorem 1 bound on the `Zbias` configuration. -/
@[paper_witness "Theorem 1"]
alias thm_1_witness := FaridaniLeungWitness.witness_bias

/-- Remark 1, the exponent comparison only: `4/5 < 1/(1 + d/(2γ)) ↔ 2d < γ`, which decides when the
rate-optimal `β` is `o(n^{−4/(5d)})` for `λₙ = n^{1/d}`. The order `O_p(n²βₙ^{5d/2})` of Ross's
bound is not formalized. The remark prints `liminf βₙ^{d/2}σₙ > 0` for `liminf βₙ^{−d/2}σₙ > 0`. -/
@[paper_result "Remark 1" (verdict := partialProof) (severity := nit)]
alias remark_1 := four_fifths_lt_rate_exp_iff

/-! ### §3.2: minimax rate -/

/-- Eq. `optr`: the bias and standard-deviation rates balance at `λ^{−d/(2 + d/γ)}`. -/
@[paper_result "Eq. optr" (verdict := asStated)]
alias eq_optr := optBeta_balance

/-- Remark 2, partly: the expected number of potential sites is `∑ᵢ 1/Nᵢ` exactly, given the
proto-sites. The remark's `O(βₙ^{−d})` order comes from Lemma B.1 and is not formalized. -/
@[paper_result "Remark 2" (verdict := partialProof)]
alias remark_2 := E_card_potential

/-- Theorem 2 is not formalized: the packing argument and the reduction from an estimator to a
signed sum are missing, and the tagged results are steps of its proof. This one is Paley–Zygmund for
finite designs (Step 2). The theorem's class, weights that depend on `x`, `𝐒`, and `n`, does not
contain `θ̂`, whose weights also depend on the proto-sites and on the untreated potential sites; the
proof covers weights that depend on any randomness of the design. -/
@[paper_result "Theorem 2" (verdict := notFormalized) (severity := minor)]
alias thm_2_pz := paley_zygmund
/-- Theorem 2, Step 2: `E S⁴ ≤ 3(ES²)²` for Rademacher sums. -/
@[paper_result "Theorem 2" (verdict := notFormalized) (severity := minor)]
alias thm_2_fourth := E_radSum_four_le
/-- Theorem 2, eq. `pz_bound`: `P(S² ≥ ½ES²) ≥ 1/12`. -/
@[paper_result "Theorem 2" (verdict := notFormalized) (severity := minor)]
alias thm_2_pz_bound := Pr_radSum_sq_ge
/-- Theorem 2, Step 2: `P(∑wₖRₖ ≥ t) ≥ 1/24` when `2t²J ≤ (∑|wₖ|)²`. -/
@[paper_result "Theorem 2" (verdict := notFormalized) (severity := minor)]
alias thm_2_step_2 := Pr_radSum_ge_of_abs
/-- Theorem 2, Step 3: a fixed sign vector does as well as the average. -/
@[paper_result "Theorem 2" (verdict := notFormalized) (severity := minor)]
alias thm_2_step_3 := exists_signs
/-- Theorem 2, Step 1, repaired: the outcome `a⁻¹D_{k(x)}·1{‖x − k(x)‖ ≤ h}`, `h = a^{1/γ}`,
satisfies Assumption 1 with `c = 2^γ`. -/
@[paper_result "Theorem 2" (verdict := notFormalized) (severity := minor)]
alias thm_2_step_1 := stepYLocal_spillover
/-- Theorem 2, Step 1: the printed outcome `a⁻¹D_{k(x)}` violates Assumption 1 for every `c` (`γ =
1`, cover `{0}` of `[−h, h]`), because units far from the region still respond to treatments near
`k(x)`. -/
@[paper_result "Theorem 2" (verdict := notFormalized) (severity := minor)]
alias thm_2_step_1_counterexample := stepY_not_spillover
/-- Theorem 2, Step 1: even the repaired outcome needs `c ≥ 2^γ` (shown for `γ = 1`). Assumption 1
says "there exist `c, γ`", so the proof may take that `c`; this is a reading, not an error. -/
@[paper_result "Theorem 2" (verdict := notFormalized) (severity := minor)]
alias thm_2_step_1_constant := stepYLocal_not_spillover
/-- Non-vacuity: the repaired Step 1 outcome with `c = 2^γ`. -/
@[paper_witness "Theorem 2"]
alias thm_2_witness := FaridaniLeungWitness.ptSpillover_stepYLocal_zero

/-! ### §3.3: variance -/

/-- Theorem 3 is not formalized; this is the exact decomposition `T₁ + T₂ + T₃` its proof starts
from (eq. `s2e`). The proof's uniform `Nᵢ = nω_dβₙᵈf(X̃ᵢ)(1 + o(1))` fails near the
boundary of `supp(f)` and, for finite `c`, everywhere; only averages are needed. -/
@[paper_result "Theorem 3" (verdict := notFormalized) (severity := moderate)]
alias thm_3_decomposition := var_sum_zStar

/-- Theorem 4 is not formalized; this is an exact identity for the oracle estimator `σ̃²`, which
uses the summands of `θ̂*` and the true `τ̄`: `E σ̃² = Var(θ̂* | 𝒳ₙ) + B̃`. Eq. `Bconv` is missing
the factor `βₙ^{−d}` (`ℬₙ → 0`; `βₙ^{−d}ℬₙ` has the stated limit), and Step 1 of the proof drops the
mean-zero cross term `2n⁻²βₙ^{−d}∑ᵢⱼKᵢⱼZᵢ*(τⱼ − τ̄)`, which needs its own `o_p(1)` argument. -/
@[paper_result "Theorem 4" (verdict := notFormalized) (severity := minor)]
alias thm_4_mean := E_sigmaOracle
/-- Theorem 4: `B̃ = ℬₙ + n⁻²∑(τᵢ − τ̄)²`. -/
@[paper_result "Theorem 4" (verdict := notFormalized) (severity := minor)]
alias thm_4_bias_term := bTilde_eq
/-- Theorem 4: `ℬₙ` can be negative (`−8/9` on three sites at `0, 3/2, 3` with
`τ = (1, −2, 1)`). -/
@[paper_result "Theorem 4" (verdict := notFormalized) (severity := minor)]
alias thm_4_negative := FaridaniLeungWitness.bPaper_neg
/-- Theorem 4: on the same sites the oracle estimator's mean is below the variance for every `p`. -/
@[paper_result "Theorem 4" (verdict := notFormalized) (severity := minor)]
alias thm_4_not_conservative := FaridaniLeungWitness.E_sigmaOracle_lt_var

/-- Example 1 is false as printed: Assumption 5 asks for equality at every `n`, and
`Yₓ(S) = min((x/λₙ)², 1)` with Lebesgue `η` and `Δ = [0, 1]` has `μ(λₙx, ∅) = x² + 1/(3λₙ²)`. -/
@[paper_result "Example 1" (verdict := corrected) (severity := minor)]
alias example_1_counterexample := scaledOutcome_not_scaledSiteMeans
/-- Example 1 repaired: where `g(·, {x})` and `g(·, ∅)` are continuous at `x`, `μ(λₙx, {λₙx})` and
`μ(λₙx, ∅)` converge to `g(x, {x})` and `g(x, ∅)`. -/
@[paper_result "Example 1" (verdict := corrected) (severity := minor)]
alias example_1_limit := tendsto_siteMean_scaledOutcome
/-- Example 1 with Assumption 1 under constants free of `n`: `g(y, S)` depends on `S` only through
`1{y ∈ S}`, so no treatment affects a unit at another location. -/
@[paper_result "Example 1" (verdict := corrected) (severity := minor)]
alias example_1_no_spillovers := eq_of_scaledOutcome_spillover
/-- Non-vacuity: the repaired Example 1 in the counterexample's configuration. -/
@[paper_witness "Example 1"]
alias example_1_witness := tendsto_siteMean_capSq

/-- Example 2 is false as printed: with `η` = Lebesgue measure plus a point mass at `0`, a
translation-invariant outcome has `μ(s, {s}) = 2/3` near `0` and `1/2` far from it. -/
@[paper_result "Example 2" (verdict := corrected) (severity := minor)]
alias example_2_counterexample := translationInvariant_not_scaledSiteMeans
/-- Example 2 repaired: Assumption 5 holds if `η` is translation invariant too (the proof takes
`μ¹` and `μ⁰` constant). -/
@[paper_result "Example 2" (verdict := corrected) (severity := minor)]
alias example_2_repaired := scaledSiteMeans_of_translationInvariant
/-- Non-vacuity: Lebesgue `η` with a translation-invariant outcome satisfies Assumption 5. -/
@[paper_witness "Example 2" "Assumption 5"]
alias example_2_witness := scaledSiteMeans_nearY

/-! ### Appendix B -/

/-- Lemma B.2: the finite analogue fails (on a unit grid, an end site and the site just beyond
`r` give `Nᵢ/(Nᵢ − mᵢⱼ) = Nᵢ`); the a.s. statement for random proto-sites is refuted by argument
in the note (an interval end, a corner of aperture at most `120°`, or, when `nβₙᵈ = o(log n)`, an
interior point), not in Lean. Used only for Lemma B.3, which holds anyway. -/
@[paper_result "Lemma B.2" (verdict := notFormalized) (severity := moderate)]
alias lemma_B2_grid := FaridaniLeungWitness.lNm_ratio_unbounded

/-- Lemma B.3 for every `|S|`: `∏ₛ Nₛ·P(S ⊆ ℳ_r) ≤ |S|!`, deterministically. The proof's cases
`|S| = 3, 4` reduce to ratios that Lemma B.2 does not bound. -/
@[paper_result "Lemma B.3" (verdict := asStated) (severity := moderate)]
alias lemma_B3_general := prod_mul_Pr_allPotential_le
/-- Lemma B.3's case `|S| ≤ 4`, with the constant `24` for the paper's `O(1)`. -/
@[paper_result "Lemma B.3" (verdict := asStated) (severity := moderate)]
alias lemma_B3_stated := prod_nCount_E_mInd_le
/-- Lemma B.3: the induction behind the general bound. -/
@[paper_result "Lemma B.3" (verdict := asStated) (severity := moderate)]
alias lemma_B3_induction := prod_mul_Pr_and_allPotential_le
/-- Lemma B.3: the three-site ratio in the proof is unbounded while the pairwise ones stay `≤ 2`. -/
@[paper_result "Lemma B.3" (verdict := asStated) (severity := moderate)]
alias lemma_B3_proof_gap := FaridaniLeungWitness.lprod_ratio_unbounded

/-- Eq. `Se2`: `NᵢNⱼ P(i, j ∈ ℳ_r) = (Nᵢ + Nⱼ)/(Nᵢ + Nⱼ − mᵢⱼ)` beyond `r`. -/
@[paper_result "Eq. Se2" (verdict := asStated)]
alias eq_se2 := mul_Pr_isPotential_pair
/-- Eq. `Se2`: the bound `≤ 2`. -/
@[paper_result "Eq. Se2" (verdict := asStated)]
alias eq_se2_bound := mul_Pr_isPotential_pair_le_two
/-- Eq. `Se2`, case within `r`: probability zero. -/
@[paper_result "Eq. Se2" (verdict := asStated)]
alias eq_se2_within := Pr_isPotential_pair_of_le
/-- Eq. `Se2`, case beyond `2r`: independence. -/
@[paper_result "Eq. Se2" (verdict := asStated)]
alias eq_se2_indep := Pr_isPotential_pair_indep

/-- Lemma B.4 is not formalized: its `O(n²βₙᵈ)` rate rests on eq. `Norder`. These are the exact
covariances the rate is read from. -/
@[paper_result "Lemma B.4" (verdict := notFormalized) (severity := moderate)]
alias lemma_B4_cov := E_wStar_mul_sub
/-- Lemma B.4: `E[wᵢ²] = Nᵢ(μ¹ᵢ²/p + μ⁰ᵢ²/(1 − p))`, where `wᵢ = Zᵢ* + τᵢ`. -/
@[paper_result "Lemma B.4" (verdict := notFormalized) (severity := moderate)]
alias lemma_B4_var := E_wStar_sq
/-- Eq. `s2e`, exact. -/
@[paper_result "Eq. s2e" (verdict := asStated)]
alias eq_s2e := var_sum_zStar

/-- Lemma B.5: the local-dependence Wasserstein bound, derived from PaperLib's
`wassersteinEDist_one_localDependence_variance_le`. -/
@[paper_result "Lemma B.5" (verdict := asStated) (scope := cited)]
alias lemma_B5 := wassersteinEDist_dependencyGraph_le

/-! ### Not formalized -/

/-- Regularity of the density `f` (Lipschitz boundary); needs Lebesgue measure on `ℝᵈ`. -/
paper_not_formalized "Assumption 3" (scope := definition)
/-- Non-degeneracy `liminf βₙ^{−d}σₙ² > 0` a.s.; an asymptotic hypothesis. -/
paper_not_formalized "Assumption 4" (scope := definition)
/-- Continuity of `μ¹`, `μ⁰` from continuity of `s ↦ Yₓ({s})`; measure theory. -/
paper_not_formalized "Remark 3"
/-- The packing number. -/
paper_not_formalized "Definition A.1" (scope := definition)
/-- Packing numbers of `supp(f)`. The statement and the proof of Theorem 2 pack
`λₙ^{−1}supp(f)` where `λₙ supp(f)` is meant; the proof writes `o(tₙᵈ)` for `o(tₙ^{−d})` and
`sₙ` for `tₙ`. -/
paper_not_formalized "Lemma A.1" (severity := nit)
/-- Local volumes. `(hbc)` is an absolute `o(1)` bound on `Nᵢ/n`, useless since `pᵢ → 0`;
`(lebdt)` should read `ω_d f(x)` (interior) rather than `Vol(B(x, 1) ∩ supp f)·f(x)`; and eq.
`Norder`, `maxᵢ N(i, c rₙ) = O(nβₙᵈ)` a.s., does not follow and is false when `nβₙᵈ = o(log n)`
(the maximum of `n` binomials with mean `μ = o(log n)` is of order `log n/log(log n/μ) ≫ μ`).
Theorems 1 and 4 and Lemma B.4 rely on it; sums replace maxima in their proofs. -/
paper_not_formalized "Lemma B.1" (severity := moderate)
/-- Lipschitz boundary (Adams). -/
paper_not_formalized "Definition B.1" (scope := definition)
/-- Cone condition (Adams). -/
paper_not_formalized "Definition B.2" (scope := definition)
/-- Ball probabilities. The two-ball form is false at a reentrant corner: the lens of two boundary
points on either side of the notch can lie outside `supp(f)` at every scale. Only the one-ball case
`x = x'` is used (Theorem 2, Step 1); under TauCeti's definition of a Lipschitz domain it is
`exists_pos_mul_measure_closedBall_le_measure_closedBall_inter`. -/
paper_not_formalized "Lemma B.6" (severity := minor)

end Paper
end FaridaniLeung
end ExperimentLib
