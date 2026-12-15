/-
Index of Faridani & Leung, "Designing Spatial Treatments" (arXiv 2609.08335 v1), by the paper's
numbering. Assumptions 1–5, Theorems 1–4, Remarks 1–3 and Examples 1–2 have their own counters;
the appendix numbers by section: Definition A.1 and Lemma A.1 (§A, proof of Theorem 2), and
Lemmas B.1 (`ldt`), B.2 (`lNm`), B.3 (`lprod`), B.4 (`lovar`), B.5 (`lstein`), B.6
(`lballprob`) and Definitions B.1–B.2 (§B).

Everything is formalized design-based, conditional on the proto-sites: the Matérn marks are a
uniformly random ranking and the coins are Bernoulli(`p`). The exact results are proved: `ρᵢ`,
eq. `Se2`, the unbiasedness of `θ̂*`, Lemma B.3 for every `|S|`, eq. `s2e`, the exact mean of the
oracle variance estimator, the corrected bias bound and its `O_p(r^{−γ})` rate, and the
Rademacher / Paley–Zygmund core of Theorem 2 with its Step 1 construction. The CLT (Theorem 1),
the variance limit (Theorem 3), the consistency in Theorem 4 and the local-volume lemmas are
asymptotic statements about random proto-sites and are not formalized.
`docs/notes/faridani-leung-proof-check.md` gives the verdicts.

Each alias carries a `paper_result` or `paper_witness` tag for the results index
(`lake exe results_index`, `docs/notes/results-index.md`); the results without Lean content are
recorded with `paper_not_formalized`.
-/
module

public import ExperimentLib.Papers.FaridaniLeung.Witness
public import ExperimentLib.Papers.FaridaniLeung.Product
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

/-! ### §2: setup, design and estimators -/

/-- Assumption 1 for finitely many units, outcomes indexed by the treated proto-sites. -/
@[paper_result "Assumption 1" (verdict := asStated)]
alias assumption_1 := Spillover
/-- Assumption 1 for outcomes indexed by finite sets of points (used in Theorem 2). -/
@[paper_result "Assumption 1" (verdict := asStated)]
alias assumption1Points := PtSpillover

/-- §2.2: two potential sites are more than `r` apart (the paper says "at least `r`"). -/
@[paper_result "§2.2" (verdict := asStated)]
alias sec_2_2_separation := not_isPotential_pair

/-- §2.3: `ρᵢ = P(i ∈ ℳ_r | 𝒳ₙ) = 1/Nᵢ`. -/
@[paper_result "§2.3" (verdict := asStated)]
alias sec_2_3_rho := Pr_isPotential

/-! ### §3.1: normal approximation -/

/-- §3.1: `θ̂*` is unbiased for `n⁻¹∑τ(Xᵢ)` given the proto-sites, hence for `θ₀`; the display
writes `μ(Xᵢ, {∅})` for `μ(Xᵢ, ∅)`. -/
@[paper_result "§3.1" (verdict := asStated) (severity := nit)]
alias sec_3_1_unbiased := E_thetaStar

/-- Eq. `Zbias` with `r^{−γ}` is false: a counterexample with `c = γ = r = 1`. -/
@[paper_result "Eq. Zbias" (verdict := corrected) (severity := minor)]
alias eq_zbias_counterexample := FaridaniLeungWitness.zbias_counterexample
/-- Eq. `Zbias` corrected: `|θ̂ − θ̂*| ≤ c(r − sup Δ)^{−γ}·W` for every draw. -/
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
/-- Theorem 1, bias claim: `|θ̂ − θ̂*| = O_p(r^{−γ})` (Markov), uniformly in `n`. The CLT claim is
not formalized; its proof uses eq. `Norder`, which is false when `nβₙᵈ = o(log n)`. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := moderate)]
alias thm_1_Op := Pr_abs_thetaHat_sub_ge_le
/-- Non-vacuity: the corrected Theorem 1 bound on the `Zbias` configuration. -/
@[paper_witness "Theorem 1"]
alias thm_1_witness := FaridaniLeungWitness.witness_bias

/-- Remark 1: the rate-optimal `β` meets Ross's condition iff `γ > 2d`. The equivalence is for
`λₙ = n^{1/d}`, the case the remark treats; Lean proves the exponent comparison
`4/5 < 1/(1 + d/(2γ)) ↔ 2d < γ` behind it. -/
@[paper_result "Remark 1" (verdict := asStated)]
alias remark_1 := four_fifths_lt_rate_exp_iff

/-! ### §3.2: minimax rate -/

/-- Eq. `optr`: the bias and standard-deviation rates balance at `λ^{−d/(2 + d/γ)}`. -/
@[paper_result "Eq. optr" (verdict := asStated)]
alias eq_optr := optBeta_balance

/-- Remark 2, partly: the expected number of potential sites is `∑ᵢ 1/Nᵢ` exactly, given the
proto-sites. The remark's `O(βₙ^{−d})` order comes from Lemma B.1 and is not formalized. -/
@[paper_result "Remark 2" (verdict := partialProof)]
alias remark_2 := E_card_potential

/-- Theorem 2, Step 2: Paley–Zygmund for finite designs. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2_pz := paley_zygmund
/-- Theorem 2, Step 2: `E S⁴ ≤ 3(ES²)²` for Rademacher sums. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2_fourth := E_radSum_four_le
/-- Theorem 2, eq. `pz_bound`: `P(S² ≥ ½ES²) ≥ 1/12`. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2_pz_bound := Pr_radSum_sq_ge
/-- Theorem 2, Step 2: `P(∑wₖRₖ ≥ t) ≥ 1/24` when `2t²J ≤ (∑|wₖ|)²`. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2_step_2 := Pr_radSum_ge_of_abs
/-- Theorem 2, Step 3: a fixed sign vector does as well as the average. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2_step_3 := exists_signs
/-- Theorem 2, Step 1: the outcome `a⁻¹D_{k(x)}` satisfies Assumption 1 when `c ≥ 2^γ`. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2_step_1 := stepY_spillover
/-- Theorem 2, Step 1: it fails Assumption 1 for `c < 2^γ` (`γ = 1`); the paper allows any `c`,
and scaling the outcome by `min(1, c/2^γ)` repairs the proof. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2_step_1_counterexample := stepY_not_spillover
/-- Non-vacuity: the repaired Step 1 outcome with `c = 2^γ`. -/
@[paper_witness "Theorem 2"]
alias thm_2_witness := FaridaniLeungWitness.ptSpillover_stepY_id

/-! ### §3.3: variance -/

/-- Theorem 3: the exact decomposition `T₁ + T₂ + T₃` its proof starts from (eq. `s2e`); the
limit is not formalized. The proof's uniform `Nᵢ = nω_dβₙᵈf(X̃ᵢ)(1 + o(1))` fails near the
boundary of `supp(f)` and, for finite `c`, everywhere; only averages are needed. -/
@[paper_result "Theorem 3" (verdict := partialProof) (severity := moderate)]
alias thm_3_decomposition := var_sum_zStar

/-- Theorem 4, finite form: `E σ̃² = Var(θ̂* | 𝒳ₙ) + B̃` exactly. Eq. `Bconv` is missing the
factor `βₙ^{−d}` (`ℬₙ → 0`; `βₙ^{−d}ℬₙ` has the stated limit), and Step 1 of the proof drops
the mean-zero cross term `2n⁻²βₙ^{−d}∑ᵢⱼKᵢⱼZᵢ*(τⱼ − τ̄)`, which needs its own `o_p(1)` argument. -/
@[paper_result "Theorem 4" (verdict := partialProof) (severity := minor)]
alias thm_4_mean := E_sigmaOracle
/-- Theorem 4: `B̃ = ℬₙ + n⁻²∑(τᵢ − τ̄)²`. -/
@[paper_result "Theorem 4" (verdict := partialProof) (severity := minor)]
alias thm_4_bias_term := bTilde_eq
/-- Theorem 4: `ℬₙ` can be negative (`−8/9` on three sites), so conservativeness is only
asymptotic, as the paper says. -/
@[paper_result "Theorem 4" (verdict := partialProof) (severity := minor)]
alias thm_4_negative := FaridaniLeungWitness.bPaper_neg
/-- Theorem 4: on the same sites the oracle estimator's mean is below the variance for every `p`. -/
@[paper_result "Theorem 4" (verdict := partialProof) (severity := minor)]
alias thm_4_not_conservative := FaridaniLeungWitness.E_sigmaOracle_lt_var

/-! ### Appendix B -/

/-- Lemma B.2: the finite analogue fails (on a unit grid, an end site and the site just beyond
`r` give `Nᵢ/(Nᵢ − mᵢⱼ) = Nᵢ`); the a.s. statement for random proto-sites is refuted by argument
in the note (an interval end, or a corner of aperture at most `120°`), not in Lean. Used only
for Lemma B.3, which holds anyway. -/
@[paper_result "Lemma B.2" (verdict := notFormalized) (severity := moderate)]
alias lemma_B2_grid := FaridaniLeungWitness.lNm_ratio_unbounded

/-- Lemma B.3 for every `|S|`: `∏ₛ Nₛ·P(S ⊆ ℳ_r) ≤ |S|!`, deterministically. The proof's cases
`|S| = 3, 4` reduce to ratios that Lemma B.2 does not bound. -/
@[paper_result "Lemma B.3" (verdict := asStated) (severity := moderate)]
alias lemma_B3_general := prod_mul_Pr_allPotential_le
/-- Lemma B.3 as stated (`|S| ≤ 4`, bound `24`). -/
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

/-- Lemma B.4: the exact covariances; the `O(n²βₙᵈ)` rate rests on eq. `Norder`. -/
@[paper_result "Lemma B.4" (verdict := partialProof) (severity := minor)]
alias lemma_B4_cov := E_wStar_mul_sub
/-- Lemma B.4: `Var(Zᵢ*) + τᵢ² = Nᵢ(μ¹ᵢ²/p + μ⁰ᵢ²/(1 − p))`. -/
@[paper_result "Lemma B.4" (verdict := partialProof) (severity := minor)]
alias lemma_B4_var := E_wStar_sq
/-- Eq. `s2e`, exact. -/
@[paper_result "Eq. s2e" (verdict := asStated)]
alias eq_s2e := var_sum_zStar

/-! ### Not formalized -/

/-- Bounded response. As written (`∫_B |Yₓ(S)| dη < M` for every bounded `B`, uniformly in `n`)
it fails in the paper's own simulation (Poisson units, `N(0, 1)` noise, growing region); a bound
over sets of bounded diameter is meant. -/
paper_not_formalized "Assumption 2" (severity := minor)
/-- Regularity of the density `f` (Lipschitz boundary); needs Lebesgue measure on `ℝᵈ`. -/
paper_not_formalized "Assumption 3"
/-- Non-degeneracy `liminf βₙ^{−d}σₙ² > 0` a.s.; an asymptotic hypothesis. -/
paper_not_formalized "Assumption 4"
/-- Continuous limits `μ¹`, `μ⁰` of the uncontaminated means; asymptotic. -/
paper_not_formalized "Assumption 5"
/-- Scale-normalized outcomes satisfy Assumption 5; asymptotic. -/
paper_not_formalized "Example 1"
/-- Translation-invariant outcomes satisfy Assumption 5; asymptotic. -/
paper_not_formalized "Example 2"
/-- Continuity of `μ¹`, `μ⁰` from continuity of `s ↦ Yₓ({s})`; measure theory. -/
paper_not_formalized "Remark 3"
/-- The packing number. -/
paper_not_formalized "Definition A.1"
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
/-- The local-dependence Wasserstein bound, from Ross (2011) eqs. (3.9)–(3.12); the library has
only Ross's Theorem 3.6, which Remark 1 shows is too weak here. -/
paper_not_formalized "Lemma B.5"
/-- Lipschitz boundary (Adams). -/
paper_not_formalized "Definition B.1"
/-- Cone condition (Adams). -/
paper_not_formalized "Definition B.2"
/-- Ball probabilities. The two-ball form is false at a reentrant corner (the lens of two
boundary points can lie outside `supp(f)` at every scale); only the one-ball case `x = x'` is
used (Theorem 2, Step 1), and it holds. -/
paper_not_formalized "Lemma B.6" (severity := minor)

end Paper
end FaridaniLeung
end ExperimentLib
