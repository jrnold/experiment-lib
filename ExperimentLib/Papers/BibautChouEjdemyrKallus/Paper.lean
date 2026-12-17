/-
Index of Bibaut, Chou, Ejdemyr & Kallus, "Learning the covariance of treatment effects across
many weak experiments" (arXiv:2402.17637v2; KDD '24), by the paper's numbering. The paper numbers
two propositions and two assumptions; its other claims are displayed equations in Sections 3–4,
labelled here by section. Each result with mathematical content has an alias pointing to the Lean
result that formalizes it; where the printed statement is wrong, the alias names the
counterexample and the repair. `docs/notes/bibaut-chou-ejdemyr-kallus-proof-check.md` gives the
verdicts.

Not formalized:
* Section 4.1's 2SLS equivalence of the naive `β̂` and Section 4.3's LIMLK/TLS equivalence
  (matrix square roots and generalized eigenvectors).
* Section 4.4's `k`-class identity (projection matrices; checked exactly in Python).
* The consistency corollaries (`K → ∞`): only exact expectations are formalized.
* Sections 5–6 (simulations, the Netflix application).
-/
module

public import ExperimentLib.Papers.BibautChouEjdemyrKallus.Estimators
public import ExperimentLib.Papers.BibautChouEjdemyrKallus.NPIV
public import ExperimentLib.Papers.BibautChouEjdemyrKallus.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace BibautChouEjdemyrKallus
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Learning the covariance of treatment effects across many weak experiments"
  authors := ["Aurélien Bibaut", "Winston Chou", "Simon Ejdemyr", "Nathan Kallus"]
  arxiv := "2402.17637"
  arxivVersion := 2
  venue := some "KDD 2024"
  doi := some "10.1145/3637528.3672034"
  license := "arXiv non-exclusive distribution license 1.0 (the KDD version is CC BY 4.0)"
  formalPapers := .eligible
  linear := ["JRN-679"]
  note := "docs/notes/bibaut-chou-ejdemyr-kallus-proof-check.md"
  folders := ["ExperimentLib/Papers/BibautChouEjdemyrKallus"]

/-! ### §2: setup -/

/-- §2.2: `Λ_K`, the covariance of the true ATEs over the `K` experiments (divisor `K`). -/
@[paper_result "Section 2.2, Λ_K" (verdict := asStated)]
alias sec_2_2_lamK := CellModel.LamK
/-- §2.3: the OLS parameter `θ₁(Λ_K) = Λ_SS,K⁻¹ Λ_SY,K`. -/
@[paper_result "Section 2.3, θ₁" (verdict := asStated)]
alias sec_2_3_theta1 := theta1

/-! ### §3: causal models -/

/-- §3.1: with no direct effects, `θ₁(Λ_K) = β`. -/
@[paper_result "Section 3.1, β = θ₁ = θ₂" (verdict := asStated)]
alias sec_3_1_ols := theta1_eq_of_linear
/-- §3.1: with no direct effects, `Λ_K γ = 0` iff `γ_S = −γ_Y β`, so `θ₂,Ψ(Λ_K) = β` for
every `Ψ`. -/
@[paper_result "Section 3.1, β = θ₁ = θ₂" (verdict := asStated)]
alias sec_3_1_tls := theta2_eq_of_linear
/-- §3.1: `(1, −β)` is in the kernel of `Λ_K`. -/
@[paper_result "Section 3.1, β = θ₁ = θ₂" (verdict := asStated)]
alias sec_3_1_kernel := lam_kernel_witness
/-- §3.1: `h(S) = θ₁ᵀS` is an unbiased surrogate index when there are no direct effects. -/
@[paper_result "Section 3.1, surrogate index" (verdict := asStated)]
alias sec_3_1_proxy := proxy_no_direct

/-- §3.2: the printed INSIDE condition `π_Yᵀ Π_S = 0` does not give `θ₁ = β`:
`Π_S = (1, 2, 3)`, `π_Y = (2, −1, 0)` has `Cov_K(Π_S, π_Y) = −2/3`. -/
@[paper_result "Section 3.2, Λ_K under INSIDE" (verdict := corrected) (severity := moderate)]
alias sec_3_2_counterexample := inside_counterexample
/-- §3.2: in that example `θ₁(Λ_K) = β − 1`. -/
@[paper_result "Section 3.2, Λ_K under INSIDE" (verdict := corrected) (severity := moderate)]
alias sec_3_2_counterexample_value := inside_counterexample_value
/-- §3.2, repaired: `θ₁(Λ_K) = β + Λ_SS,K⁻¹ Cov_K(Π_S, π_Y)` for any direct effects. -/
@[paper_result "Section 3.2, Λ_K under INSIDE" (verdict := corrected) (severity := moderate)]
alias sec_3_2_formula := theta1_eq_add
/-- §3.2, repaired: `θ₁(Λ_K) = β` iff the direct effects are uncorrelated with the first stage
(centred INSIDE). -/
@[paper_result "Section 3.2, Λ_K under INSIDE" (verdict := corrected) (severity := moderate)]
alias sec_3_2_iff := theta1_eq_iff
/-- §3.2, repaired: under centred INSIDE the printed block form of `Λ_K` holds. -/
@[paper_result "Section 3.2, Λ_K under INSIDE" (verdict := corrected) (severity := moderate)]
alias sec_3_2_blocks := lam_inside
/-- §3.2: the ATE on `θ₁ᵀS` is the `S`-mediated effect, given `θ₁ = β` (centred INSIDE). -/
@[paper_result "Section 3.2, S-mediated ATE" (verdict := conditional)]
alias sec_3_2_mediated := proxy_mediated

/-- Proposition 1 is false as stated: with `h(s) = s²/2`, `θ₁ = 2 + 3ε/2` while the leading
term is `4/5`, a gap that does not shrink with `ε`. -/
@[paper_result "Proposition 1" (verdict := corrected) (severity := moderate)]
alias prop_1_counterexample := uncentred_lead_counterexample
/-- Proposition 1, repaired (one secondary metric): the centred leading term
`Cov_K(π, πg)/Var_K(π)` is within `Mε/c` of `θ₁` when `Var_K(π) ≥ cε²`. -/
@[paper_result "Proposition 1" (verdict := corrected) (severity := moderate)]
alias prop_1_repaired := abs_theta1_sub_centred_lead_le

/-! ### §4: estimators -/

/-- §4.1: `E[τ̂_g(t) τ̂_h(s)] = τ_g(t)τ_h(s) + 1{s = t}(4/n)Ω̄_t`. -/
@[paper_result "Section 4.1, naive estimator bias" (verdict := corrected) (severity := minor)]
alias sec_4_1_second_moment := CellModel.integral_tauHat_mul
/-- §4.1: `E Σ̂_K = Λ_K + (1 − 1/K)(4/n)Ω̄_K`; the paper drops the factor `1 − 1/K`. -/
@[paper_result "Section 4.1, naive estimator bias" (verdict := corrected) (severity := minor)]
alias sec_4_1_bias := CellModel.integral_sigmaHat

/-- §4.2: under complete randomization `E Λ̂₂(t) = τ(t)τ(t)ᵀ − (μₜ₁ + μₜ₀)(μₜ₁ + μₜ₀)ᵀ/(n − 1)`,
not `τ(t)τ(t)ᵀ`. -/
@[paper_result "Section 4.2, jackknifed second moment" (verdict := corrected) (severity := major)]
alias sec_4_2_lam2 := CellModel.integral_lam2Hat
/-- §4.2: constant outcomes `c` give `E Λ̂ᴶᴷ_K = −4c²/(n − 1) ≠ 0 = Λ_K` for every `K`. -/
@[paper_result "Section 4.2, jackknifed second moment" (verdict := corrected) (severity := major)]
alias sec_4_2_counterexample := jk_counterexample
/-- §4.2, repair: the split-sample covariance (two folds per experiment) is exactly unbiased in
the paper's design. -/
@[paper_result "Section 4.2, jackknifed second moment" (verdict := corrected) (severity := major)]
alias sec_4_2_split_sample := integral_cfHat_cell
/-- §4.2, repair: the split-sample covariance is unbiased for any disjoint unbiased folds. -/
@[paper_result "Section 4.2, jackknifed second moment" (verdict := corrected) (severity := major)]
alias sec_4_2_split_sample_general := integral_cfHat

/-- Proposition 2, exact: `E Λ̂ᴶᴷ_K = Λ_K − (4/N)Ω̄_K − K⁻¹∑ₜ(μₜ₁ + μₜ₀)(μₜ₁ + μₜ₀)ᵀ/(n − 1)`;
the last term is not `O(M/N)`. -/
@[paper_result "Proposition 2" (verdict := corrected) (severity := major)]
alias prop_2_exact := CellModel.integral_jkHat
/-- Proposition 2: constant outcomes violate the `O(M/N)` bound with `M = 0`. -/
@[paper_result "Proposition 2" (verdict := corrected) (severity := major)]
alias prop_2_counterexample := jk_counterexample
/-- Proposition 2, repaired: with outcomes centred within each experiment the bias is exactly
`−(4/N)Ω̄_K`, at most `4M/N`. -/
@[paper_result "Proposition 2" (verdict := corrected) (severity := major)]
alias prop_2_repaired := CellModel.abs_integral_jkHat_sub_le

/-- §4.4: under homoskedasticity `E Λ̂ᵀᶜ_K = Λ_K − (4/N)Ω`, not `Λ_K`. -/
@[paper_result "Section 4.4, TC unbiasedness" (verdict := corrected) (severity := minor)]
alias sec_4_4_tc := CellModel.integral_tcHat
/-- §4.4, repaired: `Σ̂_K − (1 − 1/K)(4/n)Ω` is exactly unbiased. -/
@[paper_result "Section 4.4, TC unbiasedness" (verdict := corrected) (severity := minor)]
alias sec_4_4_tc_fixed := CellModel.integral_tcHat_fixed

/-! ### Non-vacuity -/

/-- The constant-outcome model satisfies the hypotheses of Proposition 2 and §4.2. -/
@[paper_witness "Proposition 2"]
alias witness_const := constModel
/-- Proposition 2, exact, applies to the constant-outcome model with `K = m = 1`, `c = 1`. -/
@[paper_witness "Proposition 2"]
alias witness_prop_2_exact := WitnessApplied.integral_jkHat_model
/-- Proposition 2, repaired, applies to the centred constant model (`c = 0`, `B = 0`). -/
@[paper_witness "Proposition 2"]
alias witness_prop_2_repaired := WitnessApplied.abs_integral_jkHat_sub_le_model
/-- The kernel of `Λ_K` is nontrivial, so the TLS statement is not vacuous. -/
@[paper_witness "Section 3.1, β = θ₁ = θ₂"]
alias witness_kernel := lam_kernel_witness

/-! ### Not formalized -/

/-- §2.1 says each experiment "has two arms with `n` units" but every estimator uses `n/2` units
per arm and `N = Kn`. -/
paper_not_formalized "Section 2.1, data" (severity := nit)

/-- §3.1's error conditions `E[η | S, U, A] = 0` and `E[ε | S, U, A] = 0` force `η = 0`, because
`η` is a function of `(S, U, A)` within an experiment; `E[η | U, A] = 0` is meant. -/
paper_not_formalized "Section 3.1, error conditions" (severity := minor)

/-- Small effects, `‖π_S(t)‖∞ ≤ ε`: the hypothesis `hπ` of `abs_theta1_sub_centred_lead_le`. -/
paper_not_formalized "Assumption 1"

/-- Bounded Hessian: enters `abs_theta1_sub_centred_lead_le` through the Taylor bound
`|rₜ| ≤ Mπₜ²/2`, taken as a hypothesis. -/
paper_not_formalized "Assumption 2"

/-- The naive `β̂` is 2SLS with instrument `T` (a standard identity; not needed elsewhere). -/
paper_not_formalized "Section 4.1, 2SLS equivalence"

/-- The consistency corollary for `θᵢ(Λ̂ᴶᴷ_K)` as `K → ∞` with `n` fixed fails under complete
randomization, because the expectation keeps the `O(1/n)` level term (`integral_jkHat`); the law
of large numbers step is not formalized. -/
paper_not_formalized "Section 4.2, consistency corollary" (severity := major)

/-- LIMLK as TLS on the `Ω^{-1/2}`-transformed scatterplot. The noise term is
`(1 − 1/K)(4/n)I`, still isotropic, so the conclusion stands; the text's "smallest eigenvector of
`Λ_K`" should be the smallest generalized eigenvector of `(Λ_K, Ω)`, which is what `θ₂,Ω` uses. -/
paper_not_formalized "Section 4.3, LIMLK" (severity := nit)

/-- The `k`-class identity with `k = 1 + 4/n` holds only if `Ω` is estimated by the
within-experiment covariance of `D̃ = 2(2A − 1)D`, which estimates `4Ω̄` plus a level term, not
`Ω`. With the within-cell covariance of `D` the TC estimator is
`N⁻¹ D̃⁰ᵀ(P_T − n⁻¹M_{T×A})D̃⁰`; checked exactly in Python, where adding a constant to every
outcome changes the printed `k`-class estimate but not TC. -/
paper_not_formalized "Section 4.4, k-class identity" (severity := moderate)

/-- Simulations. -/
paper_not_formalized "Section 5"

/-- The Netflix application. -/
paper_not_formalized "Section 6"

end Paper
end BibautChouEjdemyrKallus
end ExperimentLib
