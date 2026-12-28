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
* Convergence as `K → ∞`: only exact expectations are formalized, and the counterexample to the
  jackknife's consistency corollary, whose estimator is not random.
* Proposition 1 for more than one secondary metric.
* Sections 5–6 (simulations, the Netflix application).
-/
module

public import ExperimentLib.Papers.BibautChouEjdemyrKallus.Estimators
public import ExperimentLib.Papers.BibautChouEjdemyrKallus.Jackknife
public import ExperimentLib.Papers.BibautChouEjdemyrKallus.NPIVModel
public import ExperimentLib.Papers.BibautChouEjdemyrKallus.Theta2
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
  source := .latex
  review := .rederivation

/-! ### §2: setup -/

/-- §2.2: `Λ_K`, the covariance of the true ATEs over the `K` experiments (divisor `K`). -/
@[paper_result "Section 2.2, Λ_K" (verdict := asStated) (scope := definition)]
alias sec_2_2_lamK := CellModel.LamK
/-- §2.3: the OLS parameter `θ₁(Λ_K) = Λ_SS,K⁻¹ Λ_SY,K`. -/
@[paper_result "Section 2.3, θ₁" (verdict := asStated) (scope := definition)]
alias sec_2_3_theta1 := theta1

/-- §2.3: `θ₂,Ψ(Λ) = −γ_S/γ_Y`, where `(Λ − κΨ)γ = 0` for the smallest `κ ≥ 0` with a solution,
read where `γ_Y ≠ 0`. -/
@[paper_result "Section 2.3, θ₂" (verdict := asStated) (severity := minor) (scope := definition)]
alias sec_2_3_theta2 := IsTheta2
/-- §2.3: applied to an indefinite matrix, as an estimate of `Λ_K` may be, the smallest-`κ ≥ 0` rule
skips the negative eigenvalue: for `[[1 − (u − 1/u), 1], [1, 1]]` and `Ψ = I`, `θ₂ = 1/u` if `u ≤ 1`
but `−u` if `u > 1`, a jump from 1 to −1 at a `Λ_K` with `β = 1` and no direct effects. -/
@[paper_result "Section 2.3, θ₂" (verdict := asStated) (severity := minor) (scope := definition)]
alias sec_2_3_theta2_jump := isTheta2_nearSingular

/-! ### §3: causal models -/

/-- §3.1: under the structural model with no direct effects, `τ_S(t) = π_S(t)`,
`τ_Y(t) = π_S(t)ᵀβ`, and `θ₁(Λ_K) = β`. -/
@[paper_result "Section 3.1, β = θ₁ = θ₂" (verdict := asStated)]
alias sec_3_1_ols := theta1_eq_beta
/-- §3.1: under the same model, `κ = 0` is the smallest generalized eigenvalue and
`θ₂,Ψ(Λ_K) = β`, for every `Ψ`. -/
@[paper_result "Section 3.1, β = θ₁ = θ₂" (verdict := asStated)]
alias sec_3_1_tls := theta2_eq_beta
/-- §3.1: if `τ_Y(t) = τ_S(t)ᵀβ` for every `t`, then `(1, −β)` is in the kernel of `Λ_K`. -/
@[paper_result "Section 3.1, β = θ₁ = θ₂" (verdict := asStated)]
alias sec_3_1_kernel := lam_kernel_witness
/-- §3.1: with no direct effects, the ATE on `Y` in a new experiment equals the difference in arm
means of `h(S) = Sᵀθ`, for `θ = θ₁(Λ_K)` and for `θ = θ₂,Ψ(Λ_K)`. -/
@[paper_result "Section 3.1, surrogate index" (verdict := asStated)]
alias sec_3_1_proxy := surrogate_index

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
/-- §3.2: under centred INSIDE, if `β ≠ 0` and the direct effects vary across experiments, the TLS
parameter with `Ψ = I` differs from `β`, which confirms the paper's remark on `θ₂,Ψ(Λ_K)`. -/
@[paper_result "Section 3.2, Λ_K under INSIDE" (verdict := corrected) (severity := moderate)]
alias sec_3_2_tls := not_isTheta2_of_direct
/-- §3.2: under the printed INSIDE condition the difference in arm means of `θ₁(Λ_K)ᵀS` need not be
the `S`-mediated effect: in the example above it is `β − 1`, and the natural indirect effect is
`β`. -/
@[paper_result "Section 3.2, S-mediated ATE" (verdict := corrected) (severity := moderate)]
alias sec_3_2_mediated_counterexample := mediated_counterexample
/-- §3.2, repaired: under centred INSIDE the natural indirect effect
`E[Y(a, S(1)) − Y(a, S(0))]` in a new experiment is `E[S(1) − S(0)]ᵀβ`, the difference in arm means
of `h(S) = Sᵀθ₁(Λ_K)`. -/
@[paper_result "Section 3.2, S-mediated ATE" (verdict := corrected) (severity := moderate)]
alias sec_3_2_mediated := mediated_ate

/-- Proposition 1 is false as stated: with `h(s) = s²/2`, `θ₁ = 2 + 3ε/2` while the leading
term is `4/5`; the gap tends to `6/5` as `ε → 0`. -/
@[paper_result "Proposition 1" (verdict := corrected) (severity := moderate)]
alias prop_1_counterexample := uncentred_lead_counterexample
/-- Proposition 1, repaired (one secondary metric): for twice-differentiable `h` with `|h''| ≤ M`,
`θ₁(Λ_K)` is within `Mε/c` of the centred leading term `Cov_K(π, πg)/Var_K(π)`,
`g(t) = E[h'(S(t, 0))]`, when `Var_K(π) ≥ cε²`. -/
@[paper_result "Proposition 1" (verdict := corrected) (severity := moderate)]
alias prop_1_repaired := prop1_centred
/-- Proposition 1: the centred leading term is not a weighted average of the gradients. With
gradients 1 and 0 and effects `(ε, 2ε)` it is `−1`, and `θ₁ = −1 + 3ε/2`. -/
@[paper_result "Proposition 1" (verdict := corrected) (severity := moderate)]
alias prop_1_negative_weight := centred_lead_negative_weight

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
/-- §4.2: with no unit-level noise, `n = 100`, treatment mean 2, and control mean 1, `τ(t)² = 1` but
`E Λ̂₂(t) = 10/11`. -/
@[paper_result "Section 4.2, jackknifed second moment" (verdict := corrected) (severity := major)]
alias sec_4_2_counterexample := lam2_counterexample
/-- §4.2, repair: centring each experiment's outcomes at their pooled sample mean leaves
`E Λ̂₂(t) = τ(t)τ(t)ᵀ + (4/n)Ω̄_t/(n − 1)`, whose bias does not depend on the outcome level. -/
@[paper_result "Section 4.2, jackknifed second moment" (verdict := corrected) (severity := major)]
alias sec_4_2_centred := CellModel.integral_lam2HatC
/-- §4.2, repair: the split-sample covariance (two folds per experiment) is exactly unbiased in
the paper's design with an even number of units per arm. -/
@[paper_result "Section 4.2, jackknifed second moment" (verdict := corrected) (severity := major)]
alias sec_4_2_split_sample := integral_cfHat_cell
/-- §4.2, repair: the split-sample covariance is unbiased for any disjoint unbiased folds. -/
@[paper_result "Section 4.2, jackknifed second moment" (verdict := corrected) (severity := major)]
alias sec_4_2_split_sample_general := integral_cfHat

/-- Proposition 2, exact: `E Λ̂ᴶᴷ_K = Λ_K − (4/N)Ω̄_K − K⁻¹∑ₜ(μₜ₁ + μₜ₀)(μₜ₁ + μₜ₀)ᵀ/(n − 1)`;
the last term is not `O(M/N)`. -/
@[paper_result "Proposition 2" (verdict := corrected) (severity := major)]
alias prop_2_exact := CellModel.integral_jkHat
/-- Proposition 2 is false: no constant `C` gives `|E Λ̂ᴶᴷ_K − Λ_K| ≤ CM/N` for all `M > 0` and all
designs with within-cell covariances bounded by `M`, even with `Λ_K > 0`. -/
@[paper_result "Proposition 2" (verdict := corrected) (severity := major)]
alias prop_2_counterexample := jk_no_uniform_bound
/-- Proposition 2, repaired: if the two arm means of one metric sum to zero in each experiment
(centring at the true means), the bias is at most `4M/N`. -/
@[paper_result "Proposition 2" (verdict := corrected) (severity := major)]
alias prop_2_repaired := CellModel.abs_integral_jkHat_sub_le
/-- Proposition 2 with outcomes centred at each experiment's sample mean:
`E Λ̂ᴶᴷ_K = Λ_K − (4/N)Ω̄_K + 4Ω̄_K/(n(n − 1))`; the last term does not shrink with `K`. -/
@[paper_result "Proposition 2" (verdict := corrected) (severity := major)]
alias prop_2_centred := CellModel.integral_jkHatC

/-- §4.2: `θ₁(Λ̂ᴶᴷ_K)` is not consistent as `K → ∞` with `n` fixed. With `n = 100`, no unit-level
noise, `Y = 1` (`β = 0`), and `S = 1` except `S = 2` in the treatment arm of every other experiment,
`Λ_SS = 1/4` and `θ₁(Λ_K) = 0`, but `θ₁(Λ̂ᴶᴷ_K) = −20/73` for every even `K`. -/
@[paper_result "Section 4.2, consistency corollary" (verdict := falseCounterexample)
  (severity := major)]
alias sec_4_2_inconsistent := jk_theta1_inconsistent

/-- §4.4: under homoskedasticity `E Λ̂ᵀᶜ_K = Λ_K − (4/N)Ω`, not `Λ_K`. -/
@[paper_result "Section 4.4, TC unbiasedness" (verdict := corrected) (severity := minor)]
alias sec_4_4_tc := CellModel.integral_tcHat
/-- §4.4, repaired: `Σ̂_K − (1 − 1/K)(4/n)Ω` is exactly unbiased. -/
@[paper_result "Section 4.4, TC unbiasedness" (verdict := corrected) (severity := minor)]
alias sec_4_4_tc_fixed := CellModel.integral_tcHat_fixed

/-! ### Non-vacuity -/

/-- The constant-outcome model is an instance of the design of Proposition 2 and §4.2. -/
@[paper_witness "Proposition 2"]
alias witness_const := constModel
/-- Proposition 2, exact, applies to the constant-outcome model with `K = m = 1`, `c = 1`. -/
@[paper_witness "Proposition 2"]
alias witness_prop_2_exact := WitnessApplied.integral_jkHat_model
/-- Proposition 2, repaired, applies to the centred constant model (`c = 0`, `B = 0`). -/
@[paper_witness "Proposition 2"]
alias witness_prop_2_repaired := WitnessApplied.abs_integral_jkHat_sub_le_model
/-- §3.1 on two fair-coin experiments with first-stage effects 0 and 1: `θ₁(Λ_K) = β = 2`. -/
@[paper_witness "Section 3.1, β = θ₁ = θ₂"]
alias witness_theta1 := WitnessApplied.theta1_model
/-- §3.1 on the same experiments: `θ₂,Ψ(Λ_K) = β = 2` with `Ψ = I`. -/
@[paper_witness "Section 3.1, β = θ₁ = θ₂"]
alias witness_theta2 := WitnessApplied.theta2_model
/-- §3.1's surrogate index on the same experiments and a new one with first-stage effect 1. -/
@[paper_witness "Section 3.1, surrogate index"]
alias witness_surrogate := WitnessApplied.surrogate_model
/-- §3.2's `S`-mediated ATE, repaired, with first-stage effects `(0, 1, 2)` and direct effects
`(1, −2, 1)`. -/
@[paper_witness "Section 3.2, S-mediated ATE"]
alias witness_mediated := WitnessApplied.mediated_model
/-- Proposition 1, repaired, with `h(s) = s²/2`, effects `(1, 2)`, `ε = 2`, and `c = 1/16`. -/
@[paper_witness "Proposition 1"]
alias witness_prop_1_repaired := WitnessApplied.prop1_model

/-! ### Not formalized -/

/-- §2.1 says each experiment "has two arms with `n` units" but every estimator uses `n/2` units
per arm and `N = Kn`. -/
paper_not_formalized "Section 2.1, data" (severity := nit) (scope := definition)

/-- §3.1's error conditions `E[η | S, U, A] = 0` and `E[ε | S, U, A] = 0` force `η = 0`, because
`η` is a function of `(S, U, A)` within an experiment; `E[η | U, A] = 0` is meant. -/
paper_not_formalized "Section 3.1, error conditions" (severity := minor) (scope := definition)

/-- Small effects, `‖π_S(t)‖∞ ≤ ε`: the hypothesis `hπ` of `prop1_centred`. -/
paper_not_formalized "Assumption 1" (scope := definition)

/-- Bounded Hessian: the hypotheses `hd1`, `hd2`, and `hH` of `prop1_centred`, for one secondary
metric. -/
paper_not_formalized "Assumption 2" (scope := definition)

/-- The naive `β̂` is 2SLS with instrument `T` (a standard identity; not needed elsewhere). -/
paper_not_formalized "Section 4.1, 2SLS equivalence"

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
paper_not_formalized "Section 5" (scope := noClaim)

/-- The Netflix application. -/
paper_not_formalized "Section 6" (scope := noClaim)

end Paper
end BibautChouEjdemyrKallus
end ExperimentLib
