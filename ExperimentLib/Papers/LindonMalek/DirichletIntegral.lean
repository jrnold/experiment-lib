/-
Eq. (3) of Lindon & Malek (arXiv:2011.03567v2) as a ratio of marginal likelihoods (Appendix A.4).

Under `M₁` the parameter has the prior `Dirichlet(α₀)` (`TauCeti.Probability.dirichletMeasure`), so
the probability of the sequence `x₁, …, x_n` is `∫ ∏_k θ(x_k) dDirichlet(α₀)`; under `M₀` it is
`∏_k θ₀(x_k)`. The Dirichlet moments are TauCeti's `integral_prod_pow_dirichletMeasure`.

* `dirRatio_eq_integral`: `B(α + s)/B(α) = ∫ θ^s dDirichlet(α)`.
* `prod_observations_eq_prod_counts`: `∏_k θ(x_k) = θ^{S_n}`.
* `bfProc_eq_marginal_div`: **eq. (3)**, `BF₁₀(x_{1:n}) = p(x_{1:n} | M₁)/p(x_{1:n} | M₀)` is the
  closed form `B(α₀ + S_n)/B(α₀) · 1/θ₀^{S_n}`.
-/
module

public import ExperimentLib.Papers.LindonMalek.Martingale
public import TauCeti.Probability.Distributions.Dirichlet.MixedMoments

@[expose] public section

open MeasureTheory Finset Real
open TauCeti.Probability

namespace ExperimentLib
namespace LindonMalek

variable {ι : Type*} [Fintype ι]

/-- **The Dirichlet integral.** `B(α + s)/B(α) = ∫ ∏ᵢ θᵢ^{sᵢ} dDirichlet(α)(θ)`. -/
theorem dirRatio_eq_integral {α : ι → ℝ} (hα : ∀ i, 0 < α i) (s : ι → ℕ) :
    dirRatio α s = ∫ θ, ∏ i, θ i ^ s i ∂dirichletMeasure α := by
  rw [integral_prod_pow_dirichletMeasure hα s, prod_div_distrib]
  unfold dirRatio mvBeta
  rw [sum_add_distrib, div_div_div_eq, div_mul_div_comm]
  congr 1; ring

variable {Ω : Type*} [DecidableEq ι]

/-- The likelihood of the sequence `X 1, …, X n` is `θ^{S_n}`. -/
lemma prod_observations_eq_prod_counts (θ : ι → ℝ) (X : ℕ → Ω → ι) (n : ℕ) (ω : Ω) :
    ∏ k ∈ range n, θ (X (k + 1) ω) = ∏ j, θ j ^ counts X n ω j := by
  simp only [counts]
  rw [← prod_fiberwise (range n) (fun k => X (k + 1) ω)]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_const]
  exact prod_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]

/-- **Eq. (3).** The Bayes factor `p(x_{1:n} | M₁)/p(x_{1:n} | M₀)`, with the marginal likelihood
`p(x_{1:n} | M₁) = ∫ ∏_k θ(x_k) dDirichlet(α₀)(θ)` and `p(x_{1:n} | M₀) = ∏_k θ₀(x_k)`, is the
closed form `B(α₀ + S_n)/B(α₀) · 1/θ₀^{S_n}`. -/
theorem bfProc_eq_marginal_div {α : ι → ℝ} (hα : ∀ i, 0 < α i) (θ₀ : ι → ℝ)
    (X : ℕ → Ω → ι) (n : ℕ) (ω : Ω) :
    (∫ θ, ∏ k ∈ range n, θ (X (k + 1) ω) ∂dirichletMeasure α) /
        ∏ k ∈ range n, θ₀ (X (k + 1) ω) =
      mvBeta (fun i => α i + counts X n ω i) / mvBeta α * (1 / ∏ i, θ₀ i ^ counts X n ω i) := by
  rw [prod_observations_eq_prod_counts, mul_one_div]
  congr 1
  rw [show mvBeta (fun i => α i + counts X n ω i) / mvBeta α = dirRatio α (counts X n ω) from rfl,
    dirRatio_eq_integral hα]
  exact integral_congr_ae (ae_of_all _ fun θ => prod_observations_eq_prod_counts _ X n ω)

/-- The process `O_n(θ₀)` of the test is the Bayes factor `p(x_{1:n} | M₁)/p(x_{1:n} | M₀)`. -/
theorem bfProc_eq_bayesFactor_integral {α : ι → ℝ} (hα : ∀ i, 0 < α i) (θ₀ : ι → ℝ)
    (X : ℕ → Ω → ι) (n : ℕ) (ω : Ω) :
    bfProc α θ₀ X n ω = (∫ θ, ∏ k ∈ range n, θ (X (k + 1) ω) ∂dirichletMeasure α) /
      ∏ k ∈ range n, θ₀ (X (k + 1) ω) := by
  rw [bfProc_eq_marginal_div hα, mul_one_div]
  rfl

end LindonMalek
end ExperimentLib
