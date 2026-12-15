/-
Exact formulas behind the mSPRT of Johari, Pekelis & Walsh (arXiv:1512.04922v3), §5–6 and
Appendix B.

* `expFam_lr_prod` (**eq. (7)**): for a one-parameter exponential family
  `f_θ(x) = f₀(x) exp(θx − ψ(θ))`, the likelihood ratio of `n` observations is
  `(f_θ(s_n)/f_θ₀(s_n))^n` with `s_n` the sample mean, provided `f₀(s_n) ≠ 0`.
  `expFam_lr_prod_support` shows the proviso is needed: for Bernoulli data the base density
  vanishes at a non-integer mean and the printed form reads `0/0`.
* The normal likelihood ratio `normalLR`, its product form `normal_lr_prod`, and the
  normal-mixture closed form `normal_mixture_closed_form` (the closed form behind the deployed
  normal mSPRT; not printed in arXiv v3, which defers it to Johari et al. 2017) are general and
  live in `Statistics/Sequential/NormalMixture.lean`.
* `twoSample_lr`, `twoSample_lr_prod` (§6 and Appendix B, the two-sample reduction): for paired
  observations `X ~ N(μ − θ/2, σ²)`, `Y ~ N(μ + θ/2, σ²)`, the likelihood ratio of `θ` against
  `θ₀` at fixed `μ` equals that of `D = Y − X ~ N(θ, 2σ²)`; `μ` drops out, so the one-sample
  normal mSPRT on the differences tests the composite null `θ = θ₀` for every `μ`.
-/
module

public import ExperimentLib.Statistics.Sequential.NormalMixture

@[expose] public section

open MeasureTheory Finset Real ProbabilityTheory
open scoped NNReal ENNReal

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential

/-! ### Exponential families, eq. (7) -/

/-- The exponential-family density `f_θ(x) = f₀(x) exp(θx − ψ(θ))`. -/
noncomputable def expFam (f₀ ψ : ℝ → ℝ) (θ x : ℝ) : ℝ := f₀ x * exp (θ * x - ψ θ)

lemma expFam_ratio (f₀ ψ : ℝ → ℝ) (θ θ₀ x : ℝ) (hx : f₀ x ≠ 0) :
    expFam f₀ ψ θ x / expFam f₀ ψ θ₀ x = exp ((θ - θ₀) * x - (ψ θ - ψ θ₀)) := by
  unfold expFam
  rw [mul_div_mul_left _ _ hx, ← exp_sub]
  ring_nf

/-- **Eq. (7).** For an exponential family, the likelihood ratio of `θ` against `θ₀` on `n`
observations is `(f_θ(s_n)/f_θ₀(s_n))^n`, `s_n` the sample mean, when `f₀(s_n) ≠ 0`. -/
theorem expFam_lr_prod (f₀ ψ : ℝ → ℝ) (θ θ₀ : ℝ) {n : ℕ} (hn : n ≠ 0) (x : ℕ → ℝ)
    (hx : ∀ i ∈ range n, f₀ (x i) ≠ 0) (hs : f₀ ((∑ i ∈ range n, x i) / n) ≠ 0) :
    ∏ i ∈ range n, expFam f₀ ψ θ (x i) / expFam f₀ ψ θ₀ (x i) =
      (expFam f₀ ψ θ ((∑ i ∈ range n, x i) / n) /
        expFam f₀ ψ θ₀ ((∑ i ∈ range n, x i) / n)) ^ n := by
  rw [prod_congr rfl fun i hi => expFam_ratio f₀ ψ θ θ₀ (x i) (hx i hi), expFam_ratio _ _ _ _ _ hs,
    ← exp_sum, ← exp_nat_mul]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- Eq. (7) needs `f₀(s_n) ≠ 0`. For Bernoulli data (`f₀ = 1` on `{0, 1}`, `0` elsewhere) with
observations `0, 1`, the likelihood ratio of `θ = 1` against `θ₀ = 0` is `e`, while the printed
form `(f₁(1/2)/f₀(1/2))²` is `0/0` (read as `0` in Lean). -/
theorem expFam_lr_prod_support :
    let f₀ : ℝ → ℝ := fun y => if y = 0 ∨ y = 1 then 1 else 0
    ∏ i ∈ range 2, expFam f₀ 0 1 (i : ℝ) / expFam f₀ 0 0 (i : ℝ) = exp 1 ∧
      (expFam f₀ 0 1 ((∑ i ∈ range 2, (i : ℝ)) / 2) /
        expFam f₀ 0 0 ((∑ i ∈ range 2, (i : ℝ)) / 2)) ^ 2 = 0 := by
  intro f₀
  constructor
  · simp [f₀, expFam, prod_range_succ]
  · have : (∑ i ∈ range 2, (i : ℝ)) / 2 = 1 / 2 := by norm_num [sum_range_succ]
    rw [this]
    norm_num [f₀, expFam]

/-! ### The two-sample reduction (§6, Appendix B) -/

/-- **Two-sample reduction, one pair.** With `X ~ N(μ − θ/2, σ²)` and `Y ~ N(μ + θ/2, σ²)`, the
likelihood ratio of `θ` against `θ₀` at fixed `μ` equals the `N(θ, 2σ²)` likelihood ratio of
`Y − X`; `μ` drops out. -/
theorem twoSample_lr {σ2 : ℝ≥0} (hσ : σ2 ≠ 0) (μ θ θ₀ x y : ℝ) :
    (gaussianPDFReal (μ - θ / 2) σ2 x * gaussianPDFReal (μ + θ / 2) σ2 y) /
        (gaussianPDFReal (μ - θ₀ / 2) σ2 x * gaussianPDFReal (μ + θ₀ / 2) σ2 y) =
      gaussianPDFReal θ (2 * σ2) (y - x) / gaussianPDFReal θ₀ (2 * σ2) (y - x) := by
  have h2σ : (2 * σ2 : ℝ≥0) ≠ 0 := mul_ne_zero two_ne_zero hσ
  have hσ' : (σ2 : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  rw [mul_div_mul_comm, gaussianPDFReal_ratio _ _ hσ, gaussianPDFReal_ratio _ _ hσ,
    gaussianPDFReal_ratio _ _ h2σ, ← exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- **Two-sample reduction, `n` pairs.** The likelihood ratio of `n` pairs equals the one-sample
normal likelihood ratio `normalLR (2σ²) θ₀ n d̄ θ` of the mean difference `d̄ = mean(Y − X)`,
whatever `μ`. Hence the two-stream normal mSPRT is the one-sample normal mSPRT on the
differences, and its type I error bound holds uniformly over the nuisance mean `μ`. -/
theorem twoSample_lr_prod {σ2 : ℝ≥0} (hσ : σ2 ≠ 0) (μ θ θ₀ : ℝ) (x y : ℕ → ℝ) {n : ℕ}
    (hn : n ≠ 0) :
    ∏ i ∈ range n, (gaussianPDFReal (μ - θ / 2) σ2 (x i) * gaussianPDFReal (μ + θ / 2) σ2 (y i)) /
        (gaussianPDFReal (μ - θ₀ / 2) σ2 (x i) * gaussianPDFReal (μ + θ₀ / 2) σ2 (y i)) =
      normalLR (2 * σ2 : ℝ≥0) θ₀ n ((∑ i ∈ range n, (y i - x i)) / n) θ := by
  rw [prod_congr rfl fun i _ => twoSample_lr hσ μ θ θ₀ (x i) (y i)]
  exact normal_lr_prod (mul_ne_zero two_ne_zero hσ) θ θ₀ (fun i => y i - x i) hn

end JohariKoomenPekelisWalsh
end ExperimentLib
