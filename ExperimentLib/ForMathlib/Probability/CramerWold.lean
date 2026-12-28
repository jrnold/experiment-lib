module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The Cramér-Wold device with a Gaussian limit

`TendstoInDistribution.multivariateGaussian_of_linear`: random vectors, possibly on different
probability spaces, converge in distribution to a centered Gaussian vector when every linear
combination of the coordinates converges to the corresponding centered Gaussian variable. Mathlib's
`tendstoInDistribution_iff_tendstoInDistribution_inner` needs one probability space for the whole
sequence. TauCeti's `tendstoInDistribution_iff_tendstoInDistribution_inner_dep` also allows varying
spaces, for a general limit; the statement here names the Gaussian limit of each combination.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix RealInnerProductSpace

namespace ProbabilityTheory

/-- **Cramér-Wold device** for a centered Gaussian limit and varying probability spaces. -/
theorem TendstoInDistribution.multivariateGaussian_of_linear {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → EuclideanSpace ℝ ι} {V : Matrix ι ι ℝ}
    (hV : V.PosSemidef) (hX : ∀ n, AEMeasurable (X n) (P n))
    (h : ∀ t : ι → ℝ, TendstoInDistribution (fun n ω ↦ ∑ k, t k * X n ω k) atTop (id : ℝ → ℝ) P
      (gaussianReal 0 (t ⬝ᵥ (V *ᵥ t)).toNNReal)) :
    TendstoInDistribution X atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P
      (multivariateGaussian 0 V) := by
  refine .of_tendsto_charFun hX aemeasurable_id fun t ↦ ?_
  have h1 := (h t).tendsto_charFun 1
  rw [Measure.map_id, charFun_gaussianReal] at h1
  rw [Measure.map_id, charFun_multivariateGaussian hV]
  have hnn : 0 ≤ (t : ι → ℝ) ⬝ᵥ (V *ᵥ (t : ι → ℝ)) := by
    simpa using hV.dotProduct_mulVec_nonneg (t : ι → ℝ)
  have hval : Complex.exp (((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
      (((t : ι → ℝ) ⬝ᵥ (V *ᵥ (t : ι → ℝ))).toNNReal : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2) =
      Complex.exp ((⟪t, (0 : EuclideanSpace ℝ ι)⟫ : ℂ) * Complex.I -
        ((t : ι → ℝ) ⬝ᵥ (V *ᵥ (t : ι → ℝ)) : ℝ) / 2) := by
    have : ((((t : ι → ℝ) ⬝ᵥ (V *ᵥ (t : ι → ℝ))).toNNReal : ℝ) : ℂ) =
        (((t : ι → ℝ) ⬝ᵥ (V *ᵥ (t : ι → ℝ)) : ℝ) : ℂ) := by rw [Real.coe_toNNReal _ hnn]
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, zero_mul, Complex.ofReal_one,
      one_pow, mul_one]
    rw [← this]
  rw [hval] at h1
  refine h1.congr fun n ↦ ?_
  rw [charFun_map_eq_charFun_map_inner_one (hX n)]
  congr 2

end ProbabilityTheory
