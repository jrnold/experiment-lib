/-
Copyright (c) 2026 Jiyuan Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiyuan Tan

# The bounded local-dependence central limit theorem

For a sequence of triangular arrays `Xₙ : ιₙ → Ωₙ → ℝ` that are mean-zero with `Var(∑ Xₙ) = 1`,
equipped with dependency neighborhoods, and whose two Stein error terms vanish
(`Var(∑ XᵢTᵢ) → 0` and `∑ E[|Xᵢ|Tᵢ²] → 0`), the standardized sum `Wₙ = ∑ Xₙ` converges in
distribution to a standard normal: `P[Wₙ ≤ s] → Φ(s)` for every `s`.

Modified for NetworkInterference: upstream proved this from its own Stein-solution bounds through
characteristic functions and Lévy continuity. Here it is a corollary of PaperLib's
Chen–Goldstein–Shao local-dependence bound,
`W₁(law Wₙ, N(0,1)) ≤ √(2/π)·√Var(∑ XᵢTᵢ) + ∑ E|Xᵢ Tᵢ²|`
(`ProbabilityTheory.wassersteinEDist_one_localDependence_variance_le_of_bdd`), and the Gaussian
Kolmogorov–Wasserstein smoothing inequality `|Fₙ(s) − Φ(s)| ≤ 2√W₁`
(`ProbabilityTheory.abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein`). The
statement of `stein_cdf_clt` is unchanged.
-/

module
public import Causalean.Mathlib.Probability.SteinMethod.DependencyCLT
public import PaperLib.Probability.SteinMethod.LocalDependence
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Moments.Variance

/-!
# Local-dependence central limit theorem

`stein_cdf_clt`: pointwise CDF convergence to the standard normal for bounded mean-zero
triangular arrays with local-dependence neighborhoods whose two Stein error terms vanish.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Real Topology

namespace Causalean.Mathlib.Probability.SteinMethod

/-- **The bounded local-dependence CLT (CDF form).** Fix, for each sample size `n`,
[a probability measure `μ n`](hyp:μ), [triangular-array summands `X n i`](hyp:X), and [an
index-dependent neighborhood set `N n i` for each `i`](hyp:N), all [jointly measurable](hyp:hmeas).
Suppose the summands are [uniformly bounded by a nonnegative constant sequence
`B n`](hyp:hB,hbound), [mean zero](hyp:hmean), and each summand is [independent of the sum
of the summands outside its neighborhood](hyp:hindep); suppose the standardized sum has
[unit variance](hyp:hvar), and that [the variance of the neighborhood-weighted cross
term](hyp:herr1) and [the aggregate third-absolute-moment error term](hyp:herr2) both tend
to zero as `n → ∞`. Then [for every threshold `s`, the CDF of the dependency sum under `μ n`
at `s` converges, as `n → ∞`, to the standard-normal CDF at `s`](goal).

Proof: PaperLib's Chen–Goldstein–Shao Wasserstein bound and the Kolmogorov–Wasserstein
smoothing inequality give `|Fₙ(s) − Φ(s)| ≤ 2·√(√(2/π)·√(herr1 n) + herr2 n) → 0`. -/
theorem stein_cdf_clt
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (X : ∀ n, ι n → Ω n → ℝ) (N : ∀ n, ι n → Finset (ι n))
    (hmeas : ∀ n i, Measurable (X n i))
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (hbound : ∀ n i ω, |X n i ω| ≤ B n)
    (hmean : ∀ n i, ∫ ω, X n i ω ∂(μ n) = 0)
    (hindep : ∀ n i, IndepFun (X n i) (fun ω => ∑ j ∈ Finset.univ \ N n i, X n j ω) (μ n))
    (hvar : ∀ n, ∫ ω, (depSum (X n) ω) ^ 2 ∂(μ n) = 1)
    (herr1 : Tendsto
      (fun n => variance (fun ω => ∑ i, X n i ω * nbhdSum (X n) (N n) i ω) (μ n)) atTop (𝓝 0))
    (herr2 : Tendsto
      (fun n => ∑ i, ∫ ω, |X n i ω| * (nbhdSum (X n) (N n) i ω) ^ 2 ∂(μ n)) atTop (𝓝 0))
    (s : ℝ) :
    Tendsto (fun n => ((μ n).map (depSum (X n))).real (Set.Iic s)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic s))) := by
  set V : ℕ → ℝ :=
    fun n => variance (fun ω => ∑ i, X n i ω * nbhdSum (X n) (N n) i ω) (μ n) with hVdef
  set E : ℕ → ℝ :=
    fun n => ∑ i, ∫ ω, |X n i ω| * (nbhdSum (X n) (N n) i ω) ^ 2 ∂(μ n) with hEdef
  have hE0 : ∀ n, 0 ≤ E n := fun n =>
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => by positivity
  -- The per-`n` Kolmogorov bound.
  have hbd : ∀ n, |((μ n).map (depSum (X n))).real (Set.Iic s) -
      (gaussianReal 0 1).real (Set.Iic s)| ≤ 2 * √(√(2 / π) * √(V n) + E n) := by
    intro n
    have hLD : IsLocalDependencyNeighborhood (μ n) (X n) (N n) :=
      isLocalDependencyNeighborhood_iff_compl.mpr ⟨hmeas n, fun i => by
        simpa only [Finset.compl_eq_univ_sdiff] using hindep n i⟩
    have hW := wassersteinEDist_one_localDependence_variance_le_of_bdd hLD
      (fun i => ⟨B n, hbound n i⟩) (hmean n) (hvar n)
    have hV : variance (fun ω ↦ ∑ i, X n i ω * localDepNeighborhoodSum (N n) (X n) i ω) (μ n)
        = V n := rfl
    have hE : ∑ i, ∫ ω, |X n i ω * localDepNeighborhoodSum (N n) (X n) i ω ^ 2| ∂(μ n)
        = E n := by
      refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [abs_mul, abs_pow, sq_abs]
      rfl
    rw [hV, hE] at hW
    have hfin : TauCeti.wassersteinEDist 1 ((μ n).map (fun ω ↦ ∑ i, X n i ω))
        (gaussianReal 0 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
    have hc := abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein hfin s
    rw [cdf_eq_real, cdf_eq_real] at hc
    refine hc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
    exact ENNReal.toReal_le_of_le_ofReal (by have := hE0 n; positivity) hW
  -- The bound tends to zero.
  have hlim : Tendsto (fun n => 2 * √(√(2 / π) * √(V n) + E n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => √(2 / π) * √(V n) + E n) atTop (𝓝 0) := by
      have := (((Real.continuous_sqrt.tendsto 0).comp herr1).const_mul (√(2 / π))).add herr2
      simpa using this
    have h2 := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul 2
    simpa using h2
  rw [← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hbd n) hlim

end Causalean.Mathlib.Probability.SteinMethod
