module

public import PaperLib.Probability.SteinMethod.CombinatorialCLT.BerryEsseen
public import TauCeti.Probability.Cdf.BoundedLipschitzDist
public import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# A central limit theorem for randomly permuted weights

For centered weights `u` and bounded data `x`, the sum `t^(-1/2) ∑ u (π τ) x τ` over a uniform
random permutation `π` is asymptotically normal when no single weight is of order `√t`. This
restates the combinatorial central limit theorem of Bolthausen (PaperLib) for sequences and means of
bounded continuous functions.

## Main definitions

* `permSum u x π`: the sum. `permAverage f`: the mean over the permutations.

## Main results

* `tendsto_permAverage`: the central limit theorem, with a limit variance that may be zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BoundedContinuousFunction NNReal

namespace ExperimentLib.Statistics.Resampling

variable {t : ℕ}

/-- The [average of the data](goal). -/
noncomputable def dataMean (x : Fin t → ℝ) : ℝ := (t : ℝ)⁻¹ * ∑ τ, x τ

/-- The [variance of the data](goal), with divisor `t`. -/
noncomputable def dataVar (x : Fin t → ℝ) : ℝ := (t : ℝ)⁻¹ * ∑ τ, (x τ - dataMean x) ^ 2

/-- The [scaled sum of the data with permuted weights](goal). -/
noncomputable def permSum (u x : Fin t → ℝ) (π : Equiv.Perm (Fin t)) : ℝ :=
  (√(t : ℝ))⁻¹ * ∑ τ, u (π τ) * x τ

/-- The [mean over all permutations](goal). -/
noncomputable def permAverage (f : Equiv.Perm (Fin t) → ℝ) : ℝ :=
  ((t.factorial : ℝ))⁻¹ * ∑ π, f π

/-- The matrix of the combinatorial central limit theorem. -/
noncomputable def permMatrix (u x : Fin t → ℝ) (i j : Fin t) : ℝ :=
  (√(t : ℝ))⁻¹ * (u j * (x i - dataMean x))

theorem sum_sub_dataMean (x : Fin t → ℝ) : ∑ τ, (x τ - dataMean x) = 0 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, dataMean,
      mul_inv_cancel_left₀ this, sub_self]

theorem isDoublyCentered_permMatrix {u : Fin t → ℝ} (hu : ∑ τ, u τ = 0) (x : Fin t → ℝ) :
    IsDoublyCenteredMatrix (permMatrix u x) := by
  constructor
  · intro i
    simp only [permMatrix, ← mul_sum, ← sum_mul, hu, zero_mul, mul_zero]
  · intro j
    simp only [permMatrix, ← mul_sum, sum_sub_dataMean, mul_zero]

theorem permLinearStat_permMatrix {u : Fin t → ℝ} (hu : ∑ τ, u τ = 0) (x : Fin t → ℝ) :
    permLinearStat (permMatrix u x) = permSum u x := by
  funext π
  have h : ∑ τ, u (π τ) = 0 := by rw [Equiv.sum_comp π u, hu]
  simp only [permLinearStat_apply, permMatrix, permSum, ← mul_sum, mul_sub, sum_sub_distrib,
    ← sum_mul, h, zero_mul, mul_zero, sub_zero]

theorem sum_permMatrix_sq (ht : 0 < t) (u x : Fin t → ℝ) :
    ∑ i, ∑ j, permMatrix u x i j ^ 2 = t * (((t : ℝ)⁻¹ * ∑ τ, u τ ^ 2) * dataVar x) := by
  have h0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have h : ∀ i j, permMatrix u x i j ^ 2 = (t : ℝ)⁻¹ * ((x i - dataMean x) ^ 2 * u j ^ 2) :=
    fun i j => by
      rw [permMatrix, mul_pow, inv_pow, Real.sq_sqrt h0.le]; ring
  simp only [h, ← mul_sum, ← sum_mul, dataVar]
  field_simp

theorem sum_permMatrix_cube_le (ht : 0 < t) (u : Fin t → ℝ) {x : Fin t → ℝ} {M : ℝ}
    (hx : ∀ τ, |x τ| ≤ M) :
    ∑ i, ∑ j, |permMatrix u x i j| ^ 3 ≤
      t * ((2 * M) ^ 3 * ((‖u‖ / √t) * ((t : ℝ)⁻¹ * ∑ τ, u τ ^ 2))) := by
  have h0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.mpr h0
  have hs2 : √(t : ℝ) ^ 2 = t := Real.sq_sqrt h0.le
  have hM : 0 ≤ M := (abs_nonneg _).trans (hx ⟨0, ht⟩)
  have h1 : |dataMean x| ≤ M := by
    rw [dataMean, abs_mul, abs_of_pos (inv_pos.mpr h0), inv_mul_le_iff₀ h0]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun τ _ => hx τ).trans_eq ?_)
    simp
  have h2 : ∀ i j, |permMatrix u x i j| ^ 3 ≤
      (√(t : ℝ))⁻¹ ^ 3 * ((2 * M) ^ 3 * (‖u‖ * u j ^ 2)) := fun i j => by
    rw [permMatrix, abs_mul, abs_mul, mul_pow, mul_pow, abs_of_pos (inv_pos.mpr hs)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_comm]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 3
      linarith [hx i]
    · rw [pow_succ', sq_abs]
      exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm u j))
        (sq_nonneg _)
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h2 i j).trans_eq ?_
  simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  rw [hs2]
  ring

/-- **The central limit theorem for permuted weights.** Let the sample sizes tend to
[infinity](hyp:hn), the weights be [centered](hyp:hu), with [mean squares that converge to
`V`](hyp:hV) and [largest weight of smaller order than the root of the sample size](hyp:hm), and the
data be [bounded](hyp:hx) with [variances that converge to `s`](hyp:hs). Then [the mean of any
bounded continuous function of the permuted sum converges to its mean under `N(0, V s)`](goal). -/
theorem tendsto_permAverage {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {u x : ∀ k, Fin (n k) → ℝ}
    (hu : ∀ k, ∑ τ, u k τ = 0) {M V s : ℝ} (hx : ∀ k τ, |x k τ| ≤ M)
    (hV : Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ τ, u k τ ^ 2) atTop (𝓝 V))
    (hs : Tendsto (fun k => dataVar (x k)) atTop (𝓝 s))
    (hm : Tendsto (fun k => ‖u k‖ / √(n k)) atTop (𝓝 0)) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun k => permAverage fun π => g (permSum (u k) (x k) π)) atTop
      (𝓝 (∫ y, g y ∂gaussianReal 0 (V * s).toNNReal)) := by
  let _ : ∀ k, MeasurableSpace (Equiv.Perm (Fin (n k))) := fun k => ⊤
  have _ : ∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (n k))) := fun k => ⟨fun _ => trivial⟩
  have hint : ∀ k (f : Equiv.Perm (Fin (n k)) → ℝ),
      permAverage f = ∫ π, f π ∂Equiv.Perm.uniformMeasure (Fin (n k)) := fun k f => by
    rw [Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul, permAverage]
  have hn2 : ∀ᶠ k in atTop, 2 ≤ n k := hn.eventually_ge_atTop 2
  -- the variance of the sum
  set S : ℕ → ℝ := fun k => (n k : ℝ) / ((n k : ℝ) - 1) *
    (((n k : ℝ)⁻¹ * ∑ τ, u k τ ^ 2) * dataVar (x k)) with hS
  have hratio : Tendsto (fun k => (n k : ℝ) / ((n k : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => (1 - (m : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).inv₀ (by norm_num)
    refine (h1.comp hn).congr' ?_
    filter_upwards [hn2] with k hk
    have : (2 : ℝ) ≤ n k := by exact_mod_cast hk
    simp only [Function.comp_apply]
    have h2 : (n k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hSlim : Tendsto S atTop (𝓝 (V * s)) := by simpa using hratio.mul (hV.mul hs)
  have hSsum : ∀ᶠ k in atTop, 1 / ((n k : ℝ) - 1) *
      ∑ i, ∑ j, permMatrix (u k) (x k) i j ^ 2 = S k := by
    filter_upwards [hn2] with k hk
    rw [sum_permMatrix_sq (by omega), hS]; ring
  have hS0 : ∀ᶠ k in atTop, 0 ≤ S k := by
    filter_upwards [hSsum, hn2] with k h1 h2
    have : (2 : ℝ) ≤ n k := by exact_mod_cast h2
    rw [← h1]
    exact mul_nonneg (div_nonneg one_pos.le (by linarith))
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have hVs : 0 ≤ V * s := ge_of_tendsto hSlim hS0
  simp only [hint]
  rcases hVs.eq_or_lt with h0 | hpos
  · -- zero variance
    rw [← h0, Real.toNNReal_zero, gaussianReal_zero_var, integral_dirac]
    rw [← h0] at hSlim
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hg⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := 0)) (ε / 2)
      (half_pos hε)
    have hbd : ∀ y, |g y - g 0| ≤ ε / 2 + 2 * ‖g‖ / δ ^ 2 * y ^ 2 := fun y => by
      by_cases hy : |y| < δ
      · have h1 := hg (x := y) (by rwa [Real.dist_eq, sub_zero])
        rw [Real.dist_eq] at h1
        have : 0 ≤ 2 * ‖g‖ / δ ^ 2 * y ^ 2 := by positivity
        linarith
      · have h1 : |g y - g 0| ≤ 2 * ‖g‖ := by
          have h2 := g.norm_coe_le_norm y
          have h3 := g.norm_coe_le_norm 0
          rw [Real.norm_eq_abs] at h2 h3
          have := abs_sub (g y) (g 0)
          linarith
        have h2 : 1 ≤ y ^ 2 / δ ^ 2 := by
          rw [one_le_div (by positivity), ← sq_abs y]
          exact pow_le_pow_left₀ hδ.le (not_lt.mp hy) 2
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * ‖g‖)
        have h4 : 2 * ‖g‖ / δ ^ 2 * y ^ 2 = 2 * ‖g‖ * (y ^ 2 / δ ^ 2) := by ring
        linarith
    have hlim : Tendsto (fun k => 2 * ‖g‖ / δ ^ 2 * S k) atTop (𝓝 0) := by
      simpa using hSlim.const_mul (2 * ‖g‖ / δ ^ 2)
    filter_upwards [hn2, hSsum, hlim.eventually_lt_const (half_pos hε)] with k hk h1 h2
    have h3 := integral_permLinearStat_sq hk (isDoublyCentered_permMatrix (hu k) (x k))
    rw [permLinearStat_permMatrix (hu k), div_eq_inv_mul, ← one_div, h1] at h3
    have hi : ∀ f : Equiv.Perm (Fin (n k)) → ℝ,
        Integrable f (Equiv.Perm.uniformMeasure (Fin (n k))) :=
      fun f => Equiv.Perm.integrable_uniformMeasure f
    have h4 : ∫ π, g (permSum (u k) (x k) π) ∂Equiv.Perm.uniformMeasure (Fin (n k)) - g 0 =
        ∫ π, (g (permSum (u k) (x k) π) - g 0) ∂Equiv.Perm.uniformMeasure (Fin (n k)) := by
      rw [integral_sub (hi _) (hi _)]; simp
    rw [Real.dist_eq, h4]
    refine (abs_integral_le_integral_abs).trans_lt ((integral_mono (hi _) (hi _)
      fun π => hbd (permSum (u k) (x k) π)).trans_lt ?_)
    rw [integral_add (hi _) (hi _), integral_const_mul, h3]
    simp
    linarith
  · -- positive variance
    set σ : ℕ → ℝ := fun k => √(S k)
    have hv0 : (V * s).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hpos).ne'
    have hSpos : ∀ᶠ k in atTop, 0 < S k := hSlim.eventually_const_lt hpos
    let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 (V * s).toNNReal, inferInstance⟩
    let K : ℕ → ProbabilityMeasure ℝ := fun k =>
      ⟨(Equiv.Perm.uniformMeasure (Fin (n k))).map (permSum (u k) (x k)),
        (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr
          inferInstance⟩
    have := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero (α := ℝ≥0))
    have hc1 : Continuous (cdf (gaussianReal 0 1)) := Measure.continuous_cdf_of_noAtoms _
    have := nullSingletonClass_gaussianReal (μ := 0) hv0
    have hKS : Tendsto (fun k => 451 * (σ k ^ 3)⁻¹ * ((2 * M) ^ 3 * ((‖u k‖ / √(n k)) *
        ((n k : ℝ)⁻¹ * ∑ τ, u k τ ^ 2)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => σ k ^ 3) atTop (𝓝 (√(V * s) ^ 3)) := (hSlim.sqrt).pow 3
      have h2 := (h1.inv₀ (by positivity) |>.const_mul 451).mul
        ((hm.mul hV).const_mul ((2 * M) ^ 3))
      simpa using h2
    have hcdf : ∀ y, Tendsto (fun k => cdf (K k : Measure ℝ) y) atTop
        (𝓝 (cdf (ν : Measure ℝ) y)) := fun y => by
      have h1 : Tendsto (fun k => cdf (gaussianReal 0 1) (y / σ k)) atTop
          (𝓝 (cdf (ν : Measure ℝ) y)) := by
        have h2 : cdf (ν : Measure ℝ) y = cdf (gaussianReal 0 1) (y / √(V * s)) := by
          change cdf (gaussianReal 0 (V * s).toNNReal) y = _
          rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv0, sub_zero,
            Real.coe_toNNReal _ hpos.le]
        rw [h2]
        exact (hc1.tendsto _).comp ((hSlim.sqrt.inv₀ (Real.sqrt_pos.mpr hpos).ne').const_mul y)
      refine tendsto_of_tendsto_of_dist h1 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hKS)
      filter_upwards [hn2, hSsum, hSpos] with k hk h2 h3
      have hσ : 0 < σ k := Real.sqrt_pos.mpr h3
      have hσ2 : σ k ^ 2 = S k := Real.sq_sqrt h3.le
      have h4 := bolthausen_combinatorial_clt_gaussianReal hk
        (isDoublyCentered_permMatrix (hu k) (x k)) hσ (h2.trans hσ2.symm)
      rw [permLinearStat_permMatrix (hu k)] at h4
      have h5 := (abs_cdf_sub_le_kolmogorovSmirnovDist _ _ y).trans h4
      have h6 : cdf (gaussianReal 0 ⟨σ k ^ 2, sq_nonneg _⟩) y =
          cdf (gaussianReal 0 1) (y / σ k) := by
        rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0
          (v := ⟨σ k ^ 2, sq_nonneg _⟩) (NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'), sub_zero]
        change cdf (gaussianReal 0 1) (y / √(σ k ^ 2)) = _
        rw [Real.sqrt_sq hσ.le]
      rw [h6] at h5
      rw [dist_comm, Real.dist_eq]
      refine h5.trans ((mul_le_mul_of_nonneg_left (sum_permMatrix_cube_le (by omega) (u k) (hx k))
        (by positivity)).trans_eq ?_)
      have : (n k : ℝ) ≠ 0 := by positivity
      field_simp
    have h1 := ProbabilityMeasure.tendsto_boundedLipschitzDist_iff_tendsto.mp
      (ProbabilityMeasure.tendsto_boundedLipschitzDist_of_tendsto_kolmogorovDist (μs := K) (μ := ν)
        (tendsto_kolmogorovDist_of_forall_tendsto_cdf (ν := gaussianReal 0 (V * s).toNNReal)
          (Measure.continuous_cdf_of_noAtoms _) hcdf))
    have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h1 g
    refine h2.congr fun k => ?_
    exact integral_map (Measurable.of_discrete).aemeasurable g.continuous.aestronglyMeasurable

end ExperimentLib.Statistics.Resampling
