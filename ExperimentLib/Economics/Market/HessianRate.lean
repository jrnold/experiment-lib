module

public import ExperimentLib.Economics.Market.HessianEstimate
public import ExperimentLib.Economics.Market.PacingExpansion
public import ExperimentLib.Statistics.Asymptotics.ConvexProcess
public import ExperimentLib.Statistics.Asymptotics.SecondDifference

/-!
# The rate of a numerical Hessian of a sampled market

The mean squared error of the second difference of a sampled dual objective at the population
multipliers `β` is at most a constant times `e⁴ + 1 / (t e)`: the bias is of order `e²` and the
variance of order `1 / (t e)`. Taking the second difference at root-`t` consistent multipliers
instead changes it by less than the standard deviation.

## Main results

* `exists_integral_secondDifference_sub_sq_le`: the mean squared error.
* `tendsto_div_of_small_step`: the variance is of smaller order than `1 / (t e²)`.
* `tendstoInMeasure_secondDifference_sub`: the effect of the estimated multipliers, with the rates
  `1 / (√t e)` and `1 / √(t e)` as `tendstoInMeasure_secondDifference_sub_sqrt` and
  `tendstoInMeasure_secondDifference_sub_sqrt_mul`.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Theorem 9.
-/

open MeasureTheory Finset Filter Topology ProbabilityTheory

@[expose] public section

namespace ExperimentLib.Economics

open ExperimentLib.Statistics.Asymptotics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace Θ]
  [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {θ : ℕ → Ω → Θ}

omit [DecidableEq ι] in
/-- [The mean highest bid is convex](goal), for [bounded values](hyp:hv). -/
theorem convexOn_meanTopBid [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) :
    ConvexOn ℝ Set.univ (meanTopBid μ v) := by
  refine ⟨convex_univ, fun y _ z _ s r hs hr hsr => ?_⟩
  simp only [smul_eq_mul]
  unfold meanTopBid
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_topBid hv _).const_mul _) ((integrable_topBid hv _).const_mul _)]
  exact integral_mono (integrable_topBid hv _)
    (((integrable_topBid hv _).const_mul _).add ((integrable_topBid hv _).const_mul _))
    fun ξ => topBid_convexComb_le hs hr _ _

/-- [The error of a second difference as an estimate of `h`](goal) splits into its deviation from
the population's second difference and the bias. -/
theorem sq_sub_le_two_mul (x m h : ℝ) : (x - h) ^ 2 ≤ 2 * (x - m) ^ 2 + 2 * (m - h) ^ 2 := by
  nlinarith [sq_nonneg (x - m - (m - h))]

/-- **The mean squared error of a numerical Hessian.** Let [the items be drawn independently from
the supply](hyp:hθ), let [the values be bounded](hyp:hv), and let [the mean highest bid be four
times continuously differentiable](hyp:hc) at [positive multipliers `β`](hyp:hβ). Then there are
`C` and `r > 0` such that, [for every sample size `t ≥ 1` and every step `0 < e ≤ r`, the second
difference at `β` of the sampled dual objective estimates the second derivative of the population
dual objective with mean squared error at most `C (e⁴ + 1 / (t e))`](goal). -/
theorem exists_integral_secondDifference_sub_sq_le (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 4 (meanTopBid μ v) β)
    (i k : ι) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ t : ℕ, t ≠ 0 → ∀ e, 0 < e → e ≤ r →
      ∫ ω, (secondDifference (dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t))
          b) β e i k - dualHessian μ v b β (Pi.single i 1) (Pi.single k 1)) ^ 2 ∂P ≤
        C * (e ^ 4 + 1 / (t * e)) := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have hc' : ContDiffAt ℝ 4 (dualObjective μ v b) β :=
    hc.sub (ContDiffAt.sum fun i _ => contDiffAt_const.mul
      ((by fun_prop : ContDiffAt ℝ 4 (fun y : ι → ℝ => y i) β).log (hβ i).ne'))
  obtain ⟨C₁, r₁, hC₁, hr₁, h1⟩ := exists_abs_secondDifference_sub_le hc' i k
  obtain ⟨C₂, r₂, hC₂, hr₂, h2⟩ := exists_abs_secondDifference_sub_le hc i k
  set K := |fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β (Pi.single i 1) (Pi.single k 1)| + C₂
    with hK
  have hK0 : 0 ≤ K := by positivity
  have hV : 0 ≤ V := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    obtain ⟨ω⟩ := P.nonempty_of_neZero
    exact (hv.nonneg j (θ 0 ω)).trans (hv.le j (θ 0 ω))
  refine ⟨2 * C₁ ^ 2 + V * K, min 1 (min r₁ r₂), by positivity,
    lt_min one_pos (lt_min hr₁ hr₂), fun t ht e he her => ?_⟩
  have : NeZero t := ⟨ht⟩
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  have he1 : e ≤ 1 := her.trans (min_le_left _ _)
  have k1 := h1 e he (her.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have k2 := h2 e he (her.trans ((min_le_right _ _).trans (min_le_right _ _)))
  set m := secondDifference (dualObjective μ v b) β e i k
  set h := dualHessian μ v b β (Pi.single i 1) (Pi.single k 1)
  have hΔ : |secondDifference (meanTopBid μ v) β e i k| ≤ K := by
    have := abs_sub_abs_le_abs_sub (secondDifference (meanTopBid μ v) β e i k)
      (fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β (Pi.single i 1) (Pi.single k 1))
    have h3 : C₂ * e ^ 2 ≤ C₂ := mul_le_of_le_one_right hC₂ (pow_le_one₀ he.le he1)
    linarith
  obtain ⟨hi, hle⟩ := (hθ.first t).integral_secondDifference_sub_sq_le (b := b) hv β he i k
  set X : Ω → ℝ := fun ω => secondDifference (dualObjective (sampleSupply t)
    (sampleValue v (firstItems (θ · ω) t)) b) β e i k with hX
  have hi' : Integrable (fun ω => (X ω - m) ^ 2) P := hi
  have hle' : ∫ ω, (X ω - m) ^ 2 ∂P ≤
      V * |secondDifference (meanTopBid μ v) β e i k| / (2 * e * t) := hle
  have hbias : (m - h) ^ 2 ≤ C₁ ^ 2 * e ^ 4 := by
    have : |m - h| ≤ C₁ * e ^ 2 := k1
    calc (m - h) ^ 2 = |m - h| ^ 2 := (sq_abs _).symm
      _ ≤ (C₁ * e ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by ring
  calc ∫ ω, (X ω - h) ^ 2 ∂P
      ≤ ∫ ω, (2 * (X ω - m) ^ 2 + 2 * (m - h) ^ 2) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
          ((hi'.const_mul 2).add (integrable_const _))
            (ae_of_all _ fun ω => sq_sub_le_two_mul _ _ _)
    _ = 2 * ∫ ω, (X ω - m) ^ 2 ∂P + 2 * (m - h) ^ 2 := by
        rw [integral_add (hi'.const_mul 2) (integrable_const _), integral_const_mul]
        simp
    _ ≤ 2 * (V * K / (2 * e * t)) + 2 * (C₁ ^ 2 * e ^ 4) := by
        gcongr
        exact hle'.trans (by gcongr)
    _ = 2 * C₁ ^ 2 * e ^ 4 + V * K * (1 / (t * e)) := by
        have h1 := he.ne'
        have h2 := ht0.ne'
        field_simp
        ring
    _ ≤ (2 * C₁ ^ 2 + V * K) * (e ^ 4 + 1 / (t * e)) := by
        have a1 : 0 ≤ 1 / (t * e) := by positivity
        have a2 : 0 ≤ e ^ 4 := by positivity
        have a3 : 0 ≤ V * K := by positivity
        nlinarith [mul_nonneg a3 a2, mul_nonneg (sq_nonneg C₁) a1]

/-- **The variance is not of order `1 / (t e²)`.** In the setting of
`exists_integral_secondDifference_sub_sq_le`, let [the steps `e t > 0` tend to zero](hyp:he,he0)
faster than `t^(-1/6)`, that is, [`t (e t)⁶ → 0`](hyp:h6). Then [the mean squared error is of
smaller order than `(e t)⁴ + 1 / (t (e t)²)`](goal), the rate printed in Theorem 9. The condition
`√t (e t) → ∞` of the theorem allows such steps, for example `e t = t^(-1/4)`. -/
theorem tendsto_div_of_small_step (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 4 (meanTopBid μ v) β)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t)
    (h6 : Tendsto (fun t : ℕ => t * e t ^ 6) atTop (𝓝 0)) (i k : ι) :
    Tendsto (fun t : ℕ => (∫ ω, (secondDifference (dualObjective (sampleSupply t)
        (sampleValue v (firstItems (θ · ω) t)) b) β (e t) i k -
          dualHessian μ v b β (Pi.single i 1) (Pi.single k 1)) ^ 2 ∂P) /
        (e t ^ 4 + 1 / (t * e t ^ 2))) atTop (𝓝 0) := by
  obtain ⟨C, r, hC, hr, h⟩ := exists_integral_secondDifference_sub_sq_le (b := b) hθ hv hβ hc i k
  have hlim : Tendsto (fun t : ℕ => C * (t * e t ^ 6 + e t)) atTop (𝓝 0) := by
    simpa using (h6.add he).const_mul C
  refine squeeze_zero' (.of_forall fun t => by positivity) ?_ hlim
  filter_upwards [he0, he.eventually_le_const hr, eventually_ne_atTop 0] with t h1 h2 h3
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h3)
  rw [div_le_iff₀ (by positivity)]
  refine (h t h3 (e t) h1 h2).trans ?_
  have e1 : C * (t * e t ^ 6 + e t) * (e t ^ 4 + 1 / (t * e t ^ 2)) =
      C * (e t ^ 4 + 1 / (t * e t)) + C * (t * e t ^ 10 + e t ^ 5) := by
    field_simp
    ring
  rw [e1]
  exact le_add_of_nonneg_right (by positivity)

omit [Nonempty ι] [DecidableEq ι] in
/-- [The remainder of the first-order Taylor expansion is quadratic, uniformly near `β`](goal), for
[a twice continuously differentiable function](hyp:hc). -/
theorem exists_meanTopBid_remainder_le {f : (ι → ℝ) → ℝ} (hc : ContDiffAt ℝ 2 f β) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ y ∈ Metric.ball β r, ∀ z ∈ Metric.ball β r,
      |f z - f y - fderiv ℝ f y (z - y)| ≤ C * ‖z - y‖ ^ 2 := by
  obtain ⟨K, u, hu, hK⟩ := (hc.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hc.eventually (by simp)).and (eventually_mem_set.mpr hu))
  refine ⟨K, r, K.2, hr, fun y hy z hz => ?_⟩
  have hseg : segment ℝ y z ⊆ Metric.ball β r := (convex_ball β r).segment_subset hy hz
  have h1 := (convex_segment y z).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := f)
    (φ := fderiv ℝ f y) (C := K * ‖z - y‖)
    (fun w hw => (h w (hseg hw)).1.differentiableAt (by simp)) (fun w hw => by
      refine (hK.norm_sub_le (h w (hseg hw)).2 (h y hy).2).trans ?_
      gcongr
      exact norm_sub_le_of_mem_segment hw) (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans_eq (by ring)

omit [DecidableEq ι] in
/-- **One corner of the second difference.** Let [the items be drawn independently from the
supply](hyp:hθ), let [the values be bounded](hyp:hv) and let [the mean highest bid be twice
continuously differentiable at `β`](hyp:hc). Let [`y t` be bounded in probability](hyp:hy) and [the
steps `e t` tend to zero](hyp:he). If [`a t / (t (e t)²) → 0`](hyp:ha), then [the change of the
sampling error of the mean highest bid between `β + e d` and `β + e d + y / √t`, times `a / e²`,
converges to zero in probability](goal). The change is a convex function of `y` up to the
population's Taylor remainder, so pointwise convergence, which is Chebyshev's inequality, is
enough. -/
theorem tendstoInMeasure_corner (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) {e a : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t) (ha0 : ∀ t, 0 ≤ a t)
    (ha : Tendsto (fun t : ℕ => a t / (t * e t ^ 2)) atTop (𝓝 0)) (d : ι → ℝ)
    {y : ℕ → Ω → ι → ℝ} (hy : BoundedInProbability P y) :
    TendstoInMeasure P (fun t ω => a t / e t ^ 2 *
      ((meanTopBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t))
          (β + e t • d + (√(t : ℝ))⁻¹ • y t ω) -
        meanTopBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) (β + e t • d)) -
        (meanTopBid μ v (β + e t • d + (√(t : ℝ))⁻¹ • y t ω) - meanTopBid μ v (β + e t • d))))
      atTop fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  obtain ⟨C, r, hC, hr, hrem⟩ := exists_meanTopBid_remainder_le hc
  set f := meanTopBid μ v with hf
  set g : ℕ → Ω → (ι → ℝ) → ℝ := fun t ω =>
    meanTopBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) with hg
  let x : ℕ → ι → ℝ := fun t => β + e t • d
  let R : ℕ → (ι → ℝ) → ℝ := fun t z => f (x t + (√(t : ℝ))⁻¹ • z) - f (x t) -
    fderiv ℝ f (x t) ((√(t : ℝ))⁻¹ • z)
  let G : ℕ → Ω → (ι → ℝ) → ℝ := fun t ω z =>
    a t / e t ^ 2 * ((g t ω (x t + (√(t : ℝ))⁻¹ • z) - g t ω (x t)) -
      (f (x t + (√(t : ℝ))⁻¹ • z) - f (x t)))
  let F : ℕ → Ω → (ι → ℝ) → ℝ := fun t ω z =>
    a t / e t ^ 2 * (g t ω (x t + (√(t : ℝ))⁻¹ • z) - g t ω (x t) -
      fderiv ℝ f (x t) ((√(t : ℝ))⁻¹ • z))
  have hFG : ∀ t ω z, F t ω z = G t ω z + a t / e t ^ 2 * R t z := fun t ω z => by
    simp only [F, G, R]; ring
  have hx : Tendsto x atTop (𝓝 β) := by
    simpa using (he.smul_const d).const_add β
  have hsq : Tendsto (fun t : ℕ => (√(t : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  -- the population remainder, on balls
  have hR : ∀ M : ℝ, 0 < M → ∀ᶠ t : ℕ in atTop, ∀ z : ι → ℝ, ‖z‖ ≤ M →
      |a t / e t ^ 2 * R t z| ≤ C * M ^ 2 * (a t / (t * e t ^ 2)) := fun M hM => by
    have h1 : ∀ᶠ t in atTop, x t ∈ Metric.ball β (r / 2) :=
      hx.eventually (Metric.ball_mem_nhds β (half_pos hr))
    have h2 : ∀ᶠ t : ℕ in atTop, (√(t : ℝ))⁻¹ * M < r / 2 := by
      have : Tendsto (fun t : ℕ => (√(t : ℝ))⁻¹ * M) atTop (𝓝 0) := by simpa using hsq.mul_const M
      exact this.eventually_lt_const (half_pos hr)
    filter_upwards [h1, h2, eventually_ne_atTop 0] with t k1 k2 k3 z hz
    have ht : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero k3)
    have hs : 0 ≤ (√(t : ℝ))⁻¹ := by positivity
    have hn : ‖(√(t : ℝ))⁻¹ • z‖ ≤ (√(t : ℝ))⁻¹ * M := by
      rw [norm_smul, Real.norm_of_nonneg hs]; gcongr
    rw [mem_ball_iff_norm] at k1
    have hz' : x t + (√(t : ℝ))⁻¹ • z ∈ Metric.ball β r := by
      rw [mem_ball_iff_norm]
      calc ‖x t + (√(t : ℝ))⁻¹ • z - β‖ = ‖(x t - β) + (√(t : ℝ))⁻¹ • z‖ := by congr 1; abel
        _ < r := (norm_add_le _ _).trans_lt (by linarith)
    have h3 := hrem (x t) (mem_ball_iff_norm.mpr (by linarith)) _ hz'
    rw [add_sub_cancel_left] at h3
    rw [abs_mul, abs_of_nonneg (div_nonneg (ha0 t) (sq_nonneg _))]
    calc a t / e t ^ 2 * |R t z| ≤ a t / e t ^ 2 * (C * ((√(t : ℝ))⁻¹ * M) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (div_nonneg (ha0 t) (sq_nonneg _))
          gcongr
      _ = C * M ^ 2 * (a t / (t * e t ^ 2)) := by
          rw [mul_pow, inv_pow, Real.sq_sqrt ht.le]
          rcases eq_or_ne (e t) 0 with h0 | h0
          · simp [h0]
          · field_simp
  have hRlim : ∀ M : ℝ, Tendsto (fun t : ℕ => C * M ^ 2 * (a t / (t * e t ^ 2))) atTop (𝓝 0) :=
    fun M => by simpa using ha.const_mul (C * M ^ 2)
  -- convexity
  have hconv : ∀ t ω, ConvexOn ℝ Set.univ (F t ω) := fun t ω => by
    have h1 : ConvexOn ℝ Set.univ fun z => g t ω (x t + (√(t : ℝ))⁻¹ • z) := by
      have k := (convexOn_meanTopBid (μ := sampleSupply t)
        (hv.sample (firstItems (θ · ω) t))).comp_affineMap
        ((AffineMap.const ℝ (ι → ℝ) (x t)) +
          ((√(t : ℝ))⁻¹ • (LinearMap.id : (ι → ℝ) →ₗ[ℝ] _)).toAffineMap)
      simpa [Function.comp_def] using k
    have h2 : ConcaveOn ℝ Set.univ fun z => fderiv ℝ f (x t) ((√(t : ℝ))⁻¹ • z) :=
      ((fderiv ℝ f (x t)).toLinearMap.comp
        ((√(t : ℝ))⁻¹ • (LinearMap.id : (ι → ℝ) →ₗ[ℝ] _))).concaveOn convex_univ
    have h3 := ((ConvexOn.sub h1 h2).add_const (-g t ω (x t))).smul
      (div_nonneg (ha0 t) (sq_nonneg (e t)))
    refine h3.congr fun z _ => ?_
    simp only [F, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
    ring
  -- pointwise convergence
  have hG : ∀ z, TendstoInMeasure P (fun t ω => G t ω z) atTop fun _ => 0 := fun z => by
    have hb : Tendsto (fun t : ℕ => (V * ‖z‖ * (a t / (t * e t ^ 2))) ^ 2) atTop (𝓝 0) := by
      simpa using (ha.const_mul (V * ‖z‖)).pow 2
    refine tendstoInMeasure_of_integral_sq_le hb ?_
    filter_upwards [he0, eventually_ne_atTop 0] with t h1 h2
    have : NeZero t := ⟨h2⟩
    have ht : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h2)
    set h : Θ → ℝ := fun ξ => topBid (x t + (√(t : ℝ))⁻¹ • z) (v · ξ) - topBid (x t) (v · ξ)
    have hm : Measurable h := (measurable_topBid hv _).sub (measurable_topBid hv _)
    have hle : ∀ ξ, |h ξ| ≤ V * ((√(t : ℝ))⁻¹ * ‖z‖) := fun ξ => by
      have := abs_topBid_sub_le (fun i => hv.nonneg i ξ) (fun i => hv.le i ξ) (x t)
        (x t + (√(t : ℝ))⁻¹ • z)
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)] at this
    have hL : MemLp h 2 μ := MemLp.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hle)
    obtain ⟨k1, k2⟩ := (hθ.first t).integral_average_sub_sq_le hL
    have e1 : ∀ ω, G t ω z = a t / e t ^ 2 *
        ((t : ℝ)⁻¹ * ∑ τ : Fin t, h (θ τ ω) - ∫ ξ, h ξ ∂μ) := fun ω => by
      simp only [G, g, meanTopBid_sample, h, f, meanTopBid, sum_sub_distrib, firstItems]
      rw [integral_sub (integrable_topBid hv _) (integrable_topBid hv _)]
      ring
    simp only [e1, mul_pow]
    refine ⟨k1.const_mul _, ?_⟩
    rw [integral_const_mul]
    have k3 : ∫ ξ, h ξ ^ 2 ∂μ ≤ (V * ((√(t : ℝ))⁻¹ * ‖z‖)) ^ 2 := by
      have := integral_mono_of_nonneg (μ := μ) (f := fun ξ => h ξ ^ 2)
        (g := fun _ => (V * ((√(t : ℝ))⁻¹ * ‖z‖)) ^ 2) (ae_of_all _ fun ξ => sq_nonneg _)
        (integrable_const _) (ae_of_all _ fun ξ => by
          change h ξ ^ 2 ≤ _
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hle ξ) 2)
      simpa using this
    calc (a t / e t ^ 2) ^ 2 * _ ≤ (a t / e t ^ 2) ^ 2 *
          ((V * ((√(t : ℝ))⁻¹ * ‖z‖)) ^ 2 / t) := by
          gcongr
          exact k2.trans (by gcongr)
      _ = _ := by
          have := Real.sq_sqrt ht.le
          rw [mul_pow, mul_pow (√(t : ℝ))⁻¹, inv_pow, this]
          field_simp
  have hF : ∀ z, TendstoInMeasure P (fun t ω => F t ω z) atTop fun _ => (0 : ℝ) := fun z => by
    have h1 : TendstoInMeasure P (fun t (_ : Ω) => a t / e t ^ 2 * R t z) atTop fun _ => (0 : ℝ) :=
      tendstoInMeasure_const <| squeeze_zero_norm' ((hR (‖z‖ + 1) (by positivity)).mono
        fun t h => h z (by linarith)) (hRlim (‖z‖ + 1))
    have h2 := tendstoInMeasure_add (hG z) h1
    rw [add_zero] at h2
    simpa only [hFG] using h2
  have key := tendstoInMeasure_convex_eval hconv (g := fun _ => 0) continuous_const hF hy
  simp only [sub_zero] at key
  -- remove the population remainder again
  have hrest : TendstoInMeasure P (fun t ω => a t / e t ^ 2 * R t (y t ω)) atTop
      fun _ => (0 : ℝ) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨p, -, hp0, hpδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
    obtain ⟨M, hM, hMy⟩ := hy p (ENNReal.ofReal_pos.mp hp0)
    filter_upwards [hMy, hR M hM, (hRlim M).eventually_lt_const hε] with t h1 h2 h3
    refine (measure_mono fun ω hω => ?_).trans (h1.trans hpδ.le)
    rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
    by_contra hcon
    exact absurd (hω.trans (h2 _ (not_lt.mp hcon))) (not_le.mpr h3)
  have h4 := tendstoInMeasure_sub key hrest
  rw [sub_zero] at h4
  refine h4.congr (fun t => .of_forall fun ω => ?_) .rfl
  change F t ω (y t ω) - _ = G t ω (y t ω)
  rw [hFG]; ring

/-- **The numerical Hessian at estimated multipliers.** Let [the items be drawn independently from
the supply](hyp:hθ), let [the values be bounded](hyp:hv), and let [the mean highest bid be three
times continuously differentiable](hyp:hc) at [positive multipliers `β`](hyp:hβ). Let [`β'` be
root-`t` consistent for `β`](hyp:hβ') and let [the steps `e t > 0` tend to zero](hyp:he,he0). For
[scales `a t ≥ 0` with `a t / √t → 0` and `a t / (t (e t)²) → 0`](hyp:ha0,ha1,ha2), [`a t` times
the difference between the second differences of the sampled dual objective at `β' t` and at `β`
converges to zero in probability](goal). -/
theorem tendstoInMeasure_secondDifference_sub (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 3 (meanTopBid μ v) β)
    {β' : ℕ → Ω → ι → ℝ}
    (hβ' : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β)) {e a : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t) (ha0 : ∀ t, 0 ≤ a t)
    (ha1 : Tendsto (fun t : ℕ => a t / √(t : ℝ)) atTop (𝓝 0))
    (ha2 : Tendsto (fun t : ℕ => a t / (t * e t ^ 2)) atTop (𝓝 0)) (i k : ι) :
    TendstoInMeasure P (fun t ω => a t *
      (secondDifference (dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b)
          (β' t ω) (e t) i k -
        secondDifference (dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b)
          β (e t) i k)) atTop fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  have hc2 : ContDiffAt ℝ 2 (meanTopBid μ v) β := hc.of_le (by norm_num)
  -- the four corners
  have hcor := fun d => tendstoInMeasure_corner hθ hv hc2 he he0 ha0 ha2 d hβ'
  have h1 := tendstoInMeasure_comp (tendstoInMeasure_add (tendstoInMeasure_sub
    (tendstoInMeasure_sub (hcor (Pi.single i 1 + Pi.single k 1))
      (hcor (Pi.single i 1 - Pi.single k 1))) (hcor (-Pi.single i 1 + Pi.single k 1)))
    (hcor (-Pi.single i 1 - Pi.single k 1))) (g := fun x : ℝ => 4⁻¹ * x) (by fun_prop)
  -- the population's second differences
  have hc' : ContDiffAt ℝ 3 (dualObjective μ v b) β :=
    hc.sub (ContDiffAt.sum fun i _ => contDiffAt_const.mul
      ((by fun_prop : ContDiffAt ℝ 3 (fun y : ι → ℝ => y i) β).log (hβ i).ne'))
  obtain ⟨C, r, hC, hr, hL⟩ := exists_abs_secondDifference_sub_secondDifference_le hc' i k
  have hS : TendstoInMeasure P (fun t ω => a t * (secondDifference (dualObjective μ v b) (β' t ω)
      (e t) i k - secondDifference (dualObjective μ v b) β (e t) i k)) atTop fun _ => 0 := by
    have k1 : TendstoInMeasure P β' atTop fun _ => β := tendstoInMeasure_of_boundedInProbability hβ'
    have k2 : BoundedInProbability P fun (t : ℕ) ω => ‖√(t : ℝ) • (β' t ω - β)‖ :=
      hβ'.of_norm_le (C := 1) fun t ω => by rw [norm_norm, one_mul]
    have k3 := (k2.tendstoInMeasure_smul (c := fun t : ℕ => C * (a t / √(t : ℝ)))
      (by simpa using ha1.const_mul C))
    refine tendstoInMeasure_zero_of_norm_le k3 ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_prob_notMem k1 (Metric.closedBall_mem_nhds β hr)) (.of_forall fun _ => zero_le) ?_
    filter_upwards [he0, he.eventually_le_const hr, eventually_ne_atTop 0] with t j1 j2 j3
    refine measure_mono fun ω hω hmem => hω ?_
    have hst : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero j3))
    have j4 := hL (e t) j1 j2 _ hmem β (Metric.mem_closedBall_self hr.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 t), norm_smul, smul_eq_mul,
      Real.norm_of_nonneg hst.le]
    refine (mul_le_mul_of_nonneg_left j4 (ha0 t)).trans_eq ?_
    field_simp
  have h2 := tendstoInMeasure_add h1 hS
  simp only [sub_zero, add_zero, mul_zero] at h2
  refine h2.congr' ?_ .rfl
  filter_upwards [he0, eventually_ne_atTop 0] with t j1 j2
  refine .of_forall fun ω => ?_
  have hst : √(t : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero j2))).ne'
  have e0 : (√(t : ℝ))⁻¹ • √(t : ℝ) • (β' t ω - β) = β' t ω - β := by
    rw [smul_smul, inv_mul_cancel₀ hst, one_smul]
  have e1 := secondDifference_dualObjective_sub (b := b) (μ := μ) (v := v) (μ' := sampleSupply t)
    (v' := sampleValue v (firstItems (θ · ω) t)) (β' t ω) (e t) i k
  have e2 := secondDifference_dualObjective_sub (b := b) (μ := μ) (v := v) (μ' := sampleSupply t)
    (v' := sampleValue v (firstItems (θ · ω) t)) β (e t) i k
  set D := secondDifference (dualObjective (sampleSupply t)
    (sampleValue v (firstItems (θ · ω) t)) b)
  set g := meanTopBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t))
  have e3 : D (β' t ω) (e t) i k - D β (e t) i k =
      (secondDifference g (β' t ω) (e t) i k - secondDifference (meanTopBid μ v) (β' t ω) (e t) i k
        - (secondDifference g β (e t) i k - secondDifference (meanTopBid μ v) β (e t) i k)) +
      (secondDifference (dualObjective μ v b) (β' t ω) (e t) i k -
        secondDifference (dualObjective μ v b) β (e t) i k) := by
    linear_combination e1 - e2
  simp only [e0]
  rw [e3, mul_add]
  have c1 : ∀ z : ι → ℝ, z + e t • (Pi.single i 1 + Pi.single k 1) =
      z + e t • Pi.single i 1 + e t • Pi.single k (1 : ℝ) := fun z => by rw [smul_add]; abel
  have c2 : ∀ z : ι → ℝ, z + e t • (Pi.single i 1 - Pi.single k 1) =
      z + e t • Pi.single i 1 - e t • Pi.single k (1 : ℝ) := fun z => by rw [smul_sub]; abel
  have c3 : ∀ z : ι → ℝ, z + e t • (-Pi.single i 1 + Pi.single k 1) =
      z - e t • Pi.single i 1 + e t • Pi.single k (1 : ℝ) := fun z => by
    rw [smul_add, smul_neg]; abel
  have c4 : ∀ z : ι → ℝ, z + e t • (-Pi.single i 1 - Pi.single k 1) =
      z - e t • Pi.single i 1 - e t • Pi.single k (1 : ℝ) := fun z => by
    rw [smul_sub, smul_neg]; abel
  have c0 : ∀ d : ι → ℝ, β + e t • d + (β' t ω - β) = β' t ω + e t • d := fun d => by abel
  simp only [c0]
  simp only [c1, c2, c3, c4, secondDifference]
  have := j1.ne'
  field_simp
  ring

/-- **The effect of estimated multipliers is negligible at the printed rate.** Under the conditions
of Theorem 9, [steps `e t > 0` with `e t → 0` and `√t (e t) → ∞`](hyp:he,he0,het), [the second
differences of the sampled dual objective at `β' t` and at `β` differ by
`o_P(1 / (√t (e t)))`](goal). -/
theorem tendstoInMeasure_secondDifference_sub_sqrt (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 3 (meanTopBid μ v) β)
    {β' : ℕ → Ω → ι → ℝ}
    (hβ' : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β)) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t)
    (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop) (i k : ι) :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) * e t *
      (secondDifference (dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b)
          (β' t ω) (e t) i k -
        secondDifference (dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b)
          β (e t) i k)) atTop fun _ => 0 := by
  have h := tendstoInMeasure_secondDifference_sub (b := b) hθ hv hβ hc hβ' he he0
    (a := fun t : ℕ => |√(t : ℝ) * e t|) (fun t => abs_nonneg _) ?_ ?_ i k
  · refine h.congr' ?_ .rfl
    filter_upwards [he0] with t h0
    rw [abs_of_nonneg (by positivity)]
  · refine he.congr' ?_
    filter_upwards [he0, eventually_ne_atTop 0] with t h0 ht
    have : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht))
    rw [abs_of_nonneg (by positivity)]
    field_simp
  · refine (tendsto_inv_atTop_zero.comp het).congr' ?_
    filter_upwards [he0, eventually_ne_atTop 0] with t h0 ht
    have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    have : 0 < √(t : ℝ) := Real.sqrt_pos.mpr ht'
    rw [abs_of_nonneg (by positivity), Function.comp_apply]
    nth_rw 3 [← Real.sq_sqrt ht'.le]
    field_simp

/-- **The effect of estimated multipliers is negligible at the true rate.** If the steps `e t > 0`
tend to zero with [`t (e t)³ → ∞`](hyp:het), as for `e t = t^(-1/5)`, then [the second
differences of the sampled dual objective at `β' t` and at `β` differ by
`o_P(1 / √(t (e t)))`](goal), less than the standard deviation of either. -/
theorem tendstoInMeasure_secondDifference_sub_sqrt_mul (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 3 (meanTopBid μ v) β)
    {β' : ℕ → Ω → ι → ℝ}
    (hβ' : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β)) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t)
    (het : Tendsto (fun t : ℕ => t * e t ^ 3) atTop atTop) (i k : ι) :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t * e t) *
      (secondDifference (dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b)
          (β' t ω) (e t) i k -
        secondDifference (dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b)
          β (e t) i k)) atTop fun _ => 0 := by
  refine tendstoInMeasure_secondDifference_sub (b := b) hθ hv hβ hc hβ' he he0
    (a := fun t : ℕ => √(t * e t)) (fun t => Real.sqrt_nonneg _) ?_ ?_ i k
  · have h := (Real.continuous_sqrt.tendsto 0).comp he
    rw [Real.sqrt_zero] at h
    refine h.congr' ?_
    filter_upwards [he0, eventually_ne_atTop 0] with t h0 ht
    have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    rw [Function.comp_apply, ← Real.sqrt_div' _ ht'.le]
    congr 1
    field_simp
  · have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero.comp het)
    rw [Real.sqrt_zero] at h
    refine h.congr' ?_
    filter_upwards [he0, eventually_ne_atTop 0] with t h0 ht
    have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    have h2 : 0 < t * e t ^ 2 := by positivity
    rw [Function.comp_apply, Function.comp_apply, eq_div_iff h2.ne']
    calc √(t * e t ^ 3)⁻¹ * (t * e t ^ 2) = √(t * e t ^ 3)⁻¹ * √((t * e t ^ 2) ^ 2) := by
          rw [Real.sqrt_sq h2.le]
      _ = √(t * e t) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1
          field_simp

/-- **The rate of the feasible numerical Hessian.** In the setting of
`exists_integral_secondDifference_sub_sq_le`, let [`√t (β' - β)` be bounded in
probability](hyp:hβ') and let the steps [tend to zero with `t (e t)³ → ∞`](hyp:he,he0,het). Then
[the second difference of the sampled dual objective at `β' t` estimates the Hessian entry with an
error of order `(e t)² + 1 / √(t (e t))` in probability](goal). -/
theorem boundedInProbability_secondDifference_sub (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 4 (meanTopBid μ v) β)
    {β' : ℕ → Ω → ι → ℝ}
    (hβ' : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β)) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t)
    (het : Tendsto (fun t : ℕ => t * e t ^ 3) atTop atTop) (i k : ι) :
    BoundedInProbability P fun (t : ℕ) ω => (e t ^ 2 + 1 / √(t * e t))⁻¹ *
      (secondDifference (dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b)
          (β' t ω) (e t) i k - dualHessian μ v b β (Pi.single i 1) (Pi.single k 1)) := by
  have := hθ.isProbabilityMeasure
  obtain ⟨C, r, hC, hr, h1⟩ :=
    exists_integral_secondDifference_sub_sq_le (b := b) hθ hv hβ hc i k
  have h2 := tendstoInMeasure_secondDifference_sub_sqrt_mul (b := b) hθ hv hβ
    (hc.of_le (by norm_num)) hβ' he he0 het i k
  have hpos : ∀ᶠ t : ℕ in atTop, 0 < √(t * e t) := by
    filter_upwards [he0, eventually_gt_atTop 0] with t h0 ht
    exact Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr ht) h0)
  -- the effect of the estimated multipliers
  have h3 : BoundedInProbability P fun (t : ℕ) (_ : Ω) =>
      (e t ^ 2 + 1 / √(t * e t))⁻¹ * (√(t * e t))⁻¹ := fun δ _ => by
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [hpos] with t ht
    have h4 : ‖(e t ^ 2 + 1 / √(t * e t))⁻¹ * (√(t * e t))⁻¹‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one, one_div]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have h5 : {ω : Ω | 1 < ‖(e t ^ 2 + 1 / √(t * e t))⁻¹ * (√(t * e t))⁻¹‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => absurd h (not_lt.mpr h4)
    rw [h5, measure_empty]
    exact zero_le
  have h4 := BoundedInProbability.of_tendstoInMeasure (h3.smul_tendstoInMeasure_zero h2)
  -- the error at the population multipliers
  have h5 : BoundedInProbability P fun (t : ℕ) ω => (e t ^ 2 + 1 / √(t * e t))⁻¹ *
      (secondDifference (dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b)
          β (e t) i k - dualHessian μ v b β (Pi.single i 1) (Pi.single k 1)) := by
    refine boundedInProbability_of_integral_sq_le hC ?_
    filter_upwards [hpos, he0, he.eventually_le_const hr, eventually_ne_atTop 0] with t h6 h7 h8 ht
    have : NeZero t := ⟨ht⟩
    have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    simp only [mul_pow]
    refine ⟨Integrable.const_mul ?_ _, ?_⟩
    · have k1 := ((hθ.first t).integral_secondDifference_sub_sq_le (b := b) hv β h7 i k).1
      have k2 : MemLp (fun ω => secondDifference (dualObjective (sampleSupply t)
          (sampleValue v (firstItems (θ · ω) t)) b) β (e t) i k -
            secondDifference (dualObjective μ v b) β (e t) i k) 2 P := by
        refine (memLp_two_iff_integrable_sq ?_).mpr k1
        have k3 : ∀ y, Measurable fun ω => dualObjective (sampleSupply t)
            (sampleValue v (firstItems (θ · ω) t)) b y := fun y => by
          have k4 : ∀ τ : Fin t, Measurable fun ω => topBid y (v · (θ τ ω)) := fun τ =>
            (measurable_topBid hv y).comp (hθ.measurable τ)
          simp only [dualObjective, meanTopBid, integral_sampleSupply]
          exact ((Finset.measurable_fun_sum _ fun τ _ => k4 τ).const_mul _).sub_const _
        exact ((((((k3 _).sub (k3 _)).sub (k3 _)).add (k3 _)).div_const _).sub_const
          _).aestronglyMeasurable
      have k4 := (k2.add (memLp_const (secondDifference (dualObjective μ v b) β (e t) i k -
        dualHessian μ v b β (Pi.single i 1) (Pi.single k 1)))).integrable_sq
      refine k4.congr (.of_forall fun ω => ?_)
      simp only [Pi.add_apply]
      ring
    · rw [integral_const_mul]
      have k1 := h1 t ht (e t) h7 h8
      have k2 : (e t ^ 4 + 1 / (t * e t)) ≤ (e t ^ 2 + 1 / √(t * e t)) ^ 2 := by
        have k3 : (1 / √(t * e t)) ^ 2 = 1 / (t * e t) := by
          rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
        have k4 : 0 ≤ e t ^ 2 * (1 / √(t * e t)) := by positivity
        nlinarith
      rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_comm]
      exact k1.trans (mul_le_mul_of_nonneg_left k2 hC)
  refine (h4.add h5).congr ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hpos] with t ht
  refine ((congrArg P (Set.eq_empty_of_forall_notMem fun ω h => ?_)).trans measure_empty).symm
  refine h ?_
  simp only [smul_eq_mul]
  rw [mul_assoc, inv_mul_cancel_left₀ ht.ne']
  ring

end ExperimentLib.Economics
