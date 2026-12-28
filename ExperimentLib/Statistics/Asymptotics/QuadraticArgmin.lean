module

public import ExperimentLib.Optimization.ConeStability
public import ExperimentLib.Statistics.Asymptotics.AsymptoticallyLinear

/-!
# Minimizers of random objectives with a quadratic expansion

Let `Z t` be random objectives with `Z t y ≈ G t · y + (1/2) y · H y` at random points `y` that are
bounded in probability. A minimizer over a set that looks like a sign cone is close to the
minimizer of the quadratic over the cone. The minimizers are bounded in probability when the
objective does not increase along the segment from the minimizer to the origin, as for convex
objectives. Only the values at the two minimizers enter, so no uniform convergence is needed.

## Main results

* `BoundedInProbability.comp_continuous`: continuous images.
* `boundedInProbability_of_expansion`: minimizers are bounded in probability.
* `tendstoInMeasure_sub_coneArgmin_of_expansion`: the minimizer follows that of the quadratic.
-/

@[expose] public section

open ExperimentLib.Optimization MeasureTheory Filter Topology
open scoped ENNReal

namespace ExperimentLib.Statistics.Asymptotics

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {R : Measure Ω}

/-- [Continuous functions](hyp:hf) of [sequences bounded in probability](hyp:hU) [are bounded in
probability](goal). -/
theorem BoundedInProbability.comp_continuous {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] {U : ℕ → Ω → E} (hU : BoundedInProbability R U) {f : E → F}
    (hf : Continuous f) : BoundedInProbability R fun t ω => f (U t ω) := by
  intro δ hδ
  obtain ⟨M, -, h1⟩ := hU δ hδ
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : E) M).image hf).isBounded.exists_norm_le
  refine ⟨max K 1, by positivity, h1.mono fun t ht => (measure_mono fun ω hω => ?_).trans ht⟩
  rw [Set.mem_ofPred_eq] at hω ⊢
  by_contra h2
  exact (hω.trans_le ((hK _ ⟨U t ω, mem_closedBall_zero_iff.mpr (not_lt.mp h2), rfl⟩).trans
    (le_max_left _ _))).false

variable {H : Matrix ι ι ℝ} {A B : Set ι} {G : ℕ → Ω → ι → ℝ} {Z : ℕ → Ω → (ι → ℝ) → ℝ}
  {r : ℕ → Ω → ℝ} {y : ℕ → Ω → ι → ℝ}

/-- **Boundedness of minimizers.** Let [`Z t` agree with `G t · y + (1/2) y · H y` up to vanishing
terms at all random points bounded in probability](hyp:hZ), with [`H` positive definite](hyp:hH) and
[`G` bounded in probability](hyp:hG). If, with probability tending to one, [`Z t` is at most `r t`
on the segment from the origin to `y t`](hyp:hy) and [`r t` tends to zero in probability](hyp:hr),
then [`y t` is bounded in probability](goal). -/
theorem boundedInProbability_of_expansion (hH : H.PosDef) (hG : BoundedInProbability R G)
    (hZ : ∀ z : ℕ → Ω → ι → ℝ, BoundedInProbability R z →
      TendstoInMeasure R (fun t ω => Z t ω (z t ω) - coneQuad H (G t ω) (z t ω)) atTop fun _ => 0)
    (hr : TendstoInMeasure R r atTop fun _ => 0)
    (hy : Tendsto (fun t => R {ω | ¬ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Z t ω (s • y t ω) ≤ r t ω}) atTop
      (𝓝 0)) : BoundedInProbability R y := by
  intro δ hδ
  have hδ0 : 0 < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨c, hc, hcurv⟩ := exists_mul_norm_sq_le hH
  obtain ⟨K, hK, hGK⟩ := hG (δ / 2) (by positivity)
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set M := 1 + 2 * (n * K + 3) / c with hM
  have hM1 : 1 ≤ M := by rw [hM]; linarith [show 0 ≤ 2 * (n * K + 3) / c by positivity]
  have hM0 : 0 < M := by linarith
  refine ⟨M, hM0, ?_⟩
  -- the minimizer, moved to the ball of radius `M`
  set z : ℕ → Ω → ι → ℝ := fun t ω => min 1 (M / ‖y t ω‖) • y t ω with hz
  have hzM : ∀ t ω, ‖z t ω‖ ≤ M := fun t ω => by
    simp only [hz, norm_smul]
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases h0 : ‖y t ω‖ = 0
    · rw [h0, mul_zero]; exact hM0.le
    · calc _ ≤ M / ‖y t ω‖ * ‖y t ω‖ := by gcongr; exact min_le_right _ _
        _ = M := div_mul_cancel₀ _ h0
  have hzb : BoundedInProbability R z := fun δ' _ => ⟨M, hM0, .of_forall fun t => by
    have : {ω | M < ‖z t ω‖} = ∅ := by
      ext ω; simpa using hzM t ω
    rw [this, measure_empty]; exact zero_le⟩
  have h1 := (((tendstoInMeasure_iff_dist.mp (hZ z hzb)) 1 one_pos).add
    ((tendstoInMeasure_iff_dist.mp hr) 1 one_pos)).add hy
  simp only [add_zero] at h1
  filter_upwards [hGK, ENNReal.tendsto_nhds_zero.mp h1 _ hδ0] with t h2 h3
  refine (measure_mono (t := {ω | K < ‖G t ω‖} ∪
    (({ω | 1 ≤ dist (Z t ω (z t ω) - coneQuad H (G t ω) (z t ω)) 0} ∪ {ω | 1 ≤ dist (r t ω) 0}) ∪
      {ω | ¬ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Z t ω (s • y t ω) ≤ r t ω})) fun ω hω => ?_).trans
    ((measure_union_le _ _).trans ((add_le_add h2 (((measure_union_le _ _).trans (add_le_add
      (measure_union_le _ _) le_rfl)).trans h3)).trans_eq ?_))
  · by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le, not_not, Real.dist_eq,
      sub_zero] at hcon hω
    obtain ⟨k1, ⟨k2, k3⟩, k4⟩ := hcon
    have hy0 : 0 < ‖y t ω‖ := hM0.trans hω
    have k5 : ‖z t ω‖ = M := by
      simp only [hz, norm_smul]
      rw [Real.norm_of_nonneg (by positivity), min_eq_right ((div_le_one hy0).mpr hω.le),
        div_mul_cancel₀ _ hy0.ne']
    have k6 := k4 (min 1 (M / ‖y t ω‖)) (by positivity) (min_le_left _ _)
    change Z t ω (z t ω) ≤ _ at k6
    have k7 := (abs_le.mp (abs_dotProduct_le (G t ω) (z t ω))).1
    have k8 := hcurv (z t ω)
    rw [k5] at k7 k8
    have k9 : coneQuad H (G t ω) (z t ω) < 2 := by
      linarith [(abs_lt.mp k2).1, (abs_lt.mp k3).2]
    have k10 : n * (‖G t ω‖ * M) ≤ n * (K * M) := by gcongr
    have k11 : coneQuad H (G t ω) (z t ω) =
      G t ω ⬝ᵥ z t ω + 2⁻¹ * (z t ω ⬝ᵥ H.mulVec (z t ω)) := rfl
    have k12 : c * M = c + 2 * (n * K + 3) := by rw [hM]; field_simp
    have k13 : c * M ^ 2 = c * M + (c * M) * (M - 1) := by ring
    have k14 : c * M ^ 2 = (c + 2 * (n * K + 3)) * M := by rw [pow_two, ← mul_assoc, k12]
    nlinarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Minimizers follow the quadratic program.** Let [`H` be positive definite](hyp:hH), and let [`Z
t` agree with `G t · y + (1/2) y · H y` up to vanishing terms at `y t`](hyp:hy) and [at the
minimizer of the quadratic over the cone](hyp:hz). If, with probability tending to one, [`y t` lies
in the cone and its objective is at most that at the minimizer of the quadratic, plus `r
t`](hyp:hmin), and [`r t` tends to zero in probability](hyp:hr), then [the two points are close in
probability](goal). -/
theorem tendstoInMeasure_sub_coneArgmin_of_expansion (hH : H.PosDef)
    (hy : TendstoInMeasure R (fun t ω => Z t ω (y t ω) - coneQuad H (G t ω) (y t ω)) atTop
      fun _ => 0)
    (hz : TendstoInMeasure R (fun t ω => Z t ω (coneArgmin H A B (G t ω)) -
      coneQuad H (G t ω) (coneArgmin H A B (G t ω))) atTop fun _ => 0)
    (hr : TendstoInMeasure R r atTop fun _ => 0)
    (hmin : Tendsto (fun t => R {ω | ¬ (y t ω ∈ signCone A B ∧
      Z t ω (y t ω) ≤ Z t ω (coneArgmin H A B (G t ω)) + r t ω)}) atTop (𝓝 0)) :
    TendstoInMeasure R (fun t ω => y t ω - coneArgmin H A B (G t ω)) atTop fun _ => 0 := by
  obtain ⟨c, hc, hcurv⟩ := exists_mul_norm_sq_le hH
  have h1 := tendstoInMeasure_prodMk hy (tendstoInMeasure_prodMk hz hr)
  have h2 := tendstoInMeasure_comp h1
    (g := fun p : ℝ × ℝ × ℝ => √(2 / c * (|p.1| + |p.2.1| + |p.2.2|))) (by fun_prop)
  simp only [abs_zero, add_zero, mul_zero, Real.sqrt_zero] at h2
  refine tendstoInMeasure_of_dist_le' (Y := fun _ _ => (0 : ι → ℝ))
    (MeasureTheory.tendstoInMeasure_const _) h2 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmin (fun _ => zero_le)
    fun t => measure_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine fun ⟨k1, k2⟩ => hω ?_
  rw [dist_zero_right]
  refine Real.le_sqrt_of_sq_le ?_
  have k3 := (isConeArgmin_coneArgmin hH A B (G t ω)).le_sub hH k1
  have k4 := hcurv (y t ω - coneArgmin H A B (G t ω))
  rw [div_mul_eq_mul_div, le_div_iff₀' hc]
  linarith [neg_abs_le (Z t ω (y t ω) - coneQuad H (G t ω) (y t ω)), le_abs_self (r t ω),
    le_abs_self (Z t ω (coneArgmin H A B (G t ω)) - coneQuad H (G t ω) (coneArgmin H A B (G t ω)))]

end ExperimentLib.Statistics.Asymptotics
