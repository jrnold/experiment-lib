module

public import ExperimentLib.Statistics.Asymptotics.AsymptoticallyLinear
public import PaperLib.Statistics.Estimation.QuantileRegression.ConvexArgminLimit

/-!
# Random convex functions at random points

If random convex functions on `ℝⁿ` converge in probability at every fixed point, the convergence is
uniform on compact sets (the convexity lemma of Hjort and Pollard, from PaperLib), so it also holds
at random points that are bounded in probability.

## Main results

* `tendstoInMeasure_of_integral_sq_le`: convergence in mean square.
* `tendstoInMeasure_convex_eval`: evaluation at random points.
* `tendsto_prob_convex_ball`: uniform convergence on a ball of the supremum norm.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), E-Companion E.
-/

open MeasureTheory Finset Filter Topology

@[expose] public section

namespace ExperimentLib.Statistics.Asymptotics

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

/-- **Convergence in mean square.** If [the mean squares of `X t` are eventually finite and at most
`m t`](hyp:h) and [`m t → 0`](hyp:hm), then [`X t` converges to zero in probability](goal). -/
theorem tendstoInMeasure_of_integral_sq_le [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {m : ℕ → ℝ}
    (hm : Tendsto m atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, Integrable (fun ω => X t ω ^ 2) P ∧ ∫ ω, X t ω ^ 2 ∂P ≤ m t) :
    TendstoInMeasure P X atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hlim : Tendsto (fun t => ENNReal.ofReal (m t / ε ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hm.div_const (ε ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with t ⟨h1, h2⟩
  have h3 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => sq_nonneg _) h1 (ε ^ 2)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _))
    (sq_nonneg ε)).trans (h3.trans h2)
  rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
  rw [Set.mem_ofPred_eq, ← sq_abs (X t ω)]
  exact pow_le_pow_left₀ hε.le hω 2

/-- [Second moments bounded by `C`](hyp:h) make [a sequence bounded in probability](goal). -/
theorem boundedInProbability_of_integral_sq_le [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ᶠ t in atTop, Integrable (fun ω => X t ω ^ 2) P ∧ ∫ ω, X t ω ^ 2 ∂P ≤ C) :
    BoundedInProbability P X := by
  intro δ hδ
  refine ⟨√((C + 1) / δ), by positivity, ?_⟩
  filter_upwards [h] with t ⟨h1, h2⟩
  have h3 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => sq_nonneg _) h1 ((C + 1) / δ)
  have h4 : P.real {ω | (C + 1) / δ ≤ X t ω ^ 2} ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h3
    have h5 : (C + 1) * P.real {ω | (C + 1) / δ ≤ X t ω ^ 2} ≤ (C + 1) * δ := by nlinarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono fun ω hω => ?_) h4)
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [← sq_abs, ← Real.norm_eq_abs]
  exact (Real.sqrt_le_left (norm_nonneg _)).mp hω.le

/-- **The convexity lemma on `ι → ℝ`.** Let [the random functions `F t` be convex](hyp:hconv) and
[converge in probability at every point](hyp:hpt) to [a continuous `g`](hyp:hg). Then [the
convergence is uniform on every ball](goal). -/
theorem tendsto_prob_convex_ball [IsFiniteMeasure P] {F : ℕ → Ω → (ι → ℝ) → ℝ} {g : (ι → ℝ) → ℝ}
    (hconv : ∀ t ω, ConvexOn ℝ Set.univ (F t ω)) (hg : Continuous g)
    (hpt : ∀ x, TendstoInMeasure P (fun t ω => F t ω x) atTop fun _ => g x) {M ε : ℝ} (hM : 0 ≤ M)
    (hε : 0 < ε) :
    Tendsto (fun t => P {ω | ∃ x, ‖x‖ ≤ M ∧ ε < |F t ω x - g x|}) atTop (𝓝 0) := by
  let q := Fintype.equivFin ι
  let L : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) q).trans
      (EuclideanSpace.equiv (Fin (Fintype.card ι)) ℝ).symm
  let L₀ : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) := L
  have hpt' : ∀ x, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun t => P.real {ω | ε < |F t ω (L.symm x) - g (L.symm x)|}) atTop (𝓝 0) := by
    intro x ε hε
    have h1 := (tendstoInMeasure_iff_dist.mp (hpt (L.symm x))) ε hε
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun t => ?_) h2
    exact measureReal_mono (fun ω (hω : ε < |F t ω _ - g _|) => hω.le) (measure_ne_top _ _)
  have hu := PaperLib.Statistics.convex_tendstoInMeasure_uniform_on_closedBall (P := P)
    (fun t ω => (hconv t ω).comp_linearMap L.symm.toLinearMap)
    (hg.comp L.symm.continuous) hpt' (M := ‖L₀‖ * M) (by positivity) hε
  have hu' := ENNReal.tendsto_ofReal hu
  rw [ENNReal.ofReal_zero] at hu'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu' (fun _ => zero_le)
    fun t => ?_
  dsimp only
  rw [ofReal_measureReal]
  refine measure_mono fun ω ⟨x, hx, hω⟩ => ⟨L x, (L₀.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _)), ?_⟩
  simpa using hω

/-- **Random convex functions at random points.** Let [the random functions `F t` be
convex](hyp:hconv) and [converge in probability at every point](hyp:hpt) to [a continuous
`g`](hyp:hg), and let [the points `y t` be bounded in probability](hyp:hy). Then [`F t (y t)` is
`g (y t)` up to a term that converges to zero in probability](goal). -/
theorem tendstoInMeasure_convex_eval [IsFiniteMeasure P] {F : ℕ → Ω → (ι → ℝ) → ℝ}
    {g : (ι → ℝ) → ℝ} (hconv : ∀ t ω, ConvexOn ℝ Set.univ (F t ω)) (hg : Continuous g)
    (hpt : ∀ x, TendstoInMeasure P (fun t ω => F t ω x) atTop fun _ => g x) {y : ℕ → Ω → ι → ℝ}
    (hy : BoundedInProbability P y) :
    TendstoInMeasure P (fun t ω => F t ω (y t ω) - g (y t ω)) atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨p, -, hp0, hpδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.half_pos hδ.ne')
  obtain ⟨M, hM, hMy⟩ := hy p (ENNReal.ofReal_pos.mp hp0)
  have hu := ENNReal.tendsto_nhds_zero.mp
    (tendsto_prob_convex_ball hconv hg hpt hM.le (half_pos hε)) _ (ENNReal.half_pos hδ.ne')
  filter_upwards [hMy, hu] with t h1 h2
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (h1.trans hpδ.le) h2).trans (ENNReal.add_halves δ).le))
  by_cases hb : M < ‖y t ω‖
  · exact .inl hb
  · refine .inr ⟨y t ω, not_lt.mp hb, ?_⟩
    rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
    linarith

end ExperimentLib.Statistics.Asymptotics
