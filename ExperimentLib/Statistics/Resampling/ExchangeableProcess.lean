module

public import ExperimentLib.Probability.EmpiricalProcess.LipschitzClass
public import ExperimentLib.Statistics.Resampling.ConditionalSlutsky
public import ExperimentLib.Statistics.Resampling.ExchangeableWeights

/-!
# Uniform bounds for bootstrap processes over Lipschitz classes

For exchangeable weights `W` independent of an i.i.d. sample, the bootstrap process of a class
`g_y` is `t^(-1/2) ∑ (W_τ - 1) g_y(θ_τ)`. Given the weights, it is a weighted sum of independent
bounded terms, so the bounds of `ExperimentLib.Probability.EmpiricalProcess.LipschitzClass` apply
with `s²` a bound on the average of `(W_τ - 1)²`. That average converges in probability, by the
definition of the weights, and no moment of the weights is needed. The weights here are
`W_τ - 1 + d` with a bounded shift `d`, which covers the numerical bootstrap.

## Main definitions

* `shiftedProcess`: the centered process with weights `(W_τ - 1 + d) / √t`.

## Main results

* `tendsto_prob_shiftedProcess_gt`: the supremum over a ball vanishes in probability when the second
  moments of the class do.
* `tendsto_prob_shiftedProcess_sub_gt`: equicontinuity in probability.
* `exists_dyadic_bound`: a bound on the increments from a center at every distance.
* `tendsto_prob_centeredSum_gt`, `tendsto_prob_centeredSum_sub_gt`: the same for the sample.

## References

* [praestgaard1993exchangeably] Præstgaard and Wellner, "Exchangeably Weighted Bootstraps of the
  General Empirical Process", *Annals of Probability* 21 (1993), for the general theory.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace ExperimentLib.Statistics.Resampling

open ExperimentLib.Probability.EmpiricalProcess

/-! ### Events over a separable index set -/

section Slices

variable {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [TopologicalSpace.SeparableSpace S]

/-- [The event that a continuous process exceeds a level somewhere is measurable](goal). -/
theorem measurableSet_exists_lt {F : S → Ω → ℝ} (hm : ∀ y, Measurable (F y))
    (hc : ∀ ω, Continuous (F · ω)) (ε : ℝ) : MeasurableSet {ω | ∃ y, ε < F y ω} := by
  obtain ⟨D, hD, hD1⟩ := TopologicalSpace.exists_countable_dense S
  have h1 : {ω | ∃ y, ε < F y ω} = ⋃ y ∈ D, {ω | ε < F y ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨y, hy⟩ => ?_, fun ⟨y, _, hy⟩ => ⟨y, hy⟩⟩
    obtain ⟨z, hz, hz1⟩ := hD1.exists_mem_open (isOpen_lt continuous_const (hc ω)) ⟨y, hy⟩
    exact ⟨z, hz, hz1⟩
  rw [h1]
  exact .biUnion hD fun y _ => measurableSet_lt measurable_const (hm y)

variable {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Type*} [∀ t, MeasurableSpace (T t)]
  {Q : ∀ t, Measure (T t)} [∀ t, IsProbabilityMeasure (Q t)]

/-- If [the event has probability at most `η` for each value of the weights in `G`](hyp:h), then
[its joint probability is at most `η` plus the probability that the weights are outside
`G`](goal). -/
theorem jointLaw_exists_lt_le {t : ℕ} {F : S → Ω × T t → ℝ} (hm : ∀ y, Measurable (F y))
    (hc : ∀ p, Continuous (F · p)) {ε : ℝ} {η : ℝ≥0∞} (G : Set (T t))
    (h : ∀ w ∈ G, P {ω | ∃ y, ε < F y (ω, w)} ≤ η) :
    jointLaw P Q {q | ∃ y, ε < F y (q.1, q.2 t)} ≤ η + Q t Gᶜ := by
  have hA := measurableSet_exists_lt hm hc ε
  have h1 := (measurePreserving_jointLaw (P := P) (Q := Q) t).measure_preimage hA.nullMeasurableSet
  refine (le_of_eq h1).trans ?_
  rw [Measure.prod_apply_symm hA]
  set G' := toMeasurable (Q t) Gᶜ
  calc ∫⁻ w, P ((fun ω => (ω, w)) ⁻¹' {p | ∃ y, ε < F y p}) ∂Q t
      ≤ ∫⁻ w, (η + G'.indicator 1 w) ∂Q t := lintegral_mono fun w => by
        by_cases hw : w ∈ G
        · exact (h w hw).trans le_self_add
        · rw [Set.indicator_of_mem (subset_toMeasurable _ _ hw)]
          exact prob_le_one.trans le_add_self
    _ = η + Q t Gᶜ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]

end Slices

/-- [Equal weights `1 / √t` have squares that sum to one](goal). -/
theorem sum_inv_sqrt_sq_le {t : ℕ} (ht : 0 < t) :
    ∑ _τ : Fin t, ((√(t : ℝ))⁻¹) ^ 2 ≤ (1 : ℝ) ^ 2 := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt
    (Nat.cast_nonneg _), mul_inv_cancel₀ (Nat.cast_pos.mpr ht).ne', one_pow]

/-- [A positive real below a positive level](goal). -/
theorem exists_ofReal_le {η : ℝ≥0∞} (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ ENNReal.ofReal x ≤ η ∧ x ≤ ε := by
  obtain ⟨x, hx, hx1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hη
  refine ⟨min x ε, lt_min (by exact_mod_cast hx) hε, ?_, min_le_right _ _⟩
  refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
  rw [ENNReal.ofReal_coe_nnreal]; exact hx1.le

/-! ### The bootstrap process -/

section Process

variable {ι Θ Ω : Type*} [Fintype ι] [MeasurableSpace Θ] [MeasurableSpace Ω] {μ : Measure Θ}
  [IsProbabilityMeasure μ] {P : Measure Ω} {θ : ℕ → Ω → Θ} {Q : ∀ t : ℕ, Measure (Fin t → ℝ)}
  {c L R : ℝ} {d r : ℕ → ℝ} {g : ℕ → (ι → ℝ) → Θ → ℝ}

/-- The [process](goal) `t^(-1/2) ∑ (w_τ - 1 + d) (g_y(z_τ) - ∫ g_y dμ)`. -/
noncomputable def shiftedProcess (μ : Measure Θ) (g : (ι → ℝ) → Θ → ℝ) {t : ℕ} (d : ℝ)
    (w : Fin t → ℝ) (z : Fin t → Θ) (y : ι → ℝ) : ℝ :=
  centeredSum μ (fun τ => (√(t : ℝ))⁻¹ * (w τ - 1 + d)) g z y

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem shiftedProcess_one {t : ℕ} (f : (ι → ℝ) → Θ → ℝ) (z : Fin t → Θ) (y : ι → ℝ) :
    shiftedProcess μ f 1 (fun _ => 1) z y = centeredSum μ (fun _ => (√(t : ℝ))⁻¹) f z y := by
  simp [shiftedProcess]

/-- Weights whose [average squared deviation from one is at most `c² + 1`](goal). -/
def goodWeights (c : ℝ) (t : ℕ) : Set (Fin t → ℝ) :=
  {w | (t : ℝ)⁻¹ * ∑ τ, (w τ - 1) ^ 2 ≤ c ^ 2 + 1}

theorem IsExchangeableWeights.tendsto_goodWeights (hQ : IsExchangeableWeights Q c) :
    Tendsto (fun t => Q t (goodWeights c t)ᶜ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hQ.tendsto_var 1 one_pos)
    (fun _ => zero_le) fun t => measure_mono fun w hw => by
      simp only [goodWeights, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hw ⊢
      exact le_trans (by linarith) (le_abs_self _)

omit [Fintype ι] [MeasurableSpace Θ] [IsProbabilityMeasure μ] in
theorem sum_shifted_sq_le {t : ℕ} {w : Fin t → ℝ} (hw : w ∈ goodWeights c t) {d : ℝ}
    (hd : |d| ≤ 1) :
    ∑ τ, ((√(t : ℝ))⁻¹ * (w τ - 1 + d)) ^ 2 ≤ √(2 * (c ^ 2 + 1) + 2) ^ 2 := by
  rw [Real.sq_sqrt (by positivity)]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp; positivity
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have h1 : ∀ τ, ((√(t : ℝ))⁻¹ * (w τ - 1 + d)) ^ 2 ≤
      (t : ℝ)⁻¹ * (2 * (w τ - 1) ^ 2 + 2) := fun τ => by
    rw [mul_pow, inv_pow, Real.sq_sqrt ht'.le]
    gcongr
    nlinarith [sq_nonneg (w τ - 1 - d), (sq_le_one_iff_abs_le_one d).mpr hd]
  refine (sum_le_sum fun τ _ => h1 τ).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (t : ℝ)⁻¹ * ∑ τ, (w τ - 1) ^ 2 ≤ c ^ 2 + 1 := hw
  calc _ = 2 * ((t : ℝ)⁻¹ * ∑ τ, (w τ - 1) ^ 2) + 2 * ((t : ℝ)⁻¹ * t) := by ring
    _ ≤ _ := by rw [inv_mul_cancel₀ ht'.ne']; linarith

theorem continuous_shiftedProcess {f : (ι → ℝ) → Θ → ℝ} (hf : IsLipschitzClass μ f L) (hL : 0 < L)
    {t : ℕ} (d : ℝ) (w : Fin t → ℝ) (z : Fin t → Θ) : Continuous (shiftedProcess μ f d w z) :=
  hf.continuous_centeredSum hL _ _

variable (hθ : ∀ τ, Measurable (θ τ)) (hi : iIndepFun θ P) (hlaw : ∀ τ, P.map (θ τ) = μ)

omit [IsProbabilityMeasure μ] in
include hθ in
theorem measurable_shiftedProcess {f : (ι → ℝ) → Θ → ℝ} (hf : IsLipschitzClass μ f L) {t : ℕ}
    (d : ℝ) (y : ι → ℝ) : Measurable fun p : Ω × (Fin t → ℝ) =>
      shiftedProcess μ f d p.2 (fun τ => θ τ p.1) y := by
  unfold shiftedProcess centeredSum
  refine Finset.measurable_fun_sum _ fun τ _ => ?_
  have h1 : Measurable fun p : Ω × (Fin t → ℝ) => f y (θ τ p.1) :=
    ((hf.measurable y).comp (hθ τ)).comp measurable_fst
  have h2 : Measurable fun p : Ω × (Fin t → ℝ) => p.2 τ :=
    (measurable_pi_apply τ).comp measurable_snd
  exact (((h2.sub_const 1).add_const d).const_mul _).mul (h1.sub_const _)

include hθ hi hlaw

section Joint

variable [∀ t, IsProbabilityMeasure (Q t)] (hQ : IsExchangeableWeights Q c) (hL : 0 < L)
  (hg : ∀ t, IsLipschitzClass μ (g t) L) (hd : ∀ᶠ t in atTop, |d t| ≤ 1)

include hQ hL hg hd

/-- **Uniform convergence over a ball.** For [exchangeable weights](hyp:hQ) and [`L`-Lipschitz
classes](hyp:hL,hg) whose [second moments tend to zero uniformly over the ball of radius
`R`](hyp:hg2), [the supremum of the bootstrap process over the ball tends to zero in
probability](goal). -/
theorem tendsto_prob_shiftedProcess_gt (hR : 0 < R)
    (hg2 : ∀ ρ > 0, ∀ᶠ t in atTop, ∀ y, ‖y‖ ≤ R →
      MemLp (g t y) 2 μ ∧ ∫ ξ, g t y ξ ^ 2 ∂μ ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t => jointLaw P Q {q | ∃ y, ‖y‖ ≤ R ∧
      ε < |shiftedProcess μ (g t) (d t) (q.2 t) (fun τ => θ τ q.1) y|}) atTop (𝓝 0) := by
  have := hi.isProbabilityMeasure
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
  obtain ⟨η', hη', hη1⟩ : ∃ η' : ℝ, 0 < η' ∧ ENNReal.ofReal η' ≤ η / 2 ∧ η' ≤ ε :=
    exists_ofReal_le (ENNReal.half_pos hη.ne') hε
  obtain ⟨ρ, hρ, h⟩ :=
    exists_uniform_small ι (s := √(2 * (c ^ 2 + 1) + 2)) (by positivity) hL hR hη'
  filter_upwards [hg2 ρ hρ, hd, hQ.tendsto_goodWeights.eventually_le_const
    (ENNReal.half_pos hη.ne')] with t h1 h2 h3
  have h4 := jointLaw_exists_lt_le (P := P) (Q := Q) (t := t) (S := Metric.closedBall (0 : ι → ℝ) R)
    (F := fun y p => |shiftedProcess μ (g t) (d t) p.2 (fun τ => θ τ p.1) y|)
    (fun y => continuous_abs.measurable.comp (measurable_shiftedProcess hθ (hg t) _ _))
    (fun p => ((continuous_shiftedProcess (hg t) hL _ _ _).comp continuous_subtypeVal).abs)
    (ε := ε) (η := ENNReal.ofReal η') (goodWeights c t) fun w hw => by
      refine (measure_mono ?_).trans (h μ P (fun τ : Fin t => θ τ) _ (g t) (fun τ => hθ τ)
        (hi.precomp Fin.val_injective) (fun τ => hlaw τ) (hg t) (sum_shifted_sq_le hw h2) h1)
      rintro ω ⟨y, hy⟩
      exact ⟨y, mem_closedBall_zero_iff.mp y.2, hη1.2.trans_lt hy⟩
  refine le_trans (measure_mono ?_) (h4.trans ((add_le_add hη1.1 h3).trans_eq
    (ENNReal.add_halves η)))
  rintro q ⟨y, hy, hy1⟩
  exact ⟨⟨y, mem_closedBall_zero_iff.mpr hy⟩, hy1⟩

/-- **Equicontinuity in probability.** For [exchangeable weights](hyp:hQ) and [`L`-Lipschitz
classes](hyp:hL,hg), and [radii that tend to zero](hyp:hr), [the largest change of the bootstrap
process between two indices in the ball of radius `R` within that radius of each other tends to
zero in probability](goal). -/
theorem tendsto_prob_shiftedProcess_sub_gt (hR : 0 < R) (hr : Tendsto r atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun t => jointLaw P Q {q | ∃ y z, ‖y‖ ≤ R ∧ ‖z - y‖ ≤ r t ∧
      ε < |shiftedProcess μ (g t) (d t) (q.2 t) (fun τ => θ τ q.1) y -
        shiftedProcess μ (g t) (d t) (q.2 t) (fun τ => θ τ q.1) z|}) atTop (𝓝 0) := by
  have := hi.isProbabilityMeasure
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
  obtain ⟨η', hη', hη1⟩ : ∃ η' : ℝ, 0 < η' ∧ ENNReal.ofReal η' ≤ η / 2 ∧ η' ≤ ε :=
    exists_ofReal_le (ENNReal.half_pos hη.ne') hε
  obtain ⟨δ, hδ, h⟩ := exists_modulus ι (s := √(2 * (c ^ 2 + 1) + 2)) (by positivity) hL hR hη'
  filter_upwards [hr.eventually_le_const hδ, hd, hQ.tendsto_goodWeights.eventually_le_const
    (ENNReal.half_pos hη.ne')] with t h1 h2 h3
  have hc := fun p : Ω × (Fin t → ℝ) =>
    continuous_shiftedProcess (hg t) hL (d t) p.2 (fun τ => θ τ p.1)
  have h4 := jointLaw_exists_lt_le (P := P) (Q := Q) (t := t)
    (S := {p : (ι → ℝ) × (ι → ℝ) // ‖p.1‖ ≤ R ∧ ‖p.2 - p.1‖ ≤ r t})
    (F := fun y p => |shiftedProcess μ (g t) (d t) p.2 (fun τ => θ τ p.1) y.1.1 -
      shiftedProcess μ (g t) (d t) p.2 (fun τ => θ τ p.1) y.1.2|)
    (fun y => continuous_abs.measurable.comp ((measurable_shiftedProcess hθ (hg t) _ _).sub
      (measurable_shiftedProcess hθ (hg t) _ _)))
    (fun p => (((hc p).comp (continuous_fst.comp continuous_subtypeVal)).sub
      ((hc p).comp (continuous_snd.comp continuous_subtypeVal))).abs)
    (ε := ε) (η := ENNReal.ofReal η') (goodWeights c t) fun w hw => by
      refine (measure_mono ?_).trans (h μ P (fun τ : Fin t => θ τ) _ (g t) (fun τ => hθ τ)
        (hi.precomp Fin.val_injective) (fun τ => hlaw τ) (hg t) (sum_shifted_sq_le hw h2))
      rintro ω ⟨y, hy⟩
      exact ⟨y.1.1, y.1.2, y.2.1, y.2.2.trans h1, hη1.2.trans_lt hy⟩
  refine le_trans (measure_mono ?_) (h4.trans ((add_le_add hη1.1 h3).trans_eq
    (ENNReal.add_halves η)))
  rintro q ⟨y, z, hy, hz, hyz⟩
  exact ⟨⟨(y, z), hy, hz⟩, hyz⟩

/-- **A bound at every distance from a center.** For [exchangeable weights](hyp:hQ) and
[`L`-Lipschitz classes](hyp:hL,hg), [for every `η` there is a constant `K` such that, with
probability at least `1 - η` for large samples, `|X(y) - X(c)| ≤ K (1 + k) 2^k r_t` whenever `‖y -
c‖ ≤ 2^k r_t`, for every `k`](goal). -/
theorem exists_dyadic_bound (y₀ : ι → ℝ) (hr : ∀ᶠ t in atTop, 0 < r t) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K > 0, ∀ᶠ t in atTop, jointLaw P Q {q | ∃ (k : ℕ) (y : ι → ℝ), ‖y - y₀‖ ≤ 2 ^ k * r t ∧
      K * (1 + k) * (2 ^ k * r t) <
        |shiftedProcess μ (g t) (d t) (q.2 t) (fun τ => θ τ q.1) y -
          shiftedProcess μ (g t) (d t) (q.2 t) (fun τ => θ τ q.1) y₀|} ≤ η := by
  have := hi.isProbabilityMeasure
  obtain ⟨u, hu, hu1⟩ : ∃ u : ℝ, 0 ≤ u ∧ ENNReal.ofReal (12 * Real.exp (-u)) ≤ η / 2 := by
    have h1 : Tendsto (fun u : ℝ => ENNReal.ofReal (12 * Real.exp (-u))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        ((Real.tendsto_exp_neg_atTop_nhds_zero).const_mul 12)
    exact ((eventually_ge_atTop 0).and
      (h1.eventually_le_const (ENNReal.half_pos hη.ne'))).exists
  set s : ℝ := √(2 * (c ^ 2 + 1) + 2) with hs
  have hs0 : 0 < s := by positivity
  have hA := cubeChainConst_pos (ι := ι)
  refine ⟨cubeChainConst ι * (1 + u) * (s * L), by positivity, ?_⟩
  filter_upwards [hr, hd, hQ.tendsto_goodWeights.eventually_le_const
    (ENNReal.half_pos hη.ne')] with t h1 h2 h3
  have hc := fun p : Ω × (Fin t → ℝ) =>
    continuous_shiftedProcess (hg t) hL (d t) p.2 (fun τ => θ τ p.1)
  have h4 := jointLaw_exists_lt_le (P := P) (Q := Q) (t := t)
    (S := Σ k : ℕ, {y : ι → ℝ // ‖y - y₀‖ ≤ 2 ^ k * r t})
    (F := fun y p => |shiftedProcess μ (g t) (d t) p.2 (fun τ => θ τ p.1) y.2.1 -
      shiftedProcess μ (g t) (d t) p.2 (fun τ => θ τ p.1) y₀| -
        cubeChainConst ι * (1 + u) * (s * L) * (1 + y.1) * (2 ^ y.1 * r t))
    (fun y => (continuous_abs.measurable.comp ((measurable_shiftedProcess hθ (hg t) _ _).sub
      (measurable_shiftedProcess hθ (hg t) _ _))).sub_const _)
    (fun p => continuous_sigma fun k => (((hc p).comp continuous_subtypeVal).sub
      (continuous_const (y := shiftedProcess μ (g t) (d t) p.2 (fun τ => θ τ p.1) y₀))).abs.sub
        (continuous_const (y := cubeChainConst ι * (1 + u) * (s * L) * (1 + k) * (2 ^ k * r t))))
    (ε := 0) (η := ENNReal.ofReal (12 * Real.exp (-u))) (goodWeights c t) fun w hw => by
      refine (measure_mono ?_).trans (measure_dyadic_increment_le
        (X := fun y ω => shiftedProcess μ (g t) (d t) w (fun τ => θ τ ω) y) (P := P)
        (measurable_centeredSum (hg t) (fun τ : Fin t => hθ τ) _)
        (fun ω => (hg t).continuous_centeredSum hL _ _) (mul_pos hs0 hL)
        (hasSubgaussianMGF_centeredSum_sub (fun τ : Fin t => hθ τ) (hi.precomp Fin.val_injective)
          (fun τ => hlaw τ) (hg t) (sum_shifted_sq_le hw h2) hs0 hL) y₀ h1 hu)
      rintro ω ⟨⟨k, y⟩, hy⟩
      refine ⟨k, y.1, y.2, lt_of_le_of_lt ?_ (sub_pos.mp hy)⟩
      have h5 : 1 + (u + k) ≤ (1 + u) * (1 + k) := by
        nlinarith [mul_nonneg hu (Nat.cast_nonneg (α := ℝ) k)]
      calc _ = cubeChainConst ι * (s * L) * (2 ^ k * r t) * (1 + (u + k)) := by ring
        _ ≤ cubeChainConst ι * (s * L) * (2 ^ k * r t) * ((1 + u) * (1 + k)) := by gcongr
        _ = _ := by ring
  refine le_trans (measure_mono ?_) (h4.trans ((add_le_add hu1 h3).trans_eq
    (ENNReal.add_halves η)))
  rintro q ⟨k, y, hy, hyz⟩
  exact ⟨⟨k, y, hy⟩, sub_pos.mpr hyz⟩

end Joint

/-! ### The sample -/

section Sample

variable (hL : 0 < L) (hg : ∀ t, IsLipschitzClass μ (g t) L)

include hL hg

/-- **Uniform convergence over a ball, for the sample.** For [`L`-Lipschitz classes](hyp:hL,hg)
whose [second moments tend to zero uniformly over the ball of radius `R`](hyp:hg2), [the supremum
of the empirical process over the ball tends to zero in probability](goal). -/
theorem tendsto_prob_centeredSum_gt (hR : 0 < R)
    (hg2 : ∀ ρ > 0, ∀ᶠ t in atTop, ∀ y, ‖y‖ ≤ R →
      MemLp (g t y) 2 μ ∧ ∫ ξ, g t y ξ ^ 2 ∂μ ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t => P {ω | ∃ y, ‖y‖ ≤ R ∧
      ε < |centeredSum μ (fun _ : Fin t => (√(t : ℝ))⁻¹) (g t) (fun τ => θ τ ω) y|}) atTop
      (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
  obtain ⟨η', hη', hη1⟩ : ∃ η' : ℝ, 0 < η' ∧ ENNReal.ofReal η' ≤ η ∧ η' ≤ ε :=
    exists_ofReal_le hη hε
  obtain ⟨ρ, hρ, h⟩ := exists_uniform_small ι one_pos hL hR hη'
  filter_upwards [hg2 ρ hρ, eventually_gt_atTop 0] with t h1 ht
  refine (measure_mono ?_).trans ((h μ P (fun τ : Fin t => θ τ) _ (g t) (fun τ => hθ τ)
    (hi.precomp Fin.val_injective) (fun τ => hlaw τ) (hg t) (sum_inv_sqrt_sq_le ht) h1).trans
      hη1.1)
  rintro ω ⟨y, hy, hy1⟩
  exact ⟨y, hy, hη1.2.trans_lt hy1⟩

/-- **Equicontinuity in probability, for the sample.** For [`L`-Lipschitz classes](hyp:hL,hg) and
[radii that tend to zero](hyp:hr), [the largest change of the empirical process between two indices
in the ball of radius `R` within that radius of each other tends to zero in probability](goal). -/
theorem tendsto_prob_centeredSum_sub_gt (hR : 0 < R) (hr : Tendsto r atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun t => P {ω | ∃ y z, ‖y‖ ≤ R ∧ ‖z - y‖ ≤ r t ∧
      ε < |centeredSum μ (fun _ : Fin t => (√(t : ℝ))⁻¹) (g t) (fun τ => θ τ ω) y -
        centeredSum μ (fun _ : Fin t => (√(t : ℝ))⁻¹) (g t) (fun τ => θ τ ω) z|}) atTop
      (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
  obtain ⟨η', hη', hη1⟩ : ∃ η' : ℝ, 0 < η' ∧ ENNReal.ofReal η' ≤ η ∧ η' ≤ ε :=
    exists_ofReal_le hη hε
  obtain ⟨δ, hδ, h⟩ := exists_modulus ι one_pos hL hR hη'
  filter_upwards [hr.eventually_le_const hδ, eventually_gt_atTop 0] with t h1 ht
  refine (measure_mono ?_).trans ((h μ P (fun τ : Fin t => θ τ) _ (g t) (fun τ => hθ τ)
    (hi.precomp Fin.val_injective) (fun τ => hlaw τ) (hg t) (sum_inv_sqrt_sq_le ht)).trans hη1.1)
  rintro ω ⟨y, z, hy, hz, hyz⟩
  exact ⟨y, z, hy, hz.trans h1, hη1.2.trans_lt hyz⟩

end Sample

end Process

end ExperimentLib.Statistics.Resampling
