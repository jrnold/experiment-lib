/-
Theorem 4.1 and Lemmas A.2 and A.3 of Lindon & Malek (arXiv:2011.03567v2) for inhomogeneous
Poisson processes.

A Poisson process with intensity function `a λ` is a Poisson random measure on `ℝ`
(`TauCeti.Probability.IsPoissonRandomMeasure`: independent Poisson counts on disjoint sets) whose
mean measure has density `a λ` (`intensity a λ`). `nextTime T M` is the time of the first point of
the configuration `M` after `T`, with value `⊤` if there is none.

* `measureReal_nextTime_le_eq_integral`, `indepFun_history_nextTime`: the background of §4, the
  waiting-time density and the memoryless property.
* `isFirstPoints_nextTime`: for independent Poisson processes with intensities `a_k λ` the times of
  their next points are independent and `P(τ_k > t) = e^{−a_k ∫_T^t λ}`.
* `poisson_nextMark`, `poisson_nextMark_eq`, `poisson_cond_nextMark`,
  `poisson_nextMark_of_tendsto`: **Theorem 4.1**, repaired. The next point exists and has mark `j`
  with probability `σ_ρ(δ)_j · P(there is a next point)`. This is `σ_ρ(δ)_j` if `Λ(T, ∞) = ∞` or
  given that there is a next point, and `σ_ρ(δ)_j (1 − e^{−AL})` if `Λ(T, ∞) = L`.
* `poisson_two_nextMark_eq`: **Lemma A.3**, repaired.
* `poisson_finite_mass_counterexample`, `poisson_thm_4_1_counterexample`: as printed, both fail.
  For two independent Poisson processes with intensity `e^{−t}` the next point after `0` comes from
  process 1 with probability `(1 − e^{−2})/2`, not `1/2`.
* `poisson_cond_nextTime_eq_integral`: **Lemma A.2**.
* `exists_independent_poisson`: independent Poisson processes with given intensities exist.
-/
module

public import ExperimentLib.Papers.LindonMalek.FirstPoints
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Independence
public import TauCeti.Probability.PointProcess.Poisson.Laplace

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real Filter Topology Set
open TauCeti.Probability
open scoped ENNReal

namespace ExperimentLib
namespace LindonMalek

/-! ### Intensities and next points -/

/-- The mean measure `B ↦ ∫_B a λ` of a Poisson process with intensity function `a λ`. -/
noncomputable def intensity (a : ℝ) (lam : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun s => ENNReal.ofReal (a * lam s)

instance (a : ℝ) (lam : ℝ → ℝ) : SigmaFinite (intensity a lam) := by
  unfold intensity; infer_instance

lemma intensity_Ioc {a : ℝ} (ha : 0 ≤ a) {lam : ℝ → ℝ} (hlam : LocallyIntegrable lam)
    (hnn : ∀ s, 0 ≤ lam s) {T t : ℝ} (ht : T ≤ t) :
    intensity a lam (Set.Ioc T t) = ENNReal.ofReal (a * cumInt lam T t) := by
  have hint : IntegrableOn (fun s => a * lam s) (Set.Ioc T t) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1
      (intervalIntegrable_of_locallyIntegrable hlam T t)).const_mul a
  rw [intensity, withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun s => mul_nonneg ha (hnn s)),
    integral_const_mul, cumInt, intervalIntegral.integral_of_le ht]

/-- The time of the first point of the configuration `M` after `T`: the infimum of the `r` for
which `(T, r]` holds a point, and `⊤` if there is none. -/
noncomputable def nextTime (T : ℝ) (M : Measure ℝ) : EReal :=
  sInf ((fun r : ℝ => (r : EReal)) '' {r | M (Set.Ioc T r) ≠ 0})

lemma measure_Ioc_eq_zero_of_lt_nextTime {T t : ℝ} {M : Measure ℝ}
    (h : (t : EReal) < nextTime T M) : M (Set.Ioc T t) = 0 := by
  by_contra hne
  exact absurd (sInf_le (Set.mem_image_of_mem _ hne)) (not_le.2 h)

lemma le_nextTime {T t : ℝ} {M : Measure ℝ} (h : M (Set.Ioc T t) = 0) :
    (t : EReal) ≤ nextTime T M := by
  refine le_sInf ?_
  rintro _ ⟨r, hr, rfl⟩
  refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun hlt => hr ?_)
  exact measure_mono_null (Set.Ioc_subset_Ioc_right hlt.le) h

lemma measurable_nextTime (T : ℝ) : Measurable (nextTime T) := by
  refine measurable_of_Iio fun x => ?_
  have hset : nextTime T ⁻¹' Set.Iio x =
      ⋃ q ∈ {q : ℚ | ((q : ℝ) : EReal) < x}, {M | M (Set.Ioc T (q : ℝ)) ≠ 0} := by
    ext M
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, nextTime, sInf_lt_iff,
      Set.exists_mem_image]
    constructor
    · rintro ⟨r, hr, hrx⟩
      obtain ⟨q, hrq, hqx⟩ := EReal.lt_iff_exists_rat_btwn.1 hrx
      refine ⟨q, hqx, fun h0 => hr ?_⟩
      exact measure_mono_null (Set.Ioc_subset_Ioc_right (EReal.coe_lt_coe_iff.1 hrq).le) h0
    · rintro ⟨q, hqx, hq⟩
      exact ⟨q, hq, hqx⟩
  rw [hset]
  refine MeasurableSet.biUnion (Set.to_countable _) fun q _ => ?_
  exact (Measure.measurable_coe measurableSet_Ioc (measurableSet_singleton 0)).compl

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- The next point after `T` of a Poisson process with intensity `a λ` comes after `t` with
probability `e^{−a ∫_T^t λ}`. -/
theorem measureReal_lt_nextTime [IsProbabilityMeasure μ] {N : Ω → Measure ℝ} {a : ℝ}
    {lam : ℝ → ℝ} (hN : IsPoissonRandomMeasure μ N (intensity a lam)) (ha : 0 ≤ a)
    (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s) {T t : ℝ} (ht : T ≤ t) :
    μ.real {ω | (t : EReal) < nextTime T (N ω)} = exp (-(a * cumInt lam T t)) := by
  have hvoid : ∀ r, T ≤ r → μ.real {ω | N ω (Set.Ioc T r) = 0} =
      exp (-(a * cumInt lam T r)) := fun r hr => by
    have hL := intensity_Ioc ha hlam hnn hr
    rw [hN.measureReal_apply_eq_zero_eq_exp measurableSet_Ioc
      (by rw [hL]; exact ENNReal.ofReal_ne_top),
      hL, ENNReal.toReal_ofReal (mul_nonneg ha (cumInt_nonneg hnn hr))]
  refine le_antisymm ?_ ?_
  · rw [← hvoid t ht]
    exact measureReal_mono fun ω hω => measure_Ioc_eq_zero_of_lt_nextTime hω
  · have hc : Tendsto (fun r => exp (-(a * cumInt lam T r))) (𝓝[>] t)
        (𝓝 (exp (-(a * cumInt lam T t)))) := by
      have hc' : Continuous fun r => exp (-(a * cumInt lam T r)) :=
        Real.continuous_exp.comp
          ((continuous_cumInt_of_locallyIntegrable hlam T).const_mul a).neg
      exact (hc'.tendsto t).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← hvoid r (ht.trans (le_of_lt hr))]
    exact measureReal_mono fun ω hω =>
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hr) (le_nextTime hω)

/-- **The waiting time to the next point (§4).** The next point after `T` of a Poisson process with
intensity `λ` has density `λ(s) e^{−∫_T^s λ}` on `(T, ∞)`:
`P(T < τ ≤ t) = ∫_T^t λ(s) e^{−∫_T^s λ} ds` for every `t ≥ T`. -/
theorem measureReal_nextTime_le_eq_integral [IsProbabilityMeasure μ] {N : Ω → Measure ℝ}
    {lam : ℝ → ℝ} (hN : IsPoissonRandomMeasure μ N (intensity 1 lam))
    (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s) {T t : ℝ} (ht : T ≤ t) :
    μ.real {ω | (T : EReal) < nextTime T (N ω) ∧ nextTime T (N ω) ≤ t} =
      ∫ s in T..t, lam s * exp (-cumInt lam T s) := by
  have hset : {ω | (T : EReal) < nextTime T (N ω) ∧ nextTime T (N ω) ≤ t} =
      {ω | (T : EReal) < nextTime T (N ω)} \ {ω | (t : EReal) < nextTime T (N ω)} := by
    ext ω; simp
  have hm : MeasurableSet {ω | (t : EReal) < nextTime T (N ω)} :=
    measurableSet_lt measurable_const ((measurable_nextTime T).comp hN.measurable)
  rw [integral_firstPoint_density hlam hnn ht, hset,
    measureReal_sdiff (setOf_coe_lt_anti (fun ω => nextTime T (N ω)) ht) hm,
    measureReal_lt_nextTime hN zero_le_one hlam hnn le_rfl,
    measureReal_lt_nextTime hN zero_le_one hlam hnn ht, cumInt_self]
  simp

lemma nextTime_restrict_Ioi (T : ℝ) (M : Measure ℝ) :
    nextTime T (M.restrict (Set.Ioi T)) = nextTime T M := by
  unfold nextTime
  simp only [Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.2 (Set.Ioc_subset_Ioi_self)]

/-- **The memoryless property (§4).** For a Poisson process, the waiting time to the next point
after `T` and the count in `(T, t]` are independent of the history up to `T`. -/
theorem indepFun_history_nextTime {N : Ω → Measure ℝ} {Λ : Measure ℝ}
    (hN : IsPoissonRandomMeasure μ N Λ) (T t : ℝ) :
    IndepFun (fun ω => (N ω).restrict (Set.Iic T))
      (fun ω => (nextTime T (N ω), N ω (Set.Ioc T t))) μ := by
  have h := hN.indepFun_restrict (s := Set.Iic T) (t := Set.Ioi T) measurableSet_Iic
    measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl)
  have hg : Measurable fun M : Measure ℝ => (nextTime T M, M (Set.Ioc T t)) :=
    (measurable_nextTime T).prodMk (Measure.measurable_coe measurableSet_Ioc)
  have h2 := h.comp measurable_id hg
  have e : ((fun M : Measure ℝ => (nextTime T M, M (Set.Ioc T t))) ∘
      fun ω => (N ω).restrict (Set.Ioi T)) = fun ω => (nextTime T (N ω), N ω (Set.Ioc T t)) := by
    funext ω
    simp only [Function.comp_apply, nextTime_restrict_Ioi,
      Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.2 (Set.Ioc_subset_Ioi_self)]
  rw [e] at h2
  exact h2

/-! ### Independent processes -/

section Race

variable {ι : Type*} {N : ι → Ω → Measure ℝ} {a : ι → ℝ} {lam : ℝ → ℝ} {T : ℝ}

/-- For independent Poisson processes with intensities `a_k λ`, the times of their next points
after `T` are independent with survival functions `e^{−a_k ∫_T^t λ}`. -/
theorem isFirstPoints_nextTime [IsProbabilityMeasure μ]
    (hN : ∀ k, IsPoissonRandomMeasure μ (N k) (intensity (a k) lam)) (hind : iIndepFun N μ)
    (ha : ∀ k, 0 ≤ a k) (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s) (T : ℝ) :
    IsFirstPoints μ (fun k ω => nextTime T (N k ω)) a lam T where
  meas k := (measurable_nextTime T).comp (hN k).measurable
  indep := hind.comp (fun _ => nextTime T) fun _ => measurable_nextTime T
  surv k _ ht := measureReal_lt_nextTime (hN k) (ha k) hlam hnn ht

variable [Fintype ι] [DecidableEq ι] {ρ δ : ι → ℝ}

/-- **Theorem 4.1, general form.** For independent Poisson processes with intensities
`ρ_k e^{δ_k} λ`, the next point after `T` exists and comes from process `j` with probability
`σ_ρ(δ)_j` times the probability that there is a next point. -/
theorem poisson_nextMark [IsProbabilityMeasure μ]
    (hN : ∀ k, IsPoissonRandomMeasure μ (N k) (intensity (ρ k * exp (δ k)) lam))
    (hind : iIndepFun N μ) (hρ : ∀ k, 0 ≤ ρ k) (hρ1 : ∑ k, ρ k = 1)
    (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s) (T : ℝ) (j : ι) :
    μ.real (nextMark (fun k ω => nextTime T (N k ω)) j) =
      softmaxρ ρ δ j * μ.real (somePoint fun k ω => nextTime T (N k ω)) :=
  have ha : ∀ k, 0 ≤ ρ k * exp (δ k) := fun k => mul_nonneg (hρ k) (exp_pos _).le
  (isFirstPoints_nextTime hN hind ha hlam hnn T).measureReal_nextMark hlam hnn ha
    (sum_rho_exp_pos_of_sum_eq_one hρ hρ1 δ) j

/-- **Theorem 4.1, repaired.** If `Λ(T, ∞) = ∞`, the next point after `T` of independent Poisson
processes with intensities `ρ_k e^{δ_k} λ` comes from process `j` with probability `σ_ρ(δ)_j`. -/
theorem poisson_nextMark_eq [IsProbabilityMeasure μ]
    (hN : ∀ k, IsPoissonRandomMeasure μ (N k) (intensity (ρ k * exp (δ k)) lam))
    (hind : iIndepFun N μ) (hρ : ∀ k, 0 ≤ ρ k) (hρ1 : ∑ k, ρ k = 1)
    (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s) {T : ℝ}
    (hΛ : Tendsto (cumInt lam T) atTop atTop) (j : ι) :
    μ.real (nextMark (fun k ω => nextTime T (N k ω)) j) = softmaxρ ρ δ j := by
  have ha : ∀ k, 0 ≤ ρ k * exp (δ k) := fun k => mul_nonneg (hρ k) (exp_pos _).le
  rw [poisson_nextMark hN hind hρ hρ1 hlam hnn T j,
    (isFirstPoints_nextTime hN hind ha hlam hnn T).measureReal_somePoint_of_tendsto_atTop
      (sum_rho_exp_pos_of_sum_eq_one hρ hρ1 δ) hΛ, mul_one]

/-- **Theorem 4.1, conditional form.** Given that there is a next point after `T`, it comes from
process `j` with probability `σ_ρ(δ)_j`, whenever `Λ(T, t] > 0` for some `t`. -/
theorem poisson_cond_nextMark [IsProbabilityMeasure μ]
    (hN : ∀ k, IsPoissonRandomMeasure μ (N k) (intensity (ρ k * exp (δ k)) lam))
    (hind : iIndepFun N μ) (hρ : ∀ k, 0 ≤ ρ k) (hρ1 : ∑ k, ρ k = 1)
    (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s) {T : ℝ}
    (hne : ∃ t, 0 < cumInt lam T t) (j : ι) :
    (μ[|somePoint fun k ω => nextTime T (N k ω)]).real
      (nextMark (fun k ω => nextTime T (N k ω)) j) = softmaxρ ρ δ j :=
  have ha : ∀ k, 0 ≤ ρ k * exp (δ k) := fun k => mul_nonneg (hρ k) (exp_pos _).le
  (isFirstPoints_nextTime hN hind ha hlam hnn T).cond_nextMark hlam hnn ha
    (sum_rho_exp_pos_of_sum_eq_one hρ hρ1 δ) hne j

/-- **Theorem 4.1 with finite cumulative intensity.** If `Λ(T, t] → L < ∞`, the next point comes
from process `j` with probability `σ_ρ(δ)_j (1 − e^{−AL})`, `A = ∑ ρ_k e^{δ_k}`. -/
theorem poisson_nextMark_of_tendsto [IsProbabilityMeasure μ]
    (hN : ∀ k, IsPoissonRandomMeasure μ (N k) (intensity (ρ k * exp (δ k)) lam))
    (hind : iIndepFun N μ) (hρ : ∀ k, 0 ≤ ρ k) (hρ1 : ∑ k, ρ k = 1)
    (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s) {T L : ℝ}
    (hL : Tendsto (cumInt lam T) atTop (𝓝 L)) (j : ι) :
    μ.real (nextMark (fun k ω => nextTime T (N k ω)) j) =
      softmaxρ ρ δ j * (1 - exp (-((∑ k, ρ k * exp (δ k)) * L))) := by
  have ha : ∀ k, 0 ≤ ρ k * exp (δ k) := fun k => mul_nonneg (hρ k) (exp_pos _).le
  rw [poisson_nextMark hN hind hρ hρ1 hlam hnn T j,
    (isFirstPoints_nextTime hN hind ha hlam hnn T).measureReal_somePoint_of_tendsto hL]

end Race

/-- **Lemma A.3, repaired.** For two independent Poisson processes with intensities `e^{δ₀} λ` and
`e^{δ₁} λ` and `Λ(T, ∞) = ∞`, the next point after `T` comes from process 1 with probability
`e^{δ₁}/(e^{δ₀} + e^{δ₁})`. -/
theorem poisson_two_nextMark_eq [IsProbabilityMeasure μ] {N : Fin 2 → Ω → Measure ℝ}
    {δ : Fin 2 → ℝ} {lam : ℝ → ℝ}
    (hN : ∀ k, IsPoissonRandomMeasure μ (N k) (intensity (exp (δ k)) lam))
    (hind : iIndepFun N μ) (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s) {T : ℝ}
    (hΛ : Tendsto (cumInt lam T) atTop atTop) :
    μ.real {ω | nextTime T (N 1 ω) < nextTime T (N 0 ω)} =
      exp (δ 1) / (exp (δ 0) + exp (δ 1)) := by
  have ha : ∀ k, 0 ≤ exp (δ k) := fun k => (exp_pos _).le
  have hA : 0 < ∑ k, exp (δ k) := by rw [Fin.sum_univ_two]; positivity
  have h := isFirstPoints_nextTime hN hind ha hlam hnn T
  have hset : nextMark (fun k ω => nextTime T (N k ω)) 1 =
      {ω | nextTime T (N 1 ω) < nextTime T (N 0 ω)} := by
    ext ω
    simp only [nextMark, Fin.forall_fin_two, Set.mem_ofPred_eq]
    exact ⟨fun hω => hω.2.1 (by simp), fun hω =>
      ⟨lt_of_lt_of_le hω le_top, fun _ => hω, fun hne => absurd rfl hne⟩⟩
  rw [← hset, h.measureReal_nextMark hlam hnn ha hA 1,
    h.measureReal_somePoint_of_tendsto_atTop hA hΛ, mul_one, Fin.sum_univ_two]

/-! ### Lemma A.2 -/

/-- **Lemma A.2 for a Poisson process.** Given no point in `(t₀, T]`, the next point after `t₀` of
a Poisson process with intensity `λ` has density `λ(s) e^{−∫_T^s λ}` on `(T, ∞)`. -/
theorem poisson_cond_nextTime_eq_integral [IsProbabilityMeasure μ] {N : Ω → Measure ℝ}
    {lam : ℝ → ℝ} (hN : IsPoissonRandomMeasure μ N (intensity 1 lam))
    (hlam : LocallyIntegrable lam) (hnn : ∀ s, 0 ≤ lam s) {t₀ T t : ℝ} (hT : t₀ ≤ T)
    (ht : T ≤ t) :
    (μ[|{ω | (T : EReal) < nextTime t₀ (N ω)}]).real
        {ω | (T : EReal) < nextTime t₀ (N ω) ∧ nextTime t₀ (N ω) ≤ t} =
      ∫ s in T..t, lam s * exp (-cumInt lam T s) :=
  cond_firstPoint_eq_integral ((measurable_nextTime t₀).comp hN.measurable)
    (fun t ht => (measureReal_lt_nextTime hN zero_le_one hlam hnn ht).trans (by
      rw [one_mul])) hlam hnn hT ht

/-! ### Existence and the counterexample -/

/-- Independent Poisson processes with intensities `a_k λ` exist. -/
theorem exists_independent_poisson {ι : Type*} [Fintype ι] (a : ι → ℝ) (lam : ℝ → ℝ) :
    ∃ P : Measure (ι → Measure ℝ), IsProbabilityMeasure P ∧
      (∀ k, IsPoissonRandomMeasure P (fun ω => ω k) (intensity (a k) lam)) ∧
      iIndepFun (fun k (ω : ι → Measure ℝ) => ω k) P := by
  refine ⟨Measure.pi fun k => (intensity (a k) lam).poissonLaw, inferInstance, fun k => ?_,
    iIndepFun_pi (μ := fun k => (intensity (a k) lam).poissonLaw)
      (X := fun _ => (id : Measure ℝ → Measure ℝ)) fun _ => aemeasurable_id⟩
  refine (Measure.isPoissonRandomMeasure_poissonLaw (intensity (a k) lam)).of_identDistrib
    (measurable_pi_apply k) ⟨aemeasurable_id, (measurable_pi_apply k).aemeasurable, ?_⟩
  rw [Measure.map_id]
  exact (measurePreserving_eval (fun k => (intensity (a k) lam).poissonLaw) k).map_eq.symm

/-- **Theorem 4.1 and Lemma A.3 are false as printed.** There are two independent Poisson
processes with the same intensity `λ(t) = e^{−t}` for which the next point after `0` comes from
process 1 with probability `(1 − e^{−2})/2 ≈ 0.432`, not `e^{δ₁}/(e^{δ₀} + e^{δ₁}) = 1/2`: with
probability `e^{−2}` there is no next point. -/
theorem poisson_finite_mass_counterexample :
    ∃ P : Measure (Fin 2 → Measure ℝ), IsProbabilityMeasure P ∧
      (∀ k, IsPoissonRandomMeasure P (fun ω => ω k)
        (intensity (exp ((0 : Fin 2 → ℝ) k)) fun t => exp (-t))) ∧
      iIndepFun (fun k (ω : Fin 2 → Measure ℝ) => ω k) P ∧
      P.real {ω | nextTime 0 (ω 1) < nextTime 0 (ω 0)} = (1 - exp (-2)) / 2 ∧
      P.real {ω | nextTime 0 (ω 1) < nextTime 0 (ω 0)} <
        exp ((0 : Fin 2 → ℝ) 1) / (exp ((0 : Fin 2 → ℝ) 0) + exp ((0 : Fin 2 → ℝ) 1)) := by
  obtain ⟨P, hP, hN, hind⟩ := exists_independent_poisson
    (fun k => exp ((0 : Fin 2 → ℝ) k)) fun t => exp (-t)
  have hlc : Continuous fun t : ℝ => exp (-t) := Real.continuous_exp.comp continuous_neg
  have ha : ∀ k, 0 ≤ exp ((0 : Fin 2 → ℝ) k) := fun k => (exp_pos _).le
  have hA : 0 < ∑ k, exp ((0 : Fin 2 → ℝ) k) := by rw [Fin.sum_univ_two]; positivity
  have h := isFirstPoints_nextTime hN hind ha hlc.locallyIntegrable (fun s => (exp_pos _).le) 0
  have hL : Tendsto (cumInt (fun s => exp (-s)) 0) atTop (𝓝 1) := by
    have h : cumInt (fun s => exp (-s)) 0 = fun t => 1 - exp (-t) := funext cumInt_exp_neg
    rw [h]
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_sub 1
  have hset : nextMark (fun k (ω : Fin 2 → Measure ℝ) => nextTime 0 (ω k)) 1 =
      {ω | nextTime 0 (ω 1) < nextTime 0 (ω 0)} := by
    ext ω
    simp only [nextMark, Fin.forall_fin_two, Set.mem_ofPred_eq]
    exact ⟨fun hω => hω.2.1 (by simp), fun hω =>
      ⟨lt_of_lt_of_le hω le_top, fun _ => hω, fun hne => absurd rfl hne⟩⟩
  have hval : P.real {ω | nextTime 0 (ω 1) < nextTime 0 (ω 0)} = (1 - exp (-2)) / 2 := by
    rw [← hset, h.measureReal_nextMark hlc.locallyIntegrable (fun s => (exp_pos _).le) ha hA 1,
      h.measureReal_somePoint_of_tendsto hL]
    simp only [Fin.sum_univ_two, Pi.zero_apply, Real.exp_zero]
    norm_num
    ring
  refine ⟨P, hP, hN, hind, hval, ?_⟩
  rw [hval]
  have : 0 < exp (-2 : ℝ) := exp_pos _
  simp only [Pi.zero_apply, Real.exp_zero]
  linarith

/-- **Theorem 4.1 is false as printed**, in its own notation: `ρ = (1/2, 1/2)`, `δ₀ = δ₁ = log 2`,
and `λ(t) = e^{−t}`. The next point after `0` exists and has mark 1 with probability
`(1 − e^{−2})/2 ≈ 0.432`, while `σ_ρ(δ)₁ = 1/2`. -/
theorem poisson_thm_4_1_counterexample :
    ∃ P : Measure (Fin 2 → Measure ℝ), IsProbabilityMeasure P ∧
      (∀ k, IsPoissonRandomMeasure P (fun ω => ω k)
        (intensity ((1 / 2) * exp (log 2)) fun t => exp (-t))) ∧
      iIndepFun (fun k (ω : Fin 2 → Measure ℝ) => ω k) P ∧
      P.real (nextMark (fun k (ω : Fin 2 → Measure ℝ) => nextTime 0 (ω k)) 1) =
        (1 - exp (-2)) / 2 ∧
      softmaxρ (fun _ : Fin 2 => 1 / 2) (fun _ => log 2) 1 = 1 / 2 ∧
      (1 - exp (-2)) / 2 < (1 / 2 : ℝ) := by
  obtain ⟨P, hP, hN, hind⟩ := exists_independent_poisson
    (fun _ : Fin 2 => (1 / 2) * exp (log 2)) fun t => exp (-t)
  have hlc : Continuous fun t : ℝ => exp (-t) := Real.continuous_exp.comp continuous_neg
  have hL : Tendsto (cumInt (fun s => exp (-s)) 0) atTop (𝓝 1) := by
    have h : cumInt (fun s => exp (-s)) 0 = fun t => 1 - exp (-t) := funext cumInt_exp_neg
    rw [h]
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_sub 1
  have hsm : softmaxρ (fun _ : Fin 2 => 1 / 2) (fun _ => log 2) 1 = 1 / 2 := by
    simp only [softmaxρ, Fin.sum_univ_two, exp_log two_pos]
    norm_num
  refine ⟨P, hP, hN, hind, ?_, hsm, by linarith [exp_pos (-2 : ℝ)]⟩
  rw [poisson_nextMark_of_tendsto (ρ := fun _ : Fin 2 => 1 / 2) (δ := fun _ => log 2) hN hind
    (fun _ => by norm_num) (by norm_num) hlc.locallyIntegrable (fun s => (exp_pos _).le) hL 1, hsm]
  simp only [Fin.sum_univ_two, exp_log two_pos]
  norm_num
  ring

end LindonMalek
end ExperimentLib
