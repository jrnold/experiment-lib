module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.MeasureTheory.Measure.BoundedLipschitzDist
public import TauCeti.Probability.RandomLaw.TendstoInLaw

/-!
# Convergence of conditional laws in probability

A bootstrap statistic `T t ω w` depends on the data `ω`, with law `P`, and on independent weights
`w`, with law `Q t`. Its conditional law given the data is the image of `Q t` under `T t ω`. The
bootstrap is consistent for a law `ν` when the bounded Lipschitz distance between the conditional
law and `ν` tends to zero in probability.

## Main definitions

* `CondLawTendsto P Q T ν`: the conditional laws of `T` converge to `ν` in probability. It is
  TauCeti's `TendstoInLawInProbability` for the image laws
  (`condLawTendsto_iff_tendstoInLawInProbability`).

## Main results

* `condLawTendsto_of_integral`: it is enough that conditional means of bounded continuous functions
  converge in probability.
* `condLawTendsto_of_ae`: convergence in distribution for almost every data sequence suffices.
* `CondLawTendsto.tendstoInDistribution_prodMk`: with a limit law for a function of the data, the
  pair converges to the product of the limits, so the statistic is asymptotically independent of the
  data.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

namespace ExperimentLib.Statistics.Resampling

variable {Ω E : Type*} {S : ℕ → Type*} [MeasurableSpace Ω] [∀ t, MeasurableSpace (S t)]
  [PseudoMetricSpace E] [MeasurableSpace E] {P : Measure Ω} {Q : ∀ t, Measure (S t)}
  {T : ∀ t, Ω → S t → E} {ν : Measure E}

/-- [The conditional laws of `T t` given the data converge to `ν` in probability](goal): for every
`ε > 0`, the probability that the bounded Lipschitz distance between the law of `T t ω` under `Q t`
and `ν` is at least `ε` tends to zero. This is bootstrap consistency for the limit law `ν`. The
probability is an outer probability when the distance is not measurable in the data. -/
def CondLawTendsto (P : Measure Ω) (Q : ∀ t, Measure (S t)) (T : ∀ t, Ω → S t → E)
    (ν : Measure E) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε →
    Tendsto (fun t => P {ω | ε ≤ boundedLipschitzDist ((Q t).map (T t ω)) ν}) atTop (𝓝 0)

/-- [Conditional convergence](hyp:h) [depends only on the statistics for large `t`](goal). -/
theorem CondLawTendsto.congr {T' : ∀ t, Ω → S t → E} (hT : ∀ᶠ t in atTop, T t = T' t)
    (h : CondLawTendsto P Q T ν) : CondLawTendsto P Q T' ν := fun ε hε =>
  (h ε hε).congr' (hT.mono fun t ht => by rw [ht])

/-- [Conditional convergence is TauCeti's conditional convergence in law](goal) for the random laws
`(Q t).map (T t ω)`. The definitions differ only in `ε ≤` against `ε <`. -/
theorem condLawTendsto_iff_tendstoInLawInProbability :
    CondLawTendsto P Q T ν ↔
      TauCeti.TendstoInLawInProbability P (fun t ω => (Q t).map (T t ω)) ν := by
  rw [TauCeti.tendstoInLawInProbability_def]
  constructor
  · intro h ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ => zero_le) fun t => measure_mono fun ω (hω : ε < _) => show ε ≤ _ from hω.le
  · intro h ε hε
    obtain ⟨δ, hδ0, hδ⟩ := exists_between hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ0)
      (fun _ => zero_le) fun t => measure_mono fun ω (hω : ε ≤ _) =>
        show δ < _ from hδ.trans_le hω

variable [PolishSpace E] [BorelSpace E]

/-- [A bounded Lipschitz ball contains a finite intersection of conditions on means of bounded
continuous functions](goal). -/
theorem exists_finset_boundedLipschitzDist_lt (ν : Measure E) [IsProbabilityMeasure ν] {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ (F : Finset (E →ᵇ ℝ)) (δ : ℝ), 0 < δ ∧ ∀ (K : Measure E)
      [IsProbabilityMeasure K], (∀ f ∈ F, |∫ x, f x ∂K - ∫ x, f x ∂ν| < δ) →
        boundedLipschitzDist K ν < ε := by
  classical
  let l : Filter (ProbabilityMeasure E) :=
    ⨅ f : E →ᵇ ℝ, comap (fun K : ProbabilityMeasure E => ∫ x, f x ∂(K : Measure E))
      (𝓝 (∫ x, f x ∂ν))
  have h1 : Tendsto (fun K : ProbabilityMeasure E => K) l (𝓝 ⟨ν, inferInstance⟩) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f =>
      tendsto_iff_comap.mpr (iInf_le _ f)
  have h2 : {K : ProbabilityMeasure E | boundedLipschitzDist (K : Measure E) ν < ε} ∈ l :=
    (ProbabilityMeasure.tendsto_boundedLipschitzDist_iff_tendsto.mpr h1).eventually_lt_const hε
  have h3 : ∃ (F : Finset (E →ᵇ ℝ)) (δ : ℝ), 0 < δ ∧ ∀ K : ProbabilityMeasure E,
      (∀ f ∈ F, |∫ x, f x ∂(K : Measure E) - ∫ x, f x ∂ν| < δ) →
        K ∈ {K : ProbabilityMeasure E | boundedLipschitzDist (K : Measure E) ν < ε} := by
    refine iInf_sets_induct (p := fun s : Set (ProbabilityMeasure E) =>
      ∃ (F : Finset (E →ᵇ ℝ)) (δ : ℝ), 0 < δ ∧ ∀ K : ProbabilityMeasure E,
        (∀ f ∈ F, |∫ x, f x ∂(K : Measure E) - ∫ x, f x ∂ν| < δ) → K ∈ s) h2
      ⟨∅, 1, one_pos, fun _ _ => Set.mem_univ _⟩ ?_
    rintro f s t hs ⟨F, δ, hδ, hF⟩
    obtain ⟨u, hu, hus⟩ := hs
    obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp hu
    refine ⟨insert f F, min r δ, lt_min hr hδ, fun K hK => ⟨hus (hru ?_), hF K fun g hg => ?_⟩⟩
    · exact (hK f (Finset.mem_insert_self _ _)).trans_le (min_le_left _ _)
    · exact (hK g (Finset.mem_insert_of_mem hg)).trans_le (min_le_right _ _)
  obtain ⟨F, δ, hδ, h4⟩ := h3
  exact ⟨F, δ, hδ, fun K hK h => h4 ⟨K, hK⟩ h⟩

/-- **Conditional means suffice.** Let [the statistic be measurable in the weights](hyp:hT). If [the
conditional mean of every bounded continuous function of the statistic converges in probability to
its mean under `ν`](hyp:h), then [the conditional laws converge to `ν` in probability](goal). -/
theorem condLawTendsto_of_integral [∀ t, IsProbabilityMeasure (Q t)] [IsProbabilityMeasure ν]
    (hT : ∀ t ω, AEMeasurable (T t ω) (Q t))
    (h : ∀ f : E →ᵇ ℝ, TendstoInMeasure P (fun t ω => ∫ s, f (T t ω s) ∂Q t) atTop
      fun _ => ∫ x, f x ∂ν) : CondLawTendsto P Q T ν := by
  intro ε hε
  obtain ⟨F, δ, hδ, hF⟩ := exists_finset_boundedLipschitzDist_lt ν hε
  have h1 : ∀ f ∈ F, Tendsto (fun t => P {ω | δ ≤ |∫ s, f (T t ω s) ∂Q t - ∫ x, f x ∂ν|}) atTop
      (𝓝 0) := fun f _ => by simpa [Real.dist_eq] using tendstoInMeasure_iff_dist.mp (h f) δ hδ
  have h2 := tendsto_finsetSum F h1
  rw [Finset.sum_const_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun t => (measure_mono fun ω hω => ?_).trans (measure_biUnion_finset_le F _)
  by_contra hne
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hne
  have : IsProbabilityMeasure ((Q t).map (T t ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hT t ω)).mpr inferInstance
  refine absurd (hF ((Q t).map (T t ω)) fun f hf => ?_) (not_lt.mpr hω)
  rw [integral_map (hT t ω) f.continuous.aestronglyMeasurable]
  exact hne f hf

/-- **Almost sure convergence suffices.** Let [the statistic be measurable](hyp:hT). If [for almost
every data sequence the statistic converges in distribution to `ν`](hyp:h), then [the conditional
laws converge to `ν` in probability](goal). -/
theorem condLawTendsto_of_ae [IsFiniteMeasure P] [∀ t, IsProbabilityMeasure (Q t)]
    [IsProbabilityMeasure ν] (hT : ∀ t, Measurable (Function.uncurry (T t)))
    (h : ∀ᵐ ω ∂P, ∀ f : E →ᵇ ℝ,
      Tendsto (fun t => ∫ s, f (T t ω s) ∂Q t) atTop (𝓝 (∫ x, f x ∂ν))) :
    CondLawTendsto P Q T ν := by
  refine condLawTendsto_of_integral (fun t ω => ((hT t).comp measurable_prodMk_left).aemeasurable)
    fun f => tendstoInMeasure_of_tendsto_ae (fun t => ?_) (h.mono fun ω hω => hω f)
  exact (StronglyMeasurable.integral_prod_right (f := fun ω s => f (T t ω s))
    (f.continuous.measurable.comp (hT t)).stronglyMeasurable).aestronglyMeasurable

theorem norm_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] {K : Measure α}
    [IsProbabilityMeasure K] {g : α → ℝ} {c : ℝ} (hg : ∀ x, |g x| ≤ c) : ‖∫ x, g x ∂K‖ ≤ c := by
  have := norm_integral_le_of_norm_le_const (μ := K) (f := g) (C := c)
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hg x))
  rwa [probReal_univ, mul_one] at this

/-- [Bounded functions that converge to zero in probability have means that converge to
zero](goal). -/
theorem tendsto_integral_of_tendstoInMeasure_of_bound [IsProbabilityMeasure P] {A : ℕ → Ω → ℝ}
    {C : ℝ} (hm : ∀ t, AEStronglyMeasurable (A t) P) (hb : ∀ t, ∀ᵐ ω ∂P, ‖A t ω‖ ≤ C)
    (h : TendstoInMeasure P A atTop fun _ => 0) : Tendsto (fun t => ∫ ω, A t ω ∂P) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, -, h1⟩ := (h.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have := tendsto_integral_of_dominated_convergence (fun _ => C) (fun k => hm (ns (ms k)))
    (integrable_const C) (fun k => hb (ns (ms k))) h1
  simpa using this

omit [PolishSpace E] in
/-- [Convergence of conditional laws gives convergence of the conditional means of Lipschitz
functions, uniformly over a parameter chosen by the data](goal). -/
theorem CondLawTendsto.tendstoInMeasure_integral [∀ t, IsProbabilityMeasure (Q t)]
    (hT : ∀ t ω, AEMeasurable (T t ω) (Q t)) (h : CondLawTendsto P Q T ν) {g : ℕ → Ω → E → ℝ}
    {c : ℝ} (hc : 0 < c) (hg : ∀ t ω, LipschitzWith (Real.toNNReal c) (g t ω))
    (hb : ∀ t ω x, |g t ω x| ≤ c) :
    TendstoInMeasure P (fun t ω => ∫ s, g t ω (T t ω s) ∂Q t - ∫ x, g t ω x ∂ν) atTop
      fun _ => 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (ENNReal.ofReal (ε / c)) (ENNReal.ofReal_pos.mpr (by positivity))) (fun _ => zero_le)
    fun t => measure_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs] at hω
  have h1 : LipschitzWith 1 fun x => c⁻¹ * g t ω x := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have := (hg t ω).dist_le_mul x y
    rw [Real.coe_toNNReal _ hc.le] at this
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc), NNReal.coe_one, one_mul,
      inv_mul_le_iff₀ hc]
    exact this
  have h2 : ∀ x, ‖c⁻¹ * g t ω x‖ ≤ 1 := fun x => by
    rw [norm_mul, Real.norm_of_nonneg (inv_pos.mpr hc).le, inv_mul_le_iff₀ hc, mul_one]
    exact hb t ω x
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (ofReal_abs_integral_sub_integral_le_boundedLipschitzDist h1 h2)
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc),
    integral_map (hT t ω) (hg t ω).continuous.aestronglyMeasurable, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hω (inv_pos.mpr hc).le

/-- **Asymptotic independence.** Let [the statistic be measurable](hyp:hT) with [conditional laws
that converge to `ν` in probability](hyp:h), and let [`X t` be functions of the data that converge
in distribution to `Z`](hyp:hX). Then [the pair `(X t, T t)` converges in distribution, under the
joint law of data and weights, to the product of the law of `Z` and `ν`](goal). -/
theorem CondLawTendsto.tendstoInDistribution_prodMk {F Ω' : Type*} [PseudoMetricSpace F]
    [MeasurableSpace F] [SecondCountableTopology F] [BorelSpace F] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [IsProbabilityMeasure P]
    [∀ t, IsProbabilityMeasure (Q t)] [IsProbabilityMeasure ν]
    (hT : ∀ t, Measurable (Function.uncurry (T t))) (h : CondLawTendsto P Q T ν)
    {X : ℕ → Ω → F} {Z : Ω' → F} (hX : TendstoInDistribution X atTop Z (fun _ => P) P') :
    TendstoInDistribution (fun t (p : Ω × S t) => (X t p.1, T t p.1 p.2)) atTop
      (fun p : Ω' × E => (Z p.1, p.2)) (fun t => P.prod (Q t)) (P'.prod ν) := by
  have hmX := hX.forall_aemeasurable
  have hm : ∀ t, AEMeasurable (fun p : Ω × S t => (X t p.1, T t p.1 p.2)) (P.prod (Q t)) :=
    fun t => (hmX t).comp_fst.prodMk (hT t).aemeasurable
  have hmZ : AEMeasurable (fun p : Ω' × E => (Z p.1, p.2)) (P'.prod ν) :=
    hX.aemeasurable_limit.comp_fst.prodMk measurable_snd.aemeasurable
  refine ⟨hm, hmZ, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  have hfc := hL.continuous
  -- a bound that also dominates the Lipschitz constant
  obtain ⟨z0⟩ : Nonempty (F × E) := (P'.prod ν).nonempty_of_neZero.map fun p => (Z p.1, p.2)
  set c : ℝ := |f z0| + |C| + L + 1 with hcdef
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hc : 0 < c := by positivity
  have hb : ∀ z, |f z| ≤ c := fun z => by
    have h1 := (hC z z0).trans (le_abs_self C)
    rw [Real.dist_eq] at h1
    have h2 := abs_sub_abs_le_abs_sub (f z) (f z0)
    linarith
  have hLc : ∀ y, LipschitzWith (Real.toNNReal c) fun x => f (y, x) := fun y => by
    refine LipschitzWith.of_dist_le_mul fun x x' => (hL.dist_le_mul _ _).trans ?_
    rw [Real.coe_toNNReal _ hc.le, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (f z0), abs_nonneg C]) dist_nonneg
  have h1 := h.tendstoInMeasure_integral
    (fun t ω => ((hT t).comp measurable_prodMk_left).aemeasurable) hc
    (fun t ω => hLc (X t ω)) fun t ω x => hb (X t ω, x)
  -- the mean over `ν` is a bounded continuous function of the data statistic
  let B : F →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun y => ∫ x, f (y, x) ∂ν)
    (continuous_of_dominated (fun y => (hfc.comp (by fun_prop)).aestronglyMeasurable)
      (fun y => .of_forall fun x => hb (y, x)) (integrable_const c)
      (.of_forall fun x => hfc.comp (by fun_prop))) c fun y =>
        norm_integral_le_of_abs_le fun x => hb (y, x)
  have h2 : Tendsto (fun t => ∫ ω, B (X t ω) ∂P) atTop (𝓝 (∫ ω, B (Z ω) ∂P')) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hmX hX.aemeasurable_limit).mp hX B
  have hi : ∀ t, Integrable (fun p : Ω × S t => f (X t p.1, T t p.1 p.2)) (P.prod (Q t)) :=
    fun t => .of_bound (hfc.measurable.comp_aemeasurable (hm t)).aestronglyMeasurable c
      (.of_forall fun p => hb _)
  have hiB : ∀ t, Integrable (fun ω => B (X t ω)) P := fun t =>
    .of_bound (B.continuous.measurable.comp_aemeasurable (hmX t)).aestronglyMeasurable c
      (.of_forall fun ω => norm_integral_le_of_abs_le fun x => hb (X t ω, x))
  have h3 : Tendsto (fun t => ∫ ω, (∫ s, f (X t ω, T t ω s) ∂Q t - B (X t ω)) ∂P) atTop
      (𝓝 0) := by
    refine tendsto_integral_of_tendstoInMeasure_of_bound (C := c + c)
      (fun t => ((hi t).integral_prod_left.sub (hiB t)).aestronglyMeasurable)
      (fun t => .of_forall fun ω => ?_) h1
    refine (norm_sub_le _ _).trans (add_le_add
      (norm_integral_le_of_abs_le fun s => hb (X t ω, T t ω s))
      (norm_integral_le_of_abs_le fun x => hb (X t ω, x)))
  have h4 := h3.add h2
  rw [zero_add] at h4
  have h5 : ∫ z, f z ∂((P'.prod ν).map fun p : Ω' × E => (Z p.1, p.2)) = ∫ ω, B (Z ω) ∂P' := by
    rw [integral_map hmZ hfc.aestronglyMeasurable, integral_prod]
    · rfl
    · exact .of_bound (hfc.measurable.comp_aemeasurable hmZ).aestronglyMeasurable c
        (.of_forall fun p => hb _)
  change Tendsto (fun t => ∫ z, f z ∂((P.prod (Q t)).map fun p : Ω × S t =>
    (X t p.1, T t p.1 p.2))) atTop (𝓝 (∫ z, f z ∂((P'.prod ν).map fun p : Ω' × E => (Z p.1, p.2))))
  rw [h5]
  refine h4.congr fun t => ?_
  rw [integral_map (hm t) hfc.aestronglyMeasurable, integral_prod _ (hi t),
    integral_sub (hi t).integral_prod_left (hiB t), sub_add_cancel]

end ExperimentLib.Statistics.Resampling
