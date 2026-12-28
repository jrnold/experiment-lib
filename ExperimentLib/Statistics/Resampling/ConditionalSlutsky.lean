module

public import ExperimentLib.Statistics.Asymptotics.BoundedInProbability
public import ExperimentLib.Statistics.Resampling.ConditionalLaw
public import Mathlib.Probability.ProductMeasure

/-!
# Slutsky's lemma and continuous mappings for conditional laws

A bootstrap statistic is a function of the data `ω` and of weights that are independent of the data.
`jointLaw P Q` puts the data and the weights for all sample sizes on one probability space, so
unconditional limits there can use the usual tools. A term that vanishes in probability on that
space does not change conditional limits in probability.

## Main definitions

* `jointLaw P Q`: the data and, independently, one vector of weights for each sample size.

## Main results

* `CondLawTendsto.of_tendstoInMeasure_sub`: Slutsky's lemma.
* `CondLawTendsto.comp_continuous`: the continuous mapping theorem.
* `CondLawTendsto.tendsto_prob_lt`: conditional probabilities of closed sets.
-/

@[expose] public section

open ExperimentLib.Statistics.Asymptotics MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction ENNReal

namespace ExperimentLib.Statistics.Resampling

variable {Ω : Type*} {S : ℕ → Type*} [MeasurableSpace Ω] [∀ t, MeasurableSpace (S t)]
  {P : Measure Ω} {Q : ∀ t, Measure (S t)}

/-- The [law of the data and of independent weights for every sample size](goal). -/
noncomputable def jointLaw (P : Measure Ω) (Q : ∀ t, Measure (S t))
    [∀ t, IsProbabilityMeasure (Q t)] : Measure (Ω × ∀ t, S t) :=
  P.prod (Measure.infinitePi Q)

instance [IsProbabilityMeasure P] [∀ t, IsProbabilityMeasure (Q t)] :
    IsProbabilityMeasure (jointLaw P Q) := by unfold jointLaw; infer_instance

theorem measurePreserving_fst_jointLaw [IsProbabilityMeasure P]
    [∀ t, IsProbabilityMeasure (Q t)] : MeasurePreserving Prod.fst (jointLaw P Q) P :=
  measurePreserving_fst

/-- [The data and the weights for sample size `t` have the law `P ⊗ Q t`](goal). -/
theorem measurePreserving_jointLaw [IsProbabilityMeasure P] [∀ t, IsProbabilityMeasure (Q t)]
    (t : ℕ) : MeasurePreserving (fun p : Ω × ∀ t, S t => (p.1, p.2 t)) (jointLaw P Q)
      (P.prod (Q t)) :=
  (MeasurePreserving.id P).prod (measurePreserving_eval_infinitePi Q t)

/-- [Markov's inequality for conditional probabilities](goal), without measurability of the
event. -/
theorem measure_slice_ge_le {T : Type*} [MeasurableSpace T] {R : Measure T}
    [SFinite R] (A : Set (Ω × T)) {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδ' : δ ≠ ∞) :
    P {ω | δ ≤ R {s | (ω, s) ∈ A}} ≤ (P.prod R) A / δ := by
  set A' := toMeasurable (P.prod R) A
  have hA' : MeasurableSet A' := measurableSet_toMeasurable _ _
  have h : ∀ ω, R {s | (ω, s) ∈ A} ≤ R (Prod.mk ω ⁻¹' A') := fun ω =>
    measure_mono fun s (hs : (ω, s) ∈ A) => subset_toMeasurable _ _ hs
  calc _ ≤ P {ω | δ ≤ R (Prod.mk ω ⁻¹' A')} := by
        refine measure_mono fun ω hω => ?_
        rw [Set.mem_ofPred_eq] at hω ⊢
        exact hω.trans (h ω)
    _ ≤ (∫⁻ ω, R (Prod.mk ω ⁻¹' A') ∂P) / δ :=
        meas_ge_le_lintegral_div (measurable_measure_prodMk_left hA').aemeasurable hδ hδ'
    _ = _ := by rw [← Measure.prod_apply hA', measure_toMeasurable]

/-- [An event about the data has at most its own probability on the joint space](goal). -/
theorem jointLaw_fst_le [IsProbabilityMeasure P] [∀ t, IsProbabilityMeasure (Q t)]
    (A : Set Ω) : jointLaw P Q {q | q.1 ∈ A} ≤ P A := by
  have h1 := measurePreserving_fst_jointLaw (P := P) (Q := Q)
  have h2 := Measure.le_map_apply (μ := jointLaw P Q) h1.measurable.aemeasurable A
  rwa [h1.map_eq] at h2

section Slutsky

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [PolishSpace E] [BorelSpace E]
  {T T' : ∀ t, Ω → S t → E} {ν : Measure E}

/-- [Two statistics that are within `ε` of each other off an event have laws within `ε` plus twice
the probability of the event](goal). -/
theorem boundedLipschitzDist_map_le {T : Type*} [MeasurableSpace T] {R : Measure T}
    [IsProbabilityMeasure R] {f g : T → E} (hf : AEMeasurable f R) (hg : AEMeasurable g R) {ε : ℝ}
    (hε : 0 ≤ ε) : boundedLipschitzDist (R.map f) (R.map g) ≤
      ENNReal.ofReal ε + 2 * R {s | ε ≤ ‖f s - g s‖} := by
  refine boundedLipschitzDist_le_iff.mpr fun φ hφ hb => ?_
  set A := {s | ε ≤ ‖f s - g s‖}
  have hA : NullMeasurableSet A R := nullMeasurableSet_le aemeasurable_const (hf.sub hg).norm
  have hφm := hφ.continuous.measurable
  have h1 : Integrable (fun s => φ (f s)) R :=
    .of_bound (hφm.comp_aemeasurable hf).aestronglyMeasurable 1 (.of_forall fun s => hb _)
  have h2 : Integrable (fun s => φ (g s)) R :=
    .of_bound (hφm.comp_aemeasurable hg).aestronglyMeasurable 1 (.of_forall fun s => hb _)
  rw [integral_map hf hφm.aestronglyMeasurable, integral_map hg hφm.aestronglyMeasurable,
    ← integral_sub h1 h2]
  have h3 : ∀ s, |φ (f s) - φ (g s)| ≤ ε + A.indicator (fun _ => 2) s := fun s => by
    by_cases hs : s ∈ A
    · rw [Set.indicator_of_mem hs]
      have := (abs_sub (φ (f s)) (φ (g s))).trans (add_le_add (hb (f s)) (hb (g s)))
      linarith
    · rw [Set.indicator_of_notMem hs, add_zero]
      have h4 := hφ.dist_le_mul (f s) (g s)
      rw [NNReal.coe_one, one_mul, dist_eq_norm (f s), Real.dist_eq] at h4
      exact h4.trans (not_le.mp hs).le
  have h5 : |∫ s, (φ (f s) - φ (g s)) ∂R| ≤ ε + 2 * R.real A := by
    refine abs_integral_le_integral_abs.trans ((integral_mono (h1.sub h2).abs
      ((integrable_const ε).add ((integrable_const (2 : ℝ)).indicator₀ hA)) h3).trans_eq ?_)
    rw [integral_add' (integrable_const ε) ((integrable_const (2 : ℝ)).indicator₀ hA),
      integral_indicator₀ hA]
    simp [mul_comm]
  refine (ENNReal.ofReal_le_ofReal h5).trans ?_
  rw [ENNReal.ofReal_add hε (by positivity), ENNReal.ofReal_mul zero_le_two, ofReal_measureReal]
  simp

/-- **Slutsky's lemma for conditional laws.** Let [the conditional laws of `T t` converge to `ν` in
probability](hyp:h). If [`T' t - T t` converges to zero in probability under the joint law of data
and weights](hyp:hsub), then [the conditional laws of `T' t` converge to `ν` in
probability](goal). [Both statistics are measurable in the weights](hyp:hT,hT'). -/
theorem CondLawTendsto.of_tendstoInMeasure_sub [IsProbabilityMeasure P]
    [∀ t, IsProbabilityMeasure (Q t)] (h : CondLawTendsto P Q T ν)
    (hT : ∀ t, ∀ᵐ ω ∂P, AEMeasurable (T t ω) (Q t))
    (hT' : ∀ t, ∀ᵐ ω ∂P, AEMeasurable (T' t ω) (Q t))
    (hsub : TendstoInMeasure (jointLaw P Q)
      (fun t p => T' t p.1 (p.2 t) - T t p.1 (p.2 t)) atTop fun _ => 0) :
    CondLawTendsto P Q T' ν := by
  intro ε hε
  obtain ⟨e, -, he0, he⟩ := ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.half_pos hε.ne')
  replace he0 := ENNReal.ofReal_pos.mp he0
  rw [tendstoInMeasure_iff_dist] at hsub
  set δ := ENNReal.ofReal (e / 4) with hδ
  have hδ0 : δ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h1 := ENNReal.Tendsto.div_const (hsub (e / 2) (half_pos he0)) (.inr hδ0)
  rw [ENNReal.zero_div] at h1
  have h2 := (h (ε / 2) (ENNReal.half_pos hε.ne')).add h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun t => ?_
  refine le_trans ?_ (add_le_add_right (measure_slice_ge_le _ hδ0 ENNReal.ofReal_ne_top) _)
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [hT t, hT' t] with ω hω hω' (h3 : ε ≤ _)
  by_contra hcon
  change ¬ (_ ∨ _) at hcon
  rw [not_or] at hcon
  obtain ⟨h4, h5⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_le, dist_zero_right] at h4 h5
  have h6 : Measure.infinitePi Q {w | e / 2 ≤ ‖T' t ω (w t) - T t ω (w t)‖} =
      Q t {s | e / 2 ≤ ‖T' t ω s - T t ω s‖} :=
    (measurePreserving_eval_infinitePi Q t).measure_preimage
      (nullMeasurableSet_le aemeasurable_const (hω'.sub hω).norm)
  rw [h6] at h5
  have h7 := boundedLipschitzDist_map_le hω' hω (half_pos he0).le
  refine absurd h3 (not_le.mpr ?_)
  calc _ ≤ _ := boundedLipschitzDist_triangle _ ((Q t).map (T t ω)) _
    _ ≤ (ENNReal.ofReal (e / 2) + 2 * δ) + _ := by
        gcongr; exact h7.trans (by gcongr)
    _ = ENNReal.ofReal e + _ := by
        have : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        rw [hδ, this, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add he h4
    _ = ε := ENNReal.add_halves ε

end Slutsky

section Mapping

variable {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [PolishSpace E] [BorelSpace E]
  [PseudoMetricSpace F] [MeasurableSpace F] [PolishSpace F] [BorelSpace F]
  {T : ∀ t, Ω → S t → E} {ν : Measure E}

/-- [Probability laws near `ν` satisfy any property that holds for all weakly convergent
sequences](goal), eventually. -/
theorem exists_boundedLipschitzDist_lt [IsProbabilityMeasure ν] {p : Measure E → Prop}
    (h : ∀ K : ℕ → ProbabilityMeasure E, Tendsto K atTop (𝓝 ⟨ν, inferInstance⟩) →
      ∃ n, p (K n)) :
    ∃ ε > 0, ∀ K : Measure E, IsProbabilityMeasure K → boundedLipschitzDist K ν < ε → p K := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n : ℕ, ∃ K : Measure E, IsProbabilityMeasure K ∧
      boundedLipschitzDist K ν < ((n : ℝ≥0∞) + 1)⁻¹ ∧ ¬ p K := fun n =>
    hcon _ (ENNReal.inv_pos.mpr (by finiteness))
  choose K hK h2 h3 using h1
  obtain ⟨n, hn⟩ := h (fun n => ⟨K n, hK n⟩) <| by
    refine ProbabilityMeasure.tendsto_boundedLipschitzDist_iff_tendsto.mp ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
      fun n => (h2 n).le
    exact (tendsto_add_atTop_iff_nat (f := fun n : ℕ => ((n : ℝ≥0∞))⁻¹) 1).mpr
      ENNReal.tendsto_inv_nat_nhds_zero |>.congr fun n => by push_cast; rfl
  exact h3 n hn

/-- **Continuous mapping theorem for conditional laws.** If [the conditional laws of `T t` converge
to `ν` in probability](hyp:h) and [`g` is continuous](hyp:hg), then [those of `g (T t)` converge to
the image of `ν` in probability](goal). -/
theorem CondLawTendsto.comp_continuous [IsProbabilityMeasure ν] [∀ t, IsProbabilityMeasure (Q t)]
    (h : CondLawTendsto P Q T ν) (hT : ∀ t, ∀ᵐ ω ∂P, AEMeasurable (T t ω) (Q t)) {g : E → F}
    (hg : Continuous g) : CondLawTendsto P Q (fun t ω s => g (T t ω s)) (ν.map g) := by
  intro ε hε
  have hν : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr inferInstance
  obtain ⟨δ, hδ, h1⟩ := exists_boundedLipschitzDist_lt (ν := ν)
    (p := fun K => boundedLipschitzDist (K.map g) (ν.map g) < ε) fun K hK => by
      have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous K _ hK hg
      have h3 := ProbabilityMeasure.tendsto_boundedLipschitzDist_iff_tendsto.mpr h2
      exact (h3.eventually_lt_const hε).exists
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ) (fun _ => zero_le)
    fun t => measure_mono_ae ?_
  filter_upwards [hT t] with ω hω (h2 : ε ≤ _)
  by_contra h3
  have : IsProbabilityMeasure ((Q t).map (T t ω)) :=
    (Measure.isProbabilityMeasure_map_iff hω).mpr inferInstance
  have h4 := h1 _ this (not_le.mp h3)
  rw [AEMeasurable.map_map_of_aemeasurable hg.measurable.aemeasurable hω] at h4
  exact absurd h2 (not_le.mpr h4)

/-- **Conditional probabilities of closed sets.** If [the conditional laws of `T t` converge to `ν`
in probability](hyp:h), [`C` is closed](hyp:hC), and [`ν C < a`](hyp:ha), then [the conditional
probability of `C` is below `a` with probability tending to one](goal). -/
theorem CondLawTendsto.tendsto_prob_lt [IsProbabilityMeasure ν] [∀ t, IsProbabilityMeasure (Q t)]
    (h : CondLawTendsto P Q T ν) (hT : ∀ t, ∀ᵐ ω ∂P, AEMeasurable (T t ω) (Q t)) {C : Set E}
    (hC : IsClosed C) {a : ℝ≥0∞} (ha : ν C < a) :
    Tendsto (fun t => P {ω | a ≤ Q t {s | T t ω s ∈ C}}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, h1⟩ := exists_boundedLipschitzDist_lt (ν := ν) (p := fun K => K C < a)
    fun K hK => by
      have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hK hC
      exact (eventually_lt_of_limsup_lt (h2.trans_lt ha)).exists
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ) (fun _ => zero_le)
    fun t => measure_mono_ae ?_
  filter_upwards [hT t] with ω hω (h2 : a ≤ _)
  by_contra h3
  have : IsProbabilityMeasure ((Q t).map (T t ω)) :=
    (Measure.isProbabilityMeasure_map_iff hω).mpr inferInstance
  have h4 := h1 _ this (not_le.mp h3)
  rw [Measure.map_apply_of_aemeasurable hω hC.measurableSet] at h4
  exact absurd h2 (not_le.mpr h4)

end Mapping

section Remainder

variable {E : Type*} [NormedAddCommGroup E]

/-- [The probability of an event under the joint law is at most `e` plus the probability of data for
which the conditional probability exceeds `e`](goal). -/
theorem jointLaw_slice_le [IsProbabilityMeasure P] [∀ t, IsProbabilityMeasure (Q t)] {t : ℕ}
    {A : Set (Ω × S t)} (hA : NullMeasurableSet A (P.prod (Q t))) (e : ℝ≥0∞) :
    jointLaw P Q {p | (p.1, p.2 t) ∈ A} ≤ e + P {ω | e < Q t {s | (ω, s) ∈ A}} := by
  have e1 : jointLaw P Q {p | (p.1, p.2 t) ∈ A} = P.prod (Q t) A :=
    (measurePreserving_jointLaw (P := P) (Q := Q) t).measure_preimage hA
  rw [e1, Measure.prod_apply₀ hA]
  set B := {ω | e < Q t {s | (ω, s) ∈ A}}
  have h2 : ∀ ω, Q t (Prod.mk ω ⁻¹' A) ≤ e + (toMeasurable P B).indicator 1 ω := fun ω => by
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem (subset_toMeasurable _ _ hω)]
      exact prob_le_one.trans le_add_self
    · exact (not_lt.mp hω).trans le_self_add
  calc _ ≤ ∫⁻ ω, (e + (toMeasurable P B).indicator 1 ω) ∂P := lintegral_mono h2
    _ = e + P B := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]

/-- **Conditional bounds give unconditional ones.** Let [the events be measurable in data and
weights](hyp:hA). If [their conditional probabilities are at most `r t ω`](hyp:h) and [`r t` tends
to zero in probability](hyp:hr), then [their probabilities under the joint law tend to
zero](goal). -/
theorem tendsto_jointLaw_of_slice [IsProbabilityMeasure P] [∀ t, IsProbabilityMeasure (Q t)]
    {A : ∀ t, Set (Ω × S t)} (hA : ∀ᶠ t in atTop, NullMeasurableSet (A t) (P.prod (Q t)))
    {r : ℕ → Ω → ℝ} (hr : TendstoInMeasure P r atTop fun _ => 0)
    (h : ∀ t ω, Q t {s | (ω, s) ∈ A t} ≤ ENNReal.ofReal (r t ω)) :
    Tendsto (fun t => jointLaw P Q {p | (p.1, p.2 t) ∈ A t}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist] at hr
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨e, -, he0, he⟩ := ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.half_pos hδ.ne')
  replace he0 := ENNReal.ofReal_pos.mp he0
  filter_upwards [hA, ENNReal.tendsto_nhds_zero.mp (hr e he0) (δ / 2) (ENNReal.half_pos hδ.ne')]
    with t hAt ht
  refine (jointLaw_slice_le hAt (ENNReal.ofReal e)).trans ?_
  refine (add_le_add he.le ((measure_mono fun ω hω => ?_).trans ht)).trans_eq (ENNReal.add_halves δ)
  rw [Set.mem_ofPred_eq] at hω ⊢
  have h1 := hω.trans_le (h t ω)
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg he0.le] at h1
  rw [Real.dist_eq, sub_zero]
  exact h1.le.trans (le_abs_self _)

/-- [Convergence in probability of functions of the data](hyp:h) [carries over to the joint
space](goal). -/
theorem tendstoInMeasure_jointLaw_fst {F : Type*} [PseudoMetricSpace F] [IsProbabilityMeasure P]
    [∀ t, IsProbabilityMeasure (Q t)] {X : ℕ → Ω → F} {a : F}
    (h : TendstoInMeasure P X atTop fun _ => a) :
    TendstoInMeasure (jointLaw P Q) (fun t q => X t q.1) atTop fun _ => a := by
  rw [tendstoInMeasure_iff_dist] at h ⊢
  refine fun ε hε => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => zero_le) fun t => ?_
  exact jointLaw_fst_le (P := P) (Q := Q) {ω | ε ≤ dist (X t ω) a}

private theorem boundedInProbability_aux [MeasurableSpace E] [PolishSpace E] [BorelSpace E]
    [IsProbabilityMeasure P] [∀ t, IsProbabilityMeasure (Q t)] {ν : Measure E}
    [IsProbabilityMeasure ν] {T : ∀ t, Ω → S t → E} (h : CondLawTendsto P Q T ν)
    (hT : ∀ t, AEMeasurable (Function.uncurry (T t)) (P.prod (Q t))) :
    BoundedInProbability (jointLaw P Q) fun t q => T t q.1 (q.2 t) := by
  intro δ hδ
  have hδ0 : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  -- the limit has little mass far from zero
  have h1 : Tendsto (fun n : ℕ => ν {x | (n : ℝ) ≤ ‖x‖}) atTop (𝓝 0) := by
    have h2 := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ => {x : E | (n : ℝ) ≤ ‖x‖})
      (fun n => (measurableSet_le measurable_const measurable_norm).nullMeasurableSet)
      (fun m n hmn x (hx : (n : ℝ) ≤ ‖x‖) => (Nat.cast_le.mpr hmn).trans hx)
      ⟨0, measure_ne_top _ _⟩
    have h3 : ⋂ n : ℕ, {x : E | (n : ℝ) ≤ ‖x‖} = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      exact exists_nat_gt ‖x‖
    rwa [h3, measure_empty] at h2
  obtain ⟨n, hn, hn0⟩ := ((h1.eventually_lt_const (ENNReal.half_pos hδ0.ne')).and
    (eventually_gt_atTop 0)).exists
  refine ⟨n, Nat.cast_pos.mpr hn0, ?_⟩
  have hT1 : ∀ t, ∀ᵐ ω ∂P, AEMeasurable (T t ω) (Q t) := fun t => by
    filter_upwards [Measure.ae_ae_of_ae_prod (hT t).ae_eq_mk] with ω hω
    exact ⟨_, (hT t).measurable_mk.comp measurable_prodMk_left, hω⟩
  have h4 := h.tendsto_prob_lt hT1 (isClosed_le continuous_const continuous_norm) hn
  filter_upwards [ENNReal.tendsto_nhds_zero.mp h4 _ (ENNReal.half_pos hδ0.ne')] with t ht
  have hA : NullMeasurableSet {q : Ω × S t | (n : ℝ) ≤ ‖T t q.1 q.2‖} (P.prod (Q t)) :=
    nullMeasurableSet_le aemeasurable_const (hT t).norm
  have hsub : {q : Ω × ((t : ℕ) → S t) | (n : ℝ) < ‖T t q.1 (q.2 t)‖} ⊆
      {q | (q.1, q.2 t) ∈ {q : Ω × S t | (n : ℝ) ≤ ‖T t q.1 q.2‖}} := fun q hq => by
    rw [Set.mem_ofPred_eq] at hq
    exact hq.le
  refine (measure_mono hsub).trans ((jointLaw_slice_le hA (ENNReal.ofReal δ / 2)).trans ?_)
  refine (add_le_add le_rfl ((measure_mono fun ω hω => ?_).trans ht)).trans_eq
    (ENNReal.add_halves _)
  rw [Set.mem_ofPred_eq] at hω ⊢
  exact hω.le

/-- **Conditional limits are tight.** Let [the statistic be measurable](hyp:hT). If [its conditional
laws converge to `ν` in probability](hyp:h), then [it is bounded in probability under the joint law
of data and weights](goal). -/
theorem CondLawTendsto.boundedInProbability [MeasurableSpace E] [PolishSpace E] [BorelSpace E]
    [IsProbabilityMeasure P] [∀ t, IsProbabilityMeasure (Q t)] {ν : Measure E}
    [IsProbabilityMeasure ν] {T : ∀ t, Ω → S t → E} (h : CondLawTendsto P Q T ν)
    (hT : ∀ᶠ t in atTop, AEMeasurable (Function.uncurry (T t)) (P.prod (Q t))) :
    BoundedInProbability (jointLaw P Q) fun t q => T t q.1 (q.2 t) := by
  classical
  obtain ⟨n, hn⟩ := eventually_atTop.mp hT
  have h1 : ∀ t, n ≤ t → (if n ≤ t then T t else 0) = T t := fun t ht => ite_eq_left ht
  have h2 := boundedInProbability_aux (T := fun t => if n ≤ t then T t else 0)
    (h.congr ((eventually_ge_atTop n).mono fun t ht => (h1 t ht).symm)) fun t => by
      by_cases ht : n ≤ t
      · rw [h1 t ht]; exact hn t ht
      · simp only [ite_eq_right ht]; exact aemeasurable_const
  intro δ hδ
  obtain ⟨K, hK, h3⟩ := h2 δ hδ
  refine ⟨K, hK, ?_⟩
  filter_upwards [h3, eventually_ge_atTop n] with t h4 ht
  rwa [h1 t ht] at h4

end Remainder

end ExperimentLib.Statistics.Resampling
