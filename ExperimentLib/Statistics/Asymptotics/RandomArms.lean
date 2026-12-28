module

public import ExperimentLib.Statistics.Asymptotics.IndependentSum
public import ExperimentLib.Statistics.Asymptotics.RandomIndex
public import ExperimentLib.Statistics.Asymptotics.SampleMean
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Differences of estimators from two arms of random sizes

An experiment sends each of `t` units to one of two arms at random. Each arm's estimator is
asymptotically linear in that arm's own units, and the arm sizes are random, depend on each other,
and are independent of the units. The difference of the two estimators is then asymptotically normal
at the root-`t` rate, with variance `σ₁² / r₁ + σ₀² / r₀` when a share `r` of the units goes to each
arm.

## Main results

* `tendstoInMeasure_linear_randomIndex`: an estimator evaluated at the random arm size equals the
  linear approximation at that size, up to `o_P(1/√t)`.
* `tendstoInMeasure_mean_randomIndex`: the linear approximation at the random arm size equals the
  one at a deterministic size.
* `tendstoInDistribution_arms`: the limit law of the difference.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Theorem 14 and Lemma EC.24.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology

@[expose] public section

namespace ExperimentLib.Statistics.Asymptotics

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω}

/-- [Arm sizes with `N t / t → r > 0`](hyp:hr,hN) [exceed every bound with probability tending to
one](goal). -/
theorem tendsto_prob_le_of_div {N : ℕ → Ω → ℕ} {r : ℝ} (hr : 0 < r)
    (hN : TendstoInMeasure P (fun (t : ℕ) ω => (N t ω : ℝ) / t) atTop fun _ => r) (K : ℕ) :
    Tendsto (fun t => P {ω | N t ω ≤ K}) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℕ => (K : ℝ) / t) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_prob_notMem hN (U := Set.Ioi (r / 2)) (Ioi_mem_nhds (half_lt_self hr)))
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [h1.eventually_lt_const (half_pos hr)] with t ht
  refine measure_mono fun ω hω => ?_
  have h2 : N t ω ≤ K := hω
  have h3 : (N t ω : ℝ) / t ≤ (K : ℝ) / t := by gcongr
  exact fun h4 => absurd (h3.trans_lt ht) (not_lt.mpr (le_of_lt h4))

section Arm

variable [IsProbabilityMeasure P] {A X : ℕ → Ω → ℝ} {a : ℝ} {Y : Ω → T} {N : ℕ → Ω → ℕ} {r : ℝ}

/-- **An estimator at a random arm size.** Let [`A n` be asymptotically linear with terms
`X`](hyp:h), where [`A n`](hyp:hA) and [`X k`](hyp:hF) are measurable functions of the arm's units
`Y`, and let [the arm sizes be independent of the units](hyp:hi), with [`N t / t → r > 0`](hyp:hr,
hNr). Then [`√t (A (N t) - (a + (1 / N t) ∑_{k < N t} X k)) → 0` in probability](goal). -/
theorem tendstoInMeasure_linear_randomIndex (h : IsAsymptoticallyLinear P A a X)
    (hA : ∀ n, ∃ F : T → ℝ, Measurable F ∧ A n =ᵐ[P] F ∘ Y)
    (hF : ∀ k, ∃ F : T → ℝ, Measurable F ∧ X k = F ∘ Y)
    (hN : ∀ t, Measurable (N t)) (hi : ∀ t, IndepFun (N t) Y P) (hr : 0 < r)
    (hNr : TendstoInMeasure P (fun (t : ℕ) ω => (N t ω : ℝ) / t) atTop fun _ => r) :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) *
      (A (N t ω) ω - (a + (N t ω : ℝ)⁻¹ * ∑ k ∈ range (N t ω), X k ω))) atTop fun _ => 0 := by
  have h0 := tendsto_prob_le_of_div hr hNr
  have h1 := tendstoInMeasure_randomIndex (Y := Y) (fun n => ?_) h hN hi h0
  · have h2 := tendstoInMeasure_comp hNr (g := fun y : ℝ => √(y⁻¹))
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_inv₀ hr.ne'))
    have h3 := tendstoInMeasure_comp (tendstoInMeasure_prodMk h2 h1)
      (g := fun p : ℝ × ℝ => p.1 * p.2) continuous_mul.continuousAt
    simp only [mul_zero] at h3
    refine tendstoInMeasure_congr_of_tendsto_measure h3 ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h0 0) (fun _ => bot_le)
      fun t => measure_mono fun ω hω => ?_
    by_contra hcon
    have hpos : 0 < N t ω := not_le.mp hcon
    refine hω ?_
    have hn : (0 : ℝ) < N t ω := Nat.cast_pos.mpr hpos
    have hs : 0 < √(N t ω : ℝ) := Real.sqrt_pos.mpr hn
    have hsq : √(N t ω : ℝ) * √(N t ω : ℝ) = N t ω := Real.mul_self_sqrt hn.le
    simp only [smul_eq_mul]
    rw [inv_div, Real.sqrt_div (Nat.cast_nonneg t)]
    field_simp
    rw [Real.sq_sqrt hn.le]
    ring
  · obtain ⟨F, hFm, hFe⟩ := hA n
    choose G hGm hGe using hF
    refine ⟨fun y => √(n : ℝ) • (F y - a) - (√(n : ℝ))⁻¹ • ∑ k ∈ range n, G k y, by fun_prop, ?_⟩
    filter_upwards [hFe] with ω hω
    simp only [hω, hGe, Function.comp_apply]

/-- **Means at random and deterministic arm sizes.** For [independent](hyp:hind), [identically
distributed](hyp:hid), [centered](hyp:h0), [square-integrable](hyp:hX) terms, [the means of the
first `N t` and of the first `m t` terms differ by `o_P(1/√t)`](goal) when [`N t / t`](hyp:hNr) and
[`m t / t`](hyp:hm) have the same limit `r > 0`. -/
theorem tendstoInMeasure_mean_randomIndex (hX : MemLp (X 0) 2 P) (hind : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (h0 : ∫ ω, X 0 ω ∂P = 0)
    (hF : ∀ k, ∃ F : T → ℝ, Measurable F ∧ X k = F ∘ Y)
    (hN : ∀ t, Measurable (N t)) (hi : ∀ t, IndepFun (N t) Y P) (hr : 0 < r)
    (hNr : TendstoInMeasure P (fun (t : ℕ) ω => (N t ω : ℝ) / t) atTop fun _ => r) {m : ℕ → ℕ}
    (hm : Tendsto (fun t : ℕ => (m t : ℝ) / t) atTop (𝓝 r)) :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) * ((N t ω : ℝ)⁻¹ * ∑ k ∈ range (N t ω), X k ω -
      (m t : ℝ)⁻¹ * ∑ k ∈ range (m t), X k ω)) atTop fun _ => 0 := by
  have hinv : ContinuousAt (fun y : ℝ => y⁻¹) r := continuousAt_inv₀ hr.ne'
  have h1 := tendstoInMeasure_sum_randomIndex_sub hX hind hid h0 hF hN hi hNr hm
  have h2 := tendstoInMeasure_comp hNr (g := fun y : ℝ => y⁻¹) hinv
  have h3 := tendstoInMeasure_comp (tendstoInMeasure_prodMk h2 h1)
    (g := fun p : ℝ × ℝ => p.1 * p.2) continuous_mul.continuousAt
  have h4 : TendstoInMeasure P (fun (t : ℕ) ω => ((N t ω : ℝ) / t)⁻¹ - ((m t : ℝ) / t)⁻¹) atTop
      fun _ => 0 := by
    simpa using tendstoInMeasure_sub h2 (tendstoInMeasure_const (P := P) (hinv.tendsto.comp hm))
  have h5 := (boundedInProbability_sum hX hind hid h0 hm).smul_tendstoInMeasure_zero h4
  have h6 := tendstoInMeasure_add h3 h5
  simp only [mul_zero, add_zero] at h6
  refine h6.congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine .of_forall fun ω => ?_
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.mpr ht'
  have e : (t : ℝ) * (√(t : ℝ))⁻¹ = √(t : ℝ) := by
    nth_rw 1 [← Real.mul_self_sqrt ht'.le]
    field_simp
  simp only [smul_eq_mul, inv_div]
  simp only [div_eq_mul_inv]
  calc _ = ((t : ℝ) * (√(t : ℝ))⁻¹) * ((N t ω : ℝ)⁻¹ * ∑ k ∈ range (N t ω), X k ω -
        (m t : ℝ)⁻¹ * ∑ k ∈ range (m t), X k ω) := by ring
    _ = _ := by rw [e]

end Arm

/-- The law of `X - Y` for independent `X ~ N(0, v / r)` and `Y ~ N(0, w / s)` [is `N(0, v / r + w /
s)`](goal). -/
theorem linCombLaw_ceilMeanLaw (v w : NNReal) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (linCombLaw 1 (-1) (ceilMeanLaw v r) (ceilMeanLaw w s) : Measure ℝ) =
      gaussianReal 0 (v / r + w / s).toNNReal := by
  have hlaw : ∀ (v : NNReal) {r : ℝ}, 0 < r →
      (ceilMeanLaw v r : Measure ℝ) = gaussianReal 0 (v / r).toNNReal := fun v r hr => by
    rw [ceilMeanLaw, ProbabilityMeasure.toMeasure_map, toMeasure_gaussianLaw,
      gaussianReal_map_const_mul, mul_zero]
    congr 1
    refine NNReal.coe_injective ?_
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity), inv_pow,
      Real.sq_sqrt hr.le]
    ring
  rw [linCombLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod, hlaw v hr,
    hlaw w hs]
  have hv0 : 0 ≤ (v : ℝ) / r := by positivity
  have hw0 : 0 ≤ (w : ℝ) / s := by positivity
  set G := (gaussianReal 0 ((v : ℝ) / r).toNNReal).prod (gaussianReal 0 ((w : ℝ) / s).toNNReal)
  have k1 : HasLaw (fun p : ℝ × ℝ => p.1) (gaussianReal 0 ((v : ℝ) / r).toNNReal) G :=
    ⟨by fun_prop, measurePreserving_fst.map_eq⟩
  have k2 : HasLaw (fun p : ℝ × ℝ => -p.2) (gaussianReal 0 ((w : ℝ) / s).toNNReal) G := by
    refine ⟨by fun_prop, ?_⟩
    have : G.map (fun p : ℝ × ℝ => -p.2) = (G.map Prod.snd).map fun y => -y := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [this, measurePreserving_snd.map_eq, gaussianReal_map_neg, neg_zero]
  have k3 : IndepFun (fun p : ℝ × ℝ => p.1) (fun p : ℝ × ℝ => -p.2) G :=
    indepFun_prod (X := id) (Y := fun y : ℝ => -y) measurable_id measurable_neg
  have k4 := gaussianReal_add_gaussianReal_of_indepFun k3 k1 k2
  rw [add_zero, ← Real.toNNReal_add hv0 hw0] at k4
  rw [← k4]
  congr 1
  funext p
  simp

theorem TendstoInDistribution.congr_limit_measure {Z : ℕ → Ω → ℝ} [IsProbabilityMeasure P]
    {ν ν' : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : TendstoInDistribution Z atTop id (fun _ => P) ν) (hν : ν = ν') :
    TendstoInDistribution Z atTop id (fun _ => P) ν' := by
  subst hν
  exact h

/-- **The difference of two arms of random sizes.** For each arm `w`, let [the estimator be
asymptotically linear](hyp:h) with [independent](hyp:hind), [identically distributed](hyp:hid),
[centered](hyp:h0), [square-integrable](hyp:hX) terms, where [the estimator](hyp:hA) and [the
terms](hyp:hF) are measurable functions of the arm's units. Let [the units of the two arms be
independent](hyp:hY), [the arm sizes be independent of the units](hyp:hi), and [a share `r w > 0` of
the units go to arm `w`](hyp:hr,hNr). Then [`√t` times the centered difference of the estimators
converges to `N(0, Var X₁ / r₁ + Var X₀ / r₀)`](goal). The two arm sizes may depend on each other.
-/
theorem tendstoInDistribution_arms [IsProbabilityMeasure P] {A X : Bool → ℕ → Ω → ℝ}
    {a r : Bool → ℝ} {Y : Bool → Ω → T} {N : Bool → ℕ → Ω → ℕ}
    (h : ∀ w, IsAsymptoticallyLinear P (A w) (a w) (X w))
    (hA : ∀ w n, ∃ F : T → ℝ, Measurable F ∧ A w n =ᵐ[P] F ∘ Y w)
    (hF : ∀ w k, ∃ F : T → ℝ, Measurable F ∧ X w k = F ∘ Y w) (hYm : ∀ w, Measurable (Y w))
    (hX : ∀ w, MemLp (X w 0) 2 P) (hind : ∀ w, iIndepFun (X w) P)
    (hid : ∀ w k, IdentDistrib (X w k) (X w 0) P P) (h0 : ∀ w, ∫ ω, X w 0 ω ∂P = 0)
    (hY : IndepFun (Y true) (Y false) P) (hN : ∀ w t, Measurable (N w t))
    (hi : ∀ w t, IndepFun (N w t) (Y w) P) (hr : ∀ w, 0 < r w)
    (hNr : ∀ w, TendstoInMeasure P (fun (t : ℕ) ω => (N w t ω : ℝ) / t) atTop fun _ => r w) :
    TendstoInDistribution (fun (t : ℕ) ω => √(t : ℝ) *
      (A true (N true t ω) ω - A false (N false t ω) ω - (a true - a false))) atTop id (fun _ => P)
      (gaussianReal 0
        (Var[X true 0; P] / r true + Var[X false 0; P] / r false).toNNReal) := by
  -- deterministic sizes
  set m : Bool → ℕ → ℕ := fun w t => ⌈(t : ℝ) * r w⌉₊ with hmdef
  have hm : ∀ w, Tendsto (fun t : ℕ => (m w t : ℝ) / t) atTop (𝓝 (r w)) := fun w => by
    have h1 := (tendsto_nat_ceil_mul_div_atTop (hr w).le).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr fun t => ?_
    simp only [Function.comp_apply, hmdef, mul_comm]
  have hmean : ∀ w, P[X w 0] = 0 := h0
  have hlaw := fun w => hasAsymptoticLaw_sampleMean_ceil (X w) (hX w) (hind w) (hid w) (hr w)
  have hmeas : ∀ w t, ∃ F : T → ℝ, Measurable F ∧ sampleMean (X w) (m w t) = F ∘ Y w :=
    fun w t => by
      choose F hFm hFe using hF w
      refine ⟨fun y => (m w t : ℝ)⁻¹ * ∑ k ∈ range (m w t), F k y, by fun_prop, ?_⟩
      funext ω
      simp only [sampleMean, hFe, Function.comp_apply]
  have hsum := (hlaw true).add_of_indepFun (hlaw false) (fun t => by
    obtain ⟨F, hFm, hFe⟩ := hmeas true t
    obtain ⟨G, hGm, hGe⟩ := hmeas false t
    change IndepFun (sampleMean (X true) (m true t)) (sampleMean (X false) (m false t)) P
    rw [hFe, hGe]
    exact hY.comp hFm hGm) 1 (-1)
  have hν := linCombLaw_ceilMeanLaw Var[X true 0; P].toNNReal Var[X false 0; P].toNNReal
    (hr true) (hr false)
  rw [Real.coe_toNNReal _ (variance_nonneg _ _), Real.coe_toNNReal _ (variance_nonneg _ _)] at hν
  have hd' := hsum.tendstoInDistribution
  have hd := TendstoInDistribution.congr_limit_measure hd' hν
  -- replace the estimators at random sizes
  have harm : ∀ w, TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) * (A w (N w t ω) ω - a w -
      sampleMean (X w) (m w t) ω)) atTop fun _ => 0 := fun w => by
    have k1 := tendstoInMeasure_linear_randomIndex (h w) (hA w) (hF w) (hN w) (hi w) (hr w) (hNr w)
    have k2 := tendstoInMeasure_mean_randomIndex (hX w) (hind w) (hid w) (h0 w) (hF w) (hN w)
      (hi w) (hr w) (hNr w) (hm w)
    have k3 := tendstoInMeasure_add k1 k2
    rw [add_zero] at k3
    refine k3.congr_left fun t => .of_forall fun ω => ?_
    simp only [sampleMean]
    ring
  have hdiff := tendstoInMeasure_sub (harm true) (harm false)
  rw [sub_zero] at hdiff
  have hAm : ∀ w n, AEMeasurable (A w n) P := fun w n => by
    obtain ⟨F, hFm, hFe⟩ := hA w n
    exact (hFm.comp (hYm w)).aemeasurable.congr hFe.symm
  have hAN : ∀ w t, AEMeasurable (fun ω => A w (N w t ω) ω) P := fun w t =>
    aemeasurable_eval_randomIndex (hAm w) (hN w t).aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hd ?_ fun t =>
    (((hAN true t).sub (hAN false t)).sub_const _).const_mul _
  refine hdiff.congr_left fun t => .of_forall fun ω => ?_
  simp only [Pi.sub_apply, smul_eq_mul, hmean]
  ring

end ExperimentLib.Statistics.Asymptotics
