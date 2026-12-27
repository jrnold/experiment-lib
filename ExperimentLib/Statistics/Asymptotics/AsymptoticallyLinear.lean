module

public import ExperimentLib.Statistics.Asymptotics.BoundedInProbability
public import ExperimentLib.Statistics.Asymptotics.InProbability
public import Mathlib.Probability.CentralLimitTheorem

/-!
# Asymptotically linear estimators

An estimator is asymptotically linear when `√t (A t - a)` is `t^{-1/2}` times a sum of independent
mean-zero terms, up to an error that converges to zero in probability. The terms are values of the
influence function at the data.

## Main definitions

* `IsAsymptoticallyLinear P A a X`: the expansion with terms `X`.

## Main results

* `boundedInProbability_iff_along`: this library's and TauCeti's notions agree.
* `IsAsymptoticallyLinear.comp_hasFDerivAt`: the delta method.
* `IsAsymptoticallyLinear.tendstoInDistribution`: the central limit theorem for a real estimator.
* `IsAsymptoticallyLinear.tendstoInDistribution_multivariate`: the same for a vector.

## Relation to Causalean

`Causalean.Stat.IsAsymLinear` and `IsAsymLinearVec` state the same expansion for an influence
function applied to a bundled i.i.d. sample, with its mean and second moment as fields. Here the
terms are any random vectors, so the delta method, the change on events of vanishing probability,
and evaluation at a random sample size need no moment or sampling hypothesis. The remainder is
Mathlib's `TendstoInMeasure`.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Theorem 10.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology

@[expose] public section

namespace ExperimentLib.Statistics.Asymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Algebra of `o_P(1)` and `O_P(1)` -/

omit [NormedSpace ℝ E] in
/-- [The library's and TauCeti's definitions of boundedness in probability agree](goal). -/
theorem boundedInProbability_iff_along [IsFiniteMeasure P] {U : ℕ → Ω → E} :
    BoundedInProbability P U ↔ TauCeti.IsBoundedInProbabilityAlong (fun _ => P) U atTop := by
  have h : ∀ (δ : ℝ), 0 < δ → ∀ s : Set Ω, P s ≤ ENNReal.ofReal δ ↔ P.real s ≤ δ := fun δ hδ s => by
    rw [← ofReal_measureReal, ENNReal.ofReal_le_ofReal_iff hδ.le]
  rw [TauCeti.isBoundedInProbabilityAlong_iff]
  constructor
  · intro hU δ hδ
    obtain ⟨M, hM, h1⟩ := hU δ hδ
    exact ⟨M, hM, h1.mono fun t ht => (h δ hδ _).mp ht⟩
  · intro hU δ hδ
    obtain ⟨M, hM, h1⟩ := hU δ hδ
    exact ⟨M, hM, h1.mono fun t ht => (h δ hδ _).mpr ht⟩

omit [NormedSpace ℝ E] in
theorem BoundedInProbability.add [IsFiniteMeasure P] {U W : ℕ → Ω → E}
    (hU : BoundedInProbability P U) (hW : BoundedInProbability P W) :
    BoundedInProbability P fun t ω => U t ω + W t ω :=
  boundedInProbability_iff_along.mpr
    ((boundedInProbability_iff_along.mp hU).add (boundedInProbability_iff_along.mp hW))

omit [NormedSpace ℝ E] in
theorem BoundedInProbability.of_tendstoInMeasure [IsFiniteMeasure P] {U : ℕ → Ω → E} {c : E}
    (h : TendstoInMeasure P U atTop fun _ => c) : BoundedInProbability P U :=
  boundedInProbability_iff_along.mpr
    (TauCeti.tendstoInProbability_iff_tendstoInMeasure.mpr h).isBoundedInProbabilityAlong

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- [A bound by a multiple of the norm](hyp:h) [preserves boundedness in probability](goal). -/
theorem BoundedInProbability.of_norm_le {U : ℕ → Ω → E} {W : ℕ → Ω → F} {C : ℝ}
    (hU : BoundedInProbability P U) (h : ∀ t ω, ‖W t ω‖ ≤ C * ‖U t ω‖) :
    BoundedInProbability P W := by
  intro δ hδ
  obtain ⟨M, hM, h1⟩ := hU δ hδ
  refine ⟨(|C| + 1) * M, by positivity, h1.mono fun t ht => (measure_mono fun ω hω => ?_).trans ht⟩
  rw [Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  have h2 : C * ‖U t ω‖ ≤ (|C| + 1) * M := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg (U t ω))
    nlinarith [abs_nonneg C, norm_nonneg (U t ω), not_lt.mp hcon]
  linarith [h t ω]

theorem BoundedInProbability.clm {U : ℕ → Ω → E} (hU : BoundedInProbability P U) (L : E →L[ℝ] F) :
    BoundedInProbability P fun t ω => L (U t ω) :=
  hU.of_norm_le fun _ _ => L.le_opNorm _

/-- [Deterministic factors that tend to zero](hyp:hc) [send a sequence bounded in probability to
zero](goal). -/
theorem BoundedInProbability.tendstoInMeasure_smul {U : ℕ → Ω → E} (hU : BoundedInProbability P U)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    TendstoInMeasure P (fun t ω => c t • U t ω) atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨r, -, hr0, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  obtain ⟨M, hM, hMU⟩ := hU r (ENNReal.ofReal_pos.mp hr0)
  have h1 : Tendsto (fun t => ‖c t‖) atTop (𝓝 0) := by simpa using hc.norm
  filter_upwards [hMU, h1.eventually_lt_const (div_pos hε hM)] with t h2 h3
  refine (measure_mono fun ω hω => ?_).trans (h2.trans hrδ.le)
  rw [Set.mem_ofPred_eq, dist_zero_right, norm_smul] at hω
  rw [Set.mem_ofPred_eq]
  by_contra hcon
  rw [lt_div_iff₀ hM] at h3
  nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hcon) (norm_nonneg (c t))]

/-- [`O_P(1) · o_P(1) = o_P(1)`](goal). -/
theorem BoundedInProbability.smul_tendstoInMeasure_zero [IsFiniteMeasure P] {U : ℕ → Ω → ℝ}
    {W : ℕ → Ω → E} (hU : BoundedInProbability P U) (hW : TendstoInMeasure P W atTop fun _ => 0) :
    TendstoInMeasure P (fun t ω => U t ω • W t ω) atTop fun _ => 0 :=
  TauCeti.tendstoInProbability_iff_tendstoInMeasure.mp
    ((boundedInProbability_iff_along.mp hU).smul_tendstoInProbability_zero
      (TauCeti.tendstoInProbability_iff_tendstoInMeasure.mpr hW))

omit [NormedSpace ℝ E] in
/-- [Changing a sequence on events of vanishing probability](hyp:h) [keeps it bounded in
probability](goal). -/
theorem BoundedInProbability.congr {U W : ℕ → Ω → E} (hU : BoundedInProbability P U)
    (h : Tendsto (fun t => P {ω | W t ω ≠ U t ω}) atTop (𝓝 0)) : BoundedInProbability P W := by
  intro δ hδ
  obtain ⟨M, hM, h1⟩ := hU (δ / 2) (half_pos hδ)
  refine ⟨M, hM, ?_⟩
  filter_upwards [h1, h.eventually_le_const (ENNReal.ofReal_pos.mpr (half_pos hδ))] with t h2 h3
  calc P {ω | M < ‖W t ω‖} ≤ P ({ω | M < ‖U t ω‖} ∪ {ω | W t ω ≠ U t ω}) := by
        refine measure_mono fun ω hω => ?_
        by_cases h4 : W t ω = U t ω
        · left; rwa [Set.mem_ofPred_eq, ← h4]
        · exact Or.inr h4
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
        (measure_union_le _ _).trans (add_le_add h2 h3)
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

section Zero

variable {α : Type*} {l : Filter α}

omit [NormedSpace ℝ E] in
theorem tendstoInMeasure_add {X Y : α → Ω → E} {a b : E}
    (hX : TendstoInMeasure P X l fun _ => a) (hY : TendstoInMeasure P Y l fun _ => b) :
    TendstoInMeasure P (fun t ω => X t ω + Y t ω) l fun _ => a + b :=
  TauCeti.tendstoInProbability_iff_tendstoInMeasure.mp
    ((TauCeti.tendstoInProbability_iff_tendstoInMeasure.mpr hX).add
      (TauCeti.tendstoInProbability_iff_tendstoInMeasure.mpr hY))

/-- **Continuous mapping at a constant**, without measurability. -/
theorem tendstoInMeasure_comp {S T : Type*} [PseudoMetricSpace S] [PseudoMetricSpace T]
    {X : α → Ω → S} {a : S} (hX : TendstoInMeasure P X l fun _ => a) {g : S → T}
    (hg : ContinuousAt g a) : TendstoInMeasure P (fun t ω => g (X t ω)) l fun _ => g a :=
  TauCeti.tendstoInProbability_iff_tendstoInMeasure.mp
    ((TauCeti.tendstoInProbability_iff_tendstoInMeasure.mpr hX).continuousAt_comp hg)

omit [NormedSpace ℝ E] in
theorem tendstoInMeasure_sub {X Y : α → Ω → E} {a b : E}
    (hX : TendstoInMeasure P X l fun _ => a) (hY : TendstoInMeasure P Y l fun _ => b) :
    TendstoInMeasure P (fun t ω => X t ω - Y t ω) l fun _ => a - b := by
  simpa only [sub_eq_add_neg] using
    tendstoInMeasure_add hX (tendstoInMeasure_comp hY continuous_neg.continuousAt)

theorem tendstoInMeasure_pi_iff {κ : Type*} [Fintype κ] {S : κ → Type*}
    [∀ j, PseudoMetricSpace (S j)] {X : α → Ω → ∀ j, S j} {c : ∀ j, S j} :
    TendstoInMeasure P X l (fun _ => c) ↔
      ∀ j, TendstoInMeasure P (fun t ω => X t ω j) l fun _ => c j := by
  simp only [← TauCeti.tendstoInProbability_iff_tendstoInMeasure]
  exact TauCeti.tendstoInProbability_pi_iff

omit [NormedSpace ℝ E] in
theorem tendstoInMeasure_sum {κ : Type*} [Fintype κ] {X : κ → α → Ω → E} {c : κ → E}
    (h : ∀ j, TendstoInMeasure P (X j) l fun _ => c j) :
    TendstoInMeasure P (fun t ω => ∑ j, X j t ω) l fun _ => ∑ j, c j :=
  tendstoInMeasure_comp (X := fun t ω j => X j t ω) (a := c) (tendstoInMeasure_pi_iff.mpr h)
    (g := fun y : κ → E => ∑ j, y j)
    (by fun_prop : Continuous fun y : κ → E => ∑ j, y j).continuousAt

theorem tendstoInMeasure_prodMk {S T : Type*} [PseudoMetricSpace S] [PseudoMetricSpace T]
    {X : α → Ω → S} {Y : α → Ω → T} {a : S} {b : T}
    (hX : TendstoInMeasure P X l fun _ => a) (hY : TendstoInMeasure P Y l fun _ => b) :
    TendstoInMeasure P (fun t ω => (X t ω, Y t ω)) l fun _ => (a, b) :=
  TauCeti.tendstoInProbability_iff_tendstoInMeasure.mp
    ((TauCeti.tendstoInProbability_iff_tendstoInMeasure.mpr hX).prodMk
      (TauCeti.tendstoInProbability_iff_tendstoInMeasure.mpr hY))

omit [NormedSpace ℝ E] in
theorem tendstoInMeasure_const {c : α → E} {a : E} (h : Tendsto c l (𝓝 a)) :
    TendstoInMeasure P (fun t _ => c t) l fun _ => a := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with t ht
  simp [ht.not_ge]

omit [NormedSpace ℝ E] in
/-- If [`R → 0` in probability](hyp:hR) and [`‖X‖ ≤ R` off events of vanishing
probability](hyp:h), then [`X → 0` in probability](goal). -/
theorem tendstoInMeasure_zero_of_norm_le {X : α → Ω → E} {R : α → Ω → ℝ}
    (hR : TendstoInMeasure P R l fun _ => 0)
    (h : Tendsto (fun a => P {ω | ¬ ‖X a ω‖ ≤ R a ω}) l (𝓝 0)) :
    TendstoInMeasure P X l fun _ => 0 := by
  refine tendstoInMeasure_of_dist_le' (tendstoInMeasure_const tendsto_const_nhds) hR ?_
  simpa only [dist_zero_right] using h

/-- [Convergence in probability to `a`](hyp:hX) puts the sequence [in any neighborhood of
`a`](hyp:hU) [with probability tending to one](goal). -/
theorem tendsto_prob_notMem {S : Type*} [PseudoMetricSpace S] {X : α → Ω → S} {a : S}
    (hX : TendstoInMeasure P X l fun _ => a) {U : Set S} (hU : U ∈ 𝓝 a) :
    Tendsto (fun t => P {ω | X t ω ∉ U}) l (𝓝 0) := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_dist.mp hX ρ hρ) (fun _ => bot_le) fun t => measure_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  exact not_lt.mp fun h => hω (hρU h)

end Zero

/-! ### The expansion -/

/-- **Asymptotic linearity.** [`√t (A t - a) = t^{-1/2} ∑_{τ < t} X τ + o_P(1)`](goal). -/
def IsAsymptoticallyLinear (P : Measure Ω) (A : ℕ → Ω → E) (a : E) (X : ℕ → Ω → E) : Prop :=
  TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) • (A t ω - a) - (√(t : ℝ))⁻¹ • ∑ τ ∈ range t, X τ ω)
    atTop fun _ => 0

namespace IsAsymptoticallyLinear

variable {A : ℕ → Ω → E} {a : E} {X : ℕ → Ω → E}

theorem boundedInProbability [IsFiniteMeasure P] (h : IsAsymptoticallyLinear P A a X)
    (hX : BoundedInProbability P fun (t : ℕ) ω => (√(t : ℝ))⁻¹ • ∑ τ ∈ range t, X τ ω) :
    BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (A t ω - a) := by
  simpa using (BoundedInProbability.of_tendstoInMeasure h).add hX

/-- **Delta method.** If [`√t (A t - a)` is bounded in probability](hyp:hA) and [`g` has derivative
`L` at `a`](hyp:hg), then [`g (A t)` is asymptotically linear with terms `L (X τ)`](goal). -/
theorem comp_hasFDerivAt (h : IsAsymptoticallyLinear P A a X)
    (hA : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (A t ω - a)) {g : E → F}
    {L : E →L[ℝ] F} (hg : HasFDerivAt g L a) :
    IsAsymptoticallyLinear P (fun t ω => g (A t ω)) (g a) fun τ ω => L (X τ ω) := by
  have h1 := hA.tendstoInMeasure_sqrt_smul_sub_fderiv hg
  have h2 := tendstoInMeasure_comp h L.continuous.continuousAt
  rw [map_zero] at h2
  have h3 := tendstoInMeasure_add h1 h2
  rw [add_zero] at h3
  unfold IsAsymptoticallyLinear
  refine h3.congr_left fun t => .of_forall fun ω => ?_
  simp only [map_sub, map_smul, map_sum]
  abel

/-- [Changing an estimator on events of vanishing probability](hyp:hB) [keeps the expansion](goal).
-/
theorem congr (h : IsAsymptoticallyLinear P A a X) {B : ℕ → Ω → E}
    (hB : Tendsto (fun t => P {ω | B t ω ≠ A t ω}) atTop (𝓝 0)) :
    IsAsymptoticallyLinear P B a X := by
  refine tendstoInMeasure_congr_of_tendsto_measure h ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ => bot_le)
    fun t => measure_mono fun ω hω hBA => hω ?_
  simp only [hBA]

/-- **Central limit theorem for a real estimator.** For [an asymptotically linear
estimator](hyp:h) with [independent, identically distributed, square-integrable, mean-zero
terms](hyp:hX,hi,hd,h0), [`√t (A t - a)` converges in distribution to `N(0, Var X)`](goal). -/
theorem tendstoInDistribution [IsProbabilityMeasure P] {A X : ℕ → Ω → ℝ} {a : ℝ}
    (h : IsAsymptoticallyLinear P A a X) (hA : ∀ t ≠ 0, AEMeasurable (A t) P)
    (hX : MemLp (X 0) 2 P)
    (hi : iIndepFun X P) (hd : ∀ τ, IdentDistrib (X τ) (X 0) P P) (h0 : ∫ ω, X 0 ω ∂P = 0) :
    TendstoInDistribution (fun (t : ℕ) ω => √t * (A t ω - a)) atTop id (fun _ => P)
      (gaussianReal 0 Var[X 0; P].toNNReal) := by
  have h1 := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (HasLaw.id (μ := gaussianReal 0 Var[X 0; P].toNNReal)) hX hi hd
  simp only [h0, mul_zero, sub_zero] at h1
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 h fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, aemeasurable_const]
  · exact ((hA t ht).sub_const _).const_mul _

/-- **Central limit theorem for a vector.** The same for [an asymptotically linear
vector](hyp:h): [`√t (A t - a)` converges in distribution to `N(0, S)`](goal) with [`S` the matrix
of second moments of the terms](hyp:hS). -/
theorem tendstoInDistribution_multivariate [IsProbabilityMeasure P] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {A X : ℕ → Ω → κ → ℝ} {a : κ → ℝ} (h : IsAsymptoticallyLinear P A a X)
    (hA : ∀ t ≠ 0, AEMeasurable (A t) P) (hX : ∀ i, MemLp (fun ω => X 0 ω i) 2 P)
    (hi : iIndepFun X P) (hd : ∀ τ, IdentDistrib (X τ) (X 0) P P)
    (h0 : ∀ i, ∫ ω, X 0 ω i ∂P = 0) {S : Matrix κ κ ℝ}
    (hS : ∀ i j, ∫ ω, X 0 ω i * X 0 ω j ∂P = S i j) :
    TendstoInDistribution (fun (t : ℕ) ω => WithLp.toLp 2 (√(t : ℝ) • (A t ω - a))) atTop id
      (fun _ => P) (multivariateGaussian 0 S) := by
  have hL : Continuous (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ) := PiLp.continuous_toLp 2 _
  have hY : ∀ i, MemLp (fun ω => (WithLp.toLp 2 (X 0 ω) : EuclideanSpace ℝ κ) i) 2 P := hX
  have hY2 : MemLp (fun ω => (WithLp.toLp 2 (X 0 ω) : EuclideanSpace ℝ κ)) 2 P :=
    MemLp.of_eval_piLp hY
  have h1 := tendstoInDistribution_inv_sqrt_smul_sum (P := P)
    (X := fun τ ω => (WithLp.toLp 2 (X τ ω) : EuclideanSpace ℝ κ)) (S := S)
    (HasLaw.id (μ := multivariateGaussian 0 S))
    (by
      ext i
      rw [eval_integral_piLp fun i => (hY i).integrable one_le_two]
      exact h0 i)
    (fun i j => by
      rw [covariance_eq_sub (hY i) (hY j)]
      simp only [h0, mul_zero, sub_zero]
      exact hS i j)
    hY2 (hi.comp (fun _ => WithLp.toLp 2) fun _ => hL.measurable)
    fun τ => (hd τ).comp hL.measurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ fun t =>
    hL.measurable.comp_aemeasurable ?_
  rotate_left
  · rcases eq_or_ne t 0 with rfl | ht
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_smul, aemeasurable_const]
    · exact ((hA t ht).sub_const a).const_smul √(t : ℝ)
  have h2 := tendstoInMeasure_comp h (g := (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ))
    hL.continuousAt
  refine h2.congr_left fun t => .of_forall fun ω => ?_
  simp [WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_sum]

end IsAsymptoticallyLinear

end ExperimentLib.Statistics.Asymptotics
