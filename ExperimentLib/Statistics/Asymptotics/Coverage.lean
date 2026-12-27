module

public import ExperimentLib.Statistics.Asymptotics.AsymptoticallyLinear
public import ExperimentLib.Statistics.Asymptotics.InProbability
public import ExperimentLib.Statistics.Asymptotics.SampleMean
public import Mathlib.Probability.CDF

/-!
# Asymptotic coverage of studentized intervals

## Main results

* `tendsto_measure_of_agree`: events that agree off sets of vanishing probability.
* `tendsto_measure_abs_le`: `P(|T| ≤ z τ̂) → P(|N(0, 1)| ≤ z)` when `T ⇒ N(0, τ²)` and `τ̂ → τ > 0`.
* `gaussianReal_Icc_of_cdf`: the interval of the two-sided quantile has mass `1 - α`.
* `tendsto_coverage_of_tendstoInMeasure`, `tendsto_coverage_of_halfWidth_pos`: intervals that do not
  shrink have coverage tending to one or to zero.
* `tendsto_coverage`: `A ± z √(v̂ / t)` covers with probability tending to `1 - α`.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Theorem 7 and Equation (26).
-/

@[expose] public section

open scoped Topology ENNReal
open MeasureTheory ProbabilityTheory Finset Filter

namespace ExperimentLib.Statistics.Asymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- If [`P(Aₙ) → c`](hyp:hA) and [the events `Eₙ` agree with `Aₙ` off sets of vanishing
probability](hyp:hB,h), then [`P(Eₙ) → c`](goal). No measurability is needed. -/
lemma tendsto_measure_of_agree {A E B : ℕ → Set Ω} {c : ℝ≥0∞}
    (hA : Tendsto (fun n => P (A n)) atTop (𝓝 c)) (hB : Tendsto (fun n => P (B n)) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ ω ∉ B n, ω ∈ E n ↔ ω ∈ A n) :
    Tendsto (fun n => P (E n)) atTop (𝓝 c) := by
  have hup : Tendsto (fun n => P (A n) + P (B n)) atTop (𝓝 c) := by simpa using hA.add hB
  have hlo : Tendsto (fun n => P (A n) - P (B n)) atTop (𝓝 c) := by
    simpa using ENNReal.Tendsto.sub hA hB (Or.inr ENNReal.zero_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [h] with n hn
    rw [tsub_le_iff_right]
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le (E n) (B n))
    by_cases hb : ω ∈ B n
    · exact Or.inr hb
    · exact Or.inl ((hn ω hb).mpr hω)
  · filter_upwards [h] with n hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le (A n) (B n))
    by_cases hb : ω ∈ B n
    · exact Or.inr hb
    · exact Or.inl ((hn ω hb).mp hω)

/-- If [`T_K ⇒ N(0, τ²)`](hyp:hT) and [`τ̂_K → τ > 0` in probability](hyp:hτ,hτc), then
[`P(|T_K| ≤ z τ̂_K) → P(|N(0, 1)| ≤ z)`](goal). -/
lemma tendsto_measure_abs_le {T τhat : ℕ → Ω → ℝ} {τ z : ℝ} (hτ : 0 < τ)
    (hT : TendstoInDistribution T atTop (fun g : ℝ => τ * g) (fun _ => P) (gaussianReal 0 1))
    (hτm : ∀ K, AEMeasurable (τhat K) P) (hτc : TendstoInMeasure P τhat atTop fun _ => τ) :
    Tendsto (fun K => P {ω | |T K ω| ≤ z * τhat K ω}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have hg : Continuous fun p : ℝ × ℝ => |p.1| - z * p.2 := by fun_prop
  have hS := hT.continuous_comp_prodMk_of_tendstoInMeasure_const hg hτc hτm
  have hlim : (fun g : ℝ => |τ * g| - z * τ) ⁻¹' Set.Iic 0 = Set.Icc (-z) z := by
    ext g
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, sub_nonpos, abs_mul, abs_of_pos hτ]
    rw [mul_comm z τ, mul_le_mul_iff_right₀ hτ, abs_le]
  have hbd : (fun g : ℝ => |τ * g| - z * τ) ⁻¹' {0} ⊆ {z, -z} := by
    intro g hg0
    simp only [Set.mem_preimage, Set.mem_singleton_iff, abs_mul, abs_of_pos hτ] at hg0
    have : |g| = z := mul_left_cancel₀ hτ.ne' (by linarith)
    rcases abs_choice g with h | h
    · left; linarith
    · right; simp only [Set.mem_singleton_iff]; linarith
  have hmeas : Measurable fun g : ℝ => |τ * g| - z * τ := by fun_prop
  have hnull :
      ((gaussianReal 0 1).map fun g : ℝ => |τ * g| - z * τ) (frontier (Set.Iic 0)) = 0 := by
    rw [frontier_Iic, Measure.map_apply hmeas (measurableSet_singleton 0)]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_mono_null hbd ((Set.toFinite _).measure_zero _)
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hS.tendsto hnull
  change Tendsto (fun K => P.map (fun ω => |T K ω| - z * τhat K ω) (Set.Iic 0)) atTop
    (𝓝 ((gaussianReal 0 1).map (fun g : ℝ => |τ * g| - z * τ) (Set.Iic 0))) at h
  rw [Measure.map_apply hmeas measurableSet_Iic, hlim] at h
  refine h.congr fun K => ?_
  rw [Measure.map_apply_of_aemeasurable (hS.forall_aemeasurable K) measurableSet_Iic]
  congr 1
  ext ω
  simp

/-- If [`Φ(z) = 1 - α/2`](hyp:hz) with [`α < 1`](hyp:hα), then [`P(|N(0, 1)| ≤ z) = 1 - α`](goal).
-/
theorem gaussianReal_Icc_of_cdf {z α : ℝ} (hα : α < 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α := by
  have hna : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h1 : (gaussianReal 0 1).real (Set.Iic z) = 1 - α / 2 := by
    rw [← hz, ProbabilityTheory.cdf_eq_real]
  have h2 : (gaussianReal 0 1).real (Set.Iio (-z)) = α / 2 := by
    have h3 : (gaussianReal 0 1).real (Set.Iio (-z)) = (gaussianReal 0 1).real (Set.Ioi z) := by
      have h4 : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
        rw [gaussianReal_map_neg, neg_zero]
      conv_lhs => rw [← h4]
      rw [map_measureReal_apply measurable_neg measurableSet_Iio]
      congr 1
      ext x; simp
    rw [h3, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, h1]
    ring
  have hzz : -z ≤ z := by
    by_contra hcon
    push Not at hcon
    have h5 : (gaussianReal 0 1).real (Set.Iic z) ≤ (gaussianReal 0 1).real (Set.Iio (-z)) :=
      measureReal_mono (fun x hx => lt_of_le_of_lt hx hcon) (measure_ne_top _ _)
    linarith
  have e : Set.Icc (-z) z = Set.Iic z \ Set.Iio (-z) := by
    ext x; simp [and_comm]
  have hsub : Set.Iio (-z) ⊆ Set.Iic z := fun x hx => (le_of_lt hx).trans hzz
  rw [e, measureReal_sdiff hsub measurableSet_Iio, h1, h2]
  ring

/-- [The distribution function of a measure is continuous](goal) at [a point without
mass](hyp:h). -/
theorem continuousAt_measure_Iic {ρ : Measure ℝ} [IsFiniteMeasure ρ] {c : ℝ} (h : ρ {c} = 0) :
    ContinuousAt (fun r => ρ (Set.Iic r)) c := by
  have h1 : Tendsto (fun r => ρ (Set.Icc (c - |r - c|) (c + |r - c|))) (𝓝 c) (𝓝 0) := by
    have k1 := tendsto_measure_Icc_nhdsWithin_right ρ c
    rw [h] at k1
    refine k1.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun r => abs_nonneg _⟩)
    have : Continuous fun r : ℝ => |r - c| := by fun_prop
    simpa using this.tendsto c
  have hup := (tendsto_const_nhds (x := ρ (Set.Iic c))).add h1
  rw [add_zero] at hup
  have hlo : Tendsto (fun r => ρ (Set.Iic c) - ρ (Set.Icc (c - |r - c|) (c + |r - c|))) (𝓝 c)
      (𝓝 (ρ (Set.Iic c))) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := ρ (Set.Iic c))) h1
      (Or.inr ENNReal.zero_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun r => ?_) fun r => ?_
  · refine tsub_le_iff_right.mpr ((measure_mono fun y hy => ?_).trans (measure_union_le _ _))
    rcases le_or_gt y r with h2 | h2
    · exact Or.inl h2
    · have h3 : y ≤ c := hy
      have := neg_abs_le (r - c)
      exact Or.inr ⟨by linarith, by linarith [abs_nonneg (r - c)]⟩
  · refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
    rcases le_or_gt y c with h2 | h2
    · exact Or.inl h2
    · have h3 : y ≤ r := hy
      have := le_abs_self (r - c)
      exact Or.inr ⟨by linarith [abs_nonneg (r - c)], by linarith⟩

omit [IsProbabilityMeasure P] in
/-- **Random critical values.** If [`P(R_t ≤ c) → G c` for every constant `c`](hyp:hR), [`G` is
continuous at `c₀`](hyp:hG), and [`ĉ_t → c₀` in probability](hyp:hc), then
[`P(R_t ≤ ĉ_t) → G c₀`](goal). Neither `R` nor `ĉ` need be measurable. -/
theorem tendsto_measure_le_of_tendstoInMeasure {R c : ℕ → Ω → ℝ} {G : ℝ → ENNReal} {c₀ : ℝ}
    (hR : ∀ r, Tendsto (fun t => P {ω | R t ω ≤ r}) atTop (𝓝 (G r))) (hG : ContinuousAt G c₀)
    (hc : TendstoInMeasure P c atTop fun _ => c₀) :
    Tendsto (fun t => P {ω | R t ω ≤ c t ω}) atTop (𝓝 (G c₀)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff.mp (hG.eventually (lt_mem_nhds ha))
    have h2 := h1 (y := c₀ - ρ / 2) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hρ)]
      exact half_lt_self hρ)
    have h3 := tendstoInMeasure_iff_dist.mp hc _ (half_pos hρ)
    have h4 : Tendsto (fun t => P {ω | R t ω ≤ c₀ - ρ / 2} - P {ω | ρ / 2 ≤ dist (c t ω) c₀}) atTop
        (𝓝 (G (c₀ - ρ / 2))) := by
      simpa using ENNReal.Tendsto.sub (hR (c₀ - ρ / 2)) h3 (Or.inr ENNReal.zero_ne_top)
    filter_upwards [h4.eventually (lt_mem_nhds h2)] with t ht
    refine ht.trans_le (tsub_le_iff_right.mpr ?_)
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases h5 : ρ / 2 ≤ dist (c t ω) c₀
    · exact Or.inr h5
    · left
      rw [not_le, Real.dist_eq, abs_lt] at h5
      have h6 : R t ω ≤ c₀ - ρ / 2 := hω
      change R t ω ≤ c t ω
      linarith [h5.1]
  · intro a ha
    obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff.mp (hG.eventually (gt_mem_nhds ha))
    have h2 := h1 (y := c₀ + ρ / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hρ)]
      exact half_lt_self hρ)
    have h3 := (hR (c₀ + ρ / 2)).add (tendstoInMeasure_iff_dist.mp hc _ (half_pos hρ))
    rw [add_zero] at h3
    filter_upwards [h3.eventually (gt_mem_nhds h2)] with t ht
    refine lt_of_le_of_lt ?_ ht
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases h5 : ρ / 2 ≤ dist (c t ω) c₀
    · exact Or.inr h5
    · left
      rw [not_le, Real.dist_eq, abs_lt] at h5
      have h6 : R t ω ≤ c t ω := hω
      change R t ω ≤ c₀ + ρ / 2
      linarith [h5.2]

/-- **Asymptotic coverage.** Let [`√t (A t - a) ⇒ N(0, s²)` with `s > 0`](hyp:hs,hA) and [the
variance estimator `v̂ t → s²` in probability](hyp:hv), and let [`z` be the `1 - α/2` standard
normal quantile](hyp:hα,hz). Then [`A t ± z √(v̂ t) / √t` covers `a` with probability tending to
`1 - α`](goal). -/
theorem tendsto_coverage {A vhat : ℕ → Ω → ℝ} {a s z α : ℝ} (hs : 0 < s)
    (hA : TendstoInDistribution (fun (t : ℕ) ω => √t * (A t ω - a)) atTop id (fun _ => P)
      (gaussianReal 0 (s ^ 2).toNNReal))
    (hv : TendstoInMeasure P vhat atTop fun _ => s ^ 2)
    (hα : α < 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun t : ℕ => P.real {ω | a ∈ Set.Icc (A t ω - z * √(vhat t ω) / √t)
      (A t ω + z * √(vhat t ω) / √t)}) atTop (𝓝 (1 - α)) := by
  have hlaw : (gaussianReal 0 1).map (fun g : ℝ => s * g) = gaussianReal 0 (s ^ 2).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.coe_injective (by simp [Real.coe_toNNReal _ (sq_nonneg s)])
  have hT : TendstoInDistribution (fun (t : ℕ) ω => √t * (A t ω - a)) atTop (fun g : ℝ => s * g)
      (fun _ => P) (gaussianReal 0 1) := by
    refine ⟨hA.forall_aemeasurable, by fun_prop, ?_⟩
    convert hA.tendsto using 2
    exact ProbabilityMeasure.toMeasure_injective (by simpa using hlaw)
  have hsq : TendstoInMeasure P (fun t ω => √(vhat t ω)) atTop fun _ => s := by
    have := (TauCeti.tendstoInProbability_iff_tendstoInMeasure.mpr hv).continuousAt_comp
      (g := Real.sqrt) Real.continuous_sqrt.continuousAt
    rw [Real.sqrt_sq hs.le] at this
    exact TauCeti.tendstoInProbability_iff_tendstoInMeasure.mp this
  -- the limit of the probabilities for a fixed critical value
  have hna : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hR : ∀ r, Tendsto (fun t : ℕ => P {ω | |√t * (A t ω - a)| ≤ r}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-(r / s)) (r / s)))) := fun r => by
    have h1 := tendsto_measure_abs_le (z := r / s) hs hT (τhat := fun _ _ => s)
      (fun _ => aemeasurable_const) (tendstoInMeasure_of_tendsto_ae
        (fun _ => aestronglyMeasurable_const) (.of_forall fun _ => tendsto_const_nhds))
    simpa only [div_mul_cancel₀ _ hs.ne'] using h1
  have hG : ContinuousAt (fun r : ℝ => gaussianReal 0 1 (Set.Icc (-(r / s)) (r / s))) (z * s) := by
    have hm : Measurable fun g : ℝ => s * |g| := by fun_prop
    have k1 : ((gaussianReal 0 1).map fun g : ℝ => s * |g|) {z * s} = 0 := by
      rw [Measure.map_apply hm (measurableSet_singleton _)]
      refine measure_mono_null (t := {z, -z}) (fun g hg => ?_) ((Set.toFinite _).measure_zero _)
      have h2 : |g| = z := by
        have : s * |g| = z * s := hg
        exact mul_left_cancel₀ hs.ne' (by linarith)
      rcases abs_choice g with h3 | h3
      · left; linarith
      · right; rw [Set.mem_singleton_iff]; linarith
    have := Measure.isFiniteMeasure_map (gaussianReal 0 1) fun g : ℝ => s * |g|
    refine (continuousAt_measure_Iic k1).congr (.of_forall fun r => ?_)
    beta_reduce
    rw [Measure.map_apply hm measurableSet_Iic]
    congr 1
    ext g
    rw [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, ← abs_le, le_div_iff₀' hs]
  have hzs : TendstoInMeasure P (fun t ω => z * √(vhat t ω)) atTop fun _ => z * s := by
    have := (TauCeti.tendstoInProbability_iff_tendstoInMeasure.mpr hsq).continuousAt_comp
      (g := fun y => z * y) (by fun_prop)
    exact TauCeti.tendstoInProbability_iff_tendstoInMeasure.mp this
  have h1 := tendsto_measure_le_of_tendstoInMeasure hR hG hzs
  rw [mul_div_cancel_right₀ _ hs.ne'] at h1
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  rw [← gaussianReal_Icc_of_cdf hα hz]
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hr : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  simp only [Function.comp_apply, Measure.real]
  congr 2
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, abs_mul, abs_of_pos hr, Set.mem_Icc, mul_comm,
    ← le_div_iff₀ hr, abs_le]
  constructor <;> rintro ⟨k1, k2⟩ <;> constructor <;> linarith

/-- If [`X t → d` in probability](hyp:hX), then [`P(X t ≥ 0)` tends to one when `d > 0`](goal:1) and
[to zero when `d < 0`](goal:2). -/
theorem tendsto_prob_nonneg {X : ℕ → Ω → ℝ} {d : ℝ} (hX : TendstoInMeasure P X atTop fun _ => d) :
    (0 < d → Tendsto (fun t => P.real {ω | 0 ≤ X t ω}) atTop (𝓝 1)) ∧
      (d < 0 → Tendsto (fun t => P.real {ω | 0 ≤ X t ω}) atTop (𝓝 0)) := by
  constructor <;> intro hd
  · have h1 := tendsto_measure_of_agree (P := P) (A := fun _ => Set.univ) (c := 1)
      (E := fun t => {ω | 0 ≤ X t ω}) (by simp) (tendstoInMeasure_iff_dist.mp hX d hd)
      (.of_forall fun t ω hω => ?_)
    · exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
    · rw [Set.mem_ofPred_eq, not_le, Real.dist_eq, abs_lt] at hω
      exact ⟨fun _ => Set.mem_univ ω, fun _ => by rw [Set.mem_ofPred_eq]; linarith [hω.1]⟩
  · have h1 := tendsto_measure_of_agree (P := P) (A := fun _ => ∅) (c := 0)
      (E := fun t => {ω | 0 ≤ X t ω}) (by simp) (tendstoInMeasure_iff_dist.mp hX (-d) (by linarith))
      (.of_forall fun t ω hω => ?_)
    · exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    · rw [Set.mem_ofPred_eq, not_le, Real.dist_eq, abs_lt] at hω
      exact ⟨fun h => by rw [Set.mem_ofPred_eq] at h; linarith [hω.2], fun h => absurd h (by simp)⟩

/-- **Intervals that do not shrink.** Let [`A t → a`](hyp:hA) and [the half-widths `h t →
c`](hyp:hh) in probability. Then [`A t ± h t` covers `y` with probability tending to one if
`|a - y| < c`](goal:1), and [to zero if `|a - y| > c`](goal:2). -/
theorem tendsto_coverage_of_tendstoInMeasure {A h : ℕ → Ω → ℝ} {a c : ℝ}
    (hA : TendstoInMeasure P A atTop fun _ => a) (hh : TendstoInMeasure P h atTop fun _ => c)
    (y : ℝ) :
    (|a - y| < c → Tendsto (fun t : ℕ => P.real {ω | y ∈ Set.Icc (A t ω - h t ω)
      (A t ω + h t ω)}) atTop (𝓝 1)) ∧
    (c < |a - y| → Tendsto (fun t : ℕ => P.real {ω | y ∈ Set.Icc (A t ω - h t ω)
      (A t ω + h t ω)}) atTop (𝓝 0)) := by
  have h1 := tendsto_prob_nonneg (tendstoInMeasure_sub hh
    (tendstoInMeasure_comp hA (g := fun r => |r - y|) (by fun_prop)))
  have e : ∀ t, {ω | y ∈ Set.Icc (A t ω - h t ω) (A t ω + h t ω)} =
      {ω | 0 ≤ h t ω - |A t ω - y|} := fun t => by
    ext ω
    change y ∈ Set.Icc _ _ ↔ 0 ≤ h t ω - |A t ω - y|
    rw [sub_nonneg, abs_le, Set.mem_Icc]
    constructor <;> rintro ⟨k1, k2⟩ <;> constructor <;> linarith
  simp only [e]
  exact ⟨fun hy => h1.1 (by linarith), fun hy => h1.2 (by linarith)⟩

/-- **Intervals that do not shrink cover too often.** If [`A t → a` in probability](hyp:hA) and [the
half-widths converge to a positive constant](hyp:hc,hh), then [`A t ± h t` covers `a` with
probability tending to one](goal), whatever the nominal level. -/
theorem tendsto_coverage_of_halfWidth_pos {A h : ℕ → Ω → ℝ} {a c : ℝ}
    (hc : 0 < c) (hA : TendstoInMeasure P A atTop fun _ => a)
    (hh : TendstoInMeasure P h atTop fun _ => c) :
    Tendsto (fun t : ℕ => P.real {ω | a ∈ Set.Icc (A t ω - h t ω) (A t ω + h t ω)}) atTop
      (𝓝 1) :=
  (tendsto_coverage_of_tendstoInMeasure hA hh a).1 (by simpa using hc)

end ExperimentLib.Statistics.Asymptotics
