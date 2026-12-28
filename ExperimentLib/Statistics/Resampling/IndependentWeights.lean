module

public import ExperimentLib.Economics.Market.SampleLimit
public import ExperimentLib.Statistics.Resampling.ExchangeableWeights
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Normalized independent bootstrap weights

Draw `w 1, ..., w t` independently from a law `ρ` on `[0, ∞)` and use the weights
`W τ = w τ / w̄`, where `w̄` is their average. These are exchangeable bootstrap weights with
`c² = Var w / (E w)²`, and a `p`-th moment of `ρ` bounds the `p`-th moments of `W` uniformly in `t`.

If `ρ` gives positive mass to `0`, then `w̄ = 0` has positive probability for every `t` and the
ratio is not defined. We set `W = 1` there; the probability of this event tends to zero.

## Main definitions

* `normalizeWeights`: `w ↦ w / w̄`, with value `1` when the weights sum to zero.
* `independentWeights ρ`: the laws of the normalized weights.

## Main results

* `isExchangeableWeights_independent`: the conditions on the weights.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Example 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace ExperimentLib.Statistics.Resampling

open ExperimentLib.Economics

/-- The [weights divided by their average](goal), or `1` when they sum to zero. -/
noncomputable def normalizeWeights {t : ℕ} (w : Fin t → ℝ) (τ : Fin t) : ℝ :=
  if ∑ σ, w σ = 0 then 1 else w τ / ((t : ℝ)⁻¹ * ∑ σ, w σ)

/-- The [law of normalized independent weights](goal) drawn from `ρ`. -/
noncomputable def independentWeights (ρ : Measure ℝ) (t : ℕ) : Measure (Fin t → ℝ) :=
  (Measure.pi fun _ : Fin t => ρ).map normalizeWeights

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {t : ℕ}

theorem measurable_normalizeWeights : Measurable (normalizeWeights (t := t)) := by
  refine Measurable.of_eval fun τ => ?_
  have hs : Measurable fun w : Fin t → ℝ => ∑ σ, w σ := by fun_prop
  exact Measurable.ite (measurableSet_eq_fun hs measurable_const) measurable_const
    ((measurable_pi_apply τ).div (hs.const_mul _))

instance : IsProbabilityMeasure (independentWeights ρ t) :=
  (Measure.isProbabilityMeasure_map_iff measurable_normalizeWeights.aemeasurable).mpr
    inferInstance

theorem ae_pi_nonneg (h0 : ∀ᵐ x ∂ρ, 0 ≤ x) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin t => ρ), ∀ τ, 0 ≤ w τ :=
  ae_all_iff.mpr fun τ =>
    (measurePreserving_eval (fun _ : Fin t => ρ) τ).quasiMeasurePreserving.ae h0

theorem normalizeWeights_mem {w : Fin t → ℝ} (h : ∀ τ, 0 ≤ w τ) (τ : Fin t) :
    0 ≤ normalizeWeights w τ ∧ normalizeWeights w τ ≤ t := by
  have ht : (0 : ℝ) < t := Nat.cast_pos.mpr τ.pos
  have hs : 0 ≤ ∑ σ, w σ := Finset.sum_nonneg fun σ _ => h σ
  rw [normalizeWeights]
  split_ifs with h0
  · exact ⟨zero_le_one, by exact_mod_cast τ.pos⟩
  · have hs' : 0 < ∑ σ, w σ := lt_of_le_of_ne hs (Ne.symm h0)
    have h1 : w τ ≤ ∑ σ, w σ := Finset.single_le_sum (fun σ _ => h σ) (Finset.mem_univ τ)
    refine ⟨div_nonneg (h τ) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity), ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    exact h1

theorem sum_normalizeWeights (w : Fin t → ℝ) : ∑ τ, normalizeWeights w τ = t := by
  by_cases h0 : ∑ σ, w σ = 0
  · simp [normalizeWeights, h0]
  · have ht : (t : ℝ) ≠ 0 := by
      rintro h
      have : t = 0 := by exact_mod_cast h
      subst this
      simp at h0
    simp only [normalizeWeights, ite_eq_right h0, ← Finset.sum_div]
    field_simp

theorem normalizeWeights_comp (w : Fin t → ℝ) (σ : Equiv.Perm (Fin t)) :
    normalizeWeights (w ∘ σ) = normalizeWeights w ∘ σ := by
  funext τ
  have : ∑ τ, w (σ τ) = ∑ τ, w τ := Equiv.sum_comp σ w
  simp only [normalizeWeights, Function.comp_apply, this]

theorem independentWeights_exchangeable (σ : Equiv.Perm (Fin t)) :
    (independentWeights ρ t).map (fun w => w ∘ σ) = independentWeights ρ t := by
  have hm : Measurable fun w : Fin t → ℝ => w ∘ σ := by unfold Function.comp; fun_prop
  rw [independentWeights, Measure.map_map hm measurable_normalizeWeights]
  have h1 : (fun w : Fin t → ℝ => w ∘ σ) ∘ normalizeWeights =
      normalizeWeights ∘ fun w => w ∘ σ := funext fun w => (normalizeWeights_comp w σ).symm
  rw [h1, ← Measure.map_map measurable_normalizeWeights hm]
  congr 1
  refine Measure.pi_eq (fun s hs => ?_) |>.symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h2 : (fun w : Fin t → ℝ => w ∘ σ) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun τ => s (σ.symm τ) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    exact ⟨fun h τ => by simpa using h (σ.symm τ), fun h τ => by simpa using h (σ τ)⟩
  rw [h2, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm fun τ => ρ (s τ)

/-- [The average of nonnegative independent draws falls below half its mean with exponentially small
probability](goal). -/
theorem exists_measureReal_average_lt (h0 : ∀ᵐ x ∂ρ, 0 ≤ x) (hi : Integrable id ρ)
    (hm : 0 < ∫ x, x ∂ρ) :
    ∃ κ > 0, ∀ t : ℕ, t ≠ 0 → (Measure.pi fun _ : Fin t => ρ).real
      {w | (t : ℝ)⁻¹ * ∑ τ, w τ < (∫ x, x ∂ρ) / 2} ≤ Real.exp (-(κ * t)) := by
  set m := ∫ x, x ∂ρ with hmdef
  -- a truncation level that keeps most of the mean
  have hlim : Tendsto (fun M : ℕ => ∫ x, max 0 (min x M) ∂ρ) atTop (𝓝 m) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |x|) (fun M => by fun_prop)
      hi.abs (fun M => .of_forall fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg x) ((min_le_left _ _).trans (le_abs_self x))
    · filter_upwards [h0] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈x⌉₊] with M hM
      rw [min_eq_left ((Nat.le_ceil x).trans (Nat.cast_le.mpr hM)), max_eq_right hx]
  obtain ⟨M, hM, hM0⟩ := ((hlim.eventually_const_lt (show 3 * m / 4 < m by linarith)).and
    (eventually_gt_atTop 0)).exists
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM0
  refine ⟨2 * (m / 4) ^ 2 / (M : ℝ) ^ 2, by positivity, fun t ht => ?_⟩
  have : NeZero t := ⟨ht⟩
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  have hS : IsIIDSample (Measure.pi fun _ : Fin t => ρ) ρ fun τ (s : Fin t → ℝ) => s τ :=
    isIIDSample_pi
  have h1 := hS.measureReal_le (g := fun x : ℝ => -max 0 (min x (M : ℝ))) (a := -(M : ℝ))
    (b := 0) (r := m / 4) (by fun_prop) (by linarith)
    (fun x => by
      have k1 : max 0 (min x (M : ℝ)) ≤ M := max_le hM'.le (min_le_right _ _)
      have k2 : 0 ≤ max 0 (min x (M : ℝ)) := le_max_left _ _
      constructor <;> linarith) (by linarith)
  have h2 : -2 * t * (m / 4) ^ 2 / (0 - -(M : ℝ)) ^ 2 = -(2 * (m / 4) ^ 2 / (M : ℝ) ^ 2 * t) := by
    rw [zero_sub, neg_neg]; ring
  rw [h2] at h1
  refine le_trans ?_ h1
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_pi_nonneg (t := t) h0] with w hw hlt
  have hlt' : (t : ℝ)⁻¹ * ∑ τ, w τ < m / 2 := hlt
  change m / 4 ≤ (t : ℝ)⁻¹ * ∑ τ, -max 0 (min (w τ) M) - ∫ x, -max 0 (min x M) ∂ρ
  rw [integral_neg, Finset.sum_neg_distrib, mul_neg]
  have h3 : ∑ τ, max 0 (min (w τ) M) ≤ ∑ τ, w τ := Finset.sum_le_sum fun τ _ =>
    max_le (hw τ) (min_le_left _ _)
  have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr ht0.le)
  linarith

/-- [A `p`-th moment of `ρ` bounds the `p`-th moments of the normalized weights, uniformly in
`t`](goal). -/
theorem hasUniformWeightMoment_independent (h0 : ∀ᵐ x ∂ρ, 0 ≤ x) (hi : Integrable id ρ)
    (hm : 0 < ∫ x, x ∂ρ) {p : ℝ} (hp : 0 < p) (hmp : Integrable (fun x => |x| ^ p) ρ) :
    HasUniformWeightMoment (independentWeights ρ) p := by
  obtain ⟨κ, hκ, hexp⟩ := exists_measureReal_average_lt h0 hi hm
  set m := ∫ x, x ∂ρ
  have hlim : Tendsto (fun t : ℕ => (t : ℝ) ^ p * Real.exp (-(κ * t))) atTop (𝓝 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p κ hκ).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  obtain ⟨B, hB⟩ := hlim.bddAbove_range
  have hB' : ∀ t : ℕ, (t : ℝ) ^ p * Real.exp (-(κ * t)) ≤ B := fun t => hB ⟨t, rfl⟩
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB' 0)
  set J := ∫ x, |x| ^ p ∂ρ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun x => by positivity
  refine ⟨(2 / m) ^ p * J + B, fun t τ => ?_⟩
  have ht : t ≠ 0 := τ.pos.ne'
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr τ.pos
  set π := Measure.pi fun _ : Fin t => ρ
  set A : Set (Fin t → ℝ) := {w | (t : ℝ)⁻¹ * ∑ τ, w τ < m / 2} with hA
  have hAm : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  rw [independentWeights, lintegral_map (by fun_prop) measurable_normalizeWeights]
  have h1 : ∀ᵐ w ∂π, ENNReal.ofReal (|normalizeWeights w τ| ^ p) ≤
      ENNReal.ofReal ((2 / m) ^ p * |w τ| ^ p) +
        A.indicator (fun _ => ENNReal.ofReal ((t : ℝ) ^ p)) w := by
    filter_upwards [ae_pi_nonneg (t := t) h0] with w hw
    obtain ⟨k1, k2⟩ := normalizeWeights_mem hw τ
    by_cases hwA : w ∈ A
    · rw [Set.indicator_of_mem hwA]
      refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
      rw [abs_of_nonneg k1]
      exact Real.rpow_le_rpow k1 k2 hp.le
    · rw [Set.indicator_of_notMem hwA, add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : m / 2 ≤ (t : ℝ)⁻¹ * ∑ τ, w τ := not_lt.mp hwA
      have h3 : ∑ τ, w τ ≠ 0 := fun h => by rw [h, mul_zero] at h2; linarith
      rw [← Real.mul_rpow (by positivity) (abs_nonneg _), abs_of_nonneg k1, abs_of_nonneg (hw τ)]
      refine Real.rpow_le_rpow k1 ?_ hp.le
      rw [normalizeWeights, ite_eq_right h3]
      calc w τ / ((t : ℝ)⁻¹ * ∑ σ, w σ) ≤ w τ / (m / 2) :=
            div_le_div_of_nonneg_left (hw τ) (by positivity) h2
        _ = 2 / m * w τ := by field_simp
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_add_right _ (measurable_const.indicator hAm), lintegral_indicator_const hAm]
  have h2 : ∫⁻ w, ENNReal.ofReal ((2 / m) ^ p * |w τ| ^ p) ∂π =
      ENNReal.ofReal ((2 / m) ^ p * J) := by
    rw [hJ, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hmp.const_mul _)
      (.of_forall fun x => by positivity)]
    exact (measurePreserving_eval (fun _ : Fin t => ρ) τ).lintegral_comp
      (f := fun x => ENNReal.ofReal ((2 / m) ^ p * |x| ^ p)) (by fun_prop)
  rw [h2, ENNReal.ofReal_add (by positivity) hB0]
  gcongr
  rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hB' t))
  exact mul_le_mul_of_nonneg_left (hexp t ht) (by positivity)

/-- [The average squared deviation of the normalized weights](goal), off the event of a zero sum. -/
theorem normalizeWeights_var {w : Fin t → ℝ} (h : (t : ℝ)⁻¹ * ∑ τ, w τ ≠ 0) :
    (t : ℝ)⁻¹ * ∑ τ, (normalizeWeights w τ - 1) ^ 2 =
      ((t : ℝ)⁻¹ * ∑ τ, w τ ^ 2) / ((t : ℝ)⁻¹ * ∑ τ, w τ) ^ 2 - 1 := by
  have h3 : ∑ τ, w τ ≠ 0 := right_ne_zero_of_mul h
  have ht : (t : ℝ) ≠ 0 := fun h0 => left_ne_zero_of_mul h (by rw [h0, inv_zero])
  set a := (t : ℝ)⁻¹ * ∑ τ, w τ with ha
  have h4 : ∑ τ, w τ = t * a := by rw [ha]; field_simp
  have h5 : ∀ τ, (normalizeWeights w τ - 1) ^ 2 = w τ ^ 2 / a ^ 2 - 2 * (w τ / a) + 1 := fun τ => by
    rw [normalizeWeights, ite_eq_right h3, ← ha]; ring
  simp only [h5, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **Example 4 of Liao and Kroer.** Let `ρ` be [a law on `[0, ∞)`](hyp:h0) with [a finite moment of
order `2 + ε`](hyp:hε,hmp) and [positive variance](hyp:hvar). Then [the normalized independent
weights are exchangeable bootstrap weights with `c² = Var w / (E w)²`, and their moments of order
`2 + ε` are bounded over `t`](goal). -/
theorem isExchangeableWeights_independent (h0 : ∀ᵐ x ∂ρ, 0 ≤ x) {ε : ℝ} (hε : 0 < ε)
    (hmp : Integrable (fun x => |x| ^ (2 + ε)) ρ) (hvar : 0 < Var[id; ρ]) :
    IsExchangeableWeights (independentWeights ρ) √(Var[id; ρ] / (∫ x, x ∂ρ) ^ 2) ∧
      HasUniformWeightMoment (independentWeights ρ) (2 + ε) := by
  have hL2 : MemLp id 2 ρ := by
    have h1 : MemLp id (ENNReal.ofReal (2 + ε)) ρ := by
      refine (integrable_norm_rpow_iff aestronglyMeasurable_id
        (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top).mp ?_
      rw [ENNReal.toReal_ofReal (by linarith)]
      exact hmp
    refine h1.mono_exponent ?_
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hi : Integrable id ρ := hL2.integrable one_le_two
  have hi2 : Integrable (fun x => x ^ 2) ρ := hL2.integrable_sq
  set m := ∫ x, x ∂ρ with hmdef
  have hm0 : 0 ≤ m := integral_nonneg_of_ae h0
  have hm : 0 < m := by
    refine lt_of_le_of_ne hm0 fun h => hvar.ne' ?_
    have h1 : id =ᵐ[ρ] 0 := (integral_eq_zero_iff_of_nonneg_ae h0 hi).mp h.symm
    rw [variance_congr h1, variance_zero]
  have hvar' : Var[id; ρ] = ∫ x, x ^ 2 ∂ρ - m ^ 2 := by
    rw [variance_eq_sub hL2]; rfl
  refine ⟨⟨fun t => inferInstance, fun t σ => independentWeights_exchangeable σ, fun t => ?_,
    fun t => ?_, fun δ hδ => ?_, Real.sqrt_pos.mpr (by positivity)⟩,
    hasUniformWeightMoment_independent h0 hi hm (by linarith) hmp⟩
  · refine (ae_map_iff measurable_normalizeWeights.aemeasurable ?_).mpr ?_
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun τ => measurableSet_le measurable_const (measurable_pi_apply τ)
    · filter_upwards [ae_pi_nonneg (t := t) h0] with w hw τ
      exact (normalizeWeights_mem hw τ).1
  · refine (ae_map_iff measurable_normalizeWeights.aemeasurable
      (measurableSet_eq_fun (by fun_prop) measurable_const)).mpr ?_
    exact .of_forall fun w => sum_normalizeWeights w
  · -- the strong law on an infinite product space
    set Q := Measure.infinitePi fun _ : ℕ => ρ
    have hS : IsIIDSample Q ρ fun τ (s : ℕ → ℝ) => s τ := isIIDSample_infinitePi
    have := hS.isProbabilityMeasure
    have hprod : ∀ t : ℕ, Q.map (fun (ω : ℕ → ℝ) (τ : Fin t) => ω τ) =
        Measure.pi fun _ : Fin t => ρ := fun t => by
      have h2 := (iIndepFun_iff_map_fun_eq_pi_map (f := fun (τ : Fin t) (ω : ℕ → ℝ) => ω τ)
        fun τ => (measurable_pi_apply _).aemeasurable).mp (hS.first t).indep
      rw [h2]
      congr 1
      funext τ
      exact hS.law τ
    have hlim : ∀ᵐ ω ∂Q, Tendsto (fun t : ℕ => (t : ℝ)⁻¹ *
        ∑ τ : Fin t, (normalizeWeights (fun τ : Fin t => ω τ) τ - 1) ^ 2) atTop
          (𝓝 (Var[id; ρ] / m ^ 2)) := by
      filter_upwards [hS.ae_tendsto_average (g := fun x => x) hi,
        hS.ae_tendsto_average hi2] with ω h1 h2
      have h3 := (h2.div (h1.pow 2) (by positivity)).sub_const 1
      have h4 : (∫ x, x ^ 2 ∂ρ) / (∫ x, x ∂ρ) ^ 2 - 1 = Var[id; ρ] / m ^ 2 := by
        rw [hvar', ← hmdef]; field_simp
      rw [h4] at h3
      refine h3.congr' ?_
      filter_upwards [h1.eventually_ne hm.ne'] with t ht
      exact (normalizeWeights_var (w := fun τ : Fin t => ω τ) ht).symm
    have hmeas : ∀ t : ℕ, Measurable fun w : Fin t → ℝ =>
        (t : ℝ)⁻¹ * ∑ τ, (w τ - 1) ^ 2 := fun t => by fun_prop
    have hrest : ∀ t : ℕ, Measurable fun (ω : ℕ → ℝ) (τ : Fin t) => ω τ := fun t => by fun_prop
    have hmeas' : ∀ t : ℕ, Measurable fun ω : ℕ → ℝ => (t : ℝ)⁻¹ *
        ∑ τ : Fin t, (normalizeWeights (fun τ : Fin t => ω τ) τ - 1) ^ 2 := fun t =>
      (hmeas t).comp (measurable_normalizeWeights.comp (hrest t))
    have h1 := tendstoInMeasure_of_tendsto_ae (fun t => (hmeas' t).aestronglyMeasurable) hlim
    rw [tendstoInMeasure_iff_dist] at h1
    refine (h1 δ hδ).congr fun t => ?_
    rw [Real.sq_sqrt (by positivity), independentWeights, ← hprod,
      Measure.map_map measurable_normalizeWeights (hrest t),
      Measure.map_apply (measurable_normalizeWeights.comp (hrest t))
        (measurableSet_le measurable_const (by fun_prop))]
    rfl

end ExperimentLib.Statistics.Resampling
