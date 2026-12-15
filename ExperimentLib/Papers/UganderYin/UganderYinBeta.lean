/-
M18i: Ugander & Yin (2023), Theorem 4.10 and Lemma B.7 for real weights: the `Beta(w, 1)`
facts behind weighted 1-hop-max (arXiv:2009.02297, §4.2 and Appendix B).

`UganderYin.lean` models a `Beta(wᵢ, 1)` draw for integer weights by the best of `wᵢ` tokens.
This file proves the continuous facts for real weights `w > 0`, with Mathlib's
`ProbabilityTheory.betaMeasure`:

* `betaMeasure_one_Iic`: the CDF of `Beta(w, 1)` is `x ↦ x ^ w` on `[0, 1]`
  (`betaMeasure_one_Iic_clamp` for every `x`), since `B(w, 1) = 1 / w` (`beta_one`).
* `prod_betaMeasure_snd_lt_fst`: for independent `Xᵢ ~ Beta(wᵢ, 1)`, `Xⱼ ~ Beta(wⱼ, 1)`,
  `P[Xᵢ > Xⱼ] = wᵢ / (wᵢ + wⱼ)` (`_le` for `≥`, the same value since `Beta` has no atoms).
* `map_max_prod_betaMeasure`: `max{Xᵢ, Xⱼ} ~ Beta(wᵢ + wⱼ, 1)`, as an equality of laws.
* `prod_pi_betaMeasure_lt_eq` and `pi_betaMeasure_argmax_eq`: for independent
  `Xⱼ ~ Beta(wⱼ, 1)`, `j ∈ B`, the probability that `Xᵢ` beats every other draw is
  `wᵢ / ∑_{j ∈ B} wⱼ`. Strict and weak inequalities give the same value.

The common step is `lintegral_betaMeasure_one`: `E[F(X)] = w / (w + a)` for `X ~ Beta(w, 1)`
whenever `F t = t ^ a` on `(0, 1]`, which is `∫₀¹ w t^{w-1} t^a dt`.
-/
module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section

open scoped ENNReal
open MeasureTheory Set ProbabilityTheory

namespace ExperimentLib

namespace UYBeta

/-- `B(w, 1) = 1 / w`. -/
theorem beta_one {w : ℝ} (hw : 0 < w) : beta w 1 = 1 / w := by
  have hG : Real.Gamma w ≠ 0 := (Real.Gamma_pos_of_pos hw).ne'
  rw [beta, Real.Gamma_one, Real.Gamma_add_one hw.ne']
  field_simp

/-- The `Beta(w, 1)` density is `w t^{w-1}` on `(0, 1)`. -/
theorem betaPDF_one {w : ℝ} (hw : 0 < w) :
    betaPDF w 1 = (Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (w * t ^ (w - 1))) := by
  funext t
  rw [betaPDF_eq]
  by_cases ht : 0 < t ∧ t < 1
  · rw [ite_eq_left ht, indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ht), beta_one hw, sub_self,
      Real.rpow_zero, mul_one, one_div_one_div]
  · rw [ite_eq_right ht, indicator_of_notMem (show t ∉ Ioo (0 : ℝ) 1 from ht), ENNReal.ofReal_zero]

/-- `∫_{(0, x]} c t^r dt = c x^{r+1} / (r + 1)` for `r > -1`, as a lower integral. -/
theorem lintegral_Ioc_rpow {c r x : ℝ} (hc : 0 ≤ c) (hr : -1 < r) (hx : 0 ≤ x) :
    ∫⁻ t in Ioc 0 x, ENNReal.ofReal (c * t ^ r) = ENNReal.ofReal (c * x ^ (r + 1) / (r + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero, mul_div_assoc]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
      ((intervalIntegral.intervalIntegrable_rpow' hr).const_mul c)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg hc (Real.rpow_nonneg ht.1.le _)

/-- The `Beta(w, 1)` mass of a measurable set. -/
theorem betaMeasure_one_apply {w : ℝ} (hw : 0 < w) {s : Set ℝ} (hs : MeasurableSet s) :
    betaMeasure w 1 s = ∫⁻ t in s ∩ Ioc 0 1, ENNReal.ofReal (w * t ^ (w - 1)) := by
  rw [betaMeasure, withDensity_apply _ hs, betaPDF_one hw, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_comm]
  exact setLIntegral_congr (Filter.EventuallyEqSet.inter (by rfl) Ioo_ae_eq_Ioc)

/-- The CDF of `Beta(w, 1)` at every `x`: `clamp(x)^w` with `clamp(x) = min (max x 0) 1`. -/
theorem betaMeasure_one_Iic_clamp {w : ℝ} (hw : 0 < w) (x : ℝ) :
    betaMeasure w 1 (Iic x) = ENNReal.ofReal (min (max x 0) 1 ^ w) := by
  have hc : 0 ≤ min (max x 0) 1 := le_min (le_max_right _ _) zero_le_one
  have hset : Iic x ∩ Ioc (0 : ℝ) 1 = Ioc 0 (min (max x 0) 1) := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff, le_max_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, Or.inl h1, h3⟩
    · rintro ⟨h2, h1 | h1, h3⟩
      · exact ⟨h1, h2, h3⟩
      · exact absurd h2 (not_lt.2 h1)
  rw [betaMeasure_one_apply hw measurableSet_Iic, hset,
    lintegral_Ioc_rpow hw.le (by linarith) hc, sub_add_cancel, mul_div_cancel_left₀ _ hw.ne']

/-- **CDF of `Beta(w, 1)`**: `P[X ≤ x] = x ^ w` for [`0 ≤ x ≤ 1`](hyp:hx0) (with
[`w > 0`](hyp:hw)) [is the stated identity](goal). -/
theorem betaMeasure_one_Iic {w x : ℝ} (hw : 0 < w) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    betaMeasure w 1 (Iic x) = ENNReal.ofReal (x ^ w) := by
  rw [betaMeasure_one_Iic_clamp hw, max_eq_left hx0, min_eq_left hx1]

theorem betaMeasure_one_Iic_of_nonpos {w x : ℝ} (hw : 0 < w) (hx : x ≤ 0) :
    betaMeasure w 1 (Iic x) = 0 := by
  rw [betaMeasure_one_Iic_clamp hw, max_eq_right hx, min_eq_left zero_le_one,
    Real.zero_rpow hw.ne', ENNReal.ofReal_zero]

theorem betaMeasure_one_Iic_of_one_le {w x : ℝ} (hw : 0 < w) (hx : 1 ≤ x) :
    betaMeasure w 1 (Iic x) = 1 := by
  rw [betaMeasure_one_Iic_clamp hw, max_eq_left (zero_le_one.trans hx), min_eq_right hx,
    Real.one_rpow, ENNReal.ofReal_one]

/-- `Beta(w, 1)` has no atoms: `P[X < x] = P[X ≤ x]`. -/
theorem betaMeasure_one_Iio {w : ℝ} (hw : 0 < w) (x : ℝ) :
    betaMeasure w 1 (Iio x) = betaMeasure w 1 (Iic x) := by
  rw [betaMeasure_one_apply hw measurableSet_Iio, betaMeasure_one_apply hw measurableSet_Iic]
  exact setLIntegral_congr (Filter.EventuallyEqSet.inter Iio_ae_eq_Iic (by rfl))

/-- `E[F(X)] = w / (w + a)` for `X ~ Beta(w, 1)` when `F t = t ^ a` on `(0, 1]`. -/
theorem lintegral_betaMeasure_one {w a : ℝ} (hw : 0 < w) (ha : 0 ≤ a) {F : ℝ → ℝ≥0∞}
    (hF : ∀ t ∈ Ioc (0 : ℝ) 1, F t = ENNReal.ofReal (t ^ a)) :
    ∫⁻ t, F t ∂betaMeasure w 1 = ENNReal.ofReal (w / (w + a)) := by
  set g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (w * t ^ (w - 1))
  have hg : Measurable g := by fun_prop
  rw [betaMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by rw [betaPDF_one hw]; exact hg.indicator measurableSet_Ioo)
      (ae_of_all _ fun t => by rw [betaPDF]; exact ENNReal.ofReal_lt_top), betaPDF_one hw]
  have hmul : (Ioo (0 : ℝ) 1).indicator g * F = (Ioo (0 : ℝ) 1).indicator (fun t => g t * F t) := by
    funext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp [ht]
    · simp [ht]
  rw [hmul, lintegral_indicator measurableSet_Ioo, setLIntegral_congr Ioo_ae_eq_Ioc,
    setLIntegral_congr_fun measurableSet_Ioc
      (g := fun t => ENNReal.ofReal (w * t ^ (w + a - 1))),
    lintegral_Ioc_rpow hw.le (by linarith) zero_le_one, Real.one_rpow, mul_one, sub_add_cancel]
  intro t ht
  simp only [g]
  rw [hF t ht, ← ENNReal.ofReal_mul (mul_nonneg hw.le (Real.rpow_nonneg ht.1.le _)), mul_assoc,
    ← Real.rpow_add ht.1]
  ring_nf

/-- **Ugander & Yin, Theorem 4.10(a)**: for independent `Xᵢ ~ Beta(w₁, 1)` and
`Xⱼ ~ Beta(w₂, 1)` with [`w₁ > 0`](hyp:hw₁) and [`w₂ > 0`](hyp:hw₂),
[`P[Xⱼ < Xᵢ] = w₁ / (w₁ + w₂)`](goal). -/
theorem prod_betaMeasure_snd_lt_fst {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    ((betaMeasure w₁ 1).prod (betaMeasure w₂ 1)) {p | p.2 < p.1} =
      ENNReal.ofReal (w₁ / (w₁ + w₂)) := by
  have := isProbabilityMeasureBeta hw₂ one_pos
  rw [Measure.prod_apply (measurableSet_lt measurable_snd measurable_fst)]
  refine lintegral_betaMeasure_one hw₁ hw₂.le fun t ht => ?_
  change betaMeasure w₂ 1 (Iio t) = _
  rw [betaMeasure_one_Iio hw₂, betaMeasure_one_Iic hw₂ ht.1.le ht.2]

/-- Theorem 4.10(a) with a weak inequality: [`P[Xⱼ ≤ Xᵢ] = w₁ / (w₁ + w₂)`](goal) for
[`w₁ > 0`](hyp:hw₁), [`w₂ > 0`](hyp:hw₂). -/
theorem prod_betaMeasure_snd_le_fst {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    ((betaMeasure w₁ 1).prod (betaMeasure w₂ 1)) {p | p.2 ≤ p.1} =
      ENNReal.ofReal (w₁ / (w₁ + w₂)) := by
  have := isProbabilityMeasureBeta hw₂ one_pos
  rw [Measure.prod_apply (measurableSet_le measurable_snd measurable_fst)]
  refine lintegral_betaMeasure_one hw₁ hw₂.le fun t ht => ?_
  change betaMeasure w₂ 1 (Iic t) = _
  rw [betaMeasure_one_Iic hw₂ ht.1.le ht.2]

/-- **Ugander & Yin, Theorem 4.10(b)**: for independent `Xᵢ ~ Beta(w₁, 1)` and
`Xⱼ ~ Beta(w₂, 1)` with [`w₁ > 0`](hyp:hw₁) and [`w₂ > 0`](hyp:hw₂),
[`max{Xᵢ, Xⱼ} ~ Beta(w₁ + w₂, 1)`](goal). -/
theorem map_max_prod_betaMeasure {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    ((betaMeasure w₁ 1).prod (betaMeasure w₂ 1)).map (fun p => max p.1 p.2) =
      betaMeasure (w₁ + w₂) 1 := by
  have := isProbabilityMeasureBeta hw₁ one_pos
  have := isProbabilityMeasureBeta hw₂ one_pos
  have hm : Measurable (fun p : ℝ × ℝ => max p.1 p.2) := measurable_fst.max measurable_snd
  refine Measure.ext_of_Iic _ _ fun x => ?_
  have hpre : (fun p : ℝ × ℝ => max p.1 p.2) ⁻¹' Iic x = Iic x ×ˢ Iic x := by
    ext p
    simp only [mem_preimage, mem_prod, mem_Iic, max_le_iff]
  have hc : 0 ≤ min (max x 0) 1 := le_min (le_max_right _ _) zero_le_one
  rw [Measure.map_apply hm measurableSet_Iic, hpre, Measure.prod_prod,
    betaMeasure_one_Iic_clamp hw₁, betaMeasure_one_Iic_clamp hw₂,
    betaMeasure_one_Iic_clamp (add_pos hw₁ hw₂), Real.rpow_add' hc (add_pos hw₁ hw₂).ne',
    ENNReal.ofReal_mul (Real.rpow_nonneg hc _)]

/-- `P[Xⱼ < t ∀ j] = t ^ (∑ⱼ vⱼ)` for independent `Xⱼ ~ Beta(vⱼ, 1)` and `t ∈ (0, 1]`. -/
theorem pi_betaMeasure_one_lt {κ : Type*} [Fintype κ] {v : κ → ℝ} (hv : ∀ j, 0 < v j)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    Measure.pi (fun j => betaMeasure (v j) 1) {y | ∀ j, y j < t} =
      ENNReal.ofReal (t ^ ∑ j, v j) := by
  have : ∀ j, IsProbabilityMeasure (betaMeasure (v j) 1) :=
    fun j => isProbabilityMeasureBeta (hv j) one_pos
  have hbox : {y : κ → ℝ | ∀ j, y j < t} = Set.pi univ fun _ => Iio t := by
    ext y
    simp
  rw [hbox, Measure.pi_pi, Real.rpow_sum_of_pos ht.1,
    ENNReal.ofReal_prod_of_nonneg fun j _ => Real.rpow_nonneg ht.1.le _]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [betaMeasure_one_Iio (hv j), betaMeasure_one_Iic (hv j) ht.1.le ht.2]

/-- **Ugander & Yin, Lemma B.7 (real weights), product form**: `X₀ ~ Beta(w₀, 1)` independent
of `Xⱼ ~ Beta(vⱼ, 1)`, `j ∈ κ`, with [`w₀ > 0`](hyp:hw₀) and [`vⱼ > 0`](hyp:hv):
[`P[Xⱼ < X₀ ∀ j] = w₀ / (w₀ + ∑ⱼ vⱼ)`](goal). -/
theorem prod_pi_betaMeasure_lt_eq {κ : Type*} [Fintype κ] {w₀ : ℝ} (hw₀ : 0 < w₀)
    {v : κ → ℝ} (hv : ∀ j, 0 < v j) :
    ((betaMeasure w₀ 1).prod (Measure.pi fun j => betaMeasure (v j) 1))
        {p | ∀ j, p.2 j < p.1} =
      ENNReal.ofReal (w₀ / (w₀ + ∑ j, v j)) := by
  have : ∀ j, IsProbabilityMeasure (betaMeasure (v j) 1) :=
    fun j => isProbabilityMeasureBeta (hv j) one_pos
  have hS : {p : ℝ × (κ → ℝ) | ∀ j, p.2 j < p.1} = ⋂ j, {p | p.2 j < p.1} := by
    ext p
    simp
  have hmeas : MeasurableSet {p : ℝ × (κ → ℝ) | ∀ j, p.2 j < p.1} := by
    rw [hS]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) measurable_fst
  rw [Measure.prod_apply hmeas]
  exact lintegral_betaMeasure_one hw₀ (Finset.sum_nonneg fun j _ => (hv j).le)
    fun t ht => pi_betaMeasure_one_lt hv ht

/-- **Ugander & Yin, Lemma B.7 (real weights)**: for independent `Xⱼ ~ Beta(wⱼ, 1)`, `j ∈ ι`
(the ball `B`, a finite type), with [`wⱼ > 0`](hyp:hw),
[`P[Xⱼ < Xᵢ for all j ≠ i] = wᵢ / ∑ⱼ wⱼ`](goal).

It is stated over an arbitrary finite type, so taking `ι` to be the units of `B₂(i)` gives the
paper's statement directly. It is not linked to the weighted 1-hop-max of `UganderYin.lean`, which
models `Beta(wᵢ, 1)` for integer weights by tokens (`Tok w`, `Pr_top_owner`); the bridge
(the maximum of `w` uniforms has law `Beta(w, 1)`, and so ranking by maxima equals ranking tokens)
is not formalized. -/
theorem pi_betaMeasure_argmax_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}
    (hw : ∀ j, 0 < w j) (i : ι) :
    Measure.pi (fun j => betaMeasure (w j) 1) {x | ∀ j, j ≠ i → x j < x i} =
      ENNReal.ofReal (w i / ∑ j, w j) := by
  have : ∀ j, IsProbabilityMeasure (betaMeasure (w j) 1) :=
    fun j => isProbabilityMeasureBeta (hw j) one_pos
  set p : ι → Prop := fun j => j ≠ i
  set i₀ : {j // ¬p j} := ⟨i, not_not.2 rfl⟩
  set A := Measure.pi fun j : {j // p j} => betaMeasure (w j) 1
  set B := Measure.pi fun j : {j // ¬p j} => betaMeasure (w j) 1
  set T : Set ((({j // p j}) → ℝ) × (({j // ¬p j}) → ℝ)) := {q | ∀ j, q.1 j < q.2 i₀}
  have hTmeas : MeasurableSet T := by
    have : T = ⋂ j, {q | q.1 j < q.2 i₀} := by ext q; simp [T]
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_lt
      ((measurable_pi_apply j).comp measurable_fst) ((measurable_pi_apply i₀).comp measurable_snd)
  have hpre : {x : ι → ℝ | ∀ j, j ≠ i → x j < x i} =
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) p ⁻¹' T := by
    ext x
    simp [T, p, i₀, MeasurableEquiv.piEquivPiSubtypeProd]
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun j => betaMeasure (w j) 1) p
  rw [hpre, hmp.measure_preimage hTmeas.nullMeasurableSet, Measure.prod_apply_symm hTmeas]
  -- the integrand depends on `z` only through `z i₀ ~ Beta(wᵢ, 1)`
  set F : ℝ → ℝ≥0∞ := fun t => A {y | ∀ j, y j < t}
  have hFmono : Monotone F := fun s t hst =>
    measure_mono fun y hy j => (hy j).trans_le hst
  have hsum : ∑ j, w j = w i + ∑ j : {j // p j}, w j := by
    rw [← Fintype.sum_subtype_add_sum_subtype p w, add_comm]
    congr 1
    exact Fintype.sum_eq_single i₀ fun k hk => absurd (Subtype.ext (not_not.1 k.2)) hk
  have hF : ∀ t ∈ Ioc (0 : ℝ) 1, F t = ENNReal.ofReal (t ^ ∑ j : {j // p j}, w j) :=
    fun t ht => pi_betaMeasure_one_lt (v := fun j : {j // p j} => w j) (fun j => hw j) ht
  have key := lintegral_betaMeasure_one (a := ∑ j : {j // p j}, w j) (hw i)
    (Finset.sum_nonneg fun j _ => (hw j).le) hF
  have hcomp : ∫⁻ z, F (z i₀) ∂B = ∫⁻ t, F t ∂betaMeasure (w i) 1 :=
    (measurePreserving_eval (fun j : {j // ¬p j} => betaMeasure (w j) 1) i₀).lintegral_comp
      hFmono.measurable
  rw [hsum, ← key, ← hcomp]
  rfl

/-! ### Witnesses -/

/-- Theorem 4.10(a) at `w₁ = 2`, `w₂ = 3`: `P[X₂ < X₁] = 2/5`. -/
theorem prod_betaMeasure_snd_lt_fst_two_three :
    ((betaMeasure 2 1).prod (betaMeasure 3 1)) {p | p.2 < p.1} = ENNReal.ofReal (2 / 5) := by
  rw [prod_betaMeasure_snd_lt_fst (by norm_num) (by norm_num)]
  norm_num

/-- Theorem 4.10(b) at `w₁ = 2`, `w₂ = 3`: `P[max{X₁, X₂} ≤ 1/2] = (1/2)^5 = 1/32`. -/
theorem map_max_prod_betaMeasure_two_three :
    ((betaMeasure 2 1).prod (betaMeasure 3 1)).map (fun p => max p.1 p.2) (Iic (1 / 2)) =
      ENNReal.ofReal (1 / 32) := by
  rw [map_max_prod_betaMeasure (by norm_num) (by norm_num),
    betaMeasure_one_Iic (by norm_num) (by norm_num) (by norm_num),
    show (2 : ℝ) + 3 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- Lemma B.7 with three draws of weights `1, 2, 3`: unit `0` wins with probability `1/6`. -/
theorem pi_betaMeasure_argmax_one_two_three :
    Measure.pi (fun j : Fin 3 => betaMeasure ((j : ℝ) + 1) 1)
        {x | ∀ j, j ≠ 0 → x j < x 0} = ENNReal.ofReal (1 / 6) := by
  rw [pi_betaMeasure_argmax_eq (fun j => by positivity) 0]
  norm_num [Fin.sum_univ_three]

end UYBeta

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.UYBeta

@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_10_a := prod_betaMeasure_snd_lt_fst
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_10_a_le := prod_betaMeasure_snd_le_fst
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_10_b := map_max_prod_betaMeasure
@[deprecated (since := "2026-12-13")]
alias ugander_yin_thm_4_10_a_witness := prod_betaMeasure_snd_lt_fst_two_three
@[deprecated (since := "2026-12-13")]
alias ugander_yin_thm_4_10_b_witness := map_max_prod_betaMeasure_two_three
@[deprecated (since := "2026-12-13")] alias ugander_yin_lemma_B_7 := pi_betaMeasure_argmax_eq
@[deprecated (since := "2026-12-13")] alias ugander_yin_lemma_B_7_prod := prod_pi_betaMeasure_lt_eq
@[deprecated (since := "2026-12-13")]
alias ugander_yin_lemma_B_7_witness := pi_betaMeasure_argmax_one_two_three

end ExperimentLib.UYBeta
