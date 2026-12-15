module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.Probability.Cdf

/-!
# The probability integral transform under an independent random truncation

Let `Y` be a real random variable whose law `ν` has no atoms, `Z` a random element of any
measurable space independent of `Y`, and `S ⊆ ℝ × E` a measurable set. Conditional on the event
`{(Y, Z) ∈ S}`, the cumulative distribution function of `ν` truncated to the random slice
`S_Z = {y | (y, Z) ∈ S}`, evaluated at `Y`, is uniform on `[0, 1]`.

This is the probabilistic core of exact post-selection inference [leesunsuntaylor2016]: there
`Y = ηᵀy`, `Z` is the part of a Gaussian vector `y` independent of `ηᵀy`, and `S_Z` is the union
of intervals cut out of the line `{c t + Z}` by the selection event. The statement does not need
Gaussianity, densities or conditional distributions given `Z`; only independence and the absence
of atoms.

## Main definitions

* `truncCdf ν T x = ν(T ∩ (-∞, x]) / ν(T)`: the CDF of `ν` truncated to `T` (zero when
  `ν T = 0`).

## Main results

* `truncCdf_eq_cdf_cond`: `truncCdf ν T` is the CDF of the conditional measure `ν[|T]`.
* `measure_truncCdf_le`, `measure_truncCdf_lt`: for fixed `T`,
  `ν{x ∈ T | truncCdf ν T x ≤ t} = t ν(T)` and the same with `<`, for `t ∈ [0, 1]`.
* `measure_truncCdf_le_of_indepFun`: with `Y ⊥ Z`,
  `P{(Y,Z) ∈ S, truncCdf ν S_Z Y ≤ t} = t P{(Y,Z) ∈ S}`; `measure_truncCdf_lt_of_indepFun`.
* `cond_truncCdf_le_of_indepFun`: the conditional form, `P[truncCdf ≤ t | (Y,Z) ∈ S] = t`.

## References

* [leesunsuntaylor2016], Theorems 5.2 and 5.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExperimentLib
namespace Probability

/-- The CDF of `ν` truncated to `T`: `ν(T ∩ (-∞, x]) / ν(T)`. It is `0` when `ν T = 0`. -/
noncomputable def truncCdf (ν : Measure ℝ) (T : Set ℝ) (x : ℝ) : ℝ :=
  ν.real (T ∩ Iic x) / ν.real T

theorem truncCdf_nonneg (ν : Measure ℝ) (T : Set ℝ) (x : ℝ) : 0 ≤ truncCdf ν T x :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem truncCdf_le_one (ν : Measure ℝ) [IsFiniteMeasure ν] (T : Set ℝ) (x : ℝ) :
    truncCdf ν T x ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono inter_subset_left) measureReal_nonneg

/-- The truncated CDF is the CDF of the conditional measure `ν[|T]`. -/
theorem truncCdf_eq_cdf_cond (ν : Measure ℝ) [IsFiniteMeasure ν] {T : Set ℝ}
    (hT : MeasurableSet T) (hνT : ν T ≠ 0) (x : ℝ) : truncCdf ν T x = cdf (ν[|T]) x := by
  have : IsProbabilityMeasure (ν[|T]) := cond_isProbabilityMeasure hνT
  rw [cdf_eq_real, truncCdf, measureReal_def, measureReal_def, measureReal_def, cond_apply hT,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]

/-- The conditional measure of an atomless measure has no atoms. -/
theorem nullSingletonClass_cond (ν : Measure ℝ) [NullSingletonClass ν] (T : Set ℝ) :
    NullSingletonClass (ν[|T]) :=
  ⟨fun x ↦ by
    rw [cond_apply' (measurableSet_singleton x),
      measure_mono_null inter_subset_right (measure_singleton (μ := ν) x), mul_zero]⟩

/-- **The truncated probability integral transform, fixed truncation set.** If `ν` is an atomless
probability measure on `ℝ` and `t ∈ [0, 1]`, then `ν{x ∈ T | F_T(x) ≤ t} = t ν(T)`, where `F_T`
is the CDF of `ν` truncated to `T`. -/
theorem measure_truncCdf_le (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {T : Set ℝ} (hT : MeasurableSet T) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ν {x | x ∈ T ∧ truncCdf ν T x ≤ t} = ENNReal.ofReal t * ν T := by
  by_cases hνT : ν T = 0
  · rw [hνT, mul_zero]
    exact measure_mono_null (fun x hx ↦ hx.1) hνT
  have : IsProbabilityMeasure (ν[|T]) := cond_isProbabilityMeasure hνT
  have : NullSingletonClass (ν[|T]) := nullSingletonClass_cond ν T
  have hset : {x | x ∈ T ∧ truncCdf ν T x ≤ t} = T ∩ {x | cdf (ν[|T]) x ≤ t} := by
    ext x
    simp [truncCdf_eq_cdf_cond ν hT hνT x]
  have hmeas : MeasurableSet {x | cdf (ν[|T]) x ≤ t} :=
    measurableSet_le (cdf (ν[|T])).mono.measurable measurable_const
  have hρ : (ν[|T]) {x | cdf (ν[|T]) x ≤ t} = ENNReal.ofReal t := by
    rcases ht1.lt_or_eq with ht1 | rfl
    · exact Measure.cdf_sublevel_measure _ t ht1
    · have : {x | cdf (ν[|T]) x ≤ 1} = univ := by
        ext x; simp [cdf_le_one]
      rw [this, measure_univ, ENNReal.ofReal_one]
  rw [hset, ← cond_mul_eq_inter hT _ ν, hρ]

/-- The strict form of `measure_truncCdf_le`: `ν{x ∈ T | F_T(x) < t} = t ν(T)`. -/
theorem measure_truncCdf_lt (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {T : Set ℝ} (hT : MeasurableSet T) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ν {x | x ∈ T ∧ truncCdf ν T x < t} = ENNReal.ofReal t * ν T := by
  apply le_antisymm
  · calc ν {x | x ∈ T ∧ truncCdf ν T x < t}
        ≤ ν {x | x ∈ T ∧ truncCdf ν T x ≤ t} :=
          measure_mono fun x hx ↦ ⟨hx.1, hx.2.le⟩
      _ = ENNReal.ofReal t * ν T := measure_truncCdf_le ν hT ht0 ht1
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rcases le_or_gt t ε with htε | htε
    · calc ENNReal.ofReal t * ν T ≤ ENNReal.ofReal t * 1 := by gcongr; exact prob_le_one
        _ ≤ (ε : ℝ≥0∞) := by
          rw [mul_one]; exact (ENNReal.ofReal_le_ofReal htε).trans (by simp)
        _ ≤ _ := le_add_self
    · have hε' : (0 : ℝ) < ε := hε
      have hs0 : 0 ≤ t - ε := by linarith
      have hsub : {x | x ∈ T ∧ truncCdf ν T x ≤ t - ε} ⊆ {x | x ∈ T ∧ truncCdf ν T x < t} :=
        fun x hx ↦ ⟨hx.1, by have := hx.2; have : (0 : ℝ) < ε := hε; linarith⟩
      calc ENNReal.ofReal t * ν T = ENNReal.ofReal ((t - ε) + ε) * ν T := by ring_nf
        _ ≤ (ENNReal.ofReal (t - ε) + ENNReal.ofReal ε) * ν T := by
          gcongr; exact ENNReal.ofReal_add_le
        _ = ENNReal.ofReal (t - ε) * ν T + ENNReal.ofReal ε * ν T := add_mul _ _ _
        _ ≤ ENNReal.ofReal (t - ε) * ν T + (ε : ℝ≥0∞) := by
          gcongr
          calc ENNReal.ofReal ε * ν T ≤ ENNReal.ofReal ε * 1 := by gcongr; exact prob_le_one
            _ = ε := by simp
        _ = ν {x | x ∈ T ∧ truncCdf ν T x ≤ t - ε} + ε := by
          rw [measure_truncCdf_le ν hT hs0 (by linarith)]
        _ ≤ _ := by gcongr

/-! ### Intervals with extended endpoints -/

/-- The CDF of `ν` on the extended reals: `0` at `⊥`, `1` at `⊤`. -/
noncomputable def ecdf (ν : Measure ℝ) (a : EReal) : ℝ :=
  EReal.rec 0 (fun x ↦ cdf ν x) 1 a

private theorem measureReal_coe_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (e : EReal) :
    ν.real {t : ℝ | (t : EReal) ≤ e} = ecdf ν e := by
  induction e with
  | bot => simp [ecdf]
  | top => simp [ecdf]
  | coe x => simp [ecdf, cdf_eq_real, Iic]

private theorem measureReal_coe_lt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (a : EReal) :
    ν.real {t : ℝ | (t : EReal) < a} = ecdf ν a := by
  induction a with
  | bot => simp [ecdf]
  | top => simp [ecdf]
  | coe x =>
    simp only [EReal.coe_lt_coe_iff, ecdf, EReal.rec_coe, cdf_eq_real]
    exact measureReal_congr Iio_ae_eq_Iic

/-- The `ν`-mass of `{t | a ≤ t ≤ e}` is `F(e) - F(a)`, for extended endpoints `a ≤ e`. -/
theorem measureReal_interval (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {a e : EReal} (hAE : a ≤ e) :
    ν.real {t : ℝ | a ≤ (t : EReal) ∧ (t : EReal) ≤ e} = ecdf ν e - ecdf ν a := by
  have hset : {t : ℝ | a ≤ (t : EReal) ∧ (t : EReal) ≤ e} =
      {t : ℝ | (t : EReal) ≤ e} \ {t : ℝ | (t : EReal) < a} := by
    ext t; simp [and_comm]
  have hsub : {t : ℝ | (t : EReal) < a} ⊆ {t : ℝ | (t : EReal) ≤ e} :=
    fun t ht ↦ (le_of_lt ht).trans hAE
  rw [hset, measureReal_sdiff hsub (measurableSet_lt measurable_coe_real_ereal measurable_const),
    measureReal_coe_le, measureReal_coe_lt]

/-- **The truncated CDF on an interval** [leesunsuntaylor2016, Eq. (5.8)]. For extended
endpoints `a ≤ x ≤ b`,
`F^{[a,b]}(x) = (F(x) - F(a)) / (F(b) - F(a))`, with `F(⊥) = 0` and `F(⊤) = 1`. -/
theorem truncCdf_interval (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {a b : EReal} {x : ℝ} (hAx : a ≤ x) (hxb : (x : EReal) ≤ b) :
    truncCdf ν {t : ℝ | a ≤ (t : EReal) ∧ (t : EReal) ≤ b} x =
      (cdf ν x - ecdf ν a) / (ecdf ν b - ecdf ν a) := by
  have h1 : {t : ℝ | a ≤ (t : EReal) ∧ (t : EReal) ≤ b} ∩ Iic x =
      {t : ℝ | a ≤ (t : EReal) ∧ (t : EReal) ≤ (x : EReal)} := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Iic, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, (EReal.coe_le_coe_iff.2 h.2).trans hxb⟩, h.2⟩⟩
  rw [truncCdf, h1, measureReal_interval ν hAx, measureReal_interval ν (hAx.trans hxb)]
  rfl

section Independent

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- The slice `{y | (y, z) ∈ S}` of a set in `ℝ × E`. -/
def slice (S : Set (ℝ × E)) (z : E) : Set ℝ := {y | (y, z) ∈ S}

theorem measurableSet_slice {S : Set (ℝ × E)} (hS : MeasurableSet S) (z : E) :
    MeasurableSet (slice S z) :=
  measurable_prodMk_right hS

/-- The truncated CDF at a point of `ℝ × E`, truncating to the slice through that point, is a
measurable function of the point. -/
theorem measurable_truncCdf_slice (ν : Measure ℝ) [IsFiniteMeasure ν] {S : Set (ℝ × E)}
    (hS : MeasurableSet S) :
    Measurable fun p : ℝ × E ↦ truncCdf ν (slice S p.2) p.1 := by
  have h1 : Measurable fun p : ℝ × E ↦ ν (slice S p.2 ∩ Iic p.1) := by
    have hS' : MeasurableSet {q : (ℝ × E) × ℝ | (q.2, q.1.2) ∈ S ∧ q.2 ≤ q.1.1} :=
      (hS.preimage (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
    exact measurable_measure_prodMk_left hS'
  have h2 : Measurable fun p : ℝ × E ↦ ν (slice S p.2) := by
    have hS' : MeasurableSet {q : E × ℝ | (q.2, q.1) ∈ S} := hS.preimage (by fun_prop)
    exact (measurable_measure_prodMk_left hS').comp measurable_snd
  exact h1.ennreal_toReal.div h2.ennreal_toReal

variable {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {Z : Ω → E}

/-- The pivot `F_{S_Z}(Y)`: the CDF of `ν` truncated to the slice of `S` through `Z`, at `Y`. -/
noncomputable def slicePivot (ν : Measure ℝ) (S : Set (ℝ × E)) (Y : Ω → ℝ) (Z : Ω → E)
    (ω : Ω) : ℝ :=
  truncCdf ν (slice S (Z ω)) (Y ω)

private theorem measure_pair_eq_lintegral {ν : Measure ℝ} (hY : Measurable Y) (hZ : Measurable Z)
    (hind : IndepFun Y Z P) (hlaw : P.map Y = ν) {R : Set (ℝ × E)} (hR : MeasurableSet R) :
    P {ω | (Y ω, Z ω) ∈ R} = ∫⁻ z, ν (slice R z) ∂(P.map Z) := by
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).1 hind
  rw [← hlaw, show {ω | (Y ω, Z ω) ∈ R} = (fun ω ↦ (Y ω, Z ω)) ⁻¹' R from rfl,
    ← Measure.map_apply (hY.prodMk hZ) hR, hprod, Measure.prod_apply_symm hR]
  rfl

/-- **The truncated probability integral transform under independence.** If `Y` has an atomless
law `ν`, `Z` is independent of `Y`, and `S ⊆ ℝ × E` is measurable, then for `t ∈ [0, 1]`,
`P{(Y,Z) ∈ S, F_{S_Z}(Y) ≤ t} = t P{(Y,Z) ∈ S}`: the pivot is uniform given `(Y,Z) ∈ S`. -/
theorem measure_truncCdf_le_of_indepFun {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hY : Measurable Y) (hZ : Measurable Z) (hind : IndepFun Y Z P)
    (hlaw : P.map Y = ν) {S : Set (ℝ × E)} (hS : MeasurableSet S) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    P {ω | (Y ω, Z ω) ∈ S ∧ slicePivot ν S Y Z ω ≤ t} =
      ENNReal.ofReal t * P {ω | (Y ω, Z ω) ∈ S} := by
  have hR : MeasurableSet {p : ℝ × E | p ∈ S ∧ truncCdf ν (slice S p.2) p.1 ≤ t} :=
    hS.inter (measurableSet_le (measurable_truncCdf_slice ν hS) measurable_const)
  have h1 := measure_pair_eq_lintegral hY hZ hind hlaw hR
  have h2 := measure_pair_eq_lintegral hY hZ hind hlaw hS
  simp only [mem_ofPred_eq] at h1
  unfold slicePivot
  rw [h1, h2, ← lintegral_const_mul]
  · refine lintegral_congr fun z ↦ ?_
    exact measure_truncCdf_le ν (measurableSet_slice hS z) ht0 ht1
  · exact measurable_measure_prodMk_left (hS.preimage (by fun_prop) :
      MeasurableSet {q : E × ℝ | (q.2, q.1) ∈ S})

/-- The strict form of `measure_truncCdf_le_of_indepFun`. -/
theorem measure_truncCdf_lt_of_indepFun {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hY : Measurable Y) (hZ : Measurable Z) (hind : IndepFun Y Z P)
    (hlaw : P.map Y = ν) {S : Set (ℝ × E)} (hS : MeasurableSet S) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    P {ω | (Y ω, Z ω) ∈ S ∧ slicePivot ν S Y Z ω < t} =
      ENNReal.ofReal t * P {ω | (Y ω, Z ω) ∈ S} := by
  have hR : MeasurableSet {p : ℝ × E | p ∈ S ∧ truncCdf ν (slice S p.2) p.1 < t} :=
    hS.inter (measurableSet_lt (measurable_truncCdf_slice ν hS) measurable_const)
  have h1 := measure_pair_eq_lintegral hY hZ hind hlaw hR
  have h2 := measure_pair_eq_lintegral hY hZ hind hlaw hS
  simp only [mem_ofPred_eq] at h1
  unfold slicePivot
  rw [h1, h2, ← lintegral_const_mul]
  · refine lintegral_congr fun z ↦ ?_
    exact measure_truncCdf_lt ν (measurableSet_slice hS z) ht0 ht1
  · exact measurable_measure_prodMk_left (hS.preimage (by fun_prop) :
      MeasurableSet {q : E × ℝ | (q.2, q.1) ∈ S})

/-- **The conditional law given `Z` on the event.** For measurable `B` and any `x`,
`P{(Y,Z) ∈ S, Z ∈ B, Y ≤ x} = ∫_B ν(S_z) F_{S_z}(x) d(P ∘ Z⁻¹)(z)` while
`P{(Y,Z) ∈ S, Z ∈ B} = ∫_B ν(S_z) d(P ∘ Z⁻¹)(z)`: given `(Y,Z) ∈ S` and `Z = z`, `Y` has CDF
`F_{S_z}`, the law `ν` truncated to the slice `S_z`. -/
theorem measure_inter_le_eq_setLIntegral {ν : Measure ℝ} [IsFiniteMeasure ν] (hY : Measurable Y)
    (hZ : Measurable Z) (hind : IndepFun Y Z P) (hlaw : P.map Y = ν) {S : Set (ℝ × E)}
    (hS : MeasurableSet S) {B : Set E} (hB : MeasurableSet B) (x : ℝ) :
    P {ω | (Y ω, Z ω) ∈ S ∧ Z ω ∈ B ∧ Y ω ≤ x} =
      ∫⁻ z in B, ν (slice S z) * ENNReal.ofReal (truncCdf ν (slice S z) x) ∂(P.map Z) := by
  have hR : MeasurableSet {p : ℝ × E | p ∈ S ∧ p.2 ∈ B ∧ p.1 ≤ x} :=
    hS.inter ((hB.preimage measurable_snd).inter (measurableSet_le measurable_fst
      measurable_const))
  rw [show {ω | (Y ω, Z ω) ∈ S ∧ Z ω ∈ B ∧ Y ω ≤ x} =
      {ω | (Y ω, Z ω) ∈ {p : ℝ × E | p ∈ S ∧ p.2 ∈ B ∧ p.1 ≤ x}} from rfl,
    measure_pair_eq_lintegral hY hZ hind hlaw hR, ← lintegral_indicator hB]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ B
  · rw [indicator_of_mem hz]
    have hsl : slice {p : ℝ × E | p ∈ S ∧ p.2 ∈ B ∧ p.1 ≤ x} z = slice S z ∩ Iic x := by
      ext t; simp [slice, hz]
    rw [hsl]
    by_cases h0 : ν (slice S z) = 0
    · rw [h0, zero_mul]; exact measure_mono_null inter_subset_left h0
    · rw [truncCdf, ← ENNReal.ofReal_toReal (measure_ne_top ν (slice S z)),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      have hpos : 0 < ν.real (slice S z) :=
        ENNReal.toReal_pos h0 (measure_ne_top _ _)
      rw [show (ν (slice S z)).toReal = ν.real (slice S z) from rfl, mul_div_cancel₀ _ hpos.ne',
        Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [indicator_of_notMem hz]
    have hsl : slice {p : ℝ × E | p ∈ S ∧ p.2 ∈ B ∧ p.1 ≤ x} z = ∅ := by
      ext t; simp [slice, hz]
    rw [hsl, measure_empty]

/-- **Conditional uniformity.** Given `(Y, Z) ∈ S`, the pivot `F_{S_Z}(Y)` has the uniform
CDF on `[0, 1]`: `P[F_{S_Z}(Y) ≤ t | (Y,Z) ∈ S] = t`. -/
theorem cond_truncCdf_le_of_indepFun {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hY : Measurable Y) (hZ : Measurable Z) (hind : IndepFun Y Z P)
    (hlaw : P.map Y = ν) {S : Set (ℝ × E)} (hS : MeasurableSet S)
    (hpos : P {ω | (Y ω, Z ω) ∈ S} ≠ 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    P[{ω | slicePivot ν S Y Z ω ≤ t} | {ω | (Y ω, Z ω) ∈ S}] = ENNReal.ofReal t := by
  have hSm : MeasurableSet {ω | (Y ω, Z ω) ∈ S} := hS.preimage (hY.prodMk hZ)
  rw [cond_apply hSm, show {ω | (Y ω, Z ω) ∈ S} ∩ {ω | slicePivot ν S Y Z ω ≤ t} =
    {ω | (Y ω, Z ω) ∈ S ∧ slicePivot ν S Y Z ω ≤ t} from rfl,
    measure_truncCdf_le_of_indepFun hY hZ hind hlaw hS ht0 ht1, mul_comm, mul_assoc,
    ENNReal.mul_inv_cancel hpos (measure_ne_top _ _), mul_one]

/-- **Exact conditional coverage of the central pivot region.** For `α ∈ [0, 1]`,
`P{(Y,Z) ∈ S, α/2 ≤ F_{S_Z}(Y) ≤ 1 - α/2} = (1 - α) P{(Y,Z) ∈ S}`. -/
theorem measure_truncCdf_mem_Icc_of_indepFun {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hY : Measurable Y) (hZ : Measurable Z) (hind : IndepFun Y Z P)
    (hlaw : P.map Y = ν) {S : Set (ℝ × E)} (hS : MeasurableSet S) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    P {ω | (Y ω, Z ω) ∈ S ∧ slicePivot ν S Y Z ω ∈ Icc (α / 2) (1 - α / 2)} =
      ENNReal.ofReal (1 - α) * P {ω | (Y ω, Z ω) ∈ S} := by
  have hpiv : Measurable (slicePivot ν S Y Z) :=
    (measurable_truncCdf_slice ν hS).comp (hY.prodMk hZ)
  have hSm : MeasurableSet {ω | (Y ω, Z ω) ∈ S} := hS.preimage (hY.prodMk hZ)
  set A := {ω | (Y ω, Z ω) ∈ S ∧ slicePivot ν S Y Z ω ≤ 1 - α / 2}
  set B := {ω | (Y ω, Z ω) ∈ S ∧ slicePivot ν S Y Z ω < α / 2}
  have hBA : B ⊆ A := fun ω hω ↦ ⟨hω.1, by have := hω.2; linarith⟩
  have hB : MeasurableSet B := hSm.inter (measurableSet_lt hpiv measurable_const)
  have hdiff : {ω | (Y ω, Z ω) ∈ S ∧ slicePivot ν S Y Z ω ∈ Icc (α / 2) (1 - α / 2)} = A \ B := by
    ext ω
    simp only [mem_ofPred_eq, mem_Icc, mem_sdiff, A, B, not_and, not_lt]
    tauto
  rw [hdiff, measure_sdiff hBA hB.nullMeasurableSet (measure_ne_top _ _),
    measure_truncCdf_le_of_indepFun hY hZ hind hlaw hS (by linarith) (by linarith),
    measure_truncCdf_lt_of_indepFun hY hZ hind hlaw hS (by linarith) (by linarith),
    ← ENNReal.sub_mul (fun _ _ ↦ measure_ne_top _ _), ← ENNReal.ofReal_sub _ (by linarith)]
  congr 2
  ring

end Independent

end Probability
end ExperimentLib
