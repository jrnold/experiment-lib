module

public import ExperimentLib.Economics.Market.DualSmoothness
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.NormNum

/-!
# Liao and Kroer (2024): Example EC.2, corrected

Two buyers' values are uniform on two triangles, `{v₂ ≤ 1, v₂ ≥ 2 v₁ ≥ 0}` and
`{v₁ ≤ 1, v₁ ≥ 2 v₂ ≥ 0}`, whose total area is `1/2`. For `β₂ ≥ 2 β₁` the mean highest bid is
`(5/12) β₂ + β₁² / (3 β₂)`. The paper prints
`(5/12 - β₁ / (3 β₂)) β₁ + (2 β₂ / (3 β₁)) β₂`, which at `β = (1, 4)` is `11` and not `7/4`.
Between the two rays the paper's `(β₁ + β₂) / 3` is right. The Hessian that the paper gives for
`β₂ > 2 β₁` is not the Hessian there either.

## Main results

* `uniformExample_of_two_mul_le`, `uniformExample_between`, `uniformExample_of_le_half`: the mean
  highest bid in the three regions.
* `uniformExample_counterexample`: the printed formula fails at `(1, 4)`.
* `uniformExample_hessian`: the second partial derivatives for `β₂ > 2 β₁`.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Example EC.2.
-/

open MeasureTheory Set Filter Topology

@[expose] public section

namespace ExperimentLib.LiaoKroerInference

open ExperimentLib.Economics

/-- The triangle `{0 ≤ v₂, 2 v₂ ≤ v₁ ≤ 1}`, where buyer 1 has at least twice buyer 2's value. -/
def lowerTriangle : Set (ℝ × ℝ) := {v | 0 ≤ v.2 ∧ v.1 ≤ 1 ∧ 2 * v.2 ≤ v.1}

/-- The triangle `{0 ≤ v₁, 2 v₁ ≤ v₂ ≤ 1}`. -/
def upperTriangle : Set (ℝ × ℝ) := {v | 0 ≤ v.1 ∧ v.2 ≤ 1 ∧ 2 * v.1 ≤ v.2}

/-- The supply of Example EC.2: density `2` on the two triangles. -/
noncomputable def uniformSupply : Measure (ℝ × ℝ) :=
  ENNReal.ofReal 2 • volume.restrict (upperTriangle ∪ lowerTriangle)

/-- The values are the two coordinates of the item. -/
def coordValue : Fin 2 → ℝ × ℝ → ℝ := fun i v => ![v.1, v.2] i

theorem topBid_coordValue (a b : ℝ) (v : ℝ × ℝ) :
    topBid ![a, b] (coordValue · v) = max (a * v.1) (b * v.2) := by
  refine le_antisymm (topBid_le fun i => ?_) (max_le ?_ ?_)
  · fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact le_topBid ![a, b] (coordValue · v) 0
  · exact le_topBid ![a, b] (coordValue · v) 1

theorem measurableSet_lowerTriangle : MeasurableSet lowerTriangle :=
  (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (measurable_snd.const_mul 2) measurable_fst))

theorem upperTriangle_eq : upperTriangle = Prod.swap ⁻¹' lowerTriangle := rfl

theorem lowerTriangle_subset : lowerTriangle ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  exact ⟨⟨by linarith, h2⟩, ⟨h1, by linarith⟩⟩

/-- Integrals over the lower triangle are iterated integrals. -/
theorem setIntegral_lowerTriangle {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ v in lowerTriangle, f v = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(x / 2), f (x, y) := by
  have hi : IntegrableOn f lowerTriangle volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      lowerTriangle_subset
  have hi' : Integrable (lowerTriangle.indicator f) (volume.prod volume) :=
    hi.integrable_indicator measurableSet_lowerTriangle
  rw [← integral_indicator measurableSet_lowerTriangle, Measure.volume_eq_prod,
    integral_prod _ hi', intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  congr 1
  funext x
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hx, intervalIntegral.integral_of_le (by linarith [hx.1]),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    congr 1
    funext y
    by_cases hy : y ∈ Icc 0 (x / 2)
    · rw [indicator_of_mem hy, indicator_of_mem]
      exact ⟨hy.1, hx.2, by simp only; linarith [hy.2]⟩
    · rw [indicator_of_notMem hy, indicator_of_notMem]
      exact fun h => hy ⟨h.1, by have := h.2.2; simp only at this; linarith⟩
  · rw [indicator_of_notMem hx]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => indicator_of_notMem (fun h => hx ?_) _)
    exact (lowerTriangle_subset h).1

theorem setIntegral_upperTriangle {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ v in upperTriangle, f v = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(x / 2), f (y, x) := by
  have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).setIntegral_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding (fun v => f v.swap) lowerTriangle
  have h2 := setIntegral_lowerTriangle (hf.comp continuous_swap)
  refine Eq.trans ?_ h2
  rw [Measure.volume_eq_prod]
  exact h

theorem ae_disjoint_triangles : AEDisjoint volume upperTriangle lowerTriangle := by
  refine measure_mono_null (t := {(0, 0)}) ?_ (by
    rw [← singleton_prod_singleton, Measure.volume_eq_prod, Measure.prod_prod]; simp)
  rintro ⟨x, y⟩ ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
  rw [mem_singleton_iff, Prod.mk.injEq]
  constructor <;> linarith

theorem meanTopBid_uniform (a b : ℝ) :
    meanTopBid uniformSupply coordValue ![a, b] =
      2 * ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(x / 2), max (a * y) (b * x)) +
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(x / 2), max (a * x) (b * y)) := by
  have hc : Continuous fun v : ℝ × ℝ => max (a * v.1) (b * v.2) := by fun_prop
  have hint : ∀ s ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      IntegrableOn (fun v : ℝ × ℝ => max (a * v.1) (b * v.2)) s volume := fun s hs =>
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hs
  have hsub : upperTriangle ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨(lowerTriangle_subset (show v.swap ∈ lowerTriangle from hv)).2,
      (lowerTriangle_subset (show v.swap ∈ lowerTriangle from hv)).1⟩
  simp only [meanTopBid, topBid_coordValue]
  rw [uniformSupply, integral_smul_measure, ENNReal.toReal_ofReal zero_le_two, smul_eq_mul,
    setIntegral_union₀ ae_disjoint_triangles measurableSet_lowerTriangle.nullMeasurableSet
      (hint _ hsub) (hint _ lowerTriangle_subset),
    setIntegral_upperTriangle hc, setIntegral_lowerTriangle hc]

private theorem integral_winner_two {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ 2 * b) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(x / 2), max (a * y) (b * x) = b / 6 := by
  have : ∀ x ∈ uIcc (0 : ℝ) 1, ∫ y in (0 : ℝ)..(x / 2), max (a * y) (b * x) = b / 2 * x ^ 2 := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h1 : ∀ y ∈ uIcc (0 : ℝ) (x / 2), max (a * y) (b * x) = b * x := fun y hy => by
      rw [uIcc_of_le (by linarith [hx.1])] at hy
      refine max_eq_right ?_
      nlinarith [mul_le_mul_of_nonneg_left hy.2 ha, mul_le_mul_of_nonneg_right h hx.1]
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  rw [intervalIntegral.integral_congr this, intervalIntegral.integral_const_mul, integral_pow]
  norm_num; ring

private theorem integral_split {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : 2 * a ≤ b) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(x / 2), max (a * x) (b * y) =
      a ^ 2 / (6 * b) + b / 24 := by
  have : ∀ x ∈ uIcc (0 : ℝ) 1, ∫ y in (0 : ℝ)..(x / 2), max (a * x) (b * y) =
      (a ^ 2 / (2 * b) + b / 8) * x ^ 2 := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    set c := a * x / b with hc
    have hbc : b * c = a * x := by rw [hc]; field_simp
    have hc0 : 0 ≤ c := div_nonneg (mul_nonneg ha hx.1) hb.le
    have hc1 : c ≤ x / 2 := by
      rw [hc, div_le_iff₀ hb]; nlinarith [mul_le_mul_of_nonneg_right h hx.1]
    have hi : ∀ p q : ℝ, IntervalIntegrable (fun y => max (a * x) (b * y)) volume p q := fun p q =>
      (by fun_prop : Continuous fun y => max (a * x) (b * y)).intervalIntegrable p q
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 c) (hi c (x / 2))]
    have h1 : ∀ y ∈ uIcc (0 : ℝ) c, max (a * x) (b * y) = a * x := fun y hy => by
      rw [uIcc_of_le hc0] at hy
      refine max_eq_left ?_
      rw [← hbc]; exact mul_le_mul_of_nonneg_left hy.2 hb.le
    have h2 : ∀ y ∈ uIcc c (x / 2), max (a * x) (b * y) = b * y := fun y hy => by
      rw [uIcc_of_le hc1] at hy
      refine max_eq_right ?_
      rw [← hbc]; exact mul_le_mul_of_nonneg_left hy.1 hb.le
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      smul_eq_mul, hc]
    field_simp
    ring
  rw [intervalIntegral.integral_congr this, intervalIntegral.integral_const_mul, integral_pow]
  field_simp
  norm_num
  ring

/-- **Example EC.2, corrected.** For [`0 ≤ β₁`](hyp:ha), [`0 < β₂`](hyp:hb), and
[`β₂ ≥ 2 β₁`](hyp:h), [the mean highest bid is `(5/12) β₂ + β₁² / (3 β₂)`](goal). -/
theorem uniformExample_of_two_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : 2 * a ≤ b) :
    meanTopBid uniformSupply coordValue ![a, b] = 5 / 12 * b + a ^ 2 / (3 * b) := by
  rw [meanTopBid_uniform, integral_winner_two ha (by linarith), integral_split ha hb h]
  field_simp
  ring

/-- **Example EC.2, the middle region.** For [`β₁ ≤ 2 β₂` and `β₂ ≤ 2 β₁`](hyp:h1,h2), [the mean
highest bid is `(β₁ + β₂) / 3`](goal), as printed. -/
theorem uniformExample_between {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ 2 * b)
    (h2 : b ≤ 2 * a) :
    meanTopBid uniformSupply coordValue ![a, b] = 1 / 3 * (a + b) := by
  have := integral_winner_two hb h2
  simp only [max_comm (b * _)] at this
  rw [meanTopBid_uniform, integral_winner_two ha h1, this]
  ring

/-- **Example EC.2, the third region, corrected.** For [`0 < β₁`](hyp:ha), [`0 ≤ β₂`](hyp:hb), and
[`β₁ ≥ 2 β₂`](hyp:h), [the mean highest bid is `(5/12) β₁ + β₂² / (3 β₁)`](goal). -/
theorem uniformExample_of_le_half {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : 2 * b ≤ a) :
    meanTopBid uniformSupply coordValue ![a, b] = 5 / 12 * a + b ^ 2 / (3 * a) := by
  have h1 := integral_winner_two (a := b) (b := a) hb (by linarith)
  have h2 := integral_split (a := b) (b := a) hb ha h
  simp only [max_comm (b * _)] at h1 h2
  rw [meanTopBid_uniform, h1, h2]
  field_simp
  ring

/-- **The printed formula in Example EC.2 fails.** At `β = (1, 4)`, where `β₂ ≥ 2 β₁`, [the mean
highest bid is `7/4` and the printed branch gives `11`](goal). -/
theorem uniformExample_counterexample :
    meanTopBid uniformSupply coordValue ![1, 4] = 7 / 4 ∧
      (5 / 12 - 1 / 3 * (1 / 4)) * 1 + 2 * 4 / (3 * 1) * 4 = (11 : ℝ) ∧
      meanTopBid uniformSupply coordValue ![1, 4] ≠
        (5 / 12 - 1 / 3 * (1 / 4)) * 1 + 2 * 4 / (3 * 1) * 4 := by
  have h : meanTopBid uniformSupply coordValue ![1, 4] = 7 / 4 := by
    rw [uniformExample_of_two_mul_le zero_le_one (by norm_num) (by norm_num)]; norm_num
  exact ⟨h, by norm_num, by rw [h]; norm_num⟩

/-- **Example EC.2, the Hessian for `β₂ > 2 β₁`, corrected.** For [`0 < β₁`](hyp:ha) and
[`2 β₁ < β₂`](hyp:h), [the partial derivatives of the mean highest bid are `2 β₁ / (3 β₂)` and
`5/12 - β₁² / (3 β₂²)` nearby, and the second partial derivatives at `β` are `2 / (3 β₂)`,
`-2 β₁ / (3 β₂²)`, and `2 β₁² / (3 β₂³)`](goal). The paper prints these with the roles of the two
buyers exchanged. -/
theorem uniformExample_hessian {a b : ℝ} (ha : 0 < a) (h : 2 * a < b) :
    (∀ᶠ p in 𝓝 (a, b),
      HasDerivAt (fun s => meanTopBid uniformSupply coordValue ![s, p.2])
          (2 * p.1 / (3 * p.2)) p.1 ∧
        HasDerivAt (fun s => meanTopBid uniformSupply coordValue ![p.1, s])
          (5 / 12 - p.1 ^ 2 / (3 * p.2 ^ 2)) p.2) ∧
      HasDerivAt (fun s => 2 * s / (3 * b)) (2 / (3 * b)) a ∧
      HasDerivAt (fun s => 2 * a / (3 * s)) (-(2 * a) / (3 * b ^ 2)) b ∧
      HasDerivAt (fun s => 5 / 12 - a ^ 2 / (3 * s ^ 2)) (2 * a ^ 2 / (3 * b ^ 3)) b := by
  have hb : 0 < b := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 2 * p.1 < p.2} :=
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd)
    filter_upwards [hopen.mem_nhds (show (a, b) ∈ _ from ⟨ha, h⟩)] with p hp
    obtain ⟨h1, h2⟩ := hp
    have hp2 : 0 < p.2 := by linarith
    constructor
    · have hd : HasDerivAt (fun s : ℝ => 5 / 12 * p.2 + s ^ 2 / (3 * p.2))
          (2 * p.1 / (3 * p.2)) p.1 := by
        have := (((hasDerivAt_id p.1).pow 2).div_const (3 * p.2)).const_add (5 / 12 * p.2)
        exact this.congr_deriv (by simp)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h1, gt_mem_nhds (show p.1 < p.2 / 2 by linarith)] with s hs hs'
      exact uniformExample_of_two_mul_le hs.le hp2 (by linarith)
    · have hd : HasDerivAt (fun s : ℝ => 5 / 12 * s + p.1 ^ 2 / (3 * s))
          (5 / 12 - p.1 ^ 2 / (3 * p.2 ^ 2)) p.2 := by
        have := ((hasDerivAt_id p.2).const_mul (5 / 12)).add
          ((hasDerivAt_const p.2 (p.1 ^ 2)).div ((hasDerivAt_id p.2).const_mul 3)
            (by simpa using hp2.ne'))
        refine this.congr_deriv ?_
        simp only [id]
        field_simp
        ring
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h2] with s hs
      exact uniformExample_of_two_mul_le h1.le (by linarith) hs.le
  · exact (((hasDerivAt_id a).const_mul 2).div_const (3 * b)).congr_deriv (by simp)
  · refine ((hasDerivAt_const b (2 * a)).div ((hasDerivAt_id b).const_mul 3)
      (by simpa using hb.ne')).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  · refine (((hasDerivAt_const b (a ^ 2)).div (((hasDerivAt_id b).pow 2).const_mul 3)
      (by simpa using hb.ne')).const_sub (5 / 12)).congr_deriv ?_
    simp only [id, Pi.pow_apply]
    field_simp
    ring

end ExperimentLib.LiaoKroerInference
