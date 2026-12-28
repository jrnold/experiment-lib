module

public import ExperimentLib.Papers.ShekharHoward.DesignChoice
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Shekhar & Howard, eq. (4): the empirical exposure-geometry score

The score of [shekhar2026] averages, over units, the paired `L¹` gap between a unit's exposure
coordinates (own treatment, budget-pool share, graph share, lagged treatment) and the all-treated
launch profile. Every coordinate lies in `[0, 1]` and equals one at launch, so each gap is linear in
the assignment. The expected score is therefore `1 − p` whenever every unit is treated with
probability `p`, for any joint law of the assignment, any graph, any budget pools, and any grid
point. The same holds for the population term `W1(P_d, P_⋆)` under the same `L¹` metric, because
the launch exposure is a point mass.

## Main definitions

* `IsShare`: nonnegative weights with rows summing to one, so `share a z i` is a treated share.
* `empiricalGeometry`: the score of eq. (4).
* `exposureFeature`, `launchFeature`, `designExposure`: the four exposure coordinates in `ℝ⁴` with
  the `L¹` metric, their launch value, and the exposure distribution `P_d` of a design.

## Main results

* `integral_empiricalGeometry`: the expected score is `1 − p`.
* `W1_designExposure`: `W1(P_d, P_⋆) = (1 + γ_g + γ_b + λ)(1 − p)`.
* `empiricalGeometry_eq_of_balanced`: when the share weights also have unit column sums (as for
  shares within a partition, `isShare_groupWeights` and `sum_groupWeights_left`), the realized score
  depends on the assignment only through its current and lagged treated fractions.

## References

* [shekhar2026] P. Shekhar and C. Howard, *Choosing Online Experiment Designs under Interference
  in Ads, Recommendations, and Member-Experience Systems*, arXiv:2605.25290, eqs. (3) and (4).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

@[expose] public section

namespace ExperimentLib.ShekharHoward

variable {ι : Type*} [Fintype ι]

/-! ### Exposure shares -/

/-- The weighted share `∑ j, a i j * z j` of unit `i`'s neighborhood or budget pool. -/
def share (a : ι → ι → ℝ) (z : ι → ℝ) (i : ι) : ℝ := ∑ j, a i j * z j

/-- The weights define shares: they are nonnegative and each row sums to one. -/
structure IsShare (a : ι → ι → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ a i j
  sum_eq_one : ∀ i, ∑ j, a i j = 1

/-- [Treatments at most one](hyp:hz) give [shares at most one](goal). -/
lemma IsShare.share_le_one {a : ι → ι → ℝ} (ha : IsShare a) {z : ι → ℝ} (hz : ∀ i, z i ≤ 1)
    (i : ι) : share a z i ≤ 1 := by
  rw [← ha.sum_eq_one i]
  exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (ha.nonneg i j) (hz j)

/-- The equal weights of the groups of `g`: `1/m` within a group of `m` units, zero across. -/
noncomputable def groupWeights {κ : Type*} [DecidableEq κ] (g : ι → κ) (i j : ι) : ℝ :=
  if g i = g j then ((Finset.univ.filter fun k => g k = g i).card : ℝ)⁻¹ else 0

/-- [Each unit's group weights sum to one](goal). -/
lemma sum_groupWeights_right {κ : Type*} [DecidableEq κ] (g : ι → κ) (i : ι) :
    ∑ j, groupWeights g i j = 1 := by
  have hne : ((Finset.univ.filter fun k => g k = g i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨i, by simp⟩)
  unfold groupWeights
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.univ.filter fun j => g i = g j) = Finset.univ.filter fun k => g k = g i := by
    ext k; simp [eq_comm]
  rw [this, mul_inv_cancel₀ hne]

/-- The group weights [are symmetric](goal). -/
lemma groupWeights_comm {κ : Type*} [DecidableEq κ] (g : ι → κ) (i j : ι) :
    groupWeights g i j = groupWeights g j i := by
  unfold groupWeights
  by_cases h : g i = g j
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- [Each unit receives total group weight one](goal). -/
lemma sum_groupWeights_left {κ : Type*} [DecidableEq κ] (g : ι → κ) (j : ι) :
    ∑ i, groupWeights g i j = 1 := by
  simp_rw [groupWeights_comm g _ j]; exact sum_groupWeights_right g j

/-- [Within-group shares are shares](goal). -/
lemma isShare_groupWeights {κ : Type*} [DecidableEq κ] (g : ι → κ) : IsShare (groupWeights g) where
  nonneg i j := by unfold groupWeights; split <;> positivity
  sum_eq_one := sum_groupWeights_right g

/-! ### The score of eq. (4) -/

/-- Unit `i`'s bracket in eq. (4), with budget weights `B`, graph weights `A`, current treatments
`z`, and lagged treatments `zlag`. -/
def exposureGap (γg γb lam : ℝ) (A B : ι → ι → ℝ) (z zlag : ι → ℝ) (i : ι) : ℝ :=
  |1 - z i| + γb * |1 - share B z i| + γg * |1 - share A z i| + lam * |1 - zlag i|

/-- **Eq. (4).** The empirical exposure-geometry score `Ĝ_d(θ)` of one assignment. -/
noncomputable def empiricalGeometry (γg γb lam : ℝ) (A B : ι → ι → ℝ) (z zlag : ι → ℝ) : ℝ :=
  1 / (1 + γg + γb + lam) * (1 / Fintype.card ι * ∑ i, exposureGap γg γb lam A B z zlag i)

/-- For [treatments at most one](hyp:hz), [the bracket of eq. (4) is linear in the
assignment](goal). -/
lemma exposureGap_eq {γg γb lam : ℝ} {A B : ι → ι → ℝ} (hA : IsShare A) (hB : IsShare B)
    {z zlag : ι → ℝ} (hz : ∀ i, z i ≤ 1) (hzlag : ∀ i, zlag i ≤ 1) (i : ι) :
    exposureGap γg γb lam A B z zlag i =
      (1 - z i) + γb * (1 - share B z i) + γg * (1 - share A z i) + lam * (1 - zlag i) := by
  unfold exposureGap
  rw [abs_of_nonneg (sub_nonneg.2 (hz i)), abs_of_nonneg (sub_nonneg.2 (hzlag i)),
    abs_of_nonneg (sub_nonneg.2 (hB.share_le_one hz i)),
    abs_of_nonneg (sub_nonneg.2 (hA.share_le_one hz i))]

/-- **The realized score.** If [every unit also receives total weight one](hyp:hA'), as for shares
within a partition, then [the score depends on the assignment only through the current and lagged
treated fractions](goal). -/
theorem empiricalGeometry_eq_of_balanced [Nonempty ι] {γg γb lam : ℝ} {A B : ι → ι → ℝ}
    (hA : IsShare A) (hB : IsShare B) (hA' : ∀ j, ∑ i, A i j = 1) (hB' : ∀ j, ∑ i, B i j = 1)
    {z zlag : ι → ℝ} (hz : ∀ i, z i ≤ 1) (hzlag : ∀ i, zlag i ≤ 1) :
    empiricalGeometry γg γb lam A B z zlag =
      ((1 + γg + γb) * (1 - (∑ i, z i) / Fintype.card ι) +
        lam * (1 - (∑ i, zlag i) / Fintype.card ι)) / (1 + γg + γb + lam) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have key : ∀ a : ι → ι → ℝ, (∀ j, ∑ i, a i j = 1) → ∑ i, share a z i = ∑ i, z i := by
    intro a ha
    unfold share
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ha, one_mul]
  unfold empiricalGeometry
  simp_rw [exposureGap_eq hA hB hz hzlag, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, key A hA', key B hB', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-! ### Expectation over the design -/

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z Zlag : Ω → ι → ℝ}

omit [Fintype ι] in
/-- [A measurable treatment](hyp:hZ) [in `[0, 1]`](hyp:h01) [is integrable](goal). -/
lemma integrable_of_mem_Icc (hZ : ∀ i, Measurable fun ω => Z ω i)
    (h01 : ∀ ω i, Z ω i ∈ Icc (0 : ℝ) 1) (i : ι) : Integrable (fun ω => Z ω i) μ :=
  Integrable.of_bound (hZ i).aestronglyMeasurable 1 <| Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h01 ω i).1]; exact (h01 ω i).2

omit [IsProbabilityMeasure μ] in
/-- [The share is integrable](goal). -/
lemma integrable_share (a : ι → ι → ℝ) (hZ : ∀ i, Integrable (fun ω => Z ω i) μ) (i : ι) :
    Integrable (fun ω => share a (Z ω) i) μ :=
  integrable_finsetSum _ fun j _ => (hZ j).const_mul _

omit [IsProbabilityMeasure μ] in
/-- [The expected share is `p`](goal) when [every unit is treated with probability `p`](hyp:hp). -/
lemma integral_share {a : ι → ι → ℝ} (ha : IsShare a) (hZ : ∀ i, Integrable (fun ω => Z ω i) μ)
    {p : ℝ} (hp : ∀ i, ∫ ω, Z ω i ∂μ = p) (i : ι) : ∫ ω, share a (Z ω) i ∂μ = p := by
  unfold share
  rw [integral_finsetSum _ fun j _ => (hZ j).const_mul _]
  simp_rw [integral_const_mul, hp, ← Finset.sum_mul, ha.sum_eq_one, one_mul]

/-- `1 − f` [has mean `1 − p`](goal) when [`f` has mean `p`](hyp:hp). -/
lemma integral_one_sub {f : Ω → ℝ} (hf : Integrable f μ) {p : ℝ} (hp : ∫ ω, f ω ∂μ = p) :
    ∫ ω, (1 - f ω) ∂μ = 1 - p := by
  rw [integral_sub (integrable_const _) hf, hp]; simp

variable {γg γb lam : ℝ} {A B : ι → ι → ℝ} {p : ℝ}

/-- The bracket of eq. (4) [is integrable, with mean `(1 + γ_g + γ_b + λ)(1 − p)`](goal). -/
lemma integral_exposureGap (hA : IsShare A) (hB : IsShare B)
    (hZ : ∀ i, Measurable fun ω => Z ω i) (h01 : ∀ ω i, Z ω i ∈ Icc (0 : ℝ) 1)
    (hZlag : ∀ i, Measurable fun ω => Zlag ω i) (h01lag : ∀ ω i, Zlag ω i ∈ Icc (0 : ℝ) 1)
    (hp : ∀ i, ∫ ω, Z ω i ∂μ = p) (hplag : ∀ i, ∫ ω, Zlag ω i ∂μ = p) (i : ι) :
    Integrable (fun ω => exposureGap γg γb lam A B (Z ω) (Zlag ω) i) μ ∧
      ∫ ω, exposureGap γg γb lam A B (Z ω) (Zlag ω) i ∂μ = (1 + γg + γb + lam) * (1 - p) := by
  have iZ := integrable_of_mem_Icc (μ := μ) hZ h01
  have iL := integrable_of_mem_Icc (μ := μ) hZlag h01lag
  have c := integrable_const (μ := μ) (1 : ℝ)
  have i1 : Integrable (fun ω => 1 - Z ω i) μ := c.sub (iZ i)
  have i2 : Integrable (fun ω => γb * (1 - share B (Z ω) i)) μ :=
    (c.sub (integrable_share B iZ i)).const_mul _
  have i3 : Integrable (fun ω => γg * (1 - share A (Z ω) i)) μ :=
    (c.sub (integrable_share A iZ i)).const_mul _
  have i4 : Integrable (fun ω => lam * (1 - Zlag ω i)) μ := (c.sub (iL i)).const_mul _
  have i12 : Integrable (fun ω => 1 - Z ω i + γb * (1 - share B (Z ω) i)) μ := i1.add i2
  have i123 : Integrable (fun ω => 1 - Z ω i + γb * (1 - share B (Z ω) i) +
      γg * (1 - share A (Z ω) i)) μ := i12.add i3
  have heq : (fun ω => exposureGap γg γb lam A B (Z ω) (Zlag ω) i) = fun ω =>
      1 - Z ω i + γb * (1 - share B (Z ω) i) + γg * (1 - share A (Z ω) i) +
        lam * (1 - Zlag ω i) :=
    funext fun ω => exposureGap_eq hA hB (fun j => (h01 ω j).2) (fun j => (h01lag ω j).2) i
  rw [heq]
  refine ⟨i123.add i4, ?_⟩
  rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_one_sub (iZ i) (hp i), integral_one_sub (iL i) (hplag i),
    integral_one_sub (integrable_share B iZ i) (integral_share hB iZ hp i),
    integral_one_sub (integrable_share A iZ i) (integral_share hA iZ hp i)]
  ring

/-- **The expected score of eq. (4) is `1 − p` for every design.** Let the current and lagged
treatments be measurable and [in `[0, 1]`](hyp:h01), with any joint law under which every unit is
treated with [probability `p` now](hyp:hp) and [in the previous period](hyp:hplag). For any
[graph shares](hyp:hA), any [budget shares](hyp:hB), and any grid point with
[a positive normalizer](hyp:hc), [the expected score is `1 − p`](goal). -/
theorem integral_empiricalGeometry [Nonempty ι] (hc : 0 < 1 + γg + γb + lam)
    (hA : IsShare A) (hB : IsShare B)
    (hZ : ∀ i, Measurable fun ω => Z ω i) (h01 : ∀ ω i, Z ω i ∈ Icc (0 : ℝ) 1)
    (hZlag : ∀ i, Measurable fun ω => Zlag ω i) (h01lag : ∀ ω i, Zlag ω i ∈ Icc (0 : ℝ) 1)
    (hp : ∀ i, ∫ ω, Z ω i ∂μ = p) (hplag : ∀ i, ∫ ω, Zlag ω i ∂μ = p) :
    ∫ ω, empiricalGeometry γg γb lam A B (Z ω) (Zlag ω) ∂μ = 1 - p := by
  have h := integral_exposureGap (γg := γg) (γb := γb) (lam := lam) hA hB hZ h01 hZlag h01lag
    hp hplag
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold empiricalGeometry
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => (h i).1]
  simp_rw [fun i => (h i).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-! ### The population term under the paired `L¹` metric -/

/-- Unit `i`'s exposure feature `(Z_i, γ_b Z̄_budget, γ_g Z̄_graph, λ Z_lag)` in `ℝ⁴` with the `L¹`
metric. -/
noncomputable def exposureFeature (γg γb lam : ℝ) (A B : ι → ι → ℝ) (z zlag : ι → ℝ) (i : ι) :
    PiLp 1 fun _ : Fin 4 => ℝ :=
  WithLp.toLp 1 ![z i, γb * share B z i, γg * share A z i, lam * zlag i]

/-- The launch feature `(1, γ_b, γ_g, λ)`, the same for every unit. -/
noncomputable def launchFeature (γg γb lam : ℝ) : PiLp 1 fun _ : Fin 4 => ℝ :=
  WithLp.toLp 1 ![1, γb, γg, lam]

/-- The `L¹` distance from a unit's feature to launch [is its bracket in eq. (4)](goal). -/
lemma dist_exposureFeature (hγg : 0 ≤ γg) (hγb : 0 ≤ γb) (hlam : 0 ≤ lam) (z zlag : ι → ℝ)
    (i : ι) : dist (exposureFeature γg γb lam A B z zlag i) (launchFeature γg γb lam) =
      exposureGap γg γb lam A B z zlag i := by
  have key : ∀ c x : ℝ, 0 ≤ c → |c * x - c| = c * |1 - x| := fun c x hc => by
    rw [show c * x - c = c * (x - 1) by ring, abs_mul, abs_of_nonneg hc, abs_sub_comm]
  rw [PiLp.dist_eq_of_L1, Fin.sum_univ_four]
  simp only [exposureFeature, launchFeature, exposureGap, Real.dist_eq, Matrix.cons_val]
  rw [key _ _ hγg, key _ _ hγb, key _ _ hlam, abs_sub_comm]

/-- The design-induced exposure distribution `P_d = (1/n) ∑ i, law of unit i's feature`. -/
noncomputable def designExposure (μ : Measure Ω) (γg γb lam : ℝ) (A B : ι → ι → ℝ)
    (Z Zlag : Ω → ι → ℝ) : Measure (PiLp 1 fun _ : Fin 4 => ℝ) :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ •
    ∑ i, μ.map fun ω => exposureFeature γg γb lam A B (Z ω) (Zlag ω) i

omit [IsProbabilityMeasure μ] in
/-- [Measurable treatments](hyp:hZ) give [a measurable feature](goal). -/
lemma measurable_exposureFeature (hZ : ∀ i, Measurable fun ω => Z ω i)
    (hZlag : ∀ i, Measurable fun ω => Zlag ω i) (i : ι) :
    Measurable fun ω => exposureFeature γg γb lam A B (Z ω) (Zlag ω) i := by
  have hs : ∀ a : ι → ι → ℝ, Measurable fun ω => share a (Z ω) i := fun a =>
    Finset.measurable_sum _ fun j _ => (hZ j).const_mul _
  refine (WithLp.measurable_toLp 1 _).comp (measurable_pi_iff.2 fun k => ?_)
  fin_cases k
  · exact hZ i
  · exact (hs B).const_mul _
  · exact (hs A).const_mul _
  · exact (hZlag i).const_mul _

/-- [`P_d` is a probability measure](goal). -/
lemma isProbabilityMeasure_designExposure [Nonempty ι] (hZ : ∀ i, Measurable fun ω => Z ω i)
    (hZlag : ∀ i, Measurable fun ω => Zlag ω i) :
    IsProbabilityMeasure (designExposure μ γg γb lam A B Z Zlag) := by
  refine ⟨?_⟩
  have h1 : ∀ i, (μ.map fun ω => exposureFeature γg γb lam A B (Z ω) (Zlag ω) i) univ = 1 :=
    fun i => by
      rw [Measure.map_apply (measurable_exposureFeature hZ hZlag i) MeasurableSet.univ]; simp
  simp only [designExposure, smul_apply, sum_apply, h1, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- **The population geometry term (eq. 3) under the paired `L¹` metric.** For
[nonnegative](hyp:hγg) [grid](hyp:hγb) [weights](hyp:hlam) and any design that treats every unit
with [probability `p` now](hyp:hp) and [in the previous period](hyp:hplag),
[`W1(P_d, P_⋆) = (1 + γ_g + γ_b + λ)(1 − p)`](goal). The launch exposure `P_⋆` is a point mass
because every unit has the same launch feature. -/
theorem W1_designExposure [Nonempty ι] (hγg : 0 ≤ γg) (hγb : 0 ≤ γb) (hlam : 0 ≤ lam)
    (hA : IsShare A) (hB : IsShare B)
    (hZ : ∀ i, Measurable fun ω => Z ω i) (h01 : ∀ ω i, Z ω i ∈ Icc (0 : ℝ) 1)
    (hZlag : ∀ i, Measurable fun ω => Zlag ω i) (h01lag : ∀ ω i, Zlag ω i ∈ Icc (0 : ℝ) 1)
    (hp : ∀ i, ∫ ω, Z ω i ∂μ = p) (hplag : ∀ i, ∫ ω, Zlag ω i ∂μ = p) :
    (W1 (designExposure μ γg γb lam A B Z Zlag)
      (Measure.dirac (launchFeature γg γb lam))).toReal = (1 + γg + γb + lam) * (1 - p) := by
  have := isProbabilityMeasure_designExposure (μ := μ) (γg := γg) (γb := γb) (lam := lam)
    (A := A) (B := B) hZ hZlag
  have h := integral_exposureGap (γg := γg) (γb := γb) (lam := lam) hA hB hZ h01 hZlag h01lag
    hp hplag
  have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hunit : ∀ i, ∫⁻ x, edist x (launchFeature γg γb lam)
      ∂(μ.map fun ω => exposureFeature γg γb lam A B (Z ω) (Zlag ω) i) =
        ENNReal.ofReal ((1 + γg + γb + lam) * (1 - p)) := fun i => by
    rw [lintegral_map (measurable_edist_const _) (measurable_exposureFeature hZ hZlag i),
      ← (h i).2, ofReal_integral_eq_lintegral_ofReal (h i).1]
    · simp_rw [edist_dist, dist_exposureFeature hγg hγb hlam]
    · refine Filter.Eventually.of_forall fun ω => ?_
      change 0 ≤ exposureGap γg γb lam A B (Z ω) (Zlag ω) i
      rw [← dist_exposureFeature hγg hγb hlam]; exact dist_nonneg
  have hp1 : 0 ≤ (1 + γg + γb + lam) * (1 - p) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [← (h i).2]
    refine integral_nonneg fun ω => ?_
    change 0 ≤ exposureGap γg γb lam A B (Z ω) (Zlag ω) i
    rw [← dist_exposureFeature hγg hγb hlam]; exact dist_nonneg
  rw [W1_dirac_right, designExposure, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp_rw [hunit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _), one_mul,
    ENNReal.toReal_ofReal hp1]

end Expectation

end ExperimentLib.ShekharHoward
