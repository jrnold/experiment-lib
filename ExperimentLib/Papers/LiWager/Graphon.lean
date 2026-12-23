/-
Li & Wager (arXiv:2007.13302v6), Examples 1 and 2 of Section 5 for the graphon coefficient
`Qᵢ = E[G(Uᵢ, Uⱼ)(fⱼ'(1, π) − fⱼ'(0, π))/g(Uⱼ) | Uᵢ]`.

* Example 1 (additive interference): `Qᵢ = 0` and `V = V₀` for every graphon
  (`graphonQ_eq_zero_of_additive`).
* Example 2 (disjoint communities, eq. `disjoint_bound`), with the sign condition the printed
  bound lacks (`half_integral_comQ_sq_le`): types in any probability space, measurable communities
  and loadings, and `φ` of one sign. `Examples.lean` has the counterexample without the sign
  condition and the step-graphon version.
-/
module

public import ExperimentLib.Papers.LiWager.Examples
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.Moments.Covariance

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace ExperimentLib

/-! ### Example 1 -/

section Additive

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- [The graph part of the linear coefficient](goal) (Theorem 4)
`Qᵢ = E[G(Uᵢ, Uⱼ)φⱼ/g(Uⱼ) | Uᵢ]`, `g(u) = ∫₀¹ G(u, t) dt`, for [a graphon](hyp:G), [the types of
two units](hyp:Ui,Uj) and [the derivative gap `φⱼ`](hyp:φ) under [a probability measure](hyp:μ). -/
noncomputable def graphonQ (μ : Measure Ω) (G : ℝ → ℝ → ℝ) (Ui Uj φ : Ω → ℝ) : Ω → ℝ :=
  μ[fun ω => G (Ui ω) (Uj ω) * φ ω / (∫ t in Icc (0 : ℝ) 1, G (Uj ω) t) |
    MeasurableSpace.comap Ui inferInstance]

/-- **Example 1 (additive interference).** If [`fⱼ(w, x) = aⱼ(w) + bⱼ(x)`](hyp:hf), then
[`fⱼ'(1, π) = fⱼ'(0, π)`, `Qᵢ = 0`, and `V = Var R + 2 Cov(R, Q) + E Q²` equals `V₀ = Var R`](goal)
for every graphon `G`. -/
theorem graphonQ_eq_zero_of_additive (μ : Measure Ω) (G : ℝ → ℝ → ℝ) (Ui Uj : Ω → ℝ)
    (f : Ω → Bool → ℝ → ℝ) (a : Ω → Bool → ℝ) (b : Ω → ℝ → ℝ)
    (hf : ∀ ω w x, f ω w x = a ω w + b ω x) (π : ℝ) (R : Ω → ℝ) :
    (∀ ω, deriv (f ω true) π = deriv (f ω false) π) ∧
      graphonQ μ G Ui Uj (fun ω => deriv (f ω true) π - deriv (f ω false) π) = 0 ∧
      Var[R; μ]
          + 2 * cov[R, graphonQ μ G Ui Uj
              (fun ω => deriv (f ω true) π - deriv (f ω false) π); μ]
          + ∫ ω, graphonQ μ G Ui Uj
              (fun ω => deriv (f ω true) π - deriv (f ω false) π) ω ^ 2 ∂μ
        = Var[R; μ] := by
  have hd : ∀ ω w, deriv (f ω w) π = deriv (b ω) π := by
    intro ω w
    have : f ω w = fun x => a ω w + b ω x := funext (hf ω w)
    rw [this, deriv_const_add]
  have hQ : graphonQ μ G Ui Uj (fun ω => deriv (f ω true) π - deriv (f ω false) π) = 0 := by
    unfold graphonQ
    have h0 : (fun ω => G (Ui ω) (Uj ω) * (deriv (f ω true) π - deriv (f ω false) π)
        / (∫ t in Icc (0 : ℝ) 1, G (Uj ω) t)) = 0 := by
      funext ω
      simp [hd]
    rw [h0, condExp_zero]
  refine ⟨fun ω => by rw [hd, hd], hQ, ?_⟩
  rw [hQ]
  simp

end Additive

/-! ### Example 2 -/

section Communities

variable {S K : Type*} [MeasurableSpace S] [Fintype K] [DecidableEq K] [MeasurableSpace K]
  [MeasurableSingletonClass K]

/-- [The expected degree](goal) `g(v) = ∫ G(v, w) dw` of the community graphon
`G(u, v) = a₀(u)a₀(v) + 1{com u = com v} a(u)a(v)`. -/
noncomputable def comDeg (μ : Measure S) (a0 a : S → ℝ) (com : S → K) (v : S) : ℝ :=
  ∫ w, exGraphon a0 a com v w ∂μ

/-- [The graph part of the linear coefficient](goal) `Q(u) = ∫ G(u, v)φ(v)/g(v) dv` for the
community graphon and [the mean derivative gap `φ`](hyp:φ). -/
noncomputable def comQ (μ : Measure S) (a0 a φ : S → ℝ) (com : S → K) (u : S) : ℝ :=
  ∫ v, exGraphon a0 a com u v * φ v / comDeg μ a0 a com v ∂μ

variable (μ : Measure S) [IsProbabilityMeasure μ]

omit [Fintype K] [IsProbabilityMeasure μ] in
/-- The paper's `g(v) = a₀(v)ā₀ + a(v)ā_{com v}`. -/
lemma comDeg_eq {a0 a : S → ℝ} {com : S → K} (hcom : Measurable com) (ha0 : Integrable a0 μ)
    (ha : Integrable a μ) (v : S) :
    comDeg μ a0 a com v
      = a0 v * ∫ w, a0 w ∂μ + a v * ∫ w in com ⁻¹' {com v}, a w ∂μ := by
  have hm : MeasurableSet (com ⁻¹' {com v}) := hcom (measurableSet_singleton _)
  have h : ∀ w, exGraphon a0 a com v w
      = a0 v * a0 w + (com ⁻¹' {com v}).indicator (fun w => a v * a w) w := by
    intro w
    by_cases hw : com v = com w
    · simp [exGraphon, indicator, hw]
    · simp [exGraphon, indicator, hw, Ne.symm hw]
  unfold comDeg
  simp only [h]
  rw [integral_add (ha0.const_mul _) ((ha.const_mul _).indicator hm), integral_const_mul,
    integral_indicator hm, integral_const_mul]

omit [Fintype K] [IsProbabilityMeasure μ] in
/-- **The pointwise step of Example 2 for `φ ≥ 0`**:
`0 ≤ Q(u) ≤ (a₀(u)/ā₀)∫φ + (a(u)/ā_{com u})∫_{I_{com u}} φ`. -/
lemma comQ_nonneg_le {a0 a φ : S → ℝ} {com : S → K} (hcom : Measurable com)
    (ha0i : Integrable a0 μ) (hai : Integrable a μ) (hφi : Integrable φ μ)
    (ha0 : ∀ v, 0 ≤ a0 v) (ha : ∀ v, 0 ≤ a v) (hφ : ∀ v, 0 ≤ φ v) (hb0 : 0 < ∫ v, a0 v ∂μ)
    (hb : ∀ k, 0 < ∫ v in com ⁻¹' {k}, a v ∂μ) (u : S) :
    0 ≤ comQ μ a0 a φ com u ∧
      comQ μ a0 a φ com u ≤ a0 u / (∫ v, a0 v ∂μ) * ∫ v, φ v ∂μ
        + a u / (∫ v in com ⁻¹' {com u}, a v ∂μ) * ∫ v in com ⁻¹' {com u}, φ v ∂μ := by
  have hm : MeasurableSet (com ⁻¹' {com u}) := hcom (measurableSet_singleton _)
  have hG : ∀ v, 0 ≤ exGraphon a0 a com u v := fun v => by
    unfold exGraphon
    have h1 := mul_nonneg (ha0 u) (ha0 v)
    have h2 := mul_nonneg (ha u) (ha v)
    split_ifs <;> linarith
  have hg := comDeg_eq μ hcom ha0i hai
  have hg0 : ∀ v, 0 ≤ comDeg μ a0 a com v := fun v => by
    rw [hg v]
    exact add_nonneg (mul_nonneg (ha0 v) hb0.le) (mul_nonneg (ha v) (hb _).le)
  have hF0 : ∀ v, 0 ≤ exGraphon a0 a com u v * φ v / comDeg μ a0 a com v := fun v =>
    div_nonneg (mul_nonneg (hG v) (hφ v)) (hg0 v)
  refine ⟨integral_nonneg hF0, ?_⟩
  have hr : a0 u / (∫ v, a0 v ∂μ) * ∫ v, φ v ∂μ
        + a u / (∫ v in com ⁻¹' {com u}, a v ∂μ) * ∫ v in com ⁻¹' {com u}, φ v ∂μ
      = ∫ v, (a0 u / (∫ v, a0 v ∂μ) * φ v + (com ⁻¹' {com u}).indicator
          (fun v => a u / (∫ v in com ⁻¹' {com u}, a v ∂μ) * φ v) v) ∂μ := by
    rw [integral_add (hφi.const_mul _) ((hφi.const_mul _).indicator hm), integral_const_mul,
      integral_indicator hm, integral_const_mul]
  rw [hr]
  refine integral_mono_of_nonneg (ae_of_all _ hF0)
    ((hφi.const_mul _).add ((hφi.const_mul _).indicator hm)) (ae_of_all _ fun v => ?_)
  have h1 : a0 v / comDeg μ a0 a com v ≤ 1 / ∫ v, a0 v ∂μ :=
    div_le_inv_of_mul_le (ha0 v) hb0 (by
      rw [hg v]; linarith [mul_nonneg (ha v) (hb (com v)).le])
  have t1 : a0 u * φ v * (a0 v / comDeg μ a0 a com v) ≤ a0 u / (∫ v, a0 v ∂μ) * φ v :=
    (mul_le_mul_of_nonneg_left h1 (mul_nonneg (ha0 u) (hφ v))).trans (le_of_eq (by ring))
  change exGraphon a0 a com u v * φ v / comDeg μ a0 a com v ≤ _ + _
  by_cases hv : com u = com v
  · have h2 : a v / comDeg μ a0 a com v ≤ 1 / ∫ w in com ⁻¹' {com u}, a w ∂μ :=
      div_le_inv_of_mul_le (ha v) (hb _) (by
        rw [hg v, hv]; linarith [mul_nonneg (ha0 v) hb0.le])
    have t2 : a u * φ v * (a v / comDeg μ a0 a com v)
        ≤ a u / (∫ w in com ⁻¹' {com u}, a w ∂μ) * φ v :=
      (mul_le_mul_of_nonneg_left h2 (mul_nonneg (ha u) (hφ v))).trans (le_of_eq (by ring))
    have hmem : v ∈ com ⁻¹' {com u} := by simp [hv]
    rw [indicator_of_mem hmem]
    refine le_trans (le_of_eq ?_) (add_le_add t1 t2)
    unfold exGraphon
    rw [ite_eq_left hv]
    ring
  · have hmem : v ∉ com ⁻¹' {com u} := by simp [Ne.symm hv]
    rw [indicator_of_notMem hmem, add_zero]
    refine le_trans (le_of_eq ?_) t1
    unfold exGraphon
    rw [ite_eq_right hv]
    ring

/-- Example 2's bound for `φ ≥ 0`. -/
lemma half_integral_comQ_sq_le_of_nonneg {a0 a φ : S → ℝ} {com : S → K} (hcom : Measurable com)
    (ha0m : Measurable a0) (ham : Measurable a) (hφi : Integrable φ μ)
    (ha0 : ∀ v, 0 ≤ a0 v ∧ a0 v ≤ 1) (ha : ∀ v, 0 ≤ a v ∧ a v ≤ 1) (hφ : ∀ v, 0 ≤ φ v)
    (hb0 : 0 < ∫ v, a0 v ∂μ) (hb : ∀ k, 0 < ∫ v in com ⁻¹' {k}, a v ∂μ) :
    (1 / 2) * ∫ u, comQ μ a0 a φ com u ^ 2 ∂μ
      ≤ (∫ u, a0 u ^ 2 ∂μ) / (∫ u, a0 u ∂μ) ^ 2 * (∫ u, φ u ∂μ) ^ 2
        + ∑ k, μ.real (com ⁻¹' {k})
            * ((⨍ u in com ⁻¹' {k}, a u ^ 2 ∂μ) / (⨍ u in com ⁻¹' {k}, a u ∂μ) ^ 2)
            * (⨍ u in com ⁻¹' {k}, φ u ∂μ) ^ 2 := by
  have hbd : ∀ {h : S → ℝ}, Measurable h → (∀ v, 0 ≤ h v ∧ h v ≤ 1) → Integrable h μ :=
    fun hm h01 => Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_of_nonneg (h01 v).1]; exact (h01 v).2)
  have hsq01 : ∀ {h : S → ℝ}, (∀ v, 0 ≤ h v ∧ h v ≤ 1) → ∀ v, 0 ≤ h v ^ 2 ∧ h v ^ 2 ≤ 1 :=
    fun h01 v => ⟨sq_nonneg _, pow_le_one₀ (h01 v).1 (h01 v).2⟩
  have ha0i := hbd ha0m ha0
  have hai := hbd ham ha
  have ha02 := hbd (ha0m.pow_const 2) (hsq01 ha0)
  have ha2 := hbd (ham.pow_const 2) (hsq01 ha)
  have hm : ∀ k, MeasurableSet (com ⁻¹' {k}) := fun k => hcom (measurableSet_singleton _)
  set A0 := ∫ v, a0 v ∂μ
  set Φ := ∫ v, φ v ∂μ
  set A : K → ℝ := fun k => ∫ v in com ⁻¹' {k}, a v ∂μ with hA
  set F : K → ℝ := fun k => ∫ v in com ⁻¹' {k}, φ v ∂μ with hF
  -- the squared bound, with the community part written as a sum of indicators
  have hpt : ∀ u, comQ μ a0 a φ com u ^ 2
      ≤ 2 * (a0 u ^ 2 * (Φ / A0) ^ 2
        + ∑ k, (com ⁻¹' {k}).indicator (fun u => a u ^ 2 * (F k / A k) ^ 2) u) := by
    intro u
    obtain ⟨h0, h1⟩ := comQ_nonneg_le μ hcom ha0i hai hφi (fun v => (ha0 v).1)
      (fun v => (ha v).1) hφ hb0 hb u
    have hs : ∑ k, (com ⁻¹' {k}).indicator (fun u => a u ^ 2 * (F k / A k) ^ 2) u
        = a u ^ 2 * (F (com u) / A (com u)) ^ 2 := by
      rw [Finset.sum_eq_single (com u)]
      · exact indicator_of_mem (by simp) _
      · intro k _ hk
        exact indicator_of_notMem (by simpa using Ne.symm hk) _
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hs]
    have h2 := pow_le_pow_left₀ h0 h1 2
    refine h2.trans ?_
    have e : a0 u ^ 2 * (Φ / A0) ^ 2 + a u ^ 2 * (F (com u) / A (com u)) ^ 2
        = (a0 u / A0 * Φ) ^ 2 + (a u / A (com u) * F (com u)) ^ 2 := by ring
    rw [e]
    change (a0 u / A0 * Φ + a u / A (com u) * F (com u)) ^ 2 ≤ _
    nlinarith [sq_nonneg (a0 u / A0 * Φ - a u / A (com u) * F (com u))]
  have hi1 : Integrable (fun u => a0 u ^ 2 * (Φ / A0) ^ 2) μ := ha02.mul_const _
  have hi2 : ∀ k ∈ (Finset.univ : Finset K), Integrable
      ((com ⁻¹' {k}).indicator (fun u => a u ^ 2 * (F k / A k) ^ 2)) μ :=
    fun k _ => (ha2.mul_const _).indicator (hm k)
  have hI := integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun u => sq_nonneg _)
    ((hi1.add (integrable_finsetSum _ hi2)).const_mul 2) (ae_of_all _ hpt)
  have hR : ∫ u, 2 * (a0 u ^ 2 * (Φ / A0) ^ 2
        + ∑ k, (com ⁻¹' {k}).indicator (fun u => a u ^ 2 * (F k / A k) ^ 2) u) ∂μ
      = 2 * ((∫ u, a0 u ^ 2 ∂μ) * (Φ / A0) ^ 2
        + ∑ k, (∫ u in com ⁻¹' {k}, a u ^ 2 ∂μ) * (F k / A k) ^ 2) := by
    rw [integral_const_mul, integral_add hi1 (integrable_finsetSum _ hi2), integral_mul_const,
      integral_finsetSum _ hi2]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator (hm k), integral_mul_const]
  have hP : ∀ k, μ.real (com ⁻¹' {k}) ≠ 0 := by
    intro k h0
    have hz : μ (com ⁻¹' {k}) = 0 := (measureReal_eq_zero_iff).mp h0
    have := hb k
    rw [setIntegral_measure_zero _ hz] at this
    exact lt_irrefl _ this
  have hK : ∀ k, μ.real (com ⁻¹' {k})
        * ((⨍ u in com ⁻¹' {k}, a u ^ 2 ∂μ) / (⨍ u in com ⁻¹' {k}, a u ∂μ) ^ 2)
        * (⨍ u in com ⁻¹' {k}, φ u ∂μ) ^ 2
      = (∫ u in com ⁻¹' {k}, a u ^ 2 ∂μ) * (F k / A k) ^ 2 := by
    intro k
    have hAk : A k ≠ 0 := (hb k).ne'
    have hPk := hP k
    rw [setAverage_eq, setAverage_eq, setAverage_eq]
    simp only [smul_eq_mul]
    change μ.real (com ⁻¹' {k}) * ((μ.real (com ⁻¹' {k}))⁻¹ * (∫ u in com ⁻¹' {k}, a u ^ 2 ∂μ)
      / ((μ.real (com ⁻¹' {k}))⁻¹ * A k) ^ 2) * ((μ.real (com ⁻¹' {k}))⁻¹ * F k) ^ 2 = _
    field_simp
  rw [Finset.sum_congr rfl fun k _ => hK k]
  have hI' := hI.trans_eq hR
  have e0 : (∫ u, a0 u ^ 2 ∂μ) / A0 ^ 2 * Φ ^ 2 = (∫ u, a0 u ^ 2 ∂μ) * (Φ / A0) ^ 2 := by ring
  rw [e0]
  linarith

/-- **Example 2 (eq. `disjoint_bound`) with the missing sign condition.** Let the types have [any
law `μ`](hyp:μ), let [finitely many measurable communities](hyp:hcom) partition them, and let the
[loadings be measurable with values in `[0, 1]`](hyp:ha0m,ham,ha0,ha), with [`ā₀ > 0`](hyp:hb0) and
[`āₖ > 0`](hyp:hb) (the bound divides by them). If the [integrable](hyp:hφi)
`φ(u) = E[f'(1, π) − f'(0, π) | U = u]` is [nonnegative everywhere or nonpositive
everywhere](hyp:hφ), then [`½E[Q²] ≤ (E[a₀²]/E[a₀]²)E[φ]² + ∑ₖ P(Iₖ)(E[aₖ² | Iₖ]/E[aₖ | Iₖ]²)
E[φ | Iₖ]²`](goal). Without the sign condition the bound is false
(`exQ_sq_bound_fails_of_neg_phi`). -/
theorem half_integral_comQ_sq_le {a0 a φ : S → ℝ} {com : S → K} (hcom : Measurable com)
    (ha0m : Measurable a0) (ham : Measurable a) (hφi : Integrable φ μ)
    (ha0 : ∀ v, 0 ≤ a0 v ∧ a0 v ≤ 1) (ha : ∀ v, 0 ≤ a v ∧ a v ≤ 1)
    (hφ : (∀ v, 0 ≤ φ v) ∨ (∀ v, φ v ≤ 0))
    (hb0 : 0 < ∫ v, a0 v ∂μ) (hb : ∀ k, 0 < ∫ v in com ⁻¹' {k}, a v ∂μ) :
    (1 / 2) * ∫ u, comQ μ a0 a φ com u ^ 2 ∂μ
      ≤ (∫ u, a0 u ^ 2 ∂μ) / (∫ u, a0 u ∂μ) ^ 2 * (∫ u, φ u ∂μ) ^ 2
        + ∑ k, μ.real (com ⁻¹' {k})
            * ((⨍ u in com ⁻¹' {k}, a u ^ 2 ∂μ) / (⨍ u in com ⁻¹' {k}, a u ∂μ) ^ 2)
            * (⨍ u in com ⁻¹' {k}, φ u ∂μ) ^ 2 := by
  rcases hφ with h | h
  · exact half_integral_comQ_sq_le_of_nonneg μ hcom ha0m ham hφi ha0 ha h hb0 hb
  · have hn := half_integral_comQ_sq_le_of_nonneg μ (φ := fun v => -φ v) hcom ha0m ham hφi.neg
      ha0 ha (fun v => neg_nonneg.mpr (h v)) hb0 hb
    have hQ : ∀ u, comQ μ a0 a (fun v => -φ v) com u = -comQ μ a0 a φ com u := fun u => by
      unfold comQ
      rw [← integral_neg]
      congr 1
      funext v
      ring
    simpa only [hQ, neg_sq, integral_neg, setAverage_eq, smul_neg] using hn

end Communities

end ExperimentLib
