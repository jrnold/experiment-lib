/-
The univariate Delta method, eq. (1) of Deng, Knoblich & Lu (arXiv:1803.06336v4), Section 1.2.

* `delta_univariate`: if `√n (Tₙ − θ) ⇒ N(0, 1)` and `φ` is measurable with derivative `φ'` at `θ`,
  then `√n (φ(Tₙ) − φ(θ)) ⇒ N(0, φ'²)`. This specializes PaperLib's
  `tendstoInDistribution_smul_fderiv_of_hasFDerivAt`.
* `delta_continuous_counterexample`: continuity of `φ`, which is all the text asks for, is not
  enough. For `φ(x) = |x|` at `θ = 0` the limit is `|N(0, 1)|`, which is not normal.
-/
module

public import ExperimentLib.Papers.DengKnoblichLu.Coverage
public import PaperLib.Statistics.Asymptotic.DeltaMethod

@[expose] public section

open scoped Topology NNReal
open MeasureTheory ProbabilityTheory Filter

namespace ExperimentLib
namespace DengKnoblichLu

/-- **The univariate Delta method** (eq. (1)). -/
theorem delta_univariate {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {φ : ℝ → ℝ} {θ d : ℝ} (hT : ∀ n, AEMeasurable (T n) P)
    (hφm : Measurable φ) (hφ : HasDerivAt φ d θ) (hZ : HasLaw Z (gaussianReal 0 1) P')
    (h : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (T n ω - θ)) atTop Z
      (fun _ => P) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (φ (T n ω) - φ θ)) atTop
        (fun ω => d * Z ω) (fun _ => P) P' ∧
      HasLaw (fun ω => d * Z ω) (gaussianReal 0 (d ^ 2).toNNReal) P' := by
  constructor
  · have hd := tendstoInDistribution_smul_fderiv_of_hasFDerivAt
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hT hφm hφ.hasFDerivAt h
    simpa [mul_comm d] using hd
  · exact (hasLaw_const_mul_gaussian (τ := d) rfl).comp hZ

/-- **"Any continuous transformation" is false** (Section 1.2). With `g ~ N(0, 1)`,
`Tₙ = g/√n`, `θ = 0` and the continuous `φ(x) = |x|`, `√n (Tₙ − θ) ⇒ N(0, 1)` but
`√n (φ(Tₙ) − φ(θ))` converges to no normal law. -/
theorem delta_continuous_counterexample :
    Continuous (fun x : ℝ => |x|) ∧
    TendstoInDistribution (fun (n : ℕ) (g : ℝ) => Real.sqrt n * (g / Real.sqrt n - 0)) atTop
      (id : ℝ → ℝ) (fun _ => gaussianReal 0 1) (gaussianReal 0 1) ∧
    ∀ (m : ℝ) (v : ℝ≥0), ¬ TendstoInDistribution
      (fun (n : ℕ) (g : ℝ) => Real.sqrt n * (|g / Real.sqrt n| - |(0 : ℝ)|)) atTop
      (id : ℝ → ℝ) (fun _ => gaussianReal 0 1) (gaussianReal m v) := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.sqrt_pos.mpr (by exact_mod_cast hn)
  refine ⟨continuous_abs, ?_, fun m v h => ?_⟩
  · refine tendstoInDistribution_of_ae_eventually_eq (T := fun _ => id)
      (tendstoInDistribution_const aemeasurable_id)
      (fun n => Measurable.aestronglyMeasurable (by fun_prop))
      (fun n => measurable_id.aestronglyMeasurable) (ae_of_all _ fun g => ?_)
    filter_upwards [hpos] with n hn
    rw [sub_zero, mul_div_cancel₀ _ hn.ne', id]
  · have habs : TendstoInDistribution
        (fun (n : ℕ) (g : ℝ) => Real.sqrt n * (|g / Real.sqrt n| - |(0 : ℝ)|)) atTop
        (fun g : ℝ => |g|) (fun _ => gaussianReal 0 1) (gaussianReal 0 1) := by
      refine tendstoInDistribution_of_ae_eventually_eq (T := fun _ g => |g|)
        (tendstoInDistribution_const continuous_abs.measurable.aemeasurable)
        (fun n => h.forall_aemeasurable n |>.aestronglyMeasurable)
        (fun n => continuous_abs.measurable.aestronglyMeasurable) (ae_of_all _ fun g => ?_)
      filter_upwards [hpos] with n hn
      rw [abs_zero, sub_zero, abs_div, abs_of_pos hn, mul_div_cancel₀ _ hn.ne']
    have hu := tendstoInDistribution_unique _ h habs
    rw [Measure.map_id] at hu
    have hneg : gaussianReal m v (Set.Iio 0) = 0 := by
      rw [hu, Measure.map_apply continuous_abs.measurable measurableSet_Iio]
      convert measure_empty (μ := gaussianReal 0 1) using 2
      ext g
      simp
    by_cases hv : v = 0
    · subst hv
      have h1 : gaussianReal m 0 {m} = 1 := by simp [gaussianReal_zero_var]
      rw [hu, Measure.map_apply continuous_abs.measurable (measurableSet_singleton m)] at h1
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      have h0 : gaussianReal 0 1 ((fun g : ℝ => |g|) ⁻¹' {m}) = 0 := by
        refine measure_mono_null (t := {m, -m}) (fun g hg => ?_)
          ((Set.toFinite _).measure_zero _)
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg
        rcases abs_choice g with h' | h'
        · left; linarith
        · right; simp only [Set.mem_singleton_iff]; linarith
      rw [h0] at h1
      exact zero_ne_one h1
    · have := (gaussianReal_absolutelyContinuous' m hv) hneg
      simp at this

end DengKnoblichLu
end ExperimentLib
