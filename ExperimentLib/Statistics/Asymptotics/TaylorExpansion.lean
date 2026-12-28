module

public import ExperimentLib.Statistics.Asymptotics.BoundedInProbability
public import TauCeti.Analysis.Calculus.SecondOrderExpansion

/-!
# Second-order Taylor expansion at random directions

## Main results

* `tendstoInMeasure_taylor_two`: the Taylor remainder of a `C²` function, rescaled by `e⁻²`, along
  directions that are bounded in probability.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), E-Companion E.
-/

open MeasureTheory Filter Topology

@[expose] public section

namespace ExperimentLib.Statistics.Asymptotics

/-- **Taylor's theorem at random directions.** Let [`f` be `C²` at `x`](hyp:hf), [`e → 0` through
positive values](hyp:he,he0), and [the directions `y t` be bounded in probability](hyp:hy). Then
[`e⁻² (f (x + e y) - f x - Df (e y)) - ½ D²f y y` converges to zero in probability](goal). -/
theorem tendstoInMeasure_taylor_two {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t) {y : ℕ → Ω → E}
    (hy : BoundedInProbability P y) :
    TendstoInMeasure P (fun t ω => (e t ^ 2)⁻¹ * (f (x + e t • y t ω) - f x -
      fderiv ℝ f x (e t • y t ω)) - 2⁻¹ * fderiv ℝ (fderiv ℝ f) x (y t ω) (y t ω)) atTop
      fun _ => 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨r, -, hr0, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  obtain ⟨M, hM, hMy⟩ := hy r (ENNReal.ofReal_pos.mp hr0)
  have h1 := hf.isLittleO_sub_taylor_two.def (c := ε / (2 * M ^ 2)) (by positivity)
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.mp h1
  filter_upwards [hMy, he0, he.eventually_lt_const (div_pos hρ hM)] with t h3 h4 h5
  refine (measure_mono fun ω hω => ?_).trans (h3.trans hrδ.le)
  rw [Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  rw [not_lt] at hcon
  have h6 : ‖e t • y t ω‖ < ρ := by
    rw [norm_smul, Real.norm_of_nonneg h4.le]
    exact (mul_le_mul_of_nonneg_left hcon h4.le).trans_lt ((lt_div_iff₀ hM).mp h5)
  have h7 := h2 (y := x + e t • y t ω) (by simpa [dist_eq_norm] using h6)
  simp only [add_sub_cancel_left] at h7
  have h8 : f (x + e t • y t ω) - f x - fderiv ℝ f x (e t • y t ω) -
      (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) x (e t • y t ω) (e t • y t ω) =
      e t ^ 2 * ((e t ^ 2)⁻¹ * (f (x + e t • y t ω) - f x - fderiv ℝ f x (e t • y t ω)) -
        2⁻¹ * fderiv ℝ (fderiv ℝ f) x (y t ω) (y t ω)) := by
    have : fderiv ℝ (fderiv ℝ f) x (e t • y t ω) (e t • y t ω) =
        e t ^ 2 * fderiv ℝ (fderiv ℝ f) x (y t ω) (y t ω) := by
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring
    rw [this, smul_eq_mul]
    have := h4.ne'
    field_simp
  rw [h8, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ e t ^ 2), norm_pow, norm_norm,
    norm_smul, Real.norm_of_nonneg h4.le, mul_pow, mul_left_comm] at h7
  have h9 := le_of_mul_le_mul_left h7 (by positivity)
  rw [Real.dist_eq, sub_zero] at hω
  have h10 : ε / (2 * M ^ 2) * ‖y t ω‖ ^ 2 ≤ ε / 2 := by
    calc _ ≤ ε / (2 * M ^ 2) * M ^ 2 := by gcongr
      _ = ε / 2 := by field_simp
  rw [Real.norm_eq_abs] at h9
  linarith

end ExperimentLib.Statistics.Asymptotics
