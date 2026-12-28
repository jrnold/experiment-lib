module

public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability

/-!
# Convergence in probability by comparison

Two sequences that are close converge in probability to the same constant, and a sequence may be
changed on events of vanishing probability. No measurability is assumed.

## Main results

* `tendstoInMeasure_of_dist_le`: comparison with a vanishing bound.
* `tendstoInMeasure_congr_of_tendsto_measure`: change on events of vanishing probability.
-/

open MeasureTheory Filter Topology

@[expose] public section

namespace ExperimentLib.Statistics.Asymptotics

variable {Ω α E : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter α}
  [PseudoMetricSpace E]

/-- If [`Y → c` in probability](hyp:hY), [`R → 0` in probability](hyp:hR), and [`X` is within `R`
of `Y` off events of vanishing probability](hyp:h), then [`X → c` in probability](goal). -/
theorem tendstoInMeasure_of_dist_le' {X Y : α → Ω → E} {R : α → Ω → ℝ} {c : E}
    (hY : TendstoInMeasure P Y l fun _ => c) (hR : TendstoInMeasure P R l fun _ => 0)
    (h : Tendsto (fun a => P {ω | ¬ dist (X a ω) (Y a ω) ≤ R a ω}) l (𝓝 0)) :
    TendstoInMeasure P X l fun _ => c := by
  rw [tendstoInMeasure_iff_dist] at hY hR ⊢
  intro ε hε
  have h2 := ((hY (ε / 2) (half_pos hε)).add (hR (ε / 2) (half_pos hε))).add h
  simp only [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
    fun a => (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add_left (measure_union_le _ _) _))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon hω
  obtain ⟨⟨k1, k2⟩, k3⟩ := hcon
  rw [Real.dist_eq, sub_zero] at k2
  linarith [dist_triangle (X a ω) (Y a ω) c, le_abs_self (R a ω)]

/-- If [`Y → c` in probability](hyp:hY), [`R → 0` in probability](hyp:hR), and [`X` is within `R`
of `Y`](hyp:h), then [`X → c` in probability](goal). -/
theorem tendstoInMeasure_of_dist_le {X Y : α → Ω → E} {R : α → Ω → ℝ} {c : E}
    (hY : TendstoInMeasure P Y l fun _ => c) (hR : TendstoInMeasure P R l fun _ => 0)
    (h : ∀ a, ∀ᵐ ω ∂P, dist (X a ω) (Y a ω) ≤ R a ω) : TendstoInMeasure P X l fun _ => c :=
  tendstoInMeasure_of_dist_le' hY hR <| by
    simp only [fun a => show P {ω | ¬ dist (X a ω) (Y a ω) ≤ R a ω} = 0 from ae_iff.mp (h a)]
    exact tendsto_const_nhds

/-- [Changing a sequence on events of vanishing probability](hyp:h) [does not affect convergence in
probability](goal). -/
theorem tendstoInMeasure_congr_of_tendsto_measure {X Y : α → Ω → E} {c : E}
    (hY : TendstoInMeasure P Y l fun _ => c)
    (h : Tendsto (fun a => P {ω | X a ω ≠ Y a ω}) l (𝓝 0)) : TendstoInMeasure P X l fun _ => c := by
  refine tendstoInMeasure_of_dist_le' hY (R := fun _ _ => 0) (by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    simpa [hε.not_ge] using tendsto_const_nhds) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun a => measure_mono fun ω hω hXY => hω ?_
  rw [hXY, dist_self]

/-- [Multiplying by a constant](goal) preserves convergence to zero in probability. -/
theorem tendstoInMeasure_const_mul_zero {R : α → Ω → ℝ} (hR : TendstoInMeasure P R l fun _ => 0)
    (C : ℝ) : TendstoInMeasure P (fun a ω => C * R a ω) l fun _ => 0 := by
  have := (TauCeti.tendstoInProbability_iff_tendstoInMeasure.mpr hR).const_smul C
  simpa using TauCeti.tendstoInProbability_iff_tendstoInMeasure.mp this

end ExperimentLib.Statistics.Asymptotics
