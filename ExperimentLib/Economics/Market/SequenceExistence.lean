module

public import ExperimentLib.Economics.Market.FisherExpansion
public import ExperimentLib.Economics.Market.LimitEquilibrium

/-!
# Equilibria of the sampled markets exist

Equilibria of the markets made of the first `t` items can be selected for every `t` and every draw.
In the pacing market they always exist. In the linear Fisher market a buyer may value no sampled
item, but the probability of this tends to zero.

## Main results

* `exists_isPacingSequence_of`, `exists_isFisherSequence`: the selections.
* `tendsto_prob_worthless_sample`: every buyer values some item in large samples.
-/

open Finset MeasureTheory Filter Topology

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b : ι → ℝ} {θ : ℕ → Ω → Θ}

/-- For [bounded values](hyp:hv) and [positive budgets](hyp:hb), [pacing equilibria of all sampled
markets can be selected](goal). -/
theorem exists_isPacingSequence_of (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
    (P : Measure Ω) (θ : ℕ → Ω → Θ) : ∃ β' x', IsPacingSequence P v b θ β' x' := by
  have key : ∀ (t : ℕ) (ω : Ω), ∃ q : (ι → ℝ) × (ι → Fin t → ℝ), t ≠ 0 →
      IsLimitFPPE (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b q.1 q.2 := fun t ω => by
    by_cases ht : t = 0
    · exact ⟨(0, 0), fun h => absurd ht h⟩
    · have : NeZero t := ⟨ht⟩
      obtain ⟨y, z, h⟩ := exists_isLimitFPPE (μ := sampleSupply t)
        (hv.sample (firstItems (θ · ω) t)) hb
      exact ⟨(y, z), fun _ => h⟩
  choose q hq using key
  exact ⟨fun t ω => (q t ω).1, fun t ω => (q t ω).2, fun t ht => .of_forall fun ω => hq t ω ht⟩

omit [Nonempty ι] in
/-- For [independent items](hyp:hθ) and [bounded values](hyp:hv) with [positive means](hyp:hpos),
[the probability that some buyer values no sampled item tends to zero](goal). -/
theorem tendsto_prob_worthless_sample (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hpos : ∀ i, 0 < ∫ ξ, v i ξ ∂μ) :
    Tendsto (fun t : ℕ => P {ω | ∃ i, (t : ℝ)⁻¹ * ∑ τ : Fin t, v i (θ τ ω) ≤ 0}) atTop (𝓝 0) := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have hi : ∀ i, Integrable (v i) μ := fun i =>
    .of_bound (hv.measurable i).aestronglyMeasurable V (.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (hv.nonneg i ξ)]; exact hv.le i ξ)
  have hm : ∀ i, ∀ t : ℕ, Measurable fun ω => (t : ℝ)⁻¹ * ∑ τ : Fin t, v i (θ τ ω) := fun i t =>
    have h : ∀ τ : Fin t, Measurable fun ω => v i (θ τ ω) := fun τ =>
      (hv.measurable i).comp (hθ.measurable τ)
    (Finset.measurable_fun_sum _ fun τ _ => h τ).const_mul _
  have h1 : ∀ i, Tendsto (fun t : ℕ => P {ω | ∫ ξ, v i ξ ∂μ ≤
      dist ((t : ℝ)⁻¹ * ∑ τ : Fin t, v i (θ τ ω)) (∫ ξ, v i ξ ∂μ)}) atTop (𝓝 0) := fun i =>
    tendstoInMeasure_iff_dist.mp (tendstoInMeasure_of_tendsto_ae
      (fun t => (hm i t).aestronglyMeasurable) (hθ.ae_tendsto_average (hi i))) _ (hpos i)
  have h2 := tendsto_finsetSum univ fun i _ => h1 i
  rw [sum_const_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun t => ?_
  have h3 : {ω | ∃ i, (t : ℝ)⁻¹ * ∑ τ : Fin t, v i (θ τ ω) ≤ 0} ⊆ ⋃ i ∈ univ, {ω | ∫ ξ, v i ξ ∂μ ≤
      dist ((t : ℝ)⁻¹ * ∑ τ : Fin t, v i (θ τ ω)) (∫ ξ, v i ξ ∂μ)} := fun ω ⟨i, hi0⟩ => by
    refine Set.mem_biUnion (mem_coe.mpr (mem_univ i)) ?_
    rw [Set.mem_ofPred_eq, dist_comm, Real.dist_eq]
    exact le_trans (by linarith) (le_abs_self _)
  exact (measure_mono h3).trans (measure_biUnion_finset_le univ _)

/-- For [independent items](hyp:hθ), [bounded values](hyp:hv) with [positive means](hyp:hpos), and
[positive budgets](hyp:hb), [equilibria of the sampled Fisher markets can be selected, up to events
whose probability tends to zero](goal). -/
theorem exists_isFisherSequence (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hpos : ∀ i, 0 < ∫ ξ, v i ξ ∂μ) (hb : ∀ i, 0 < b i) :
    ∃ β' x', IsFisherSequence P v b θ β' x' := by
  have key : ∀ (t : ℕ) (ω : Ω), ∃ q : (ι → ℝ) × (ι → Fin t → ℝ),
      (¬∃ i, (t : ℝ)⁻¹ * ∑ τ : Fin t, v i (θ τ ω) ≤ 0) →
        IsLimitLFM (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b q.1 q.2 :=
    fun t ω => by
      by_cases h : ∃ i, (t : ℝ)⁻¹ * ∑ τ : Fin t, v i (θ τ ω) ≤ 0
      · exact ⟨(0, 0), fun h1 => absurd h h1⟩
      · obtain ⟨y, z, h1⟩ := exists_isLimitLFM (μ := sampleSupply t)
          (hv.sample (firstItems (θ · ω) t)) (fun i => by
            rw [integral_sampleSupply]; exact not_le.mp fun h2 => h ⟨i, h2⟩) hb
        exact ⟨(y, z), fun _ => h1⟩
  choose q hq using key
  exact ⟨fun t ω => (q t ω).1, fun t ω => (q t ω).2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_prob_worthless_sample hθ hv hpos) (fun _ => zero_le)
      fun t => measure_mono fun ω hω => not_not.mp fun h => hω (hq t ω h)⟩

end ExperimentLib.Economics
