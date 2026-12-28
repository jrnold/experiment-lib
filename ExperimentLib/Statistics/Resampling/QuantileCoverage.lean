module

public import ExperimentLib.Statistics.Resampling.ConditionalSlutsky
public import TauCeti.Probability.Quantile

/-!
# Coverage with a conservative bootstrap quantile

A statistic `T` converges in distribution to `Z`, and a bootstrap statistic converges, conditionally
on the data, to a law that dominates that of `Z` stochastically. Then `T` lies below the conditional
`u`-quantile of the bootstrap statistic with probability at least `u` in the limit.

## Main results

* `le_liminf_prob_le_quantile`: the coverage statement.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Theorem 6 (for one statistic).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ExperimentLib.Statistics.Resampling

variable {Ω Ω' : Type*} {S : ℕ → Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [∀ t, MeasurableSpace (S t)] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {Q : ∀ t, Measure (S t)} [∀ t, IsProbabilityMeasure (Q t)]

/-- **Coverage with a conservative bootstrap quantile.** Let [`T` converge in distribution to
`Z`](hyp:hT), and [`Tb` converge to `ν` conditionally on the data](hyp:hb), where [`ν` dominates the
law of `Z` stochastically](hyp:hdom). For [`0 < u < 1`](hyp:hu0,hu1), let [the distribution function
of `Z` be continuous at the `u`-quantile](hyp:hcont). Then [`T` is at most the conditional
`u`-quantile of `Tb` given the data with limiting probability at least `u`](goal). -/
theorem le_liminf_prob_le_quantile {T : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hT : TendstoInDistribution T atTop Z (fun _ => P) P') {Tb : ∀ t, Ω → S t → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hb : CondLawTendsto P Q Tb ν)
    (hTb : ∀ t, ∀ᵐ ω ∂P, AEMeasurable (Tb t ω) (Q t))
    (hdom : ∀ x, ν (Set.Iic x) ≤ (P'.map Z) (Set.Iic x)) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hcont : ContinuousAt (cdf (P'.map Z)) ((P'.map Z).quantile u)) :
    ENNReal.ofReal u ≤ liminf (fun t => P {ω | T t ω ≤ ((Q t).map (Tb t ω)).quantile u})
      atTop := by
  have hZ := hT.aemeasurable_limit
  have : IsProbabilityMeasure (P'.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  set κ := P'.map Z with hκ
  set q := κ.quantile u with hq
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  -- points below the quantile where the distribution function is close to `u`
  have h1 : ∀ᶠ x in 𝓝[<] q, u - ε < cdf κ x := by
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt ?_
    have h2 := κ.le_cdf_quantile hu1
    have : (0 : ℝ) < ε := by exact_mod_cast hε
    linarith
  obtain ⟨x₁, hx₁, hx₁q⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨x₀, hx₀, hx₀q⟩ := exists_between hx₁q
  have h3 : ν (Set.Iic x₀) < ENNReal.ofReal u := by
    refine (hdom x₀).trans_lt ?_
    have h4 := (Measure.lt_quantile_iff κ hu0 hu1).mp hx₀q
    rw [cdf_eq_real] at h4
    rwa [← ENNReal.ofReal_toReal (measure_ne_top κ (Set.Iic x₀)),
      ENNReal.ofReal_lt_ofReal_iff hu0]
  have h5 := hb.tendsto_prob_lt hTb isClosed_Iic h3
  -- the quantile of the bootstrap law is above `x₀`
  have h6 : ∀ t, P {ω | T t ω < x₀} ≤ P {ω | T t ω ≤ ((Q t).map (Tb t ω)).quantile u} +
      P {ω | ENNReal.ofReal u ≤ Q t {s | Tb t ω s ∈ Set.Iic x₀}} := fun t => by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hTb t] with ω hω h7
    by_contra hcon
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_le, not_le] at hcon
    have : IsProbabilityMeasure ((Q t).map (Tb t ω)) :=
      (Measure.isProbabilityMeasure_map_iff hω).mpr inferInstance
    refine absurd (hcon.1.trans h7) (not_lt.mpr ?_)
    refine ((Measure.lt_quantile_iff _ hu0 hu1).mpr ?_).le
    rw [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hω measurableSet_Iic]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hcon.2
  have h8 : κ (Set.Iio x₀) ≤ liminf (fun t => P {ω | T t ω < x₀}) atTop := by
    have h9 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hT.tendsto
      (isOpen_Iio (a := x₀))
    refine h9.trans_eq (congrArg (fun f => liminf f atTop) (funext fun t => ?_))
    exact Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable t) measurableSet_Iio
  have h10 : ENNReal.ofReal u ≤ κ (Set.Iio x₀) + ε := by
    have h11 : κ (Set.Iic x₁) ≤ κ (Set.Iio x₀) := measure_mono fun y hy =>
      lt_of_le_of_lt (Set.mem_Iic.mp hy) hx₀
    refine le_trans ?_ (add_le_add_left h11 _)
    rw [← ENNReal.ofReal_toReal (measure_ne_top κ (Set.Iic x₁)), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (p := (κ (Set.Iic x₁)).toReal) (q := (ε : ℝ)) ENNReal.toReal_nonneg
        ε.2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [cdf_eq_real, measureReal_def] at hx₁
    linarith
  refine h10.trans (add_le_add_left (h8.trans ?_) _)
  have h12 := ENNReal.tendsto_nhds_zero.mp h5
  refine ENNReal.le_of_forall_pos_le_add fun ε' hε' _ => ?_
  calc liminf (fun t => P {ω | T t ω < x₀}) atTop
      ≤ liminf (fun t => P {ω | T t ω ≤ ((Q t).map (Tb t ω)).quantile u} + ε') atTop :=
        liminf_le_liminf ((h12 ε' (by exact_mod_cast hε')).mono fun t ht =>
          (h6 t).trans (add_le_add_right ht _))
    _ = _ := liminf_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)

end ExperimentLib.Statistics.Resampling
