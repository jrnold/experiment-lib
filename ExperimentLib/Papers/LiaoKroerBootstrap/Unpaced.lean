module

public import ExperimentLib.Papers.LiaoKroerBootstrap.ProximalWitness

/-!
# Section 4.1 of Liao and Kroer: buyers with budget left over

A buyer with `β*ᵢ = 1` and leftover budget has sampled multiplier exactly one with probability
tending to one, so `√t (β^γᵢ - 1)` tends to zero in probability, and the coordinate `i`
of the limit law is a point mass at zero.

## Main results

* `tendstoInMeasure_unpaced`: any multiple of `β^γᵢ - 1` tends to zero in probability.
* `limitLawFPPE_unpaced`: the coordinate of `J_FPPE` is zero almost surely.
* `oneBuyer_unpaced_witness`: one buyer with budget `2` and mean value `1`.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Section 4.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace ExperimentLib.LiaoKroerBootstrap

open ExperimentLib.Economics ExperimentLib.Optimization ExperimentLib.Statistics.Asymptotics
  ExperimentLib.Statistics.Resampling

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ} {x : ι → Θ → ℝ}
  {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}

/-- **Buyers with budget left over.** If [`β*ᵢ = 1`](hyp:h1) and [buyer `i` has budget left
over](hyp:hδ), then [`a t (β^γᵢ - 1)` tends to zero in probability for every sequence `a`](goal).
With `a t = √t`, the limit distribution of `√t (β^γᵢ - 1)` is a point mass at zero, and `β^γᵢ - 1 =
o_p(1/√t)`. -/
theorem tendstoInMeasure_unpaced (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (h' : IsPacingSequence P v b θ β' x') {i : ι} (h1 : β i = 1)
    (hδ : 0 < meanLeftover μ v b β x i) (a : ℕ → ℝ) :
    TendstoInMeasure P (fun t ω => a t * (β' t ω i - 1)) atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.tendsto_prob_unpaced hθ hv hb hc h' h1 hδ) (.of_forall fun _ => zero_le)
    (.of_forall fun t => measure_mono fun ω hω h2 => ?_)
  have h3 : ε ≤ dist (a t * (β' t ω i - 1)) 0 := hω
  rw [h2, sub_self, mul_zero, dist_self] at h3
  exact absurd h3 (not_le.mpr hε)

/-- [The coordinate of `J_FPPE` for a buyer with `β*ᵢ = 1`](hyp:h1) and [budget left over](hyp:hδ)
is [zero almost surely](goal). -/
theorem limitLawFPPE_unpaced [DecidableEq ι] [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    {i : ι} (h1 : β i = 1) (hδ : 0 < meanLeftover μ v b β x i) :
    ∀ᵐ y ∂limitLawFPPE μ v b β x, y i = 0 := by
  have hH := matrixPosDef_hessianMatrix (μ := μ) hv hb (h.beta_pos hb) hc
  have hm : Measurable fun g : EuclideanSpace ℝ ι => coneArgmin (hessianMatrix μ v b β)
      (leftoverBuyers μ v b β x) (degenerateBuyers μ v b β x) (WithLp.ofLp g) :=
    ((continuous_coneArgmin hH _ _).comp (PiLp.continuous_ofLp 2 _)).measurable
  rw [limitLawFPPE, ae_map_iff hm.aemeasurable (measurableSet_eq_fun (measurable_pi_apply i)
    measurable_const)]
  exact .of_forall fun g => (isConeArgmin_coneArgmin hH _ _ _).1.1 i ⟨h1, hδ⟩

/-- **One buyer with budget left over.** The buyer has value `2 u` for `u` uniform on `[0, 1]` and
budget `2`, so the leftover budget is `1`. [`√t (β^γ - 1)` tends to zero in probability](goal). -/
theorem oneBuyer_unpaced_witness : ∃ β' x',
    IsPacingSequence unitItems rampValue (fun _ => 2) (fun τ s => s τ) β' x' ∧
    TendstoInMeasure unitItems (fun (t : ℕ) s => √(t : ℝ) * (β' t s () - 1)) atTop fun _ => 0 := by
  have hv := isBoundedValuation_rampValue
  have hb : ∀ _ : Unit, (0 : ℝ) < 2 := fun _ => two_pos
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  have hm : ∫ u, stepValue 1 u ∂unitSupply = 1 := stepMarket_normalized.1 1
  have hF : IsLimitFPPE unitSupply rampValue (fun _ => 2) 1 (fun _ _ => 1) :=
    oneBuyer_isLimitFPPE (w := stepValue 1) (by rw [hm]; norm_num)
  obtain ⟨β', x', h'⟩ := exists_isPacingSequence_of hv hb unitItems fun τ s => s τ
  refine ⟨β', x', h', tendstoInMeasure_unpaced hθ hv hb hF
    (contDiffAt_oneBuyer (μ := unitSupply) rampValue 1 2) h' rfl ?_ _⟩
  have h2 := oneBuyer_meanSpend (μ := unitSupply) (w := stepValue 1) 1 ()
  rw [hm] at h2
  have h3 : meanSpend unitSupply rampValue 1 (fun _ _ => 1) () = 1 := by
    rw [show rampValue = fun _ => stepValue 1 from rfl, h2]; simp
  rw [meanLeftover, h3]
  norm_num

end ExperimentLib.LiaoKroerBootstrap
