module

public import ExperimentLib.Papers.LiaoKroerBootstrap.Lagrangian
public import ExperimentLib.Papers.LiaoKroerBootstrap.ProximalWitness

/-!
# Section 4.1, Claim 4, and Theorems 6 and 10 in a market with one buyer

One buyer with value `2 u` for the item `u`, uniform on `[0, 1]`, and budget `1`. The buyer is
degenerate. The limit of the pacing multiplier is `min(-Z, 0)`, and that of both Lagrangian
statistics is `Z² / 2`, with `Z ~ N(0, 1/3)`. This law has no atoms, so the condition of Theorem 6
holds at every level.

## Main results

* `oneBuyer_constrainedLimit_witness`: Section 4.1.
* `oneBuyer_lagrangian_witness`: Claim 4 and Theorems 6 and 10, with multinomial weights, the
  numerical Hessian, and `κ = ∞`.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Section 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Matrix ENNReal

namespace ExperimentLib.LiaoKroerBootstrap

open ExperimentLib.Economics ExperimentLib.Optimization ExperimentLib.Statistics.Asymptotics
  ExperimentLib.Statistics.Resampling

/-- **Section 4.1 in a market with one degenerate buyer.** [The scaled pacing multiplier converges
in distribution to `min(-Z, 0)` with `Z ~ N(0, 1/3)`](goal): for each bounded continuous function,
the expectations converge. -/
theorem oneBuyer_constrainedLimit_witness : ∃ β' x',
    IsPacingSequence unitItems rampValue (fun _ => 1) (fun τ s => s τ) β' x' ∧
    ∀ f : BoundedContinuousFunction (Unit → ℝ) ℝ,
      Tendsto (fun t : ℕ => ∫ s, f (√(t : ℝ) • (β' t s - 1)) ∂unitItems) atTop
        (𝓝 (∫ z, f fun _ => min (-z) 0 ∂gaussianReal 0 (1 / 3 : ℝ).toNNReal)) := by
  have hv := isBoundedValuation_rampValue
  have hb : ∀ _ : Unit, (0 : ℝ) < 1 := fun _ => one_pos
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  have hF : IsLimitFPPE unitSupply rampValue (fun _ => 1) 1 (fun _ _ => 1) :=
    (rampMarket_isLimitLFM one_pos).isLimitFPPE fun _ => le_rfl
  obtain ⟨β', x', h'⟩ := exists_isPacingSequence_of hv hb unitItems fun τ s => s τ
  have hc := contDiffAt_oneBuyer (μ := unitSupply) rampValue 1 2
  refine ⟨β', x', h', fun f => ?_⟩
  have key := hF.tendstoInDistribution_coneArgmin hθ hv hb hc h'
  have hH := matrixPosDef_hessianMatrix (μ := unitSupply) hv hb (β := 1) (fun _ => one_pos) hc
  have h1 := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ key.forall_aemeasurable
    key.aemeasurable_limit).mp key) f
  have h2 := limitLawFPPE_degenerate
  rw [limitLawFPPE] at h2
  have h3 : Measurable fun z : ℝ => fun _ : Unit => min (-z) 0 :=
    Measurable.of_eval fun _ => measurable_neg.min measurable_const
  have h4 := integral_map (μ := gaussianReal 0 (1 / 3 : ℝ).toNNReal) h3.aemeasurable
    (f := f) f.continuous.aestronglyMeasurable
  rw [← h2, integral_map key.aemeasurable_limit f.continuous.aestronglyMeasurable] at h4
  rw [← h4]
  exact h1

/-- The [law of `Z² / 2` for `Z ~ N(0, 1/3)`](goal). -/
noncomputable def halfSquareLaw : Measure ℝ :=
  (gaussianReal 0 (1 / 3 : ℝ).toNNReal).map fun z => z ^ 2 / 2

instance : IsProbabilityMeasure halfSquareLaw :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- [The law of `Z² / 2` has a continuous distribution function](goal). -/
theorem continuous_cdf_halfSquareLaw : Continuous (cdf halfSquareLaw) := by
  have h1 : Measurable fun z : ℝ => z ^ 2 / 2 := by fun_prop
  have h0 : (1 / 3 : ℝ).toNNReal ≠ 0 := by simp
  have := nullSingletonClass_gaussianReal (μ := 0) h0
  have : NullSingletonClass halfSquareLaw := ⟨fun y => by
    rw [halfSquareLaw, Measure.map_apply h1 (measurableSet_singleton y)]
    refine Set.Finite.measure_zero (Set.Finite.subset (Set.toFinite {√(2 * y), -√(2 * y)})
      fun z hz => ?_) _
    have h2 : z ^ 2 = 2 * y := by
      have : z ^ 2 / 2 = y := hz
      linarith
    rw [← h2, Real.sqrt_sq_eq_abs]
    rcases abs_choice z with h3 | h3
    · exact Or.inl h3.symm
    · exact Or.inr (by rw [Set.mem_singleton_iff, h3, neg_neg])⟩
  exact Measure.continuous_cdf_of_noAtoms _

/-- [The limit of the Lagrangian statistics is `Z² / 2`](goal). -/
theorem map_quadValue_ramp : (multivariateGaussian 0 (limitWinCov unitSupply rampValue 1)).map
    (fun g : EuclideanSpace ℝ Unit => quadValue (hessianMatrix unitSupply rampValue (fun _ => 1) 1)
      Set.univ (WithLp.ofLp g)) = halfSquareLaw := by
  have hv := isBoundedValuation_rampValue
  have hH := matrixPosDef_hessianMatrix (μ := unitSupply) hv (b := fun _ => 1) (β := 1)
    (fun _ => one_pos) (fun _ => one_pos) (contDiffAt_oneBuyer _ _ 2)
  have hm : Measurable (quadValue (hessianMatrix unitSupply rampValue (fun _ => 1) 1) Set.univ) :=
    (continuous_quadValue hH ⟨0, trivial⟩).measurable
  have h1 := map_multivariateGaussian_unit (posSemidef_limitWinCov (μ := unitSupply) hv 1)
    (f := fun g _ => quadValue (hessianMatrix unitSupply rampValue (fun _ => 1) 1) Set.univ g)
    (Measurable.of_eval fun _ => hm)
  have h2 := congrArg (Measure.map fun y : Unit → ℝ => y ()) h1
  have hof : Measurable fun g : EuclideanSpace ℝ Unit => WithLp.ofLp g :=
    WithLp.measurable_ofLp 2 _
  have hc : Measurable fun z : ℝ => fun _ : Unit => z := Measurable.of_eval fun _ => measurable_id
  have e0 : Measurable fun y : Unit → ℝ => y () := measurable_pi_apply ()
  have e1 : Measurable fun (g : EuclideanSpace ℝ Unit) (_ : Unit) =>
      quadValue (hessianMatrix unitSupply rampValue (fun _ => 1) 1) Set.univ (WithLp.ofLp g) :=
    Measurable.of_eval fun _ => hm.comp hof
  have e2 : Measurable fun (z : ℝ) (_ : Unit) =>
      quadValue (hessianMatrix unitSupply rampValue (fun _ => 1) 1) Set.univ fun _ => z :=
    Measurable.of_eval fun _ => hm.comp hc
  rw [Measure.map_map e0 e1, Measure.map_map e0 e2,
    limitWinCov_rampValue] at h2
  refine h2.trans (congrArg (Measure.map · _) (funext fun z => ?_))
  simp only [Function.comp_apply]
  rw [quadValue_univ hH]
  have h3 : hessianMatrix unitSupply rampValue (fun _ => 1) 1 = 1 := by
    ext i j
    rw [oneBuyer_hessianMatrix unitSupply rampValue 1 (β := 1) one_pos]
    simp
  rw [h3, inv_one, Matrix.one_mulVec]
  simp only [dotProduct, univ_unique, sum_singleton]
  ring

/-- **Claim 4 and Theorems 6 and 10 in a market with one degenerate buyer.** With multinomial
weights, the numerical Hessian, steps `t ^ (-1/5)`, and `κ = ∞`, [the bootstrap process converges on
every compact set, both Lagrangian statistics converge to `Z² / 2`, and the confidence region has
limiting coverage at least `1 - α` for every `α` in `(0, 1)`](goal). -/
theorem oneBuyer_lagrangian_witness : ∃ (β' : (t : ℕ) → (ℕ → ℝ) → Unit → ℝ)
      (x' : (t : ℕ) → (ℕ → ℝ) → Unit → Fin t → ℝ),
    IsPacingSequence unitItems rampValue (fun _ => 1) (fun τ s => s τ) β' x' ∧
    (∀ K : TopologicalSpace.Compacts (Unit → ℝ), CondLawTendsto unitItems multinomialWeights
      (fun (t : ℕ) s W => processPath K
        (hessianHat rampValue (fun _ => 1) (firstItems s t) (β' t s) ((t : ℝ) ^ (-(1 / 5) : ℝ)))
        (bootGrad (fun _ => 1) (β' t s) (fun τ => firstWinnerGrad (β' t s) (rampValue · (s τ))) W)
        (((t : ℝ) ^ (-(1 / 5) : ℝ))⁻¹ • (1 - β' t s)))
      ((multivariateGaussian 0 (limitWinCov unitSupply rampValue 1)).map
        fun g : EuclideanSpace ℝ Unit =>
          processPath K (hessianMatrix unitSupply rampValue (fun _ => 1) 1) (WithLp.ofLp g) 0)) ∧
    CondLawTendsto unitItems multinomialWeights (fun (t : ℕ) s W => bootStat
        (hessianHat rampValue (fun _ => 1) (firstItems s t) (β' t s) ((t : ℝ) ^ (-(1 / 5) : ℝ)))
        (bootGrad (fun _ => 1) (β' t s) (fun τ => firstWinnerGrad (β' t s) (rampValue · (s τ))) W)
        ((t : ℝ) ^ (-(1 / 5) : ℝ)) (β' t s)) halfSquareLaw ∧
    TendstoInDistribution (fun (t : ℕ) s => lagrangianStat rampValue (fun _ => 1) ∞ (firstItems s t)
        1 (meanLeftover unitSupply rampValue (fun _ => 1) 1 (fun (_ : Unit) _ => 1))) atTop
      (fun y : ℝ => y) (fun _ => unitItems) halfSquareLaw ∧
    ∀ α : ℝ, 0 < α → α < 1 → ENNReal.ofReal (1 - α) ≤ liminf (fun t : ℕ => unitItems {s |
      ((1 : Unit → ℝ), meanLeftover unitSupply rampValue (fun _ => 1) 1 (fun (_ : Unit) _ => 1)) ∈
        confRegion rampValue (fun _ => 1) ∞ (firstItems s t) (((multinomialWeights t).map fun W =>
          bootStat (hessianHat rampValue (fun _ => 1) (firstItems s t) (β' t s)
            ((t : ℝ) ^ (-(1 / 5) : ℝ))) (bootGrad (fun _ => 1) (β' t s)
              (fun τ => firstWinnerGrad (β' t s) (rampValue · (s τ))) W)
            ((t : ℝ) ^ (-(1 / 5) : ℝ)) (β' t s)).quantile (1 - α))}) atTop := by
  have hv := isBoundedValuation_rampValue
  have hb : ∀ _ : Unit, (0 : ℝ) < 1 := fun _ => one_pos
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  obtain ⟨hQ, hQp⟩ := isExchangeableWeights_multinomial
  have hF : IsLimitFPPE unitSupply rampValue (fun _ => 1) 1 (fun _ _ => 1) :=
    (rampMarket_isLimitLFM one_pos).isLimitFPPE fun _ => le_rfl
  obtain ⟨β', x', h'⟩ := exists_isPacingSequence_of hv hb unitItems fun τ s => s τ
  obtain ⟨h1, h2, h3, -⟩ := fifthStep_conditions
  have hc := contDiffAt_oneBuyer (μ := unitSupply) rampValue 1 2
  have hβ : ∀ i, 0 < (1 : Unit → ℝ) i := fun _ => one_pos
  have hbd := hF.boundedInProbability hθ hv hb h'
  have hβm : ∀ᶠ t in atTop, AEMeasurable (β' t) unitItems :=
    (eventually_ne_atTop 0).mono fun t ht => h'.aemeasurable hθ hv hb ht
  have hg := isSubgradientArray_firstWinnerGrad unitItems rampValue (fun τ s => s τ) β'
  have hgm := aemeasurable_firstWinnerGrad hv hθ hβm
  have hM := hF.tendstoInMeasure_hessianHat hθ hv hb hc h' h1 h2 h3
  refine ⟨β', x', h', fun K => ?_, ?_, ?_, fun α h4 h5 => ?_⟩
  · have key := condLawTendsto_process (b := fun _ => 1) hθ hv hβ hc hbd hβm hg hgm hQ hQp
      (by norm_num) hM h3 K
    simpa only [one_pow, one_smul] using key
  · have key := condLawTendsto_bootStat (b := fun _ => 1) hθ hv hb hβ hc hbd hβm hg hgm hQ hQp
      (by norm_num) hM h3 h1
    simpa only [one_pow, one_smul, map_quadValue_ramp] using key
  · have key := tendstoInDistribution_lagrangianStat hθ hv hb hF hc ∞
    simp only [kappaBall_top] at key
    refine ⟨key.forall_aemeasurable, aemeasurable_id, ?_⟩
    refine key.tendsto.trans_eq (congrArg 𝓝 (Subtype.ext ?_))
    exact map_quadValue_ramp.trans Measure.map_id.symm
  · refine coverage_confRegion_numerical hθ hv hb hF hc h' hg hgm hQ hQp (by norm_num) h1 h3 h1 h2
      h3 ∞ h4 h5 ?_
    simp only [kappaBall_top, map_quadValue_ramp]
    exact continuous_cdf_halfSquareLaw.continuousAt

end ExperimentLib.LiaoKroerBootstrap
