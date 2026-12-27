module

public import ExperimentLib.Papers.LiaoKroerInference.AsymptoticExamples
public import ExperimentLib.Statistics.Asymptotics.NumericalHessian
public import ExperimentLib.Statistics.Asymptotics.RandomIndex

/-!
# Instances of the lemmas on numerical Hessians, random indices, and unpaced buyers

## Main results

* `numericalHessian_witness`: Lemma EC.13 for a quadratic criterion with a random linear part.
* `binomialIndex_witness`: Lemma EC.25 for a sequence that shrinks at rate `1/n`.
* `varying_rate_witness`: Theorem 9 for a multiplier that varies with the sample.
* `leftover_limit_witness`: Lemma EC.23 and Corollary EC.1 for an unpaced buyer.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522).
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix

@[expose] public section

namespace ExperimentLib.LiaoKroerInference

open Economics Statistics.Asymptotics

/-- The limit criterion `β²`. -/
def squareCriterion (β : Unit → ℝ) : ℝ := β () ^ 2

/-- The criterion `β² + g β`. -/
def tiltedCriterion (g : ℝ) (β : Unit → ℝ) : ℝ := β () ^ 2 + g * β ()

theorem contDiff_squareCriterion : ContDiff ℝ 2 squareCriterion := by
  unfold squareCriterion
  fun_prop

theorem fderiv_tiltedCriterion_sub (g : ℝ) (β : Unit → ℝ) :
    fderiv ℝ (tiltedCriterion g) β - fderiv ℝ squareCriterion β =
      g • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) () := by
  have h1 : HasFDerivAt squareCriterion (fderiv ℝ squareCriterion β) β :=
    (contDiff_squareCriterion.differentiable (by norm_num) β).hasFDerivAt
  have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()).hasFDerivAt
    (x := β) |>.const_mul g
  have h3 : HasFDerivAt (tiltedCriterion g) _ β := h1.add h2
  rw [h3.fderiv, add_sub_cancel_left]

theorem lipschitzOnWith_tiltedCriterion (g : ℝ) :
    LipschitzOnWith ⟨2 + |g|, by positivity⟩ (tiltedCriterion g) (Metric.ball 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun β hβ γ hγ => ?_
  have h1 : ∀ δ ∈ Metric.ball (0 : Unit → ℝ) 1, |δ ()| ≤ 1 := fun δ hδ =>
    ((norm_le_pi_norm δ ()).trans_lt (mem_ball_zero_iff.mp hδ)).le
  have h2 : |β () - γ ()| ≤ dist β γ := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist β γ ()
  rw [Real.dist_eq, tiltedCriterion, tiltedCriterion, show β () ^ 2 + g * β () -
    (γ () ^ 2 + g * γ ()) = (β () + γ () + g) * (β () - γ ()) by ring, abs_mul]
  refine mul_le_mul ?_ h2 (abs_nonneg _) (NNReal.coe_nonneg _)
  change |β () + γ () + g| ≤ 2 + |g|
  linarith [abs_add_le (β () + γ ()) g, abs_add_le (β ()) (γ ()), h1 β hβ, h1 γ hγ]

theorem boundedInProbability_inv_sqrt :
    BoundedInProbability coinSequence fun (t : ℕ) (_ : ℕ → Bool) =>
      √(t : ℝ) • ((fun _ : Unit => (√(t : ℝ))⁻¹) - 0) := fun δ _ => by
  refine ⟨1, one_pos, .of_forall fun t => ?_⟩
  have e : {s : ℕ → Bool | 1 < ‖√(t : ℝ) • ((fun _ : Unit => (√(t : ℝ))⁻¹) - 0)‖} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun _ hs => ?_
    refine absurd (Set.mem_ofPred_eq ▸ hs : (1 : ℝ) < _) (not_lt.mpr ?_)
    rw [sub_zero, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_inv_le_one
  rw [e, measure_empty]
  exact bot_le

/-- **Lemma EC.13 applies** to `ψ(β) = β² + g β` with a random slope `g`, the limit criterion `β²`,
and the estimates `1/√t` of `0`: [the numerical second derivative converges to the second derivative
of `β²`](goal). -/
theorem numericalHessian_witness :
    TendstoInMeasure coinSequence (fun (t : ℕ) s => secondDifference
      (tiltedCriterion (spreadValue (s 0))) (fun _ => (√(t : ℝ))⁻¹) (quarterStep t) () ()) atTop
        fun _ => fderiv ℝ (fderiv ℝ squareCriterion) 0 (Pi.single () 1) (Pi.single () 1) := by
  have hβ := boundedInProbability_inv_sqrt
  have hse : ∀ δ : ℕ → ℝ, (∀ t, 0 < δ t) → Tendsto δ atTop (𝓝 0) → ∀ η > 0,
      Tendsto (fun t : ℕ => coinSequence {s | ∃ β, ‖β - 0‖ ≤ δ t ∧
        DifferentiableAt ℝ (tiltedCriterion (spreadValue (s 0))) β ∧
          η * ((√(t : ℝ))⁻¹ + ‖β - 0‖) <
            ‖(fderiv ℝ (tiltedCriterion (spreadValue (s 0))) β - fderiv ℝ squareCriterion β) -
              (fderiv ℝ (tiltedCriterion (spreadValue (s 0))) 0 - fderiv ℝ squareCriterion 0)‖})
                atTop (𝓝 0) := fun δ _ _ η hη => by
    refine tendsto_const_nhds.congr fun t => ((congrArg _ ?_).trans measure_empty).symm
    refine Set.eq_empty_of_forall_notMem fun s hs => ?_
    obtain ⟨β, -, -, h⟩ := hs
    rw [fderiv_tiltedCriterion_sub, fderiv_tiltedCriterion_sub, sub_self, norm_zero] at h
    exact absurd h (not_lt.mpr (by positivity))
  have hφ : ∀ᶠ β in 𝓝 (0 : Unit → ℝ), DifferentiableAt ℝ squareCriterion β :=
    .of_forall fun β => contDiff_squareCriterion.differentiable (by norm_num) β
  have hφ2 : DifferentiableAt ℝ (fderiv ℝ squareCriterion) 0 :=
    (contDiff_squareCriterion.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) 0
  have key := tendstoInMeasure_secondDifference_of_equicontinuity (P := coinSequence)
    (ψ := fun _ s => tiltedCriterion (spreadValue (s 0))) hβ hφ hφ2 one_pos
    (fun _ s => ⟨_, lipschitzOnWith_tiltedCriterion _⟩) hse (ε := quarterStep)
  have q0 : ∀ᶠ t in atTop, 0 < quarterStep t := .of_forall quarterStep_pos
  exact key tendsto_quarterStep q0 tendsto_sqrt_mul_quarterStep () ()

/-- The success probability `1/2`. -/
noncomputable def halfProb : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- **Lemma EC.25 applies** to `X n = v(θ_n) / (n + 1)` and independent binomial indices `N t` with
`t` trials: [`X (N t) → 0` in probability](goal). -/
theorem binomialIndex_witness :
    TendstoInMeasure (coinSequence.prod (Measure.infinitePi fun t : ℕ => binomial t halfProb))
      (fun t ω => spreadValue (ω.1 (ω.2 t)) * (1 / ((ω.2 t : ℝ) + 1))) atTop fun _ => 0 := by
  set P := coinSequence.prod (Measure.infinitePi fun t : ℕ => binomial t halfProb)
  have hXm : ∀ n : ℕ, Measurable fun s : ℕ → Bool => spreadValue (s n) * (1 / ((n : ℝ) + 1)) :=
    fun n => ((Measurable.of_discrete (f := spreadValue)).comp (measurable_pi_apply n)).mul_const _
  refine tendstoInMeasure_binomialIndex (P := P)
    (X := fun n ω => spreadValue (ω.1 n) * (1 / ((n : ℝ) + 1))) (N := fun t ω => ω.2 t) ?_
    (p := halfProb) (by norm_num [halfProb])
    (fun t => (measurable_pi_apply t).comp measurable_snd) (fun t => ⟨by fun_prop, ?_⟩)
    fun t => ?_
  · refine tendstoInMeasure_of_tendsto_ae
      (fun n => ((hXm n).comp measurable_fst).aestronglyMeasurable) (.of_forall fun ω => ?_)
    refine squeeze_zero (fun n => mul_nonneg (spreadValue_bounded.nonneg () _) (by positivity))
      (fun n => mul_le_mul_of_nonneg_right (spreadValue_bounded.le () _) (by positivity)) ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 / 2 : ℝ)
  · change P.map ((fun s : ℕ → ℕ => s t) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_apply t) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
    exact (measurePreserving_eval_infinitePi _ t).map_eq
  · exact (indepFun_prod (Measurable.of_eval hXm) (measurable_pi_apply t)).symm

/-- **Lemma EC.23 and Corollary EC.1 apply to an unpaced buyer** with budget `2`: [the sampled
multiplier is one with probability tending to one](goal:2), and [the leftover budget is
asymptotically normal](goal:3). -/
theorem leftover_limit_witness :
    let v : Unit → Bool → ℝ := fun _ => spreadValue
    let b : Unit → ℝ := fun _ => 2
    let β' : ℕ → (ℕ → Bool) → Unit → ℝ := fun _ _ => 1
    let x' : (t : ℕ) → (ℕ → Bool) → Unit → Fin t → ℝ := fun _ _ _ _ => 1
    IsPacingSequence coinSequence v b (fun τ s => s τ) β' x' ∧
      Tendsto (fun t => coinSequence {s | β' t s () ≠ 1}) atTop (𝓝 0) ∧
      TendstoInDistribution (fun (t : ℕ) s => WithLp.toLp 2 (√(t : ℝ) • (meanLeftover
        (sampleSupply t) (sampleValue v (firstItems s t)) b (β' t s) (x' t s) -
          meanLeftover fairCoin v b 1 fun _ _ => 1))) atTop id (fun _ => coinSequence)
            (multivariateGaussian 0
              ((1 - hessianMatrix fairCoin v b 1 *
                  projInv (pacedBuyers 1) (hessianMatrix fairCoin v b 1)) *
                limitWinCov fairCoin v 1 *
                (1 - hessianMatrix fairCoin v b 1 *
                  projInv (pacedBuyers 1) (hessianMatrix fairCoin v b 1))ᵀ)) := by
  intro v b β' x'
  have hθ := isIIDSample_infinitePi (μ := fairCoin)
  have hb : ∀ i, 0 < b i := fun _ => two_pos
  have hv : IsBoundedValuation v (3 / 2) := spreadValue_bounded
  have h : IsLimitFPPE fairCoin v b 1 fun _ _ => 1 :=
    oneBuyer_isLimitFPPE (w := spreadValue) (by rw [integral_spreadValue]; norm_num)
  have h' : IsPacingSequence coinSequence v b (fun τ s => s τ) β' x' := fun t ht =>
    .of_forall fun s => by
      have : NeZero t := ⟨ht⟩
      refine oneBuyer_isLimitFPPE (w := fun τ => spreadValue (firstItems s t τ)) ?_
      have h1 : ∫ τ, spreadValue (firstItems s t τ) ∂(sampleSupply t) ≤ ∫ _, 2 ∂(sampleSupply t) :=
        integral_mono .of_finite .of_finite fun τ =>
          (spreadValue_bounded.le () _).trans (by norm_num)
      simpa using h1
  have hs : ∀ i, (1 : Unit → ℝ) i = 1 → 0 < meanLeftover fairCoin v b 1 (fun _ _ => 1) i :=
    fun i _ => by
      have e : meanSpend fairCoin v 1 (fun _ _ => 1) i = ∫ x, spreadValue x ∂fairCoin := by
        simpa using oneBuyer_meanSpend (μ := fairCoin) (w := spreadValue) 1 i
      rw [meanLeftover, e, integral_spreadValue]
      norm_num [b]
  have hc : ContDiffAt ℝ 2 (meanTopBid fairCoin v) 1 := oneBuyer_SMO _
  refine ⟨h', h.tendsto_prob_unpaced hθ hv hb hc h' (i := ()) rfl (hs () rfl),
    h.tendstoInDistribution_leftover hθ hv hb hc hs h' fun t _ => ?_⟩
  refine (Measurable.of_eval fun i => ?_).aemeasurable
  have e : ∀ s : ℕ → Bool, meanLeftover (sampleSupply t) (sampleValue v (firstItems s t)) b
      (β' t s) (x' t s) i = 2 - (t : ℝ)⁻¹ * ∑ τ : Fin t, spreadValue (s τ) := fun s => by
    have := oneBuyer_meanSpend (μ := sampleSupply t) (w := fun τ => spreadValue (firstItems s t τ))
      1 i
    rw [Pi.one_apply, one_mul, integral_sampleSupply] at this
    exact congrArg (2 - ·) this
  simp only [e]
  refine measurable_const.sub (Measurable.const_mul (Finset.measurable_fun_sum _ fun τ _ => ?_) _)
  exact (Measurable.of_discrete (f := spreadValue)).comp (measurable_pi_apply (τ : ℕ))

/-- **Theorem 9 applies to a multiplier that varies with the sample.** For one buyer with budget
`1/2` and values `1/2` or `3/2`, the sampled multiplier is `1/2` divided by the mean sampled value:
[it is `1/3` when all values are high and `1` when all are low](goal:1,goal:2), [it is
measurable](goal:3), and [its mean squared error around `1/2`, a true expectation, is at most
`9 / t`](goal:4). -/
theorem varying_rate_witness (t : ℕ) [NeZero t] :
    let P : Measure (Fin t → Bool) := Measure.pi fun _ => fairCoin
    let β' : (Fin t → Bool) → Unit → ℝ := fun s _ =>
      1 / 2 / ∫ τ, spreadValue (s τ) ∂(sampleSupply t)
    β' (fun _ => true) () = 1 / 3 ∧ β' (fun _ => false) () = 1 ∧ Measurable β' ∧
      ∫ s, ∑ i, (β' s i - 1 / 2) ^ 2 ∂P ≤ (3 / 2 : ℝ) ^ 2 / ((1 / 2) ^ 2 * t) := by
  intro P β'
  have hv := spreadValue_bounded
  have hlow : ∀ s : Fin t → Bool, 1 / 2 ≤ ∫ τ, spreadValue (s τ) ∂(sampleSupply t) := fun s => by
    have h1 : ∫ _, (1 / 2 : ℝ) ∂(sampleSupply t) ≤ ∫ τ, spreadValue (s τ) ∂(sampleSupply t) :=
      integral_mono .of_finite .of_finite fun τ => by cases h : s τ <;> norm_num [spreadValue, h]
    simpa using h1
  have hF : ∀ s : Fin t → Bool, IsLimitFPPE (sampleSupply t)
      (sampleValue (fun _ : Unit => spreadValue) s) (fun _ => 1 / 2) (β' s) fun _ _ => 1 :=
    fun s => by
      have h1 := hlow s
      refine (oneBuyer_isLimitLFM (w := fun τ => spreadValue (s τ)) (by linarith)
        (by norm_num)).isLimitFPPE fun _ => ?_
      exact (div_le_one (by linarith)).mpr h1
  obtain ⟨G, g1, -, g3, g4⟩ := spread_isLimitFPPE.exists_integrable_sum_sq_sub_le
    (isIIDSample_pi (κ := Fin t)) hv (by norm_num : (0 : ℝ) < 1 / 2) fun _ => le_rfl
  refine ⟨?_, ?_, .of_discrete, (integral_mono_ae .of_finite g1 ?_).trans g3⟩
  · simp only [β', spreadValue, ite_true, integral_const, probReal_univ, smul_eq_mul]
    norm_num
  · simp only [β', spreadValue, Bool.false_eq_true, ite_false, integral_const, probReal_univ,
      smul_eq_mul]
    norm_num
  · filter_upwards [g4] with s h1 using h1 _ _ (hF s)

end ExperimentLib.LiaoKroerInference
