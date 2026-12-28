module

public import ExperimentLib.Economics.Market.DualExpansion
public import ExperimentLib.Economics.Market.PacingMeasurable
public import ExperimentLib.Economics.Market.SampleRate
public import ExperimentLib.Economics.Market.SubgradientAverages
public import ExperimentLib.ForMathlib.LinearAlgebra.Matrix.ProjectedInverse

/-!
# First-order expansions of sampled pacing equilibria

When the mean highest bid is `C²` at the limit multipliers `β` and every unpaced buyer has budget
left over, the multipliers of a sampled first-price pacing equilibrium are asymptotically linear,
with influence function `D_β = -(𝓗_B)⁺ (μ* - E μ*)`. Here `𝓗` is the Hessian of the dual objective,
`P` is the projection onto the paced buyers (`β i < 1`), `𝓗_B = P 𝓗 P`, and `μ*(θ)` is the gradient
of the highest bid, the vector of values that the buyers win.

The unpaced buyers are handled first: their leftover budget converges to a positive number, so
their multipliers are exactly one with probability tending to one. That leaves an unconstrained
problem in the paced coordinates.

## Main definitions

* `hessianMatrix`: `𝓗` as a matrix.
* `pacedBuyers`: the buyers with `β i < 1`.
* `pacingInfluence`: the influence function `D_β`.

## Main results

* `IsLimitFPPE.tendsto_prob_unpaced`: unpaced buyers have multiplier one in the sample, with
  probability tending to one.
* `IsLimitFPPE.isAsymptoticallyLinear`: the expansion of the multipliers.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Theorem 10 and Lemma EC.23.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix
  ExperimentLib.Statistics.Asymptotics

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace Θ]
  [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ}

/-! ### The Hessian as a matrix -/

/-- The [Hessian matrix `𝓗` of the dual objective](goal). -/
noncomputable def hessianMatrix (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i k => dualHessian μ v b β (Pi.single i 1) (Pi.single k 1)

theorem dualHessian_eq_dotProduct (y z : ι → ℝ) :
    dualHessian μ v b β y z = y ⬝ᵥ hessianMatrix μ v b β *ᵥ z := by
  have h1 : ∀ w : ι → ℝ, w = ∑ i, w i • Pi.single i (1 : ℝ) := fun w => by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1 y, h1 z]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, dotProduct,
    mulVec, hessianMatrix, Matrix.of_apply, mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

/-- [The Hessian matrix is positive definite](goal) at positive multipliers when [the mean highest
bid is `C²`](hyp:hc) and [budgets are positive](hyp:hb). The non-singularity assumed in Theorem 5 of
Liao and Kroer is automatic. -/
theorem posDef_hessianMatrix [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) {z : ι → ℝ} (hz : z ≠ 0) :
    0 < z ⬝ᵥ hessianMatrix μ v b β *ᵥ z := by
  obtain ⟨c, hc0, hcurv⟩ := exists_curvature hv hb hβ hc
  rw [← dualHessian_eq_dotProduct]
  exact (by have := norm_pos_iff.mpr hz; positivity : 0 < c * ‖z‖ ^ 2).trans_le (hcurv z)

/-- [The projected Hessian is invertible on the coordinates in `J`](goal). -/
theorem isUnit_projected_hessian [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (J : Set ι) : IsUnit (coordProj J * hessianMatrix μ v b β * coordProj J +
      (1 - coordProj J)) :=
  isUnit_projected fun _ hz _ => posDef_hessianMatrix hv hb hβ hc hz

/-- `(𝓗_B)⁺` as a continuous linear map [is supported on `J`](goal) and inverts the Hessian
there. -/
theorem projInv_hessian_spec [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (J : Set ι) :
    (∀ w, ∀ i ∉ J, (projInv J (hessianMatrix μ v b β) *ᵥ w) i = 0) ∧
      ∀ w h : ι → ℝ, (∀ i ∉ J, h i = 0) →
        dualHessian μ v b β (projInv J (hessianMatrix μ v b β) *ᵥ w) h = ∑ i, w i * h i := by
  classical
  obtain ⟨h1, -, h3, -⟩ := projInv_mul (isUnit_projected_hessian (b := b) hv hb hβ hc J)
  refine ⟨fun w i hi => ?_, fun w h hh => ?_⟩
  · rw [← h1, ← mulVec_mulVec, coordProj_mulVec, ite_eq_right hi]
  · rw [dualHessian_symm hβ hc, dualHessian_eq_dotProduct]
    set H := hessianMatrix μ v b β
    set X := projInv J H
    have k1 : ∀ u : ι → ℝ, h ⬝ᵥ coordProj J *ᵥ u = h ⬝ᵥ u := fun u => by
      rw [dotProduct_mulVec, ← mulVec_transpose, coordProj_transpose,
        coordProj_mulVec_of_support hh]
    calc h ⬝ᵥ H *ᵥ X *ᵥ w = h ⬝ᵥ coordProj J *ᵥ H *ᵥ (coordProj J * X) *ᵥ w := by rw [k1, h1]
      _ = h ⬝ᵥ (coordProj J * H * coordProj J * X) *ᵥ w := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = ∑ i, w i * h i := by
          rw [h3, k1, dotProduct]
          exact sum_congr rfl fun i _ => mul_comm _ _

/-! ### Influence functions -/

/-- The [buyers who are paced](goal), `β i < 1`. -/
def pacedBuyers (β : ι → ℝ) : Set ι := {i | β i < 1}

/-- The [influence function `-(P 𝓗 P)⁺ (μ*(ξ) - E μ*)`](goal) for the buyers in `J`; see
`moorePenrose_coordProj` for the identity between `projInv` and the Moore–Penrose inverse. -/
noncomputable def influence (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) (J : Set ι) (ξ : Θ) :
    ι → ℝ :=
  -(projInv J (hessianMatrix μ v b β) *ᵥ fun i =>
    topBidGrad β (v · ξ) i - ∫ ξ', topBidGrad β (v · ξ') i ∂μ)

omit [Nonempty ι] [Fintype ι] [DecidableEq ι] in
/-- `√t` times the centered average gradient, [as a normalized sum](goal). -/
theorem scaledGrad_eq_sum {t : ℕ} (ht : 0 < t) (s : ℕ → Θ) :
    scaledGrad μ v β (firstItems s t) = (√(t : ℝ))⁻¹ • ∑ τ ∈ range t, fun i =>
      topBidGrad β (v · (s τ)) i - ∫ ξ', topBidGrad β (v · ξ') i ∂μ := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsq : √(t : ℝ) * √(t : ℝ) = t := Real.mul_self_sqrt ht'.le
  have hsq0 : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht').ne'
  funext i
  simp only [scaledGrad, avgGrad, firstItems, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range fun τ => topBidGrad β (v · (s τ)) i]
  field_simp
  simp only [pow_two, hsq]

/-- **The abstract expansion in influence-function form.** Under the hypotheses of
`tendstoInMeasure_of_minimizer`, [the minimizers are asymptotically linear with influence function
`influence μ v b β J`](goal). -/
theorem isAsymptoticallyLinear_of_minimizer (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) {J : Set ι}
    (hJ : ∀ i ∈ J, ∫ ξ, topBidGrad β (v · ξ) i ∂μ = b i / β i) {β' : ℕ → Ω → ι → ℝ}
    (hβ' : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β))
    {U : Set (ι → ℝ)} (hU : U ∈ 𝓝 β)
    (hmin : Tendsto (fun t => P {ω | ¬ ((∀ i ∉ J, β' t ω i = β i) ∧ ∀ y ∈ U, (∀ i ∉ J, y i = β i) →
      dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b (β' t ω) ≤
        dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b y)}) atTop (𝓝 0)) :
    IsAsymptoticallyLinear P β' β fun τ ω => influence μ v b β J (θ τ ω) := by
  have := hθ.isProbabilityMeasure'
  obtain ⟨h1, h2⟩ := projInv_hessian_spec (b := b) hv hb hβ hc J
  let K : (ι → ℝ) →L[ℝ] ι → ℝ :=
    LinearMap.toContinuousLinearMap (projInv J (hessianMatrix μ v b β)).mulVecLin
  have hK : ∀ w, K w = projInv J (hessianMatrix μ v b β) *ᵥ w := fun w => rfl
  have h3 := tendstoInMeasure_of_minimizer hθ hv hb hβ hc hJ K h1 h2 hβ' hU hmin
  refine h3.congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine .of_forall fun ω => ?_
  simp only
  rw [scaledGrad_eq_sum ht, map_smul, map_sum]
  simp only [influence, hK, sum_neg_distrib, smul_neg, sub_neg_eq_add]

/-! ### Pacing equilibria -/

omit [DecidableEq ι] in
/-- [A mean subgradient](hyp:hm) of the mean highest bid [is the mean of the gradients](goal), at
[a point of differentiability](hyp:hc). -/
theorem IsMeanSubgradient.integral_topBidGrad [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) {m : ι → ℝ}
    (hm : IsMeanSubgradient μ v β m) (i : ι) : ∫ ξ, topBidGrad β (v · ξ) i ∂μ = m i := by
  classical
  have h0 : ∀ᵐ ξ ∂μ, 0 < bidGap β (v · ξ) ∨ (v · ξ) = 0 :=
    (ae_untied_of_contDiffAt hv hβ hc).mono fun ξ hξ => (em _).symm.imp_left hξ
  have h1 := (hasFDerivAt_meanTopBid hv h0).unique
    (hm.hasFDerivAt (hc.differentiableAt (by norm_num)))
  simpa [dotCLM_apply, Pi.single_apply] using congrArg (fun L => L (Pi.single i 1)) h1

/-- **The equilibria of the sampled markets.** [For every `t ≥ 1`, almost surely, `(β' t, x' t)` is
an FPPE of the market made of the first `t` items](goal), each with supply `1 / t`. -/
def IsPacingSequence (P : Measure Ω) (v : ι → Θ → ℝ) (b : ι → ℝ) (θ : ℕ → Ω → Θ)
    (β' : ℕ → Ω → ι → ℝ) (x' : (t : ℕ) → Ω → ι → Fin t → ℝ) : Prop :=
  ∀ t ≠ 0, ∀ᵐ ω ∂P, IsLimitFPPE (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b (β' t ω)
    (x' t ω)

variable {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}

omit [DecidableEq ι] in
/-- **Root-`t` rate.** [`√t (β^γ - β)` is bounded in probability](goal). No smoothness is needed. -/
theorem IsLimitFPPE.boundedInProbability (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (h' : IsPacingSequence P v b θ β' x') :
    BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β) := by
  have := hθ.isProbabilityMeasure
  obtain ⟨j, -, hj⟩ := exists_min_image univ b univ_nonempty
  have hc : ∀ i, b j ≤ b i := fun i => hj i (mem_univ i)
  have hj0 := hb j
  intro δ hδ
  set C := V ^ 2 / b j ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hM : 0 < (C + 1) / δ := by positivity
  refine ⟨√((C + 1) / δ), Real.sqrt_pos.mpr hM, ?_⟩
  filter_upwards [eventually_ne_atTop 0] with t ht
  have : NeZero t := ⟨ht⟩
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  have h1 := h.lintegral_sum_sq_sub_le (hθ.first t) hv hj0 hc
    ((h' t ht).mono fun ω hω => ⟨x' t ω, hω⟩)
  have hm : AEMeasurable (β' t) P :=
    aemeasurable_pacing hθ hv hb ((h' t ht).mono fun ω hω => ⟨x' t ω, hω⟩)
  have hm' : AEMeasurable (fun ω => ENNReal.ofReal (∑ i, (β' t ω i - β i) ^ 2)) P :=
    (Finset.aemeasurable_fun_sum _ fun i _ =>
      ((hm.eval i).sub_const _).pow_const 2).ennreal_ofReal
  have h2 := mul_meas_ge_le_lintegral₀ hm' (ENNReal.ofReal ((C + 1) / δ / t))
  have h3 : P {ω | √((C + 1) / δ) < ‖√(t : ℝ) • (β' t ω - β)‖} ≤
      P {ω | ENNReal.ofReal ((C + 1) / δ / t) ≤ ENNReal.ofReal (∑ i, (β' t ω i - β i) ^ 2)} := by
    refine measure_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hω), norm_smul, mul_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht'.le] at hω
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀' ht']
    exact hω.le.trans (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq _) ht'.le)
  refine h3.trans ?_
  have h4 := h2.trans h1
  have h5 : 0 < (C + 1) / δ / t := by positivity
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr h5).ne')
    (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos h5] at h4
  refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
  have h6 : V ^ 2 / (b j ^ 2 * t) = C / t := by rw [hC]; field_simp
  rw [h6, div_le_iff₀ h5]
  have h7 : δ * ((C + 1) / δ / t) = (C + 1) / t := by field_simp
  rw [h7]
  gcongr
  linarith

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
/-- [Boundedness at the root-`t` scale](hyp:h) gives [consistency](goal). -/
theorem tendstoInMeasure_of_boundedInProbability {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : ℕ → Ω → E} {a : E}
    (h : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (A t ω - a)) :
    TendstoInMeasure P A atTop fun _ => a := by
  have h1 := h.tendstoInMeasure_smul (c := fun t : ℕ => (√(t : ℝ))⁻¹)
    (tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop)
  rw [tendstoInMeasure_iff_dist] at h1 ⊢
  intro ε hε
  refine (h1 ε hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hsq : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)).ne'
  simp only [smul_smul, inv_mul_cancel₀ hsq, one_smul, dist_eq_norm, sub_zero]

omit [DecidableEq ι] in
theorem IsLimitFPPE.tendstoInMeasure_pacing (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (h' : IsPacingSequence P v b θ β' x') : TendstoInMeasure P β' atTop fun _ => β :=
  tendstoInMeasure_of_boundedInProbability (h.boundedInProbability hθ hv hb h')

omit [DecidableEq ι] in
/-- The winning values in the sampled equilibria [are subgradients of the highest bids](goal). -/
theorem IsPacingSequence.isTopBidSubgradient (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
    (h' : IsPacingSequence P v b θ β' x') (t : ℕ) : ∀ᵐ ω ∂P, ∀ τ : Fin t,
      IsTopBidSubgradient (β' t ω) (v · (θ τ ω)) fun i => x' t ω i τ * v i (θ τ ω) := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact .of_forall fun ω τ => τ.elim0
  have : NeZero t := ⟨ht⟩
  filter_upwards [h' t ht] with ω hω τ
  exact ae_sampleSupply_iff.mp (hω.ae_isTopBidSubgradient (hv.sample _) (hω.beta_pos hb)) τ

omit [DecidableEq ι] in
/-- [The sampled utilities converge to the population utilities](goal), in probability, when the
mean highest bid is `C²`. -/
theorem IsLimitFPPE.tendstoInMeasure_utility (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (h' : IsPacingSequence P v b θ β' x') (i : ι) :
    TendstoInMeasure P (fun t ω => meanUtility (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) (x' t ω) i) atTop fun _ => meanUtility μ v x i := by
  have := hθ.isProbabilityMeasure'
  have hβ := h.beta_pos hb
  have h1 := tendstoInMeasure_average_subgradient hθ hv (ae_untied_of_contDiffAt hv hβ hc)
    (h.tendstoInMeasure_pacing hθ hv hb h') (h'.isTopBidSubgradient hv hb) i
  rw [(h.isMeanSubgradient hv hβ).integral_topBidGrad hv hβ hc] at h1
  refine h1.congr_left fun t => .of_forall fun ω => ?_
  simp only [meanUtility, integral_sampleSupply, sampleValue, firstItems]

omit [DecidableEq ι] in
/-- **Lemma EC.23 of Liao and Kroer, unpaced buyers.** Let [the mean highest bid be `C²` at
`β`](hyp:hc). If [`β i = 1`](hyp:h1) and [buyer `i` has budget left over](hyp:hδ), then [the
sampled multiplier of buyer `i` is exactly one with probability tending to one](goal). -/
theorem IsLimitFPPE.tendsto_prob_unpaced (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (h' : IsPacingSequence P v b θ β' x') {i : ι} (h1 : β i = 1)
    (hδ : 0 < meanLeftover μ v b β x i) :
    Tendsto (fun t => P {ω | β' t ω i ≠ 1}) atTop (𝓝 0) := by
  have h2 := tendstoInMeasure_iff_dist.mp (h.tendstoInMeasure_utility hθ hv hb hc h' i) _ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  refine measure_mono_ae ?_
  filter_upwards [h' t ht] with ω hω h3
  have h4 : β' t ω i < 1 := lt_of_le_of_ne (hω.beta_le_one i) h3
  have h5 := hω.utility_eq_div hb i
  rw [(hω.leftover i).2 h4, add_zero] at h5
  have h6 := h.utility_eq_div hb i
  rw [h1, div_one] at h6
  have h7 : b i ≤ b i / β' t ω i := by
    rw [le_div_iff₀ (hω.beta_pos hb i)]
    exact mul_le_of_le_one_right (hb i).le h4.le
  rw [Real.dist_eq, h5]
  exact le_trans (by linarith) (le_abs_self _)

omit [DecidableEq ι] in
/-- **Lemma EC.23 of Liao and Kroer, paced buyers.** If [`β i < 1`](hyp:h1), then [the sampled
leftover of buyer `i` is zero with probability tending to one](goal). -/
theorem IsLimitFPPE.tendsto_prob_leftover (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (h' : IsPacingSequence P v b θ β' x') {i : ι} (h1 : β i < 1) :
    Tendsto (fun t => P {ω | meanLeftover (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b
      (β' t ω) (x' t ω) i ≠ 0}) atTop (𝓝 0) := by
  have h2 := tendstoInMeasure_iff_dist.mp (tendstoInMeasure_pi_iff.mp
    (h.tendstoInMeasure_pacing hθ hv hb h') i) _ (sub_pos.mpr h1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  refine measure_mono_ae ?_
  filter_upwards [h' t ht] with ω hω h3
  have h4 : ¬ β' t ω i < 1 := fun h4 => h3 ((hω.leftover i).2 h4)
  rw [Real.dist_eq]
  exact le_trans (by linarith) (le_abs_self _)

/-- **Theorem 10 of Liao and Kroer, multipliers.** Let [items be independent draws](hyp:hθ),
[values bounded](hyp:hv), [budgets positive](hyp:hb), and [`(β, x)` the limit FPPE](hyp:h). Let [the
mean highest bid be `C²` at `β` (SMO)](hyp:hc) and [every unpaced buyer have budget left over
(SCS)](hyp:hs). For [the equilibria of the sampled markets](hyp:h'),
[`√t (β^γ - β) = t^{-1/2} ∑ D_β(θ^τ) + o_P(1)`](goal) with `D_β = -(𝓗_B)⁺ (μ* - E μ*)`. -/
theorem IsLimitFPPE.isAsymptoticallyLinear (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (hs : ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i)
    (h' : IsPacingSequence P v b θ β' x') :
    IsAsymptoticallyLinear P β' β fun τ ω => influence μ v b β (pacedBuyers β) (θ τ ω) := by
  classical
  have := hθ.isProbabilityMeasure'
  have hβ := h.beta_pos hb
  have hJ1 : ∀ i ∉ pacedBuyers β, β i = 1 := fun i hi =>
    le_antisymm (h.beta_le_one i) (not_lt.mp hi)
  have hU : {y : ι → ℝ | (∀ i, 0 < y i) ∧ ∀ i ∈ pacedBuyers β, y i < 1} ∈ 𝓝 β := by
    refine (eventually_forall_pos hβ).and ((Filter.eventually_all).mpr fun i => ?_)
    by_cases hi : i ∈ pacedBuyers β
    · filter_upwards [(continuous_apply i).tendsto β |>.eventually_lt_const hi] with y hy _
      exact hy
    · exact .of_forall fun _ h => absurd h hi
  refine isAsymptoticallyLinear_of_minimizer hθ hv hb hβ hc (fun i hi => ?_)
    (h.boundedInProbability hθ hv hb h') hU ?_
  · rw [(h.isMeanSubgradient hv hβ).integral_topBidGrad hv hβ hc, ← h.utility_eq_div hb i,
      (h.leftover i).2 hi, add_zero]
  have h1 : Tendsto (fun t => ∑ i with i ∉ pacedBuyers β, P {ω | β' t ω i ≠ 1}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (univ.filter (· ∉ pacedBuyers β)) fun i hi =>
      h.tendsto_prob_unpaced hθ hv hb hc h' (hJ1 i (mem_filter.mp hi).2)
        (hs i (hJ1 i (mem_filter.mp hi).2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  refine le_trans (measure_mono_ae ?_) (measure_biUnion_finset_le _ _)
  filter_upwards [h' t ht] with ω hω h2
  by_contra h3
  simp only [Set.mem_iUnion, not_exists, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
    not_not] at h3
  refine h2 ⟨fun i hi => (h3 i hi).trans (hJ1 i hi).symm, fun y hy hyJ => ?_⟩
  obtain ⟨j, -, hj⟩ := exists_min_image univ b univ_nonempty
  have hy1 : ∀ i, y i ≤ 1 := fun i => by
    by_cases hi : i ∈ pacedBuyers β
    · exact (hy.2 i hi).le
    · exact ((hyJ i hi).trans (hJ1 i hi)).le
  have h4 := hω.sum_sq_le_dualObjective_sub (hv.sample _) (hb j) (fun i => hj i (mem_univ i))
    hy.1 hy1
  have h5 : 0 ≤ b j / 2 * ∑ i, (y i - β' t ω i) ^ 2 :=
    mul_nonneg (half_pos (hb j)).le (sum_nonneg fun i _ => sq_nonneg _)
  linarith

end ExperimentLib.Economics
