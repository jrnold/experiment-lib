module

public import ExperimentLib.ForMathlib.Analysis.Calculus.LipschitzFDeriv
public import ExperimentLib.Statistics.Asymptotics.AsymptoticallyLinear
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Hessian estimation by numerical differences

The second difference of a random criterion at an estimate converges to the Hessian of the limiting
criterion, when the step `ε t` goes to zero more slowly than `1 / √t` and the criterion is locally
quadratic at the scale `ε t`.

## Main definitions

* `secondDifference`: the numerical second derivative with step `ε`.

## Main results

* `tendstoInMeasure_secondDifference`: its consistency, for a locally quadratic criterion.
* `tendstoInMeasure_secondDifference_of_equicontinuity`: its consistency under stochastic
  equicontinuity of the gradients.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Lemma EC.13, after Newey and McFadden (1994), Theorem 7.4.
-/

open MeasureTheory Finset Filter Topology

@[expose] public section

namespace ExperimentLib.Statistics.Asymptotics

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}

omit [Fintype ι] in
/-- The [second difference of `f` at `y` in the directions `i` and `k`, with step `ε`](goal). -/
noncomputable def secondDifference (f : (ι → ℝ) → ℝ) (y : ι → ℝ) (ε : ℝ) (i k : ι) : ℝ :=
  (f (y + ε • Pi.single i 1 + ε • Pi.single k 1) - f (y + ε • Pi.single i 1 - ε • Pi.single k 1) -
    f (y - ε • Pi.single i 1 + ε • Pi.single k 1) + f (y - ε • Pi.single i 1 - ε • Pi.single k 1)) /
      (4 * ε ^ 2)

/-- **Consistency of the numerical Hessian.** Let [`β̂` be root-`t` consistent for `β₀`](hyp:hβ),
let [the steps `ε t > 0` satisfy `√t ε t → ∞`](hyp:hε0,hεt), and let [the
criterion `ψ t` have a random linear part and the quadratic part `½ Q`, at the scale `ε t`, along
every sequence of directions that is bounded in probability](hyp:hψ), with [`Q`
symmetric](hyp:hQ). Then [the second differences of `ψ t` at `β̂ t` converge in probability to
`Q e_i e_k`](goal). -/
theorem tendstoInMeasure_secondDifference [IsFiniteMeasure P] {ψ : ℕ → Ω → (ι → ℝ) → ℝ}
    {βhat : ℕ → Ω → ι → ℝ} {β₀ : ι → ℝ} {l : ℕ → Ω → (ι → ℝ) →ₗ[ℝ] ℝ}
    {Q : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ} (hQ : ∀ y z, Q y z = Q z y) {ε : ℕ → ℝ}
    (hε0 : ∀ᶠ t in atTop, 0 < ε t) (hεt : Tendsto (fun t : ℕ => √(t : ℝ) * ε t) atTop atTop)
    (hβ : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (βhat t ω - β₀))
    (hψ : ∀ y : ℕ → Ω → ι → ℝ, BoundedInProbability P y → TendstoInMeasure P (fun t ω =>
      (ε t ^ 2)⁻¹ * (ψ t ω (β₀ + ε t • y t ω) - ψ t ω β₀ - l t ω (ε t • y t ω)) -
        2⁻¹ * Q (y t ω) (y t ω)) atTop fun _ => 0) (i k : ι) :
    TendstoInMeasure P (fun t ω => secondDifference (ψ t ω) (βhat t ω) (ε t) i k) atTop
      fun _ => Q (Pi.single i 1) (Pi.single k 1) := by
  have h1 : TendstoInMeasure P (fun t ω => (ε t)⁻¹ • (βhat t ω - β₀)) atTop fun _ => 0 := by
    refine (hβ.tendstoInMeasure_smul (tendsto_inv_atTop_zero.comp hεt)).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop 0, hε0] with t ht h0
    refine .of_forall fun ω => ?_
    have hsq : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)).ne'
    simp only [Function.comp_apply, smul_smul]
    congr 1
    have := h0.ne'
    field_simp
  -- the criterion at a fixed offset from the estimate
  have h2 : ∀ d : ι → ℝ, TendstoInMeasure P (fun t ω => (ε t ^ 2)⁻¹ *
      (ψ t ω (βhat t ω + ε t • d) - ψ t ω β₀ - l t ω (βhat t ω + ε t • d - β₀))) atTop
      fun _ => 2⁻¹ * Q d d := fun d => by
    have k1 := tendstoInMeasure_add h1 (tendstoInMeasure_const (P := P)
      (tendsto_const_nhds (x := d) (f := atTop (α := ℕ))))
    rw [zero_add] at k1
    have k2 := hψ _ (BoundedInProbability.of_tendstoInMeasure k1)
    have k3 := tendstoInMeasure_comp k1 (g := fun z => 2⁻¹ * Q z z) (by fun_prop)
    have k4 := tendstoInMeasure_add k2 k3
    rw [zero_add] at k4
    refine k4.congr' ?_ .rfl
    filter_upwards [hε0] with t h0
    refine .of_forall fun ω => ?_
    have e : ε t • ((ε t)⁻¹ • (βhat t ω - β₀) + d) = βhat t ω + ε t • d - β₀ := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
      abel
    simp only [e, add_sub_cancel, sub_add_cancel]
  have h3 := tendstoInMeasure_add (tendstoInMeasure_sub (tendstoInMeasure_sub
    (h2 (Pi.single i 1 + Pi.single k 1)) (h2 (Pi.single i 1 - Pi.single k 1)))
    (h2 (-Pi.single i 1 + Pi.single k 1))) (h2 (-Pi.single i 1 - Pi.single k 1))
  have h4 := tendstoInMeasure_comp h3 (g := fun z : ℝ => 4⁻¹ * z) (by fun_prop)
  have e1 : (4⁻¹ : ℝ) * (2⁻¹ * Q (Pi.single i 1 + Pi.single k 1) (Pi.single i 1 + Pi.single k 1) -
      2⁻¹ * Q (Pi.single i 1 - Pi.single k 1) (Pi.single i 1 - Pi.single k 1) -
      2⁻¹ * Q (-Pi.single i 1 + Pi.single k 1) (-Pi.single i 1 + Pi.single k 1) +
      2⁻¹ * Q (-Pi.single i 1 - Pi.single k 1) (-Pi.single i 1 - Pi.single k 1)) =
      Q (Pi.single i 1) (Pi.single k 1) := by
    simp only [map_add, map_sub, map_neg, _root_.add_apply, _root_.sub_apply, _root_.neg_apply,
      hQ (Pi.single k 1) (Pi.single i 1)]
    ring
  rw [e1] at h4
  refine h4.congr' ?_ .rfl
  filter_upwards [hε0] with t h0
  refine .of_forall fun ω => ?_
  have h5 := h0.ne'
  simp only [secondDifference, map_add, map_sub, map_smul, map_neg, smul_add, smul_sub, smul_neg]
  rw [show βhat t ω + (ε t • Pi.single i 1 + ε t • Pi.single k 1) =
      βhat t ω + ε t • Pi.single i 1 + ε t • Pi.single k 1 by abel,
    show βhat t ω + (ε t • Pi.single i 1 - ε t • Pi.single k 1) =
      βhat t ω + ε t • Pi.single i 1 - ε t • Pi.single k 1 by abel,
    show βhat t ω + (-(ε t • Pi.single i 1) + ε t • Pi.single k 1) =
      βhat t ω - ε t • Pi.single i 1 + ε t • Pi.single k 1 by abel,
    show βhat t ω + (-(ε t • Pi.single i 1) - ε t • Pi.single k 1) =
      βhat t ω - ε t • Pi.single i 1 - ε t • Pi.single k 1 by abel]
  field_simp
  ring

/-- **Consistency of the numerical Hessian under stochastic equicontinuity of the gradients**
(Lemma EC.13 of Liao and Kroer). Let [`β̂` be root-`t` consistent for `β₀`](hyp:hβ), and let [`φ` be
differentiable near `β₀`](hyp:hφ) and [twice differentiable at `β₀`](hyp:hφ2). Let [the criteria
`ψ t` be Lipschitz near `β₀`](hyp:hr,hL), with [gradients that satisfy the stochastic
equicontinuity condition: for every `δ t → 0`, the supremum over the ball of radius `δ t` of
`‖(∇ψ t - ∇φ)(β) - (∇ψ t - ∇φ)(β₀)‖ / (t^{-1/2} + ‖β - β₀‖)` is `o_P(1)`](hyp:hse). Let [the steps
`ε t > 0` tend to zero with `√t ε t → ∞`](hyp:hε,hε0,hεt). Then [the numerical Hessian converges in
probability to `∇²φ(β₀)`](goal). -/
theorem tendstoInMeasure_secondDifference_of_equicontinuity [IsFiniteMeasure P]
    {ψ : ℕ → Ω → (ι → ℝ) → ℝ} {φ : (ι → ℝ) → ℝ} {βhat : ℕ → Ω → ι → ℝ} {β₀ : ι → ℝ}
    (hβ : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (βhat t ω - β₀))
    (hφ : ∀ᶠ β in 𝓝 β₀, DifferentiableAt ℝ φ β) (hφ2 : DifferentiableAt ℝ (fderiv ℝ φ) β₀)
    {r : ℝ} (hr : 0 < r) (hL : ∀ t ω, ∃ K, LipschitzOnWith K (ψ t ω) (Metric.ball β₀ r))
    (hse : ∀ δ : ℕ → ℝ, (∀ t, 0 < δ t) → Tendsto δ atTop (𝓝 0) → ∀ η > 0,
      Tendsto (fun t : ℕ => P {ω | ∃ β, ‖β - β₀‖ ≤ δ t ∧ DifferentiableAt ℝ (ψ t ω) β ∧
        η * ((√(t : ℝ))⁻¹ + ‖β - β₀‖) < ‖(fderiv ℝ (ψ t ω) β - fderiv ℝ φ β) -
          (fderiv ℝ (ψ t ω) β₀ - fderiv ℝ φ β₀)‖}) atTop (𝓝 0))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ᶠ t in atTop, 0 < ε t)
    (hεt : Tendsto (fun t : ℕ => √(t : ℝ) * ε t) atTop atTop) (i k : ι) :
    TendstoInMeasure P (fun t ω => secondDifference (ψ t ω) (βhat t ω) (ε t) i k) atTop
      fun _ => fderiv ℝ (fderiv ℝ φ) β₀ (Pi.single i 1) (Pi.single k 1) := by
  set Q := fderiv ℝ (fderiv ℝ φ) β₀ with hQdef
  have hsymm : ∀ y z, Q y z = Q z y := second_derivative_symmetric_of_eventually
    (hφ.mono fun β h => h.hasFDerivAt) hφ2.hasFDerivAt
  refine tendstoInMeasure_secondDifference (l := fun t ω => (fderiv ℝ (ψ t ω) β₀).toLinearMap)
    hsymm hε0 hεt hβ (fun y hy => ?_) i k
  rw [tendstoInMeasure_iff_dist]
  intro κ hκ
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨p, -, hp0, hpδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ2
  obtain ⟨M, hM, hMy⟩ := hy p (ENNReal.ofReal_pos.mp hp0)
  set η := κ / (2 * ((1 + 4 * M) * M)) with hη
  have hη0 : 0 < η := by positivity
  -- the gradient of `φ` is close to linear
  obtain ⟨ρ, hρ, hQ⟩ := Metric.eventually_nhds_iff.mp (hφ2.hasFDerivAt.isLittleO.def hη0)
  have hδ' : Tendsto (fun t : ℕ => |2 * M * ε t| + 1 / ((t : ℝ) + 1)) atTop (𝓝 0) := by
    have := ((hε.const_mul (2 * M)).abs).add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using this
  have hse' := hse _ (fun t => by positivity) hδ' η hη0
  have hM2 : 0 < 2 * M := by positivity
  filter_upwards [hMy, hε0, ENNReal.tendsto_nhds_zero.mp hse' _ hδ2, hεt.eventually_ge_atTop 1,
    hε.eventually_lt_const (div_pos hr hM2), hε.eventually_lt_const (div_pos hρ hM2),
    eventually_gt_atTop 0] with t h1 h2 h3 h4 h5 h6 h7
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (h1.trans hpδ.le) h3).trans (ENNReal.add_halves δ).le))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_and] at hcon
  obtain ⟨hyM, hg⟩ := hcon
  have hst : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h7)
  have hinv : (√(t : ℝ))⁻¹ ≤ ε t := by
    rw [inv_le_iff_one_le_mul₀ hst, mul_comm]; exact h4
  rw [lt_div_iff₀ hM2, mul_comm] at h5 h6
  obtain ⟨K, hK⟩ := hL t ω
  set L := fderiv ℝ (ψ t ω) β₀ with hLdef
  -- the criterion minus its quadratic approximation
  let q : (ι → ℝ) → ℝ := fun β => L (β - β₀) + 2⁻¹ * Q (β - β₀) (β - β₀)
  have hq : ∀ β, HasFDerivAt q (L + Q (β - β₀)) β := fun β => by
    have k0 : HasFDerivAt (fun β : ι → ℝ => β - β₀) (ContinuousLinearMap.id ℝ (ι → ℝ)) β :=
      (hasFDerivAt_id β).sub_const β₀
    have k1 := (L.hasFDerivAt (x := β - β₀)).comp β k0
    have k2 := ((Q.isBoundedBilinearMap.hasFDerivAt (β - β₀, β - β₀)).comp β
      (k0.prodMk k0)).const_mul (2⁻¹ : ℝ)
    refine (k1.add k2).congr_fderiv ?_
    ext z
    simp [hsymm z (β - β₀)]
    ring
  have hqc : ContDiff ℝ 1 q := by fun_prop
  set U := Metric.ball β₀ (2 * M * ε t) with hU
  have hUr : U ⊆ Metric.ball β₀ r := Metric.ball_subset_ball h5.le
  obtain ⟨K', hK'⟩ : ∃ K', LipschitzOnWith K' q U := by
    obtain ⟨K', hK'⟩ := hqc.contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_closedBall β₀ (2 * M * ε t)) (isCompact_closedBall β₀ (2 * M * ε t))
    exact ⟨K', hK'.mono Metric.ball_subset_closedBall⟩
  have hmem : β₀ + ε t • y t ω ∈ U := by
    rw [hU, mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h2.le]
    nlinarith
  have hmem0 : β₀ ∈ U := Metric.mem_ball_self (by positivity)
  have key := LipschitzOnWith.abs_sub_le_of_norm_fderiv_le Metric.isOpen_ball (convex_ball _ _)
    ((hK.mono hUr).sub hK') (C := η * (ε t * (1 + 4 * M))) (fun β hβU hd => ?_) hmem0 hmem
  · have e1 : (ε t ^ 2)⁻¹ * (ψ t ω (β₀ + ε t • y t ω) - ψ t ω β₀ - L (ε t • y t ω)) -
        2⁻¹ * Q (y t ω) (y t ω) = (ε t ^ 2)⁻¹ * ((ψ t ω (β₀ + ε t • y t ω) -
          q (β₀ + ε t • y t ω)) - (ψ t ω β₀ - q β₀)) := by
      have := h2.ne'
      simp only [q, add_sub_cancel_left, sub_self, map_zero, map_smul, _root_.smul_apply,
        smul_eq_mul]
      field_simp
      ring
    have e2 : |(ε t ^ 2)⁻¹ * ((ψ t ω (β₀ + ε t • y t ω) - q (β₀ + ε t • y t ω)) -
        (ψ t ω β₀ - q β₀))| ≤ κ / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (ε t ^ 2)⁻¹),
        inv_mul_le_iff₀ (by positivity)]
      refine key.trans ?_
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h2.le]
      calc η * (ε t * (1 + 4 * M)) * (ε t * ‖y t ω‖)
          ≤ η * (ε t * (1 + 4 * M)) * (ε t * M) := by gcongr
        _ = ε t ^ 2 * (κ / 2) := by rw [hη]; field_simp
    rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
    have hω' := hω.trans_eq (congrArg abs e1)
    linarith
  · -- the gradient bound
    have hψd : DifferentiableAt ℝ (ψ t ω) β := by
      have := hd.add (hq β).differentiableAt
      refine this.congr_of_eventuallyEq (.of_forall fun z => ?_)
      simp
    have hβ1 : ‖β - β₀‖ < 2 * M * ε t := mem_ball_iff_norm.mp hβU
    have hle : ‖β - β₀‖ ≤ |2 * M * ε t| + 1 / ((t : ℝ) + 1) :=
      hβ1.le.trans ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
    have b1 := hg β hle hψd
    have b2 := hQ (y := β) (by rw [dist_eq_norm]; exact hβ1.trans h6)
    have e : fderiv ℝ (fun β => ψ t ω β - q β) β =
        ((fderiv ℝ (ψ t ω) β - fderiv ℝ φ β) - (L - fderiv ℝ φ β₀)) +
          (fderiv ℝ φ β - fderiv ℝ φ β₀ - Q (β - β₀)) := by
      have k := (hψd.hasFDerivAt.sub (hq β)).fderiv
      change fderiv ℝ (fun β => ψ t ω β - q β) β = _ at k
      rw [k]; abel
    change ‖fderiv ℝ (fun β => ψ t ω β - q β) β‖ ≤ _
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hη0.le

end ExperimentLib.Statistics.Asymptotics
