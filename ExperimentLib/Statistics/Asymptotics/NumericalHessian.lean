module

public import ExperimentLib.Statistics.Asymptotics.AsymptoticallyLinear

/-!
# Hessian estimation by numerical differences

The second difference of a random criterion at an estimate converges to the Hessian of the limiting
criterion, when the step `ε t` goes to zero more slowly than `1 / √t` and the criterion is locally
quadratic at the scale `ε t`.

## Main definitions

* `secondDifference`: the numerical second derivative with step `ε`.

## Main results

* `tendstoInMeasure_secondDifference`: its consistency.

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

end ExperimentLib.Statistics.Asymptotics
