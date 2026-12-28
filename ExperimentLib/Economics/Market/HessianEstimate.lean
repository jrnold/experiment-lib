module

public import ExperimentLib.Economics.Market.DualExpansion
public import ExperimentLib.Statistics.Asymptotics.NumericalHessian

/-!
# The variance of a numerical Hessian of a sampled market

The Hessian of the dual objective of a pacing or Fisher market can be estimated by second
differences of the sampled dual objective, with a step `e`. On one item the second difference of
the highest bid involves four bids. Its first-order terms cancel, so it is nonzero only if two bids
are within order `e` of each other, and then it is of order `1 / e`. Its sign does not change
between items. The variance of the estimate is therefore at most a constant times `1 / (t e)`, in
every market.

## Main results

* `secondDifference_topBid_nonpos`, `secondDifference_topBid_self_nonneg`: the sign.
* `abs_secondDifference_topBid_le`: the size.
* `IsIIDSample.integral_secondDifference_sub_sq_le`: the variance bound.
* `IsIIDSample.integral_secondDifference_sub_const_sq`: the mean squared error, exactly.
* `sq_secondDifference_meanTopBid_le`: a lower bound for the variance.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Theorem 9.
-/

open MeasureTheory Finset Filter Topology ProbabilityTheory

@[expose] public section

namespace ExperimentLib.Economics

open ExperimentLib.Statistics.Asymptotics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι]

section Item

variable {w : ι → ℝ} {V : ℝ}

/-- For [nonnegative values](hyp:hw), [the highest bid increases with the multipliers](goal). -/
theorem topBid_mono (hw : ∀ i, 0 ≤ w i) : Monotone fun β => topBid β w := fun _ _ h =>
  topBid_le fun i => (mul_le_mul_of_nonneg_right (h i) (hw i)).trans (le_topBid _ w i)

/-- For [nonnegative values](hyp:hw), [the highest bid is submodular in the multipliers](goal). -/
theorem topBid_sup_add_topBid_inf_le (hw : ∀ i, 0 ≤ w i) (y z : ι → ℝ) :
    topBid (y ⊔ z) w + topBid (y ⊓ z) w ≤ topBid y w + topBid z w := by
  have h1 : topBid (y ⊔ z) w ≤ max (topBid y w) (topBid z w) := topBid_le fun i => by
    rcases le_total (y i) (z i) with h | h
    · rw [Pi.sup_apply, sup_eq_right.mpr h]; exact (le_topBid z w i).trans (le_max_right _ _)
    · rw [Pi.sup_apply, sup_eq_left.mpr h]; exact (le_topBid y w i).trans (le_max_left _ _)
  have h2 := topBid_mono hw (inf_le_left : y ⊓ z ≤ y)
  have h3 := topBid_mono hw (inf_le_right : y ⊓ z ≤ z)
  simp only at h2 h3
  rcases max_cases (topBid y w) (topBid z w) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at h1 <;> linarith

variable [DecidableEq ι]

/-- For [nonnegative values](hyp:hw), a step [`e ≥ 0`](hyp:he), and [two different
buyers](hyp:hik), [the second difference of the highest bid is not positive](goal). -/
theorem secondDifference_topBid_nonpos (hw : ∀ i, 0 ≤ w i) (y : ι → ℝ) {e : ℝ} (he : 0 ≤ e)
    {i k : ι} (hik : i ≠ k) : secondDifference (topBid · w) y e i k ≤ 0 := by
  have h := topBid_sup_add_topBid_inf_le hw (y + e • Pi.single i 1 - e • Pi.single k 1)
    (y - e • Pi.single i 1 + e • Pi.single k 1)
  have e1 : (y + e • Pi.single i 1 - e • Pi.single k 1) ⊔
      (y - e • Pi.single i 1 + e • Pi.single k 1) =
        y + e • Pi.single i 1 + e • Pi.single k 1 := by
    funext j
    simp only [Pi.sup_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne j i with rfl | hi
    · simp [hik]; linarith
    · rcases eq_or_ne j k with rfl | hk
      · simp [hi]; linarith
      · simp [hi, hk]
  have e2 : (y + e • Pi.single i 1 - e • Pi.single k 1) ⊓
      (y - e • Pi.single i 1 + e • Pi.single k 1) =
        y - e • Pi.single i 1 - e • Pi.single k 1 := by
    funext j
    simp only [Pi.inf_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne j i with rfl | hi
    · simp [hik]; linarith
    · rcases eq_or_ne j k with rfl | hk
      · simp [hi]; linarith
      · simp [hi, hk]
  rw [e1, e2] at h
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

omit [DecidableEq ι] in
/-- [The highest bid is midpoint convex](goal). -/
theorem two_mul_topBid_le (y d : ι → ℝ) : 2 * topBid y w ≤ topBid (y + d) w + topBid (y - d) w := by
  obtain ⟨i, hi⟩ := exists_topBid_eq y w
  have h1 := le_topBid (y + d) w i
  have h2 := le_topBid (y - d) w i
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  rw [← hi]
  linarith

/-- [The second difference of the highest bid in one direction is nonnegative](goal). -/
theorem secondDifference_topBid_self_nonneg (y : ι → ℝ) (e : ℝ) (i : ι) :
    0 ≤ secondDifference (topBid · w) y e i i := by
  have h := two_mul_topBid_le (w := w) y (e • Pi.single i 1 + e • Pi.single i 1)
  rw [← add_assoc, ← sub_sub] at h
  refine div_nonneg ?_ (by positivity)
  rw [add_sub_cancel_right, sub_add_cancel]
  linarith

/-- For [values in `[0, V]`](hyp:hw,hV) and [`e > 0`](hyp:he), [the second difference of the highest
bid is at most `V / (2 e)`](goal) in absolute value. -/
theorem abs_secondDifference_topBid_le (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, w i ≤ V) (y : ι → ℝ) {e : ℝ}
    (he : 0 < e) (i k : ι) : |secondDifference (topBid · w) y e i k| ≤ V / (2 * e) := by
  have hs : (0 : ι → ℝ) ≤ e • Pi.single k 1 :=
    smul_nonneg he.le (Pi.single_nonneg.mpr zero_le_one)
  have key : ∀ z : ι → ℝ, 0 ≤ topBid (z + e • Pi.single k 1) w - topBid (z - e • Pi.single k 1) w ∧
      topBid (z + e • Pi.single k 1) w - topBid (z - e • Pi.single k 1) w ≤ 2 * e * V := fun z => by
    refine ⟨sub_nonneg.mpr (topBid_mono hw ((sub_le_self z hs).trans (le_add_of_nonneg_right hs))),
      (le_abs_self _).trans ((abs_topBid_sub_le hw hV _ _).trans (le_of_eq ?_))⟩
    have : z + e • Pi.single k 1 - (z - e • Pi.single k 1) = (2 * e) • Pi.single k (1 : ℝ) := by
      rw [two_mul, add_smul]; abel
    rw [this, norm_smul, Pi.norm_single, norm_one, Real.norm_of_nonneg (by positivity)]
    ring
  have h1 := key (y + e • Pi.single i 1)
  have h2 := key (y - e • Pi.single i 1)
  rw [secondDifference, abs_div, abs_of_pos (by positivity : 0 < 4 * e ^ 2),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : |topBid (y + e • Pi.single i 1 + e • Pi.single k 1) w -
      topBid (y + e • Pi.single i 1 - e • Pi.single k 1) w -
      topBid (y - e • Pi.single i 1 + e • Pi.single k 1) w +
      topBid (y - e • Pi.single i 1 - e • Pi.single k 1) w| ≤ 2 * e * V :=
    abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  nlinarith

/-- The [second difference of the highest bid is zero](goal) on an item whose [bid gap at `y`
exceeds `4 V e`](hyp:h), for [values in `[0, V]`](hyp:hw,hV). -/
theorem secondDifference_topBid_eq_zero (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, w i ≤ V) (y : ι → ℝ) {e : ℝ}
    (he : 0 ≤ e) (i k : ι) (h : 4 * V * e < bidGap y w) :
    secondDifference (topBid · w) y e i k = 0 := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hV0 : 0 ≤ V := (hw j).trans (hV j)
  have key : ∀ d : ι → ℝ, ‖d‖ ≤ 2 * e →
      topBid (y + d) w = topBid y w + ∑ j, topBidGrad y w j * d j := fun d hd => by
    have := bidRemainder_eq_zero (β := y) (d := d) hw hV (lt_of_le_of_lt (by nlinarith) h)
    rw [bidRemainder] at this
    linarith
  have hn : ∀ j : ι, ‖e • (Pi.single j 1 : ι → ℝ)‖ = e := fun j => by
    rw [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_of_nonneg he]
  have hi := hn i
  have hk := hn k
  have k1 := key (e • Pi.single i 1 + e • Pi.single k 1) ((norm_add_le _ _).trans (by linarith))
  have k2 := key (e • Pi.single i 1 - e • Pi.single k 1) ((norm_sub_le _ _).trans (by linarith))
  have k3 := key (-(e • Pi.single i 1) + e • Pi.single k 1)
    ((norm_add_le _ _).trans (by rw [norm_neg]; linarith))
  have k4 := key (-(e • Pi.single i 1) - e • Pi.single k 1)
    ((norm_sub_le _ _).trans (by rw [norm_neg]; linarith))
  rw [secondDifference, add_assoc y, k1, add_sub_assoc y, k2, sub_eq_add_neg y, add_assoc y, k3,
    add_sub_assoc y, k4]
  refine div_eq_zero_iff.mpr (.inl ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, mul_add, mul_sub, mul_neg, sum_add_distrib,
    sum_sub_distrib, sum_neg_distrib]
  ring

end Item

variable [DecidableEq ι] [MeasurableSpace Θ] {μ : Measure Θ} {v : ι → Θ → ℝ} {V : ℝ}
  {b : ι → ℝ}

theorem measurable_secondDifference_topBid (hv : IsBoundedValuation v V) (y : ι → ℝ) (e : ℝ)
    (i k : ι) : Measurable fun ξ => secondDifference (topBid · (v · ξ)) y e i k :=
  (((measurable_topBid hv _).sub (measurable_topBid hv _)).sub (measurable_topBid hv _)).add
    (measurable_topBid hv _) |>.div_const _

/-- [The second difference of the mean highest bid is the mean of the second
differences](goal). -/
theorem secondDifference_meanTopBid [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (y : ι → ℝ)
    (e : ℝ) (i k : ι) : secondDifference (meanTopBid μ v) y e i k =
      ∫ ξ, secondDifference (topBid · (v · ξ)) y e i k ∂μ := by
  have h := integrable_topBid (μ := μ) hv
  simp only [secondDifference, meanTopBid]
  set y1 := y + e • Pi.single i (1 : ℝ) + e • Pi.single k 1
  set y2 := y + e • Pi.single i (1 : ℝ) - e • Pi.single k 1
  set y3 := y - e • Pi.single i (1 : ℝ) + e • Pi.single k 1
  set y4 := y - e • Pi.single i (1 : ℝ) - e • Pi.single k 1
  have k1 := integral_add (((h y1).sub (h y2)).sub (h y3)) (h y4)
  have k2 := integral_sub ((h y1).sub (h y2)) (h y3)
  have k3 := integral_sub (h y1) (h y2)
  simp only [Pi.sub_apply] at k1 k2
  rw [integral_div, k1, k2, k3]

/-- [The logarithmic term does not affect the error](goal) of a second difference. -/
theorem secondDifference_dualObjective_sub {Θ' : Type*} [MeasurableSpace Θ'] {μ' : Measure Θ'}
    {v' : ι → Θ' → ℝ} (y : ι → ℝ) (e : ℝ) (i k : ι) :
    secondDifference (dualObjective μ' v' b) y e i k -
        secondDifference (dualObjective μ v b) y e i k =
      secondDifference (meanTopBid μ' v') y e i k -
        secondDifference (meanTopBid μ v) y e i k := by
  simp only [secondDifference, dualObjective]
  ring

/-- The [second moment of the second difference of the highest bid is at most `V / (2 e)` times the
absolute value of its mean](goal), for [values in `[0, V]`](hyp:hv) and [`e > 0`](hyp:he). -/
theorem integral_secondDifference_sq_le [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (y : ι → ℝ) {e : ℝ} (he : 0 < e) (i k : ι) :
    ∫ ξ, secondDifference (topBid · (v · ξ)) y e i k ^ 2 ∂μ ≤
      V / (2 * e) * |secondDifference (meanTopBid μ v) y e i k| := by
  set D := fun ξ => secondDifference (topBid · (v · ξ)) y e i k with hD
  have hb : ∀ ξ, |D ξ| ≤ V / (2 * e) := fun ξ =>
    abs_secondDifference_topBid_le (fun i => hv.nonneg i ξ) (fun i => hv.le i ξ) y he i k
  have hm := measurable_secondDifference_topBid hv y e i k
  have hi : Integrable D μ :=
    Integrable.of_bound hm.aestronglyMeasurable (V / (2 * e)) (ae_of_all _ hb)
  have habs : |∫ ξ, D ξ ∂μ| = ∫ ξ, |D ξ| ∂μ := by
    rcases eq_or_ne i k with rfl | hik
    · have h0 : ∀ ξ, 0 ≤ D ξ := fun ξ => secondDifference_topBid_self_nonneg y e i
      rw [abs_of_nonneg (integral_nonneg h0)]
      exact integral_congr_ae (ae_of_all _ fun ξ => (abs_of_nonneg (h0 ξ)).symm)
    · have h0 : ∀ ξ, D ξ ≤ 0 := fun ξ =>
        secondDifference_topBid_nonpos (fun i => hv.nonneg i ξ) y he.le hik
      rw [abs_of_nonpos (integral_nonpos h0), ← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun ξ => (abs_of_nonpos (h0 ξ)).symm)
  rw [secondDifference_meanTopBid hv, habs, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ξ => sq_nonneg _) (hi.abs.const_mul _)
    (ae_of_all _ fun ξ => ?_)
  change D ξ ^ 2 ≤ V / (2 * e) * |D ξ|
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hb ξ) (abs_nonneg _)

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- **The variance of a numerical Hessian.** Draw [`t ≥ 1` items independently from the
supply](hyp:h), with [values in `[0, V]`](hyp:hv). For [every step `e > 0`](hyp:he), every `y`, and
all buyers `i` and `k`, [the second difference at `y` of the sampled dual objective differs from
that of the population dual objective by a square-integrable error with mean square at most
`V |Δ| / (2 t e)`](goal), where `Δ` is the second difference of the mean highest bid. No smoothness
is assumed. If the mean highest bid is twice continuously differentiable, `Δ` converges to its
second derivative as `e → 0`, so the bound is of order `1 / (t e)`. -/
theorem IsIIDSample.integral_secondDifference_sub_sq_le {t : ℕ} [NeZero t] {θ : Fin t → Ω → Θ}
    (h : IsIIDSample P μ θ) (hv : IsBoundedValuation v V) (y : ι → ℝ) {e : ℝ} (he : 0 < e)
    (i k : ι) :
    Integrable (fun ω => (secondDifference (dualObjective (sampleSupply t)
        (sampleValue v (θ · ω)) b) y e i k - secondDifference (dualObjective μ v b) y e i k) ^ 2)
      P ∧
    ∫ ω, (secondDifference (dualObjective (sampleSupply t) (sampleValue v (θ · ω)) b) y e i k -
        secondDifference (dualObjective μ v b) y e i k) ^ 2 ∂P ≤
      V * |secondDifference (meanTopBid μ v) y e i k| / (2 * e * t) := by
  have := h.isProbabilityMeasure'
  have hm := measurable_secondDifference_topBid hv y e i k
  have hL : MemLp (fun ξ => secondDifference (topBid · (v · ξ)) y e i k) 2 μ :=
    MemLp.of_bound hm.aestronglyMeasurable (V / (2 * e)) (ae_of_all _ fun ξ =>
      abs_secondDifference_topBid_le (fun i => hv.nonneg i ξ) (fun i => hv.le i ξ) y he i k)
  have e1 : ∀ ω, secondDifference (dualObjective (sampleSupply t) (sampleValue v (θ · ω)) b) y e i k
      - secondDifference (dualObjective μ v b) y e i k =
        (t : ℝ)⁻¹ * ∑ τ, secondDifference (topBid · (v · (θ τ ω))) y e i k -
          ∫ ξ, secondDifference (topBid · (v · ξ)) y e i k ∂μ := fun ω => by
    rw [secondDifference_dualObjective_sub, secondDifference_meanTopBid hv,
      secondDifference_meanTopBid (hv.sample (θ · ω)), integral_sampleSupply]
    rfl
  simp only [e1]
  obtain ⟨h1, h2⟩ := h.integral_average_sub_sq_le hL
  refine ⟨h1, h2.trans ?_⟩
  have h3 := integral_secondDifference_sq_le (μ := μ) hv y he i k
  have ht : (0 : ℝ) < t := Nat.cast_pos.mpr (NeZero.pos t)
  rw [div_le_div_iff₀ ht (by positivity)]
  have h4 : V / (2 * e) * |secondDifference (meanTopBid μ v) y e i k| * (2 * e * t) =
      V * |secondDifference (meanTopBid μ v) y e i k| * t := by
    field_simp
  rw [← h4]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- **Bias and variance of a sample average.** For [`t ≥ 1` independent draws](hyp:h) and [a
square-integrable `g`](hyp:hg), [the mean squared error of the average of `g` as an estimate of `c`
is `Var g / t + (E g - c)²`](goal). -/
theorem IsIIDSample.integral_average_sub_const_sq {t : ℕ} [NeZero t] {θ : Fin t → Ω → Θ}
    (h : IsIIDSample P μ θ) {g : Θ → ℝ} (hg : MemLp g 2 μ) (c : ℝ) :
    ∫ ω, ((t : ℝ)⁻¹ * ∑ τ, g (θ τ ω) - c) ^ 2 ∂P = Var[g; μ] / t + (∫ ξ, g ξ ∂μ - c) ^ 2 := by
  have := h.isProbabilityMeasure
  have ht : (0 : ℝ) < t := Nat.cast_pos.mpr (NeZero.pos t)
  have hgm : ∀ τ, AEStronglyMeasurable g (P.map (θ τ)) := fun τ => by
    rw [h.law τ]; exact hg.aestronglyMeasurable
  have hm : ∀ τ, MemLp (fun ω => g (θ τ ω)) 2 P := fun τ => by
    have : MemLp g 2 (P.map (θ τ)) := by rwa [h.law τ]
    exact this.comp_of_map (h.measurable τ).aemeasurable
  have hi : ∀ τ, ∫ ω, g (θ τ ω) ∂P = ∫ x, g x ∂μ := fun τ => by
    rw [← integral_map (h.measurable τ).aemeasurable (hgm τ), h.law τ]
  have hvar : ∀ τ, Var[fun ω => g (θ τ ω); P] = Var[g; μ] := fun τ => by
    have e1 : AEMeasurable g (P.map (θ τ)) := (hgm τ).aemeasurable
    have := variance_map e1 (h.measurable τ).aemeasurable
    rw [h.law τ] at this
    exact this.symm
  have hind : Set.Pairwise (univ : Finset (Fin t))
      fun σ τ => IndepFun (fun ω => g (θ σ ω)) (fun ω => g (θ τ ω)) P := fun σ _ τ _ hst =>
    (h.indep.comp₀ (fun _ => g) (fun τ => (h.measurable τ).aemeasurable)
      fun τ => (hgm τ).aemeasurable).indepFun hst
  set A : Ω → ℝ := fun ω => (t : ℝ)⁻¹ * ∑ τ, g (θ τ ω) with hA
  have hAm : MemLp A 2 P := (memLp_finsetSum _ fun τ _ => hm τ).const_mul _
  have hAi : ∫ ω, A ω ∂P = ∫ x, g x ∂μ := by
    simp only [hA]
    rw [integral_const_mul, integral_finsetSum _ fun τ _ => (hm τ).integrable one_le_two]
    simp only [hi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hsum : Var[fun ω => ∑ τ, g (θ τ ω); P] = ∑ τ, Var[fun ω => g (θ τ ω); P] := by
    have := IndepFun.variance_sum (fun τ _ => hm τ) hind
    rw [← this]
    congr 1
    funext ω
    simp
  have hvA : Var[A; P] = Var[g; μ] / t := by
    rw [hA, variance_const_mul, hsum]
    simp only [hvar, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hB : MemLp (fun ω => A ω - c) 2 P := hAm.sub (memLp_const c)
  have h1 := variance_eq_sub hB
  have h2 : Var[fun ω => A ω - c; P] = Var[A; P] := variance_sub_const hAm.aestronglyMeasurable c
  have h3 : ∫ ω, (A ω - c) ∂P = ∫ x, g x ∂μ - c := by
    rw [integral_sub (hAm.integrable one_le_two) (integrable_const c), hAi]; simp
  rw [h2, hvA, h3] at h1
  simp only [Pi.pow_apply] at h1
  linarith

/-- [The mean squared error of the second difference of the sampled dual objective](goal), as an
estimate of any `c`: the variance over one item divided by `t`, plus the squared bias. -/
theorem IsIIDSample.integral_secondDifference_sub_const_sq {t : ℕ} [NeZero t] {θ : Fin t → Ω → Θ}
    (h : IsIIDSample P μ θ) (hv : IsBoundedValuation v V) (y : ι → ℝ) {e : ℝ} (he : 0 < e)
    (i k : ι) (c : ℝ) :
    ∫ ω, (secondDifference (dualObjective (sampleSupply t) (sampleValue v (θ · ω)) b) y e i k -
        c) ^ 2 ∂P =
      Var[fun ξ => secondDifference (topBid · (v · ξ)) y e i k; μ] / t +
        (secondDifference (dualObjective μ v b) y e i k - c) ^ 2 := by
  have := h.isProbabilityMeasure'
  have hm := measurable_secondDifference_topBid hv y e i k
  have hL : MemLp (fun ξ => secondDifference (topBid · (v · ξ)) y e i k) 2 μ :=
    MemLp.of_bound hm.aestronglyMeasurable (V / (2 * e)) (ae_of_all _ fun ξ =>
      abs_secondDifference_topBid_le (fun i => hv.nonneg i ξ) (fun i => hv.le i ξ) y he i k)
  set s := secondDifference (dualObjective μ v b) y e i k with hs
  set m := ∫ ξ, secondDifference (topBid · (v · ξ)) y e i k ∂μ with hmdef
  have e1 : ∀ ω, secondDifference (dualObjective (sampleSupply t) (sampleValue v (θ · ω)) b) y e i k
      - c = (t : ℝ)⁻¹ * ∑ τ, secondDifference (topBid · (v · (θ τ ω))) y e i k -
          (c - s + m) := fun ω => by
    have h1 := secondDifference_dualObjective_sub (b := b) (μ := μ) (v := v) (μ' := sampleSupply t)
      (v' := sampleValue v (θ · ω)) y e i k
    rw [secondDifference_meanTopBid hv, secondDifference_meanTopBid (hv.sample (θ · ω)),
      integral_sampleSupply] at h1
    change _ - s = (t : ℝ)⁻¹ * ∑ τ, secondDifference (topBid · (v · (θ τ ω))) y e i k - m at h1
    linarith
  simp only [e1]
  rw [h.integral_average_sub_const_sq hL]
  ring

/-- **A lower bound for the second moment.** [The squared mean of the second difference of the
highest bid is at most its second moment times the share of items whose bid gap is at most
`4 V e`](goal), for [bounded values](hyp:hv) and [`e > 0`](hyp:he). -/
theorem sq_secondDifference_meanTopBid_le [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (y : ι → ℝ) {e : ℝ} (he : 0 < e) (i k : ι) :
    secondDifference (meanTopBid μ v) y e i k ^ 2 ≤
      (∫ ξ, secondDifference (topBid · (v · ξ)) y e i k ^ 2 ∂μ) *
        μ.real {ξ | bidGap y (v · ξ) ≤ 4 * V * e} := by
  set D := fun ξ => secondDifference (topBid · (v · ξ)) y e i k with hD
  set S := {ξ | bidGap y (v · ξ) ≤ 4 * V * e} with hS
  have hSm : MeasurableSet S := measurableSet_le (measurable_bidGap hv y) measurable_const
  have hb : ∀ ξ, |D ξ| ≤ V / (2 * e) := fun ξ =>
    abs_secondDifference_topBid_le (fun i => hv.nonneg i ξ) (fun i => hv.le i ξ) y he i k
  have hm := measurable_secondDifference_topBid hv y e i k
  have hi : Integrable D μ :=
    Integrable.of_bound hm.aestronglyMeasurable (V / (2 * e)) (ae_of_all _ hb)
  have hi2 : Integrable (fun ξ => D ξ ^ 2) μ :=
    (MemLp.of_bound hm.aestronglyMeasurable (V / (2 * e)) (ae_of_all _ hb)).integrable_sq
  have h0 : ∀ ξ, D ξ = D ξ * S.indicator 1 ξ := fun ξ => by
    by_cases hξ : ξ ∈ S
    · rw [Set.indicator_of_mem hξ, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hξ, mul_zero]
      exact secondDifference_topBid_eq_zero (fun i => hv.nonneg i ξ) (fun i => hv.le i ξ) y he.le
        i k (not_le.mp hξ)
  have hS1 : Integrable (S.indicator (1 : Θ → ℝ)) μ := (integrable_const 1).indicator hSm
  set A := ∫ ξ, D ξ ^ 2 ∂μ
  set q := μ.real S
  set m := ∫ ξ, D ξ ∂μ with hmdef
  have hq : ∫ ξ, S.indicator (1 : Θ → ℝ) ξ ∂μ = q := integral_indicator_one hSm
  have key : ∀ r : ℝ, 0 ≤ A - 2 * r * m + r ^ 2 * q := fun r => by
    have h1 : 0 ≤ ∫ ξ, (D ξ - r * S.indicator 1 ξ) ^ 2 ∂μ := integral_nonneg fun ξ => sq_nonneg _
    have h2 : ∀ ξ, (D ξ - r * S.indicator 1 ξ) ^ 2 =
        D ξ ^ 2 - 2 * r * D ξ + r ^ 2 * S.indicator 1 ξ := fun ξ => by
      by_cases hξ : ξ ∈ S
      · rw [Set.indicator_of_mem hξ, Pi.one_apply]; ring
      · have := h0 ξ
        rw [Set.indicator_of_notMem hξ, mul_zero] at this ⊢
        rw [this]; ring
    simp only [h2] at h1
    have k1 := integral_add (hi2.sub (hi.const_mul (2 * r))) (hS1.const_mul (r ^ 2))
    have k2 := integral_sub hi2 (hi.const_mul (2 * r))
    simp only [Pi.sub_apply] at k1
    rwa [k1, k2, integral_const_mul, integral_const_mul, hq] at h1
  rw [secondDifference_meanTopBid hv]
  change m ^ 2 ≤ A * q
  have hq0 : 0 ≤ q := measureReal_nonneg
  rcases hq0.eq_or_lt with hq0 | hq0
  · rw [← hq0] at key ⊢
    have h1 := key ((A + 1) / (2 * m))
    by_cases hm0 : m = 0
    · simp [hm0]
    · have h2 : A - 2 * ((A + 1) / (2 * m)) * m + ((A + 1) / (2 * m)) ^ 2 * 0 = -1 := by
        field_simp; ring
      linarith
  · have h1 := key (m / q)
    have h2 : A - 2 * (m / q) * m + (m / q) ^ 2 * q = A - m ^ 2 / q := by field_simp; ring
    rw [h2, sub_nonneg, div_le_iff₀ hq0] at h1
    exact h1

end ExperimentLib.Economics
