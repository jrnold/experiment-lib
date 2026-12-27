module

public import ExperimentLib.Economics.Market.LimitMarket
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Curvature and Lipschitz constants of the dual objective

On a box `∏ [b i / 2, 2]` the dual objective `H(β) = ∫ max_i β i v i dμ - ∑ i, b i log β i` is
Lipschitz and strongly convex in the supremum norm. The curvature comes from the logarithm alone:
`-log` is strongly convex with constant `1 / M²` on `(0, M]`.

## Main results

* `sq_div_le_excess`: `(y - x)² / (2 M²) ≤ y/x - 1 - log (y/x)` for `x, y ∈ (0, M]`.
* `norm_sub_sq_le_dualObjective_sub`: on `(0, M]ⁿ` the dual objective exceeds its minimum by at
  least `min b / (2 M²)` times the squared distance.
* `strongConvexOn_dualObjective`: strong convexity on the box, with constant `min b / 4`.
* `abs_dualObjective_sub_le`, `abs_dualObjective_sub_le_sqrt`: Lipschitz bounds on the box, in the
  supremum and Euclidean norms.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Lemma EC.5.
-/

open Finset MeasureTheory

@[expose] public section

namespace ExperimentLib.Economics

/-- **Curvature of the logarithm.** For [`x, y ∈ (0, M]`](hyp:hx,hxM,hy,hyM),
[`(y - x)² / (2 M²) ≤ y / x - 1 - log (y / x)`](goal). -/
theorem sq_div_le_excess {x y M : ℝ} (hx : 0 < x) (hxM : x ≤ M) (hy : 0 < y) (hyM : y ≤ M) :
    (y - x) ^ 2 / (2 * M ^ 2) ≤ y / x - 1 - Real.log (y / x) := by
  have hM : 0 < M := hx.trans_le hxM
  set g : ℝ → ℝ := fun z => z / x - 1 - (Real.log z - Real.log x) - (z - x) ^ 2 / (2 * M ^ 2)
  have hg : ∀ z, 0 < z → HasDerivAt g ((z - x) * (1 / (z * x) - 1 / M ^ 2)) z := by
    intro z hz
    have h1 : HasDerivAt g (1 / x - z⁻¹ - (2 * (z - x)) / (2 * M ^ 2)) z := by
      have := ((((hasDerivAt_id z).div_const x).sub_const 1).sub
        ((Real.hasDerivAt_log hz.ne').sub_const (Real.log x))).sub
        ((((hasDerivAt_id z).sub_const x).pow 2).div_const (2 * M ^ 2))
      exact this.congr_deriv (by simp)
    refine h1.congr_deriv ?_
    field_simp
  have hs : ∀ z, 0 < z → z ≤ M → 0 ≤ 1 / (z * x) - 1 / M ^ 2 := by
    intro z hz hzM
    rw [sub_nonneg]
    refine one_div_le_one_div_of_le (mul_pos hz hx) ?_
    rw [sq]
    exact mul_le_mul hzM hxM hx.le hM.le
  have h0 : g x = 0 := by simp [g, hx.ne']
  have key : 0 ≤ g y := by
    rw [← h0]
    rcases le_total x y with h | h
    · refine monotoneOn_of_deriv_nonneg (convex_Icc x y) (fun z hz =>
        (hg z (hx.trans_le hz.1)).continuousAt.continuousWithinAt) (fun z hz => ?_) (fun z hz => ?_)
        (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
      · rw [interior_Icc] at hz
        exact (hg z (hx.trans hz.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hz
        rw [(hg z (hx.trans hz.1)).deriv]
        exact mul_nonneg (by linarith [hz.1]) (hs z (hx.trans hz.1) (hz.2.le.trans hyM))
    · refine antitoneOn_of_deriv_nonpos (convex_Icc y x) (fun z hz =>
        (hg z (hy.trans_le hz.1)).continuousAt.continuousWithinAt) (fun z hz => ?_) (fun z hz => ?_)
        (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
      · rw [interior_Icc] at hz
        exact (hg z (hy.trans hz.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hz
        rw [(hg z (hy.trans hz.1)).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hz.2])
          (hs z (hy.trans hz.1) (hz.2.le.trans hxM))
  rw [Real.log_div hy.ne' hx.ne']
  simp only [g] at key
  linarith

variable {ι Θ : Type*} [Fintype ι] {b β β' : ι → ℝ} {c M : ℝ}

/-- For [budgets at least `c ≥ 0`](hyp:hb,hc) and [multipliers in `(0, M]`](hyp:hβ,hβM,hβ',hβM'),
[`c / (2 M²) ∑ i, (β' i - β i)² ≤ ∑ i, b i (r i - 1 - log (r i))` with `r i = β' i / β i`](goal). -/
theorem sum_sq_le_sum_excess (hc : 0 ≤ c) (hb : ∀ i, c ≤ b i) (hβ : ∀ i, 0 < β i)
    (hβM : ∀ i, β i ≤ M) (hβ' : ∀ i, 0 < β' i) (hβM' : ∀ i, β' i ≤ M) :
    c / (2 * M ^ 2) * ∑ i, (β' i - β i) ^ 2 ≤
      ∑ i, b i * (β' i / β i - 1 - Real.log (β' i / β i)) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := sq_div_le_excess (hβ i) (hβM i) (hβ' i) (hβM' i)
  calc c / (2 * M ^ 2) * (β' i - β i) ^ 2 = c * ((β' i - β i) ^ 2 / (2 * M ^ 2)) := by ring
    _ ≤ c * (β' i / β i - 1 - Real.log (β' i / β i)) := mul_le_mul_of_nonneg_left h hc
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb i)
      (sub_one_sub_log_nonneg (div_pos (hβ' i) (hβ i)))

theorem norm_sq_le_sum_sq (d : ι → ℝ) : ‖d‖ ^ 2 ≤ ∑ i, d i ^ 2 := by
  have : ‖d‖ ≤ √(∑ i, d i ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => d i ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ i))
  calc ‖d‖ ^ 2 ≤ √(∑ i, d i ^ 2) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)

/-- The box `∏ i, [b i / 2, 2]` that holds the Fisher market multipliers when `∑ i, b i = 1` and
every buyer has mean value one. -/
def lfmBox (b : ι → ℝ) : Set (ι → ℝ) := {β | ∀ i, b i / 2 ≤ β i ∧ β i ≤ 2}

omit [Fintype ι] in
theorem convex_lfmBox (b : ι → ℝ) : Convex ℝ (lfmBox b) := by
  intro x hx y hy s t hs ht hst i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e : t = 1 - s := by linarith
  subst e
  constructor <;> nlinarith [hx i, hy i, (hx i).1, (hx i).2, (hy i).1, (hy i).2]

omit [Fintype ι] in
theorem pos_of_mem_lfmBox (hb : ∀ i, 0 < b i) (h : β ∈ lfmBox b) (i : ι) : 0 < β i :=
  (half_pos (hb i)).trans_le (h i).1

omit [Fintype ι] in
theorem isCompact_lfmBox (b : ι → ℝ) : IsCompact (lfmBox b) := by
  have : lfmBox b = Set.univ.pi fun i => Set.Icc (b i / 2) 2 := by
    ext β; simp [lfmBox, Pi.le_def, forall_and]
  rw [this]
  exact isCompact_univ_pi fun i => isCompact_Icc

theorem abs_log_sub_le {x y a : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |Real.log y - Real.log x| ≤ |y - x| / a := by
  have key : ∀ x y : ℝ, a ≤ x → a ≤ y → Real.log y - Real.log x ≤ |y - x| / a := by
    intro x y hx hy
    have hx0 := ha.trans_le hx
    rw [← Real.log_div (ha.trans_le hy).ne' hx0.ne']
    calc Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hy) hx0)
      _ = (y - x) / x := by field_simp
      _ ≤ |y - x| / x := by gcongr; exact le_abs_self _
      _ ≤ |y - x| / a := by gcongr
  rw [abs_le]
  have h1 := key x y hx hy
  have h2 := key y x hy hx
  rw [abs_sub_comm] at h2
  constructor <;> linarith

theorem abs_sum_mul_log_sub_le (hb : ∀ i, 0 < b i) (hβ : β ∈ lfmBox b) (hβ' : β' ∈ lfmBox b) :
    |∑ i, b i * Real.log (β' i) - ∑ i, b i * Real.log (β i)| ≤ 2 * ∑ i, |β' i - β i| := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_pos (hb i)]
  have h := abs_log_sub_le (half_pos (hb i)) (hβ i).1 (hβ' i).1
  calc b i * |Real.log (β' i) - Real.log (β i)| ≤ b i * (|β' i - β i| / (b i / 2)) :=
        mul_le_mul_of_nonneg_left h (hb i).le
    _ = 2 * |β' i - β i| := by have := (hb i).ne'; field_simp

variable [Nonempty ι] [MeasurableSpace Θ] {μ : Measure Θ} {v : ι → Θ → ℝ} {V : ℝ}

/-- [The mean highest bid is `V`-Lipschitz in the supremum norm](goal), for a probability measure
and [values in `[0, V]`](hyp:hv). -/
theorem abs_meanTopBid_sub_le [IsProbabilityMeasure μ] (hv : IsBoundedValuation v V)
    (β β' : ι → ℝ) : |meanTopBid μ v β' - meanTopBid μ v β| ≤ V * ‖β' - β‖ := by
  rw [meanTopBid, meanTopBid, ← integral_sub (integrable_topBid hv _) (integrable_topBid hv _)]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun θ =>
    topBid β' (v · θ) - topBid β (v · θ)) (C := V * ‖β' - β‖) (ae_of_all _ fun θ =>
      abs_topBid_sub_le (fun i => hv.nonneg i θ) (fun i => hv.le i θ) β β')
  simpa using h

/-- **Lemma EC.5, Lipschitz in the supremum norm.** On [the box](hyp:hβ,hβ') with [positive
budgets](hyp:hb), [the dual objective is `(2 n + V)`-Lipschitz](goal), where `n` is the number of
buyers. -/
theorem abs_dualObjective_sub_le [IsProbabilityMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (hβ : β ∈ lfmBox b) (hβ' : β' ∈ lfmBox b) :
    |dualObjective μ v b β' - dualObjective μ v b β| ≤
      (2 * Fintype.card ι + V) * ‖β' - β‖ := by
  have h1 := abs_meanTopBid_sub_le (μ := μ) hv β β'
  have h2 := abs_sum_mul_log_sub_le hb hβ hβ'
  have h3 : ∑ i, |β' i - β i| ≤ Fintype.card ι * ‖β' - β‖ := by
    calc ∑ i, |β' i - β i| ≤ ∑ _i : ι, ‖β' - β‖ :=
          sum_le_sum fun i _ => norm_le_pi_norm (β' - β) i
      _ = _ := by simp
  simp only [dualObjective]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- [The dual objective is continuous on the box](goal). -/
theorem continuousOn_dualObjective [IsProbabilityMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) : ContinuousOn (dualObjective μ v b) (lfmBox b) :=
  (LipschitzOnWith.of_dist_le' (K := 2 * Fintype.card ι + V) fun y hy z hz => by
    rw [Real.dist_eq, dist_eq_norm]; exact abs_dualObjective_sub_le hv hb hz hy).continuousOn

/-- **Lemma EC.5, Lipschitz in the Euclidean norm.** On [the box](hyp:hβ,hβ') with [positive
budgets](hyp:hb), [the dual objective is `(V + 2 √n)`-Lipschitz for the Euclidean norm](goal). -/
theorem abs_dualObjective_sub_le_sqrt [IsProbabilityMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (hβ : β ∈ lfmBox b) (hβ' : β' ∈ lfmBox b) :
    |dualObjective μ v b β' - dualObjective μ v b β| ≤
      (V + 2 * √(Fintype.card ι)) * √(∑ i, (β' i - β i) ^ 2) := by
  have h1 := abs_meanTopBid_sub_le (μ := μ) hv β β'
  have h2 := abs_sum_mul_log_sub_le hb hβ hβ'
  have hV : 0 ≤ V := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨θ⟩ := μ.nonempty_of_neZero
    exact (hv.nonneg i θ).trans (hv.le i θ)
  have h3 : ∑ i, |β' i - β i| ≤ √(Fintype.card ι) * √(∑ i, (β' i - β i) ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |β' i - β i|)
    simpa only [sq_abs, card_univ] using this
  have h4 : ‖β' - β‖ ≤ √(∑ i, (β' i - β i) ^ 2) :=
    Real.le_sqrt_of_sq_le (norm_sq_le_sum_sq (β' - β))
  have h5 := mul_le_mul_of_nonneg_left h4 hV
  simp only [dualObjective]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

omit [MeasurableSpace Θ] in
theorem topBid_convexComb_le {w : ι → ℝ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (β β' : ι → ℝ) :
    topBid (s • β + t • β') w ≤ s * topBid β w + t * topBid β' w := topBid_le fun i => by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (le_topBid β w i) hs
  have h2 := mul_le_mul_of_nonneg_left (le_topBid β' w i) ht
  linarith

/-- **Lemma EC.5, strong convexity.** For [bounded valuations](hyp:hv) and [budgets at least
`c > 0`](hyp:hc,hb), [the dual objective is strongly convex on the box with constant `c / 4` for the
supremum norm](goal). -/
theorem strongConvexOn_dualObjective [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hc : 0 < c) (hb : ∀ i, c ≤ b i) :
    StrongConvexOn (lfmBox b) (c / 4) (dualObjective μ v b) := by
  have hb0 : ∀ i, 0 < b i := fun i => hc.trans_le (hb i)
  refine ⟨convex_lfmBox b, fun x hx y hy s t hs ht hst => ?_⟩
  set z := s • x + t • y with hz
  have hzb : z ∈ lfmBox b := convex_lfmBox b hx hy hs ht hst
  have h1 : meanTopBid μ v z ≤ s * meanTopBid μ v x + t * meanTopBid μ v y := by
    simp only [meanTopBid]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrable_topBid hv _).const_mul _) ((integrable_topBid hv _).const_mul _)]
    exact integral_mono (integrable_topBid hv _) (((integrable_topBid hv _).const_mul _).add
      ((integrable_topBid hv _).const_mul _)) fun θ => topBid_convexComb_le hs ht x y
  have h2 : ∀ u, u ∈ lfmBox b → c / 8 * ∑ i, (u i - z i) ^ 2 ≤
      ∑ i, b i * (u i / z i - 1 - Real.log (u i / z i)) := fun u hu => by
    have := sum_sq_le_sum_excess (M := 2) hc.le hb (pos_of_mem_lfmBox hb0 hzb)
      (fun i => (hzb i).2) (pos_of_mem_lfmBox hb0 hu) fun i => (hu i).2
    convert this using 2
    norm_num
  have e1 : ∑ i, (x i - z i) ^ 2 = t ^ 2 * ∑ i, (x i - y i) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : s = 1 - t := by linarith
    subst this; ring
  have e2 : ∑ i, (y i - z i) ^ 2 = s ^ 2 * ∑ i, (x i - y i) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : t = 1 - s := by linarith
    subst this; ring
  have h3 := mul_le_mul_of_nonneg_left (h2 x hx) hs
  have h4 := mul_le_mul_of_nonneg_left (h2 y hy) ht
  have h5 := norm_sq_le_sum_sq (x - y)
  simp only [Pi.sub_apply] at h5
  have h6 : s * ∑ i, b i * (x i / z i - 1 - Real.log (x i / z i)) +
      t * ∑ i, b i * (y i / z i - 1 - Real.log (y i / z i)) =
      ∑ i, b i * Real.log (z i) - s * ∑ i, b i * Real.log (x i) -
        t * ∑ i, b i * Real.log (y i) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hzi := pos_of_mem_lfmBox hb0 hzb i
    rw [Real.log_div (pos_of_mem_lfmBox hb0 hx i).ne' hzi.ne',
      Real.log_div (pos_of_mem_lfmBox hb0 hy i).ne' hzi.ne']
    have e3 : s * (x i / z i) + t * (y i / z i) = 1 := by
      rw [mul_div_assoc', mul_div_assoc', ← add_div]
      refine (div_eq_one_iff_eq hzi.ne').mpr ?_
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination b i * e3 + (b i * Real.log (z i) - b i) * hst
  have h7 : s * t * (c / 8 * ‖x - y‖ ^ 2) ≤ s * t * (c / 8 * ∑ i, (x i - y i) ^ 2) := by gcongr
  have h8 : s * (c / 8 * ∑ i, (x i - z i) ^ 2) + t * (c / 8 * ∑ i, (y i - z i) ^ 2) =
      s * t * (c / 8 * ∑ i, (x i - y i) ^ 2) := by
    rw [e1, e2]
    linear_combination s * t * (c / 8 * ∑ i, (x i - y i) ^ 2) * hst
  simp only [dualObjective, smul_eq_mul]
  linarith

/-- **Quadratic growth around the minimizer.** For [bounded valuations](hyp:hv), [budgets at least
`c > 0`](hyp:hc,hb), [a Fisher market equilibrium `β`](hyp:h), and [both multipliers at most
`M`](hyp:hM,hM'), [`c / (2 M²) ∑ i, (β' i - β i)² ≤ H(β') - H(β)`](goal). -/
theorem IsLimitLFM.sum_sq_le_dualObjective_sub [IsFiniteMeasure μ] {x : ι → Θ → ℝ}
    (hv : IsBoundedValuation v V) (hc : 0 < c) (hb : ∀ i, c ≤ b i) (h : IsLimitLFM μ v b β x)
    (hM : ∀ i, β i ≤ M) (h0 : ∀ i, 0 < β' i) (hM' : ∀ i, β' i ≤ M) :
    c / (2 * M ^ 2) * ∑ i, (β' i - β i) ^ 2 ≤
      dualObjective μ v b β' - dualObjective μ v b β :=
  (sum_sq_le_sum_excess hc.le hb h.beta_pos hM h0 hM').trans (h.dualObjective_sub_ge hv h0)

/-- **Quadratic growth around the pacing multipliers**, on `(0, 1]ⁿ`. -/
theorem IsLimitFPPE.sum_sq_le_dualObjective_sub [IsFiniteMeasure μ] {x : ι → Θ → ℝ}
    (hv : IsBoundedValuation v V) (hc : 0 < c) (hb : ∀ i, c ≤ b i) (h : IsLimitFPPE μ v b β x)
    (h0 : ∀ i, 0 < β' i) (h1 : ∀ i, β' i ≤ 1) :
    c / 2 * ∑ i, (β' i - β i) ^ 2 ≤ dualObjective μ v b β' - dualObjective μ v b β := by
  have hb0 : ∀ i, 0 < b i := fun i => hc.trans_le (hb i)
  have := (sum_sq_le_sum_excess (M := 1) hc.le hb (h.beta_pos hb0) h.beta_le_one h0 h1).trans
    (h.dualObjective_sub_ge hv hb0 h0 h1)
  simpa using this

end ExperimentLib.Economics
