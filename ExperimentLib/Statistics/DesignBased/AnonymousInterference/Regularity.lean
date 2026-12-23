module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The regularity class `ℱ` of outcome functions

Park and Wager's class `ℱ` ([parkwager2026], eq. (`tech_potential`)): outcome functions
`f : {0, 1} × [0, 1] → ℝ` whose derivatives in the exposure `x` are bounded by `C`. Only the orders
`0, 1, 2` are used (`ClassF`); the paper's third-derivative bound is not needed here.

## Main definitions

* `ClassF`: on `[0, 1]`, `h` has derivative `h'`, `h'` has derivative `h''`, and all three are
  bounded by `C`.

## Main results

* `ClassF.lipschitz`, `ClassF.lipschitz_deriv`: `h` and `h'` are `C`-Lipschitz on `[0, 1]`.
* `ClassF.taylor_flip`: the second-order Taylor remainder at `p`,
  `g(x) = h(x) − h(p) − h'(p)(x − p)`, satisfies `|g(x) − g(y)| ≤ C (|x − p| + |y − p|) |x − y|`.
* `ClassF.taylor_sq`: in particular `|g(x)| ≤ C (x − p)²`.

## Implementation notes

Moved from `Papers/ParkWager/Regularity.lean` (JRN-755).

## References

* [parkwager2026]
-/

@[expose] public section

open Set

namespace ExperimentLib.Statistics.DesignBased.AnonymousInterference

/-- [The paper's class `ℱ` up to order two](goal): on `[0, 1]`, [`h`](hyp:h) has derivative
[`h'`](hyp:h'), `h'` has derivative [`h''`](hyp:h''), and all three are bounded by [`C`](hyp:C). -/
structure ClassF (C : ℝ) (h h' h'' : ℝ → ℝ) : Prop where
  hasDeriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt h (h' x) (Icc 0 1) x
  hasDeriv' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt h' (h'' x) (Icc 0 1) x
  bound0 : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ C
  bound1 : ∀ x ∈ Icc (0 : ℝ) 1, |h' x| ≤ C
  bound2 : ∀ x ∈ Icc (0 : ℝ) 1, |h'' x| ≤ C

namespace ClassF

variable {C : ℝ} {h h' h'' : ℝ → ℝ}

/-- `h` is `C`-Lipschitz on `[0, 1]`. -/
theorem lipschitz (hF : ClassF C h h' h'') {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : |h x - h y| ≤ C * |x - y| := by
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hF.hasDeriv
    (fun t ht => by rw [Real.norm_eq_abs]; exact hF.bound1 t ht) hy hx
  simpa [Real.norm_eq_abs] using this

/-- `h'` is `C`-Lipschitz on `[0, 1]`. -/
theorem lipschitz_deriv (hF : ClassF C h h' h'') {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : |h' x - h' y| ≤ C * |x - y| := by
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hF.hasDeriv'
    (fun t ht => by rw [Real.norm_eq_abs]; exact hF.bound2 t ht) hy hx
  simpa [Real.norm_eq_abs] using this

lemma abs_sub_le_of_mem_uIcc {x y t p : ℝ} (ht : t ∈ uIcc x y) :
    |t - p| ≤ |x - p| + |y - p| := by
  rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · rw [abs_le]
    constructor <;>
    linarith [le_abs_self (x - p), neg_abs_le (x - p), le_abs_self (y - p), neg_abs_le (y - p)]

/-- **The Taylor-remainder flip bound.** For [`h ∈ ℱ`](hyp:hF) and
[`p, x, y ∈ [0, 1]`](hyp:hp,hx,hy), the remainder `g(t) = h(t) − h(p) − h'(p)(t − p)` satisfies
[`|g(x) − g(y)| ≤ C (|x − p| + |y − p|) |x − y|`](goal). -/
theorem taylor_flip (hF : ClassF C h h' h'') {p x y : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |(h x - h p - h' p * (x - p)) - (h y - h p - h' p * (y - p))|
      ≤ C * (|x - p| + |y - p|) * |x - y| := by
  have hsub : uIcc y x ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hy hx
  have hderiv : ∀ t ∈ uIcc y x, HasDerivWithinAt (fun s => h s - h p - h' p * (s - p))
      (h' t - h' p) (uIcc y x) t := by
    intro t ht
    have h1 := (hF.hasDeriv t (hsub ht)).mono hsub
    have h2 : HasDerivWithinAt (fun s => h' p * (s - p)) (h' p * 1) (uIcc y x) t :=
      ((hasDerivWithinAt_id t _).sub_const p).const_mul (h' p)
    convert (h1.sub_const (h p)).sub h2 using 1
    simp
  have hbound : ∀ t ∈ uIcc y x, ‖h' t - h' p‖ ≤ C * (|x - p| + |y - p|) := by
    intro t ht
    rw [Real.norm_eq_abs]
    have hC : 0 ≤ C := (abs_nonneg _).trans (hF.bound0 0 ⟨le_rfl, zero_le_one⟩)
    calc |h' t - h' p| ≤ C * |t - p| := hF.lipschitz_deriv (hsub ht) hp
      _ ≤ C * (|x - p| + |y - p|) := by
          gcongr
          rw [add_comm]
          exact abs_sub_le_of_mem_uIcc ht
  have := (convex_uIcc y x).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using this

/-- `|h(x) − h(p) − h'(p)(x − p)| ≤ C (x − p)²` on `[0, 1]`. -/
theorem taylor_sq (hF : ClassF C h h' h'') {p x : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : |h x - h p - h' p * (x - p)| ≤ C * (x - p) ^ 2 := by
  have := hF.taylor_flip hp hx hp
  simp only [sub_self, mul_zero, sub_zero, abs_zero, add_zero] at this
  calc |h x - h p - h' p * (x - p)| ≤ C * |x - p| * |x - p| := this
    _ = C * (x - p) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

end ClassF

end ExperimentLib.Statistics.DesignBased.AnonymousInterference
