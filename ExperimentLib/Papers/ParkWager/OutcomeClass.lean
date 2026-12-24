/-
Park & Wager (arXiv:2603.25032v2), §2.1, eq. (`tech_potential`): the class `ℱ` of potential outcome
functions, with the paper's bound on the derivatives of orders 0 to 3 (`outcomeClass`).

The proofs in `Statistics/DesignBased/AnonymousInterference/` use only orders 0 to 2, through
`ClassF`; `classF_of_mem_outcomeClass` says that every member of `ℱ` satisfies `ClassF` with its own
derivatives.
-/
module

public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.Regularity
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

open Set
open ExperimentLib.Statistics.DesignBased.AnonymousInterference

namespace ExperimentLib

namespace ParkWager

/-- [Derivatives up to order three, bounded by `C`](goal): on `[0, 1]`, [`h`](hyp:h) has
derivatives [`h'`, `h''`, `h'''`](hyp:h',h'',h''') and all four are at most [`C`](hyp:C) in absolute
value. -/
structure ClassF3 (C : ℝ) (h h' h'' h''' : ℝ → ℝ) : Prop extends ClassF C h h' h'' where
  hasDeriv'' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt h'' (h''' x) (Icc 0 1) x
  bound3 : ∀ x ∈ Icc (0 : ℝ) 1, |h''' x| ≤ C

/-- **The paper's class `ℱ`.** [Functions `f(w, x)`](goal) that are three times differentiable in
`x` on `[0, 1]` with `|f⁽ᵏ⁾(w, x)| ≤ C` for `k = 0, 1, 2, 3`, for [a constant](hyp:C). Only the
values on `[0, 1]` matter. -/
def outcomeClass (C : ℝ) : Set (Bool → ℝ → ℝ) :=
  {f | ∀ w, ∃ h' h'' h''' : ℝ → ℝ, ClassF3 C (f w) h' h'' h'''}

/-- [A member of `ℱ`](hyp:hf) satisfies [the order-two class `ClassF` with its own first and second
derivatives](goal), which is all that the linearization uses. -/
theorem classF_of_mem_outcomeClass {C : ℝ} {f : Bool → ℝ → ℝ} (hf : f ∈ outcomeClass C)
    (w : Bool) :
    ClassF C (f w) (derivWithin (f w) (Icc 0 1))
      (derivWithin (derivWithin (f w) (Icc 0 1)) (Icc 0 1)) := by
  obtain ⟨h', h'', h''', h⟩ := hf w
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have e1 : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin (f w) (Icc 0 1) x = h' x := fun x hx =>
    (h.hasDeriv x hx).derivWithin (hU x hx)
  have d2 : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (derivWithin (f w) (Icc 0 1)) (h'' x) (Icc 0 1) x := fun x hx =>
    (h.hasDeriv' x hx).congr e1 (e1 x hx)
  have e2 : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (derivWithin (f w) (Icc 0 1)) (Icc 0 1) x = h'' x := fun x hx =>
    (d2 x hx).derivWithin (hU x hx)
  refine ⟨fun x hx => ?_, fun x hx => ?_, h.bound0, fun x hx => ?_, fun x hx => ?_⟩
  · rw [e1 x hx]; exact h.hasDeriv x hx
  · rw [e2 x hx]; exact d2 x hx
  · rw [e1 x hx]; exact h.bound1 x hx
  · rw [e2 x hx]; exact h.bound2 x hx

end ParkWager

end ExperimentLib
