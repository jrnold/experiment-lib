/-
Copyright (c) 2026 Jiyuan Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiyuan Tan

Modified for NetworkInterference: the hand-rolled local-dependence Stein bound that lived here
(`stein_local_dependence_bound` and its Stein-solution lemmas) is replaced by PaperLib's
Chen–Goldstein–Shao bound (see `SteinMethod/CLT.lean`). Only the two sum definitions remain.
-/

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Sums of a dependent family

The standardized sum `depSum X = ∑ᵢ Xᵢ` and the neighborhood sums `nbhdSum X N i = ∑_{j∈Nᵢ} Xⱼ`
used by the local-dependence and dependency-graph central limit theorems.
-/

@[expose] public section

namespace Causalean.Mathlib.Probability.SteinMethod

variable {Ω : Type*} {ι : Type*}

/-- For any [sample space](hyp:Ω), any [finite index set](hyp:ι), and [family of real-valued
random variables indexed by that set](hyp:X), the [aggregate random-variable function](goal)
assigns to each sample point the sum of the family’s values at that point. -/
noncomputable def depSum [Fintype ι] (X : ι → Ω → ℝ) : Ω → ℝ := fun ω => ∑ i, X i ω

/-- For any [sample space](hyp:Ω), any [index set](hyp:ι), a [family of real-valued random
variables](hyp:X), [a finite neighborhood assigned to each index](hyp:N), and [a selected
index](hyp:i), the [neighborhood-sum random-variable function](goal) assigns to each sample
point the sum of the variables in that selected index’s neighborhood. -/
noncomputable def nbhdSum (X : ι → Ω → ℝ) (N : ι → Finset ι) (i : ι) : Ω → ℝ :=
  fun ω => ∑ j ∈ N i, X j ω

end Causalean.Mathlib.Probability.SteinMethod
