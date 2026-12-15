/-
Conditioning on one coordinate of a product design (paper-independent; first used for Wang &
Jetsupphasuk's Proposition 1, `Papers/WangJetsupphasuk`, and by Wang, Samii, Chang & Aronow's
Lemma A.1).

* `E_ind_mul_prod`: under a product design,
  `E[1{A_j = a} g(A)] = P(A_j = a) · E[g(A with A_j = a)]`.
-/
module

public import Causalean.Experimentation.DesignBased.ProductBlock

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U α : Type*} [Fintype U] [DecidableEq U] [Fintype α] [DecidableEq α]

/-- Under [a product design](hyp:Dk), `E[1{A_j = a} g(A)] = P(A_j = a) · E[g(A with A_j = a)]`:
[unit `j`'s draw is independent of the others](goal). The coordinate type is any finite type,
so `A_j` may be a whole treatment history. -/
theorem E_ind_mul_prod (Dk : U → FiniteDesign α) (j : U) (a : α) (g : (U → α) → ℝ) :
    (prodDesign Dk).E (fun z => (if z j = a then (1 : ℝ) else 0) * g z)
      = (Dk j).p a * (prodDesign Dk).E (fun z => g (Function.update z j a)) := by
  have hpt : ∀ z : U → α, (if z j = a then (1 : ℝ) else 0) * g z
      = (if z j = a then (1 : ℝ) else 0) * g (Function.update z j a) := by
    intro z
    by_cases h : z j = a
    · rw [← h, Function.update_eq_self]
    · simp [h]
  rw [FiniteDesign.E_congr _ hpt]
  have hind : (prodDesign Dk).E (fun z => if z j = a then (1 : ℝ) else 0) = (Dk j).p a := by
    rw [FiniteDesign.E_prod_apply Dk j (fun c => if c = a then (1 : ℝ) else 0)]
    simp [FiniteDesign.E]
  rw [← hind]
  refine FiniteDesign.E_prod_block_mul Dk {j} _ _ ?_ ?_
  · intro w w' hww
    rw [hww j (Finset.mem_singleton_self j)]
  · intro w w' hww
    congr 1
    funext x
    by_cases hx : x = j
    · subst hx; simp
    · rw [Function.update_of_ne hx, Function.update_of_ne hx]
      exact hww x (by simpa using hx)

end ExperimentLib
