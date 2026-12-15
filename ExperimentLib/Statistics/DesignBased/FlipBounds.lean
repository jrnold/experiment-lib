/-
Efron–Stein with flip bounds on a product design (paper-independent; first used for Li & Wager,
`Papers/LiWager`, and by Park & Wager's linearization).

* `lw_var_le_sum_flip`: if changing coordinate `j` alone moves `F` by at most `Δⱼ(w)`, then
  `Var F ≤ ∑ⱼ E[Δⱼ²]`.
* `abs_treatInd_sub_le`: a centered treatment indicator is at most `1` in absolute value.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Core.Probability.Hoeffding
public import Causalean.Experimentation.DesignBased.Designs.Bernoulli

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U : Type*}

section Flip

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

omit [Fintype ι] [∀ i, Fintype (α i)] in
lemma mergeOn_singleton (j : ι) (v w : ∀ i, α i) :
    mergeOn {j} v w = Function.update w j (v j) := by
  funext i
  by_cases h : i = j
  · subst h; simp [mergeOn]
  · simp [mergeOn, h]

/-- **Efron–Stein with flip bounds.** Under [a product design](hyp:D), if [changing coordinate
`j` alone moves the statistic `F` by at most `Δⱼ(w)`](hyp:hΔ), then [`Var F ≤ ∑ⱼ E[Δⱼ²]`](goal). -/
theorem lw_var_le_sum_flip (D : ∀ i, FiniteDesign (α i)) (F : (∀ i, α i) → ℝ)
    (Δ : ι → (∀ i, α i) → ℝ) (hΔ : ∀ j w a, |F w - F (Function.update w j a)| ≤ Δ j w) :
    (prodDesign D).Var F ≤ ∑ j, (prodDesign D).E (fun w => Δ j w ^ 2) := by
  refine (efronStein D F).trans (Finset.sum_le_sum fun j _ => FiniteDesign.E_mono _ fun w => ?_)
  have hint : F w - intOut D {j} F w
      = (prodDesign D).E (fun v => F w - F (Function.update w j (v j))) := by
    unfold intOut
    rw [FiniteDesign.E_sub, FiniteDesign.E_const]
    simp only [mergeOn_singleton]
  have hb : |F w - intOut D {j} F w| ≤ Δ j w := by
    rw [hint]
    refine (Statistics.DesignBased.abs_E_le_E (prodDesign D)
      (X := fun v : (∀ i, α i) => F w - F (Function.update w j (v j)))
      (Y := fun _ => Δ j w) fun v => hΔ j w (v j)).trans ?_
    rw [FiniteDesign.E_const]
  exact sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2

end Flip

lemma abs_treatInd_sub_le (π : ℝ) (h0 : 0 ≤ π) (h1 : π ≤ 1) (k : U) (z : U → Bool) :
    |treatInd k z - π| ≤ 1 := by
  unfold treatInd
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

end ExperimentLib
