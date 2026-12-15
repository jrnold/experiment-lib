/-
Moments of centered coins under a Bernoulli design with a common probability (paper-independent;
first used for Li & Wager, `Papers/LiWager/Setting`, and by Park & Wager's CLT).

* `bernC π`: the Bernoulli(`π`) design on `U → Bool`.
* `E_coin_fun`, `E_treatInd_sub`, `E_treatInd_sub_sq` (`π(1 − π)`), `E_treatInd_sub_mul` (zero
  across units); `E_linForm_sq`: `E[(∑_{i ∈ S} aᵢ(Wᵢ − π))²] = π(1 − π) ∑_{i ∈ S} aᵢ²`;
  `E_linForm`: a linear form in the centered coins has mean zero.
-/
module

public import ExperimentLib.Statistics.DesignBased.Designs

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [Bernoulli design with a common treatment probability](goal) [`π ∈ [0, 1]`](hyp:h0,h1). -/
noncomputable abbrev bernC (π : ℝ) (h0 : 0 ≤ π) (h1 : π ≤ 1) : FiniteDesign (U → Bool) :=
  Statistics.DesignBased.bernUniform U π h0 h1

/-! ### Moments of the centered coins -/

section Moments

variable (π : ℝ) (h0 : 0 ≤ π) (h1 : π ≤ 1)

lemma E_coin_fun (i : U) (g : Bool → ℝ) :
    (bernC π h0 h1).E (fun z => g (z i)) = π * g true + (1 - π) * g false :=
  bernoulliDesign_E_treatInd _ _ _ i g

lemma E_treatInd_sub (i : U) : (bernC π h0 h1).E (fun z => treatInd i z - π) = 0 := by
  refine (E_coin_fun π h0 h1 i (fun b => (if b then (1 : ℝ) else 0) - π)).trans ?_
  simp
  ring

lemma E_treatInd_sub_sq (i : U) :
    (bernC π h0 h1).E (fun z => (treatInd i z - π) ^ 2) = π * (1 - π) := by
  refine (E_coin_fun π h0 h1 i (fun b => ((if b then (1 : ℝ) else 0) - π) ^ 2)).trans ?_
  simp
  ring

lemma E_treatInd_sub_mul {i j : U} (h : i ≠ j) :
    (bernC π h0 h1).E (fun z => (treatInd i z - π) * (treatInd j z - π)) = 0 := by
  have hp := FiniteDesign.E_prod_apply₂ (fun _ : U => coinDesign π h0 h1) h
    (fun b : Bool => (if b then (1 : ℝ) else 0) - π)
    (fun b : Bool => (if b then (1 : ℝ) else 0) - π)
  rw [coinDesign_E] at hp
  refine hp.trans ?_
  simp
  ring

/-- Under Bernoulli(`π`), `E[(∑_{i ∈ S} aᵢ(Wᵢ − π))²] = π(1 − π) ∑_{i ∈ S} aᵢ²`. -/
theorem E_linForm_sq (S : Finset U) (a : U → ℝ) :
    (bernC π h0 h1).E (fun z => (∑ i ∈ S, a i * (treatInd i z - π)) ^ 2)
      = (∑ i ∈ S, a i ^ 2) * (π * (1 - π)) := by
  set D := bernC (U := U) π h0 h1
  have h : ∀ z, (∑ i ∈ S, a i * (treatInd i z - π)) ^ 2
      = ∑ i ∈ S, ∑ j ∈ S, (a i * a j) * ((treatInd i z - π) * (treatInd j z - π)) := by
    intro z
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [D.E_congr h, D.E_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [D.E_sum, Finset.sum_eq_single i]
  · rw [D.E_const_mul, D.E_congr (fun z => (sq (treatInd i z - π)).symm),
      E_treatInd_sub_sq]
    ring
  · intro j _ hji
    rw [D.E_const_mul, E_treatInd_sub_mul π h0 h1 (Ne.symm hji), mul_zero]
  · intro h
    exact absurd hi h

/-- Under Bernoulli(`π`), a linear form in the centered coins has mean zero. -/
theorem E_linForm (S : Finset U) (a : U → ℝ) :
    (bernC π h0 h1).E (fun z => ∑ i ∈ S, a i * (treatInd i z - π)) = 0 := by
  rw [FiniteDesign.E_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [FiniteDesign.E_const_mul, E_treatInd_sub, mul_zero]

end Moments

end ExperimentLib
