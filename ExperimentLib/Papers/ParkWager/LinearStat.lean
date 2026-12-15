/-
Park & Wager (arXiv:2603.25032v2), Appendix D: linear statistics of the centered assignment.
`var_centeredLin` (`n Var D = π(1 − π)(1/n) ∑ cᵢ²`, used for `D₁` and `D₂`), `E_centeredLin`, and
the factorization and bound for `D₃` in Lemma `coupling_lemma_Haj` (`d3_eq`, `d3_bound`).
-/
module

public import ExperimentLib.Papers.ParkWager.Setting

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

namespace ParkWager

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-! ### Linear statistics of the centered assignment -/

/-- The [linear statistic](goal) `D = (1/n) ∑ᵢ cᵢ (Wᵢ − π)` with [fixed coefficients](hyp:c)
and [centering](hyp:π) (the form of `D₁`, `D₂` and `Δₙ` given the populations). -/
noncomputable def centeredLin (π : ℝ) (c : U → ℝ) (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, c i * (treatInd i z - π)

/-- `E[D] = 0` under Bernoulli(`π`). -/
theorem E_centeredLin (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (c : U → ℝ) :
    (bern U π hπ0 hπ1).E (centeredLin π c) = 0 := by
  unfold centeredLin
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  have : ∀ i, (bern U π hπ0 hπ1).E (fun z => c i * (treatInd i z - π)) = 0 := by
    intro i
    rw [FiniteDesign.E_const_mul, FiniteDesign.E_sub, FiniteDesign.E_const]
    have h : (bern U π hπ0 hπ1).E (fun z => treatInd i z) = π :=
      bernoulliDesign_E_treat (fun _ : U => π) (fun _ => hπ0) (fun _ => hπ1) i
    rw [h]
    ring
  simp [this]

/-- **The variance identity** (`D₁`, `D₂`): under Bernoulli(`π`) and [fixed coefficients](hyp:c),
`n Var(D) = π(1 − π) (1/n) ∑ᵢ cᵢ²`. -/
theorem var_centeredLin (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (c : U → ℝ) :
    (Fintype.card U : ℝ) * (bern U π hπ0 hπ1).Var (centeredLin π c)
      = π * (1 - π) * ((1 / (Fintype.card U : ℝ)) * ∑ i, c i ^ 2) := by
  set n : ℝ := (Fintype.card U : ℝ)
  have key := FiniteDesign.Var_prod_linear_comb (fun _ : U => coinDesign π hπ0 hπ1)
    (fun i => c i / n) (fun _ b => (if b then (1 : ℝ) else 0) - π)
  have hfun : centeredLin π c
      = fun w => ∑ i, (fun i => c i / n) i * (fun (_ : U) (b : Bool) =>
          (if b then (1 : ℝ) else 0) - π) i (w i) := by
    funext w
    unfold centeredLin treatInd
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hv : (coinDesign π hπ0 hπ1).Var (fun b => (if b then (1 : ℝ) else 0) - π)
      = π * (1 - π) := by
    rw [FiniteDesign.Var_eq, coinDesign_E, coinDesign_E]
    simp
    ring
  have hD : bern U π hπ0 hπ1 = prodDesign (fun _ : U => coinDesign π hπ0 hπ1) := rfl
  rw [hD, hfun, key]
  simp only [hv]
  rcases eq_or_ne n 0 with h0 | h0
  · simp [h0]
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp

omit [DecidableEq U] in
/-- **Lemma D₃, factorization.**
`(1/n) ∑ᵢ ((1/n) ∑ⱼ cⱼ)(Wᵢ − π) = ((1/n) ∑ⱼ cⱼ)((1/n) ∑ᵢ (Wᵢ − π))`. -/
theorem d3_eq (π : ℝ) (c : U → ℝ) (z : U → Bool) :
    (1 / (Fintype.card U : ℝ)) * ∑ i, ((1 / (Fintype.card U : ℝ)) * ∑ j, c j) * (treatInd i z - π)
      = ((1 / (Fintype.card U : ℝ)) * ∑ j, c j)
        * ((1 / (Fintype.card U : ℝ)) * ∑ i, (treatInd i z - π)) := by
  rw [← Finset.mul_sum]
  ring

omit [DecidableEq U] in
/-- **Lemma D₃, bound.** With `aⱼ = ℓ(j, 1, π) − v(j, 1, π)` and `bⱼ = ℓ(j, 0, π) − v(j, 0, π)`,
`|(1/n) ∑ⱼ (aⱼ/π + bⱼ/(1 − π))| ≤ ‖a‖₁/π + ‖b‖₁/(1 − π)`, where `‖a‖₁ = (1/n) ∑ⱼ |aⱼ|` is the
`L¹` norm of the step function. -/
theorem d3_bound (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (a b : U → ℝ) :
    |(1 / (Fintype.card U : ℝ)) * ∑ j, (a j / π + b j / (1 - π))|
      ≤ ((1 / (Fintype.card U : ℝ)) * ∑ j, |a j|) / π
        + ((1 / (Fintype.card U : ℝ)) * ∑ j, |b j|) / (1 - π) := by
  have h1π : 0 < 1 - π := sub_pos.mpr hπ1
  have hn : 0 ≤ 1 / (Fintype.card U : ℝ) := by positivity
  rw [abs_mul, abs_of_nonneg hn, mul_div_assoc, mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hn
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_div, abs_div, abs_of_pos hπ0, abs_of_pos h1π]

end ParkWager

end ExperimentLib
