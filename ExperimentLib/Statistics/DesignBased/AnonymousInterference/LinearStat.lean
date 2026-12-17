module

public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.Setting

/-!
# Linear statistics of the centered assignment

Under Bernoulli(`π`) assignment, the moments of linear statistics `∑ᵢ cᵢ (Wᵢ − π)`, of the treated
share of a unit's neighbors, and of the Horvitz–Thompson weight ([parkwager2026]).

## Main definitions

* `centeredLin`: the statistic `(1/n) ∑ᵢ cᵢ (Wᵢ − π)`.
* `pwWeight`: the Horvitz–Thompson weight `ω(b) = b/π − (1 − b)/(1 − π)`.

## Main results

* `E_centeredLin`, `var_centeredLin`: `E[D] = 0` and `n Var(D) = π(1 − π)(1/n) ∑ᵢ cᵢ²`.
* `E_sq_lin`: `E[(∑ⱼ cⱼ (Wⱼ − π))²] = π(1 − π) ∑ⱼ cⱼ²`.
* `E_share_sub_sq`: `E[(Rᵢ − π)²] = π(1 − π)/degᵢ`.
* `E_pwWeight_sq`: `E[ω(Wᵢ)²] = 1/(π(1 − π))`.

## Implementation notes

Moved from `Papers/ParkWager/LinearStat.lean` and `Papers/ParkWager/Consistency.lean` (JRN-755).

## References

* [parkwager2026]
-/

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.DesignBased.AnonymousInterference

variable {U : Type*} [Fintype U] [DecidableEq U]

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

/-! ### Linear forms and the treated share -/

/-- `E[(∑ⱼ cⱼ (Wⱼ − π))²] = π(1 − π) ∑ⱼ cⱼ²` under Bernoulli(`π`). -/
theorem E_sq_lin (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (c : U → ℝ) :
    (bern U π hπ0 hπ1).E (fun z => (∑ j, c j * (treatInd j z - π)) ^ 2)
      = π * (1 - π) * ∑ j, c j ^ 2 := by
  set D := bern U π hπ0 hπ1 with hD
  have hE : D.E (fun z => ∑ j, c j * (treatInd j z - π)) = 0 := by
    rw [D.E_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [D.E_const_mul, D.E_sub, D.E_const]
    have h : D.E (fun z => treatInd j z) = π :=
      bernoulliDesign_E_treat (fun _ : U => π) (fun _ => hπ0) (fun _ => hπ1) j
    rw [h]
    ring
  have hV := FiniteDesign.Var_prod_linear_comb (fun _ : U => coinDesign π hπ0 hπ1) c
    (fun _ b => (if b then (1 : ℝ) else 0) - π)
  have hv : (coinDesign π hπ0 hπ1).Var (fun b => (if b then (1 : ℝ) else 0) - π)
      = π * (1 - π) := by
    rw [FiniteDesign.Var_eq, coinDesign_E, coinDesign_E]
    simp
    ring
  have hVar : D.Var (fun z => ∑ j, c j * (treatInd j z - π)) = π * (1 - π) * ∑ j, c j ^ 2 := by
    change (prodDesign (fun _ : U => coinDesign π hπ0 hπ1)).Var
      (fun w => ∑ i, c i * (fun (_ : U) (b : Bool) => (if b then (1 : ℝ) else 0) - π) i (w i))
      = _
    rw [hV]
    simp only [hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 := D.Var_eq (fun z => ∑ j, c j * (treatInd j z - π))
  rw [hE, hVar] at h2
  linarith

/-- **`E[(Rᵢ − π)²] = π(1 − π)/degᵢ`** for a unit with [at least one neighbor](hyp:hN). -/
theorem E_share_sub_sq (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (G : Graph U) (i : U)
    (hN : (G.N i).Nonempty) :
    (bern U π hπ0 hπ1).E (fun z => (share G z i - π) ^ 2) = π * (1 - π) / (G.N i).card := by
  have hcard : (1 : ℝ) ≤ (G.N i).card := by exact_mod_cast hN.card_pos
  have hd : G.degC i = ((G.N i).card : ℝ) := max_eq_right hcard
  have hd0 : ((G.N i).card : ℝ) ≠ 0 := by linarith
  set c : U → ℝ := fun j => (if j ∈ G.N i then 1 else 0) / ((G.N i).card : ℝ) with hc
  have hlin : ∀ z, share G z i - π = ∑ j, c j * (treatInd j z - π) := by
    intro z
    have e1 : ∑ j, c j * (treatInd j z - π) = ∑ j ∈ G.N i, c j * (treatInd j z - π) :=
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by simp [c, hj]).symm
    have e2 : ∑ j ∈ G.N i, c j * (treatInd j z - π)
        = ∑ j ∈ G.N i, (treatInd j z - π) / ((G.N i).card : ℝ) :=
      Finset.sum_congr rfl fun j hj => by simp only [c, hj, ite_true]; ring
    rw [e1, e2, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold share
    rw [hd]
    field_simp
  rw [(bern U π hπ0 hπ1).E_congr (fun z => by rw [hlin z]), E_sq_lin]
  have hs : ∑ j, c j ^ 2 = 1 / ((G.N i).card : ℝ) := by
    have : ∀ j, c j ^ 2 = (if j ∈ G.N i then 1 else 0) / ((G.N i).card : ℝ) ^ 2 := by
      intro j
      by_cases hj : j ∈ G.N i <;> simp [c, hj]
    simp only [this]
    rw [← Finset.sum_div, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    field_simp
  rw [hs]
  ring

/-! ### The Horvitz–Thompson weight -/

/-- The [Horvitz–Thompson weight](goal) `ω(b) = b/π − (1 − b)/(1 − π)` of [a unit's
treatment](hyp:b) under [treatment probability](hyp:π) `π`. -/
noncomputable def pwWeight (π : ℝ) : Bool → ℝ
  | true => 1 / π
  | false => -(1 / (1 - π))

lemma E_pwWeight_sq (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (i : U) :
    (bern U π hπ0.le hπ1.le).E (fun z => pwWeight π (z i) ^ 2) = 1 / (π * (1 - π)) := by
  have h := bernoulliDesign_E_treatInd (fun _ : U => π) (fun _ => hπ0.le) (fun _ => hπ1.le) i
    (fun b => pwWeight π b ^ 2)
  rw [h]
  have h1 : (1 - π) ≠ 0 := by linarith
  simp only [pwWeight]
  field_simp
  ring

end ExperimentLib.Statistics.DesignBased.AnonymousInterference
