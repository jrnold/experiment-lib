/-
Vacuity sweep (M23b): the hypotheses of the linear-exposure Hájek theorems
(`HajekExposure.lean`) have a model with interference. See `docs/notes/vacuity-sweep.md`.

The model is M14's single edge `pairGraph`, each unit its own cluster (`clus = id`, so `K' = 2`
and `s = 1`), at `p = 1/2`, with `Yᵢ = sᵢ`: no baseline, no direct effect, `φ₁ = φ₀ = 1`
(`pairμ`). A unit's outcome is its neighbour's treatment (`pair_interference`), every edge is cut
(`b_n = 1`, `bn_pair`), and the leading term is `−1/2 ≠ 0` (`hajekLeadExpo_pair`): the note's
`−φ b_n F/K` with `F = 1` for equal cluster sizes.
-/
module

public import ExperimentLib.Results.Hajek.HajekExposure
public import ExperimentLib.Core.GraphExamples
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (condE)

namespace ExperimentLib.Witness.HajekExposure

/-- The [pure-spillover outcomes on the single edge](goal): `Yᵢ = sᵢ`, the neighbour's treatment. -/
noncomputable abbrev pairμ : Fin 2 → (Fin 2 → Bool) → ℝ :=
  linearOutcome pairGraph (fun _ => 0) 0 1 1

/-- **The interference is real**: [unit 0's outcome changes with unit 1's treatment](goal). -/
theorem pair_interference : pairμ 0 (fun _ => true) ≠ pairμ 0 (fun j => decide (j = 0)) := by
  simp [linearOutcome, treatedShare, pairGraph, Graph.degC]

/-- [Every edge is cut](goal): `b_n = 1`. -/
theorem bn_pair : pairGraph.bn (id : Fin 2 → Fin 2) = 1 := by
  rw [Graph.bn_injective pairGraph id Function.injective_id]
  have : (univ.filter fun i : Fin 2 => (pairGraph.N i).Nonempty) = univ := by decide
  simp [this]

lemma clusterSize_id (c : Fin 2) : clusterSize (id : Fin 2 → Fin 2) c = 1 := by
  fin_cases c <;> decide

lemma card_image_id : (univ.image (id : Fin 2 → Fin 2)).card = 2 := by decide

lemma hq_pair : (1 - (1 / 2 : ℝ)) ^ (univ.image (id : Fin 2 → Fin 2)).card
    + (1 / 2 : ℝ) ^ (univ.image (id : Fin 2 → Fin 2)).card < 1 := by
  rw [card_image_id]; norm_num

lemma shareW_pair (i j : Fin 2) : pairGraph.shareW i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [Graph.shareW, pairGraph, Graph.degC]

/-- **The closed form is not zero**: with interference and equal cluster sizes,
[`hajekLeadExpo = −1/2`](goal). -/
theorem hajekLeadExpo_pair :
    hajekLeadExpo (id : Fin 2 → Fin 2) pairGraph.shareW (fun _ => 0) (fun _ => 0) 1 1 (1 / 2)
      = -1 / 2 := by
  simp only [hajekLeadExpo, ratioTerms, expoMuA1, expoMuA0, expoC1, expoC0, sameShare,
    crossShare, crossSize, shareW_pair, clusterSize_id, Fin.sum_univ_two, id]
  norm_num

/-- **`lead_linearOutcome` is not vacuous**: on the model, [`L₁ − L₀ = −1/2`](goal). -/
theorem lead_linearOutcome_witness :
    hajekLeadGen (id : Fin 2 → Fin 2) pairμ (1 / 2) (by norm_num) (by norm_num) = -1 / 2 :=
  (lead_linearOutcome id (fun _ => 0) 1 1 (1 / 2) (by norm_num) (by norm_num) pairGraph 0
    (by decide)).trans hajekLeadExpo_pair

/-- **`hajek_dim_lead_le_expo` is not vacuous** (weights `pairGraph.shareW`, `M = 1`, `s = 1`). -/
theorem hajek_dim_lead_le_expo_witness :
    |condE (design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)) (BothArms id)
        (dim id (linearOutcomeW pairGraph.shareW (fun _ => 0) (fun _ => 0) 1 1))
        - (design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)).E
          (tauHat (1 / 2) id (linearOutcomeW pairGraph.shareW (fun _ => 0) (fun _ => 0) 1 1))
        - hajekLeadExpo id pairGraph.shareW (fun _ => 0) (fun _ => 0) 1 1 (1 / 2)|
      ≤ quadArmRem ((1 / 2) * (1 - 1 / 2)) ((1 / 2) * Fintype.card (Fin 2)) 1
          (7 * 1 * Fintype.card (Fin 2)) (1 * Fintype.card (Fin 2)) (6 * 1)
          (∑ k, (clusterSize (id : Fin 2 → Fin 2) k : ℝ) ^ 2)
          (∑ k, (clusterSize (id : Fin 2 → Fin 2) k : ℝ) ^ 4)
        + quadArmRem ((1 / 2) * (1 - 1 / 2)) ((1 - 1 / 2) * Fintype.card (Fin 2)) 1
          (7 * 1 * Fintype.card (Fin 2)) (1 * Fintype.card (Fin 2)) (6 * 1)
          (∑ k, (clusterSize (id : Fin 2 → Fin 2) k : ℝ) ^ 2)
          (∑ k, (clusterSize (id : Fin 2 → Fin 2) k : ℝ) ^ 4)
        + 3 * 1 * ((1 - 1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card
          + (1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card)
        + 2 * (3 * 1) * ((1 - 1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card
          + (1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card)
          / (1 - ((1 - 1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card
            + (1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card)) :=
  hajek_dim_lead_le_expo id pairGraph.shareW (fun _ => 0) (fun _ => 0) 1 1 (1 / 2)
    (by norm_num) (by norm_num) 1 (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num)
    (by norm_num) (sum_abs_shareW_le pairGraph) (by decide) 1 zero_le_one
    (fun c => by rw [clusterSize_id]; norm_num) hq_pair

/-- **`hajek_dim_lead_le_div_K_sq_expo` is not vacuous** (same model). -/
theorem hajek_dim_lead_le_div_K_sq_expo_witness :
    |condE (design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)) (BothArms id)
        (dim id (linearOutcomeW pairGraph.shareW (fun _ => 0) (fun _ => 0) 1 1))
        - (design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)).E
          (tauHat (1 / 2) id (linearOutcomeW pairGraph.shareW (fun _ => 0) (fun _ => 0) 1 1))
        - hajekLeadExpo id pairGraph.shareW (fun _ => 0) (fun _ => 0) 1 1 (1 / 2)|
      ≤ expoConst (1 / 2) 1 (1 : ℕ) / ((univ.image (id : Fin 2 → Fin 2)).card : ℝ) ^ 2
        + 3 * 1 * ((1 - 1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card
          + (1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card)
        + 2 * (3 * 1) * ((1 - 1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card
          + (1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card)
          / (1 - ((1 - 1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card
            + (1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card)) :=
  hajek_dim_lead_le_div_K_sq_expo id pairGraph.shareW (fun _ => 0) (fun _ => 0) 1 1 (1 / 2)
    (by norm_num) (by norm_num) 1 (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num)
    (by norm_num) (sum_abs_shareW_le pairGraph) (by decide) 1
    (fun c => (clusterSize_id c).le) hq_pair

/-- **`hajek_dim_linearOutcome_le_div_K_sq` is not vacuous**: the library's model on the single
edge, with `b_n = 1` (`bn_pair`). -/
theorem hajek_dim_linearOutcome_le_div_K_sq_witness :
    |condE (design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)) (BothArms id) (dim id pairμ)
        - (gate pairμ - (1 * (1 - 1 / 2) + 1 * (1 / 2)) * pairGraph.bn id)
        - hajekLeadExpo id pairGraph.shareW (fun _ => 0) (fun _ => 0) 1 1 (1 / 2)|
      ≤ expoConst (1 / 2) 1 (1 : ℕ) / ((univ.image (id : Fin 2 → Fin 2)).card : ℝ) ^ 2
        + 3 * 1 * ((1 - 1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card
          + (1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card)
        + 2 * (3 * 1) * ((1 - 1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card
          + (1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card)
          / (1 - ((1 - 1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card
            + (1 / 2) ^ (univ.image (id : Fin 2 → Fin 2)).card)) :=
  hajek_dim_linearOutcome_le_div_K_sq id (fun _ => 0) 1 1 (1 / 2) (by norm_num) (by norm_num)
    pairGraph 0 1 (fun _ => by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) 1
    (fun c => (clusterSize_id c).le) hq_pair

/-- **`abs_hajekLeadExpo_le` is not vacuous** (same model; the bound is `7/4`, the value
`1/2`). -/
theorem abs_hajekLeadExpo_le_witness :
    |hajekLeadExpo id pairGraph.shareW (fun _ => 0) (fun _ => 0) 1 1 (1 / 2)|
      ≤ 7 * 1 * ((1 / 2) * (1 - 1 / 2)) * 1 * (1 / (1 / 2) ^ 2 + 1 / (1 - 1 / 2) ^ 2)
        / Fintype.card (Fin 2) :=
  abs_hajekLeadExpo_le id pairGraph.shareW (fun _ => 0) (fun _ => 0) 1 1 (1 / 2) (by norm_num)
    (by norm_num) 1 (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num) (by norm_num)
    (sum_abs_shareW_le pairGraph) (by decide) 1 zero_le_one
    (fun c => by rw [clusterSize_id]; norm_num)

end ExperimentLib.Witness.HajekExposure
