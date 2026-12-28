/-
Vacuity sweep: the hypotheses of Hu, Li & Wager's Theorem 2 with a graph that is not
complete, of Example 1 (every unit has a neighbour) and of Example 3 (equal cluster sizes, the
two-stage design) have models. See `docs/notes/vacuity-sweep.md`.

* `E_htAIE_linB_eq_aie`: for M12's `linB` outcomes, condition (A.2) holds on the support
  graph of the interference matrix (`i → j` iff `B j i ≠ 0`), for every matrix and every
  Bernoulli design with probabilities in `(0, 1)`. For a sparse matrix the graph is not complete,
  unlike `E_htAIE_eq_aie_complete`.
* `ade_aie_limOutcome_pair`: two units that are each other's neighbour.
* `ade_aie_twoStage_halves`: four units in two clusters of size `m = 2`, one cluster treated, so the
  spillover coefficient `m − 1` is nonzero.
* `twoStage_large_cluster_halves`: the large-cluster form on the same design.
* `remark_aie_tendsto_half`: Remark 2's rate at `π = 1/2` under Bernoulli designs.
-/
module

public import ExperimentLib.Papers.HuLiWager.HuLiWagerExamples
public import ExperimentLib.Papers.HuLiWager.HuLiWagerExample3
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Witness.HuLiWager

/-- The [support graph of an interference matrix](goal): `i → j` iff [`B j i`](hyp:B), the
effect of `i`'s treatment on `j`'s outcome, is nonzero. -/
def suppGraph {U : Type*} (B : U → U → ℝ) (i j : U) : Prop := B j i ≠ 0

open Classical in
/-- **`E_htAIE_eq_aie_of_respectsGraph` holds with the support graph of `B`**: `linB` outcomes
satisfy condition (A.2) on it, for any [baselines](hyp:a), [interference matrix](hyp:B) and
[treatment probabilities in `(0, 1)`](hyp:hp0,hp1,hp0',hp1'). -/
theorem E_htAIE_linB_eq_aie {U : Type*} [Fintype U] [DecidableEq U] (a : U → ℝ)
    (B : U → U → ℝ) (π : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1)
    (hp0' : ∀ i, π i ≠ 0) (hp1' : ∀ i, (1 : ℝ) - π i ≠ 0) :
    (bernoulliDesign π hp0 hp1).E (htAIE π (suppGraph B) (linB a B))
      = aie (bernoulliDesign π hp0 hp1) (linB a B) :=
  E_htAIE_eq_aie_of_respectsGraph (linB a B) π hp0 hp1 hp0' hp1' (suppGraph B)
    fun i j _ hE z => by rw [pairEffect_linB]; exact not_not.mp hE

/-- Every unit of the [two-unit graph](goal) `i → j` iff `i ≠ j` has a neighbour. -/
lemma limNbrs_pair_nonempty : ∀ i : Fin 2, (limNbrs (fun i j : Fin 2 => i ≠ j) i).Nonempty := by
  decide

/-- **`ade_aie_limOutcome` is not vacuous**: on two units that are each other's neighbour, for any
[design](hyp:D) and coefficients. -/
theorem ade_aie_limOutcome_pair (D : FiniteDesign (Fin 2 → Bool)) (β₁ β₂ β₃ : ℝ) (ε : Fin 2 → ℝ) :
    ade D (limOutcome (fun i j : Fin 2 => i ≠ j) β₁ β₂ β₃ ε) = β₂
      ∧ aie D (limOutcome (fun i j : Fin 2 => i ≠ j) β₁ β₂ β₃ ε) = β₃ :=
  ade_aie_limOutcome _ D β₁ β₂ β₃ ε limNbrs_pair_nonempty

/-- The [clustering `{0,1}`, `{2,3}`](goal). -/
def halves : Fin 4 → Fin 2 := ![0, 0, 1, 1]

lemma card_halves (c : Fin 2) : Fintype.card {k // halves k = c} = 2 := by
  rw [Fintype.card_subtype]; fin_cases c <;> decide

/-- **`ade_aie_twoStage_expoOutcome` is not vacuous**: four units in two clusters of size two, with
one of the two clusters treated (`ρ = 1/2`), for any potential outcomes. -/
theorem ade_aie_twoStage_halves (Y11 Y10 Y01 Y00 : Fin 4 → ℝ) :
    let D := twoStageDesign halves 1 (by simp) (fun c => by rw [card_halves c]; norm_num)
    let ρ : ℝ := (1 : ℕ) / (Fintype.card (Fin 2) : ℝ)
    ade D (expoOutcome halves Y11 Y10 Y01 Y00)
        = (ρ - ρ / (2 : ℕ)) * ((1 / (Fintype.card (Fin 4) : ℝ)) * ∑ i, (Y11 i - Y01 i))
          + (1 - ρ + ρ / (2 : ℕ)) * ((1 / (Fintype.card (Fin 4) : ℝ)) * ∑ i, (Y10 i - Y00 i))
      ∧ aie D (expoOutcome halves Y11 Y10 Y01 Y00)
        = (((2 : ℕ) : ℝ) - 1) * (ρ / (2 : ℕ) * ((1 / (Fintype.card (Fin 4) : ℝ))
            * ∑ i, (Y11 i - Y10 i))
          + (1 - ρ + ρ / (2 : ℕ)) * ((1 / (Fintype.card (Fin 4) : ℝ)) * ∑ i, (Y01 i - Y00 i))) :=
  ade_aie_twoStage_expoOutcome halves 1 (by simp) 2 (by norm_num) card_halves Y11 Y10 Y01 Y00

/-- **`twoStage_large_cluster` is not vacuous**: the same four units, with own effect 1 when not
exposed and no other effect. Here `τ_ADE = 3/4` and the approximation `1 − ρ` is `1/2`. -/
theorem twoStage_large_cluster_halves :
    ade (twoStageDesign halves 1 (by simp) (fun c => by rw [card_halves c]; norm_num))
      (expoOutcome halves (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0)) = 3 / 4 := by
  have h := (twoStage_large_cluster halves 1 (by simp) 2 (by norm_num) card_halves
    (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0)).1
  norm_num at h
  linarith

/-- **`remark_aie_tendsto` is not vacuous**: at `π = 1/2`, under Bernoulli(1/2) designs,
`τ_AIE/√n` tends to `2`. -/
theorem remark_aie_tendsto_half :
    Filter.Tendsto (fun n : ℕ => aie (bernoulliDesign (fun _ : Fin (n + 1) => (1 / 2 : ℝ))
        (fun _ => by norm_num) (fun _ => by norm_num)) (remarkOutcome (1 / 2))
        / Real.sqrt ((n : ℝ) + 1)) Filter.atTop (nhds 2) := by
  have h := (remark_aie_tendsto (π := 1 / 2) (by norm_num) (by norm_num) (fun n =>
    bernoulliDesign (fun _ : Fin (n + 1) => (1 / 2 : ℝ)) (fun _ => by norm_num)
      (fun _ => by norm_num))).1
  have h2 : 1 / Real.sqrt (1 / 2 * (1 - 1 / 2)) = 2 := by
    rw [show (1 / 2 * (1 - 1 / 2) : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rwa [h2] at h

end ExperimentLib.Witness.HuLiWager

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Witness.HuLiWager

@[deprecated (since := "2026-12-13")] alias hlw_theorem2_linB_witness := E_htAIE_linB_eq_aie
@[deprecated (since := "2026-12-13")] alias hlw_example1_witness := ade_aie_limOutcome_pair
@[deprecated (since := "2026-12-13")] alias hlw_example3_witness := ade_aie_twoStage_halves

end ExperimentLib.Witness.HuLiWager
