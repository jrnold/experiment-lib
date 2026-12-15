/-
Vacuity sweep (M18): the side conditions of Theorem 4.3 (`expProb_rgcr_treat_ge`,
`expProb_rgcr_control_ge`) and the graph hypotheses of Theorems 4.7–4.8 have a model. See
`docs/notes/vacuity-sweep.md`.

Both theorems hold for any graph and unit but assume `|B₂(i)| − dᵢ` is large: at least
`1/(1 − p)` (treatment) or `1/p` (control, corrected). An isolated unit has `|B₂(i)| − dᵢ = 1`
and fails both for every `p ∈ (0, 1)`, so the conditions are not trivial. On the path
`0 — 1 — 2` (`path3`), unit `0` has `|B₂(0)| − d₀ = 3 − 1 = 2`, which meets both at `p = 1/2`.

Theorems 4.7 and 4.8 assume a degree bound and restricted growth; the single edge `pairGraph`
(`d_max = 1`, `κ = 1`, from `Core/PairGraphBall.lean`) satisfies both
(`var_hatY_rgcr_le_growth_pair`, `var_htExp_rgcr_le_pair`).
-/
module

public import ExperimentLib.Papers.UganderYin.UganderYinVariance
public import ExperimentLib.Core.PairGraphBall
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Witness.UganderYin

lemma card_ball_path3 : (path3.ball 2 0).card = 3 := by decide

lemma deg_path3 : path3.deg 0 = 1 := by decide

/-- **`expProb_rgcr_treat_ge` is not vacuous**: its condition `1/(1 − p) ≤ |B₂(0)| − d₀`
holds on `path3` at `p = 1/2`. -/
theorem expProb_rgcr_treat_ge_path3 :
    1 / ((path3.ball 2 0).card : ℝ) * ((1 / 2 : ℝ) / (1 - 1 / 2))
      ≤ expProb (rgcrDesign unitW (1 / 2) (by norm_num) (by norm_num)) (rgcrAssign path3 unitW)
          (fullExp path3 true) 0 :=
  expProb_rgcr_treat_ge path3 (1 / 2) (by norm_num) (by norm_num) 0
    (by rw [card_ball_path3, deg_path3]; norm_num)

/-- **`expProb_rgcr_control_ge` is not vacuous**: its condition `1/p ≤ |B₂(0)| − d₀` holds
on `path3` at `p = 1/2`. -/
theorem expProb_rgcr_control_ge_path3 :
    1 / ((path3.ball 2 0).card : ℝ) * ((1 - 1 / 2 : ℝ) / (1 / 2))
      ≤ expProb (rgcrDesign unitW (1 / 2) (by norm_num) (by norm_num)) (rgcrAssign path3 unitW)
          (fullExp path3 false) 0 :=
  expProb_rgcr_control_ge path3 (1 / 2) (by norm_num) (by norm_num) 0
    (by rw [card_ball_path3, deg_path3]; norm_num)

/-- **`var_hatY_rgcr_le_growth` is not vacuous** (single edge, `d_max = 1`, `κ = 1`, `p = 1/2`,
`y ≡ 1`). -/
theorem var_hatY_rgcr_le_growth_pair (x : Bool) :
    (rgcrDesign (unitW : Fin 2 → ℕ) (1 / 2) (by norm_num) (by norm_num)).Var
        (hatY (rgcrDesign (unitW : Fin 2 → ℕ) (1 / 2) (by norm_num) (by norm_num))
          (rgcrAssign pairGraph unitW) (fullExp pairGraph x) fun _ => 1)
      ≤ (1 : ℝ) ^ 2 * (((1 : ℕ) : ℝ) + 1) ^ 2 * (1 : ℝ) ^ 4 / armProb (1 / 2) x
          / (Fintype.card (Fin 2) : ℝ) :=
  var_hatY_rgcr_le_growth pairGraph (1 / 2) (by norm_num) (by norm_num) x 1
    (fun v => (deg_pairGraph v).le) 1 restrictedGrowth_pairGraph (fun _ => 1) 1
    (fun _ => ⟨zero_le_one, le_rfl⟩)

/-- **`var_htExp_rgcr_le` is not vacuous** (single edge, `d_max = 1`, `κ = 1`, `p = 1/2`,
outcomes `≡ 1`). -/
theorem var_htExp_rgcr_le_pair :
    (rgcrDesign (unitW : Fin 2 → ℕ) (1 / 2) (by norm_num) (by norm_num)).Var
        (htExp (rgcrDesign (unitW : Fin 2 → ℕ) (1 / 2) (by norm_num) (by norm_num))
          (rgcrAssign pairGraph unitW) (fullExp pairGraph true) (fullExp pairGraph false)
          fun _ _ => 1)
      ≤ 2 / (Fintype.card (Fin 2) : ℝ) * (1 : ℝ) ^ 2 * (((1 : ℕ) : ℝ) + 1) ^ 2 * (1 : ℝ) ^ 4
          * (1 / (1 / 2 : ℝ) + 1 / (1 - 1 / 2)) :=
  var_htExp_rgcr_le pairGraph (1 / 2) (by norm_num) (by norm_num) 1
    (fun v => (deg_pairGraph v).le) 1 restrictedGrowth_pairGraph (fun _ _ => 1)
    (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩)
    1 (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ => ⟨zero_le_one, le_rfl⟩)

end ExperimentLib.Witness.UganderYin

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Witness.UganderYin

@[deprecated (since := "2026-12-13")] alias thm_4_3_treat_witness := expProb_rgcr_treat_ge_path3
@[deprecated (since := "2026-12-13")] alias thm_4_3_control_witness := expProb_rgcr_control_ge_path3
@[deprecated (since := "2026-12-13")] alias thm_4_7_witness := var_hatY_rgcr_le_growth_pair
@[deprecated (since := "2026-12-13")] alias thm_4_8_witness := var_htExp_rgcr_le_pair

end ExperimentLib.Witness.UganderYin
