/-
Vacuity sweep (M15): the graph hypotheses of Propositions 4.2 and 4.4 (a 3-net clustering of a
`d`-regular graph with restricted growth `κ`) have a model with edges. See
`docs/notes/vacuity-sweep.md`.

The model is the single edge `pairGraph` on two units: it is `1`-regular, every ball of radius
`r ≥ 1` is the whole graph, so it has restricted growth `κ = 1`, and `ThreeNet.exists_` gives a
3-net clustering `N2`. Outcomes are the constant `1`, which every exposure mapping specifies
properly, and thresholds are the degree.

* `restrictedGrowth_pairGraph`, `deg_pairGraph` (`Core/PairGraphBall`): the restricted-growth and
  regularity hypotheses.
* `witness_card_clusSet_le`, `witness_var_htExp_threeNet_le`: the two propositions on this model.
-/
module

public import ExperimentLib.Papers.UganderKarrerBackstromKleinberg.Ugander
public import ExperimentLib.Papers.UganderKarrerBackstromKleinberg.UganderGrowth
public import ExperimentLib.Core.PairGraphBall
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Witness.Ugander

/-- A [3-net clustering](goal) of the single edge. -/
noncomputable def N2 : ThreeNet pairGraph := Classical.choice (ThreeNet.exists_ pairGraph)

/-- **`card_clusSet_le_pow_three` is not vacuous** (single edge, `κ = 1`, `d = 1`). -/
theorem witness_card_clusSet_le (w : Fin 2) :
    ((clusSet pairGraph N2.assign w).card : ℝ) ≤ 1 ^ 3 :=
  card_clusSet_le_pow_three N2 restrictedGrowth_pairGraph 1 deg_pairGraph w

/-- **`var_htExp_threeNet_le` is not vacuous** (single edge, `κ = 1`, `d = 1`, `p = 1/2`, thresholds
equal to the degree, outcomes `≡ 1`, `Y_M = 1`). -/
theorem witness_var_htExp_threeNet_le :
    (design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)).Var
        (htExp (design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)) (lift N2.assign)
          (threshExp pairGraph (fun _ => 1) true) (threshExp pairGraph (fun _ => 1) false)
          fun _ _ => 1)
      ≤ (1 : ℝ) ^ 2 / (Fintype.card (Fin 2) : ℝ) *
          (((1 / 2 : ℝ) ^ (-((1 : ℝ) ^ 3)) - 1)
            + (1 : ℝ) ^ 5 * (((1 : ℕ) : ℝ) + 1) * ((1 / 2 : ℝ) ^ (-2 * (1 : ℝ) ^ 3 - 1) - 1))
        + (1 : ℝ) ^ 2 / (Fintype.card (Fin 2) : ℝ) *
          (((1 - 1 / 2 : ℝ) ^ (-((1 : ℝ) ^ 3)) - 1)
            + (1 : ℝ) ^ 5 * (((1 : ℕ) : ℝ) + 1) * ((1 - 1 / 2 : ℝ) ^ (-2 * (1 : ℝ) ^ 3 - 1) - 1))
        + 2 * (1 : ℝ) ^ 2 / (Fintype.card (Fin 2) : ℝ) * ((1 : ℝ) ^ 5 * (((1 : ℕ) : ℝ) + 1) + 1) :=
  var_htExp_threeNet_le N2 restrictedGrowth_pairGraph 1 deg_pairGraph (1 / 2) (by norm_num)
    (by norm_num) (fun _ => 1) (fun _ => 1) (fun i => by rw [deg_pairGraph]; norm_num)
    (fun i => by rw [deg_pairGraph]; norm_num)
    (fun _ _ => 1) (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) 1 (fun _ => ⟨zero_le_one, le_rfl⟩)
    (fun _ => ⟨zero_le_one, le_rfl⟩)

end ExperimentLib.Witness.Ugander

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Witness.Ugander

@[deprecated (since := "2026-12-13")] alias ugander_prop_4_2_witness := witness_card_clusSet_le
@[deprecated (since := "2026-12-13")]
alias ugander_prop_4_4_witness := witness_var_htExp_threeNet_le
@[deprecated (since := "2026-12-13")] alias deg_pair := ExperimentLib.deg_pairGraph
@[deprecated (since := "2026-12-13")] alias ball_pair := ExperimentLib.ball_pairGraph
@[deprecated (since := "2026-12-13")] alias rg_pair := ExperimentLib.restrictedGrowth_pairGraph

end ExperimentLib.Witness.Ugander
