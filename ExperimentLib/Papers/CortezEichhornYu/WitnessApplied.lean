/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4): satisfiability witnesses that apply Lemma
`bern_interp_bound` and Lemma `gen_var_bound` to concrete models, with every hypothesis
discharged.

* `bern_interp_model`: `abs_wt_le` on the nodes `x_t = t` with `T = 1` and gap `Δ = 1`.
* `gen_var_model`: `var_est_le_cov` on `WitnessCRD`'s two-stage model (three units, counts
  `(0, 1, 2)`, `Y_0 = z_0`, `Y_1 = z_1`, `Y_2 = 0`, `N i = {i}`, degree `β = 1`), with the
  covariance bound `B = β²/(n − β + 1) = 1/3` from `abs_cov_mono_disjoint_le`.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.WitnessCRD

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace CortezEichhornYu

namespace WitnessApplied

open WitnessCRD

/-- **Lemma `bern_interp_bound` on the nodes `x_t = t`, `T = 1`, `Δ = 1`:**
`|w_t| ≤ 2/1¹` for `t ≤ 1`. -/
theorem bern_interp_model : ∀ t ≤ 1, |wt (fun t : ℕ => (t : ℝ)) 1 t| ≤ 2 / (1 : ℝ) ^ 1 :=
  fun _ ht => abs_wt_le one_pos (fun t _ => by push_cast; exact le_rfl)
    (fun t _ => Nat.cast_nonneg t) (fun t ht => by exact_mod_cast ht) ht

/-- **Lemma `gen_var_bound` on the two-stage CRD model** `M3` under the counts `(0, 1, 2)` on
three units, with covariance bound `B = 1/3`. -/
theorem gen_var_model :
    (κ3.design (Fin 3) κ3_le).Var (fun s => est M3
        (fun t => (κ3.k t : ℝ) / Fintype.card (Fin 3)) 2 (fun t => treat t s))
      ≤ (1 / (Fintype.card (Fin 3) : ℝ)) ^ 2 *
          (∑ t ∈ range (2 + 1), |wt (fun t => (κ3.k t : ℝ) / Fintype.card (Fin 3)) 2 t|) ^ 2 *
          ∑ i, ∑ i', overlapB N3 (1 / 3) i i' * M3.absSum i * M3.absSum i' :=
  var_est_le_cov (κ3.design (Fin 3) κ3_le) (fun t s => treat t s) M3
    (fun t => (κ3.k t : ℝ) / Fintype.card (Fin 3)) 2 M3_supported M3_degree (by norm_num)
    (fun t ht t' ht' S S' hSS' hS hS' =>
      (κ3.abs_cov_mono_disjoint_le κ3_le (β := 1) (by simp) hSS' hS hS' ht ht').trans_eq
        (by norm_num))

end WitnessApplied

end CortezEichhornYu
