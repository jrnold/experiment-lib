/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4): satisfiability witnesses that apply Lemma
`bern_interp_bound` and Lemma `gen_var_bound` to concrete models, with every hypothesis
discharged.

* `bern_interp_model`: `abs_wt_le` on the nodes `x_t = t` with `T = 1` and gap `Δ = 1`.
* `gen_var_model`: `var_est_le_cov` on `WitnessCRD`'s two-stage model (three units, counts
  `(0, 1, 2)`, `Y_0 = z_0`, `Y_1 = z_1`, `Y_2 = 0`, `N i = {i}`, degree `β = 1`), with the
  covariance bound `B = β²/n = 1/3` from `abs_cov_mono_disjoint_le`.
* `gen_var_general`: `var_genEst_le` on the same model with weights `α_{i,t} = (−1)^{i + t}`, which
  are not interpolation weights, standard Gaussian noise, `B₁ = 1`, and `B₂ = 1/3`.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.WitnessCRD
public import ExperimentLib.Papers.CortezEichhornYu.GeneralVariance

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory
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
      (κ3.abs_cov_mono_disjoint_le κ3_le (β := 1) hSS' hS hS' ht ht').trans_eq
        (by norm_num))

/-- **Lemma `gen_var_bound` in general:** weights `α_{i,t} = (−1)^{i + t}` that vary across units,
the counts `(0, 1, 2)` on three units, standard Gaussian noise, `B₁ = 1`, `B₂ = 1/3`. The bound is
`1 · 3² · 1 · (1/3 · 1 + 1/3) + 3 · 1 · 1/3 = 7`. -/
theorem gen_var_general :
    Var[fun p => genEst M3 (fun (i : Fin 3) (t : Fin (2 + 1)) => (-1 : ℝ) ^ ((i : ℕ) + (t : ℕ)))
        (fun t => treat t p.1) (fun k => (Noise.gaussian (Fin 3 × Fin (2 + 1)) 1).ε k p.2);
        joint (κ3.design (Fin 3) κ3_le) (Noise.gaussian (Fin 3 × Fin (2 + 1)) 1)] ≤ 7 := by
  refine (var_genEst_le (κ3.design (Fin 3) κ3_le) (fun t s => treat t s) M3 (T := 2)
    (Noise.gaussian (Fin 3 × Fin (2 + 1)) 1)
    (α := fun i t => (-1 : ℝ) ^ ((i : ℕ) + (t : ℕ))) (a := 1)
    (fun i t => by simp) M3_supported M3_degree (B₁ := 1) (B₂ := 1 / 3)
    (fun t _ t' _ S S' _ _ _ => abs_cov_mono_le _ S S' _ _)
    (fun t ht t' ht' S S' hSS' hS hS' =>
      (κ3.abs_cov_mono_disjoint_le κ3_le (β := 1) hSS' hS hS' ht ht').trans_eq (by norm_num))
    N3_indeg N3_outdeg M3_absSum_le).trans_eq ?_
  have h : (Noise.gaussian (Fin 3 × Fin (2 + 1)) 1).σ2 = 1 := by simp [Noise.gaussian]
  rw [h]
  norm_num

end WitnessApplied

end CortezEichhornYu
