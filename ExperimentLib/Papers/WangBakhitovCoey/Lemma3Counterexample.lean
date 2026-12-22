/-
Wang, Bakhitov & Coey (arXiv:2410.09267v2), Lemma 3 as printed. Theorem 2 (c) bounds `|w_ar|`, not
`w_ar`, so `∑_r w_ar u_ar` can be arbitrarily close to `0` without vanishing. The estimator is then
defined, and Lemma 3's bound `|μ̂_a| ≤ M W_h |R_a|/(p²(1 − p) W_l)` fails
(`Lemma3CE.bound_counterexample`). `abs_muA_le` proves the bound with (c) in the signed form.
-/
module

public import ExperimentLib.Papers.WangBakhitovCoey.Consistency

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace WangBakhitovCoey

open Bipartite (ind ind_true ind_false)

/-! ### Lemma 3 as printed -/

namespace Lemma3CE

/-- Every edge exists under every assignment. -/
def E : Unit → Fin 3 → (Fin 3 → Bool) → Bool := fun _ _ _ => true
/-- The anchor graph: everything. -/
def G : Unit → Fin 3 → Bool := fun _ _ => true
/-- Weights `w = (1, −1.01, 1)/3`. -/
noncomputable def w : Unit → Fin 3 → ℝ := fun _ r => if r = 1 then -(101 / 300) else 1 / 3
/-- Instrument weights `u = (1, 1, 0)`. -/
def u : Unit → Fin 3 → ℝ := fun _ r => if r = 2 then 0 else 1

/-- **Lemma 3 as printed fails where the estimator is defined.** One analysis unit, three
randomization units, every edge always present, `w = (1, −1.01, 1)/3`, `u = (1, 1, 0)`, `α = 0`,
`β = 1`, `p = 1/2`. [Every printed condition of Theorems 1 and 2 holds, with `W_l = 1`,
`W_h = 1.01` and `M = 1`, and `Cov(x_a, z_a) ≠ 0`, but at `T = 𝟏` the summand exceeds
`M W_h |R_a|/(p²(1 − p) W_l)`](goal). -/
theorem bound_counterexample :
    RDriven E ∧ IsAnchor E G ∧ (∀ a r, u a r ≠ 0 → G a r = true) ∧ (∀ a, ∃ r, u a r ≠ 0)
      ∧ (∀ a r, 0 ≤ u a r) ∧ (∀ a, (Rset E a).card = 3)
      ∧ (∀ a r, 1 / 3 ≤ |w a r| ∧ |w a r| ≤ (101 / 100) / 3)
      ∧ (∀ a z, |yLin E w (fun _ => 0) (fun _ => 1) a z| ≤ 1)
      ∧ (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).Cov (xExp E w ()) (zU u ()) ≠ 0
      ∧ 1 * (101 / 100) * 3 / ((1 / 2) ^ 2 * (1 - 1 / 2) * 1)
        < |muA (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)) (1 / 2) E G w u (fun _ => 0)
            (fun _ => 1) () one| := by
  have hcov : (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).Cov (xExp E w ()) (zU u ())
      = -(1 / 1200) := by
    rw [cov_x_zU_anchor (G := G) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) _ _ w u
      (fun _ _ _ => rfl) ()]
    simp [w, u, Fin.sum_univ_three]
    norm_num
  have hEz : (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).E (zU u ()) = 1 := by
    unfold zU
    rw [FiniteDesign.E_sum]
    simp only [FiniteDesign.E_const_mul, bern_E_ind]
    simp [u, Fin.sum_univ_three]
    norm_num
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ => ⟨0, by simp [u]⟩,
    fun _ r => ?_, fun _ => ?_, fun _ r => ?_, fun _ z => ?_, ?_, ?_⟩
  · unfold u; split_ifs <;> norm_num
  · simp [Rset, E]
  · unfold w; split_ifs <;> constructor <;> norm_num [abs_of_pos, abs_of_neg]
  · simp only [yLin, xExp, E, w, Fin.sum_univ_three]
    cases z 0 <;> cases z 1 <;> cases z 2 <;> norm_num [abs_le]
  · rw [hcov]; norm_num
  · have hval : muA (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)) (1 / 2) E G w u (fun _ => 0)
        (fun _ => 1) () one = -(3267 / 25) := by
      unfold muA betaHat
      rw [hcov, hEz]
      simp [yLin, xExp, zU, WHat, cAnchor, E, G, w, u, one, Fin.sum_univ_three]
      norm_num
    rw [hval]
    norm_num [abs_of_neg]

end Lemma3CE

end WangBakhitovCoey
end ExperimentLib
