/-
Non-vacuity witnesses for Wang, Samii, Chang & Aronow (arXiv:2010.13599v5). See
`docs/notes/wang-samii-chang-aronow-proof-check.md`.

* `witness_tendsto_cdf_std_htEst`: `N = n + 1` nodes, `p = 1/2`, circle average `μᵢ = Zᵢ` (no
  interference). The outcomes are bounded by `1`, each node shares an interfering node only with
  itself (`c = 1`), and `N·Var(τ̂_HT) = 1`, so every hypothesis of Proposition 2 holds with
  `σ_min = 1`.
* `witness_var_htEst_two_node`: the two-node schedule of the Proposition 6 counterexample with
  `B(i) = {i}`
  satisfies the hypotheses of the corrected bound, which gives `9/2 ≤ 5`.
-/
module

public import ExperimentLib.Papers.WangSamiiChangAronow.CLT

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.UnknownInterference

namespace ExperimentLib
namespace WangSamiiChangAronow
namespace Witness

attribute [local instance low] Classical.propDecidable

/-- Circle average equal to the node's own treatment: `μᵢ(z) = 1{zᵢ = 1}`. -/
def ownY (n : ℕ) : Fin (n + 1) → (Fin (n + 1) → Bool) → ℝ := fun i z => if z i then 1 else 0

/-- [With own-treatment outcomes, a node shares an interfering node only with itself](goal). -/
theorem ownY_interfDep {n : ℕ} {i j : Fin (n + 1)} (h : InterfDep (ownY n) i j) : i = j := by
  obtain ⟨ℓ, hi, hj⟩ := h
  have key : ∀ k, Interferes (ownY n) ℓ k → ℓ = k := by
    intro k hk
    rcases hk with hk | ⟨z, hz⟩
    · exact hk
    · by_contra hne
      apply hz
      simp only [ownY, Function.update_of_ne (Ne.symm hne)]
  exact (key i hi).symm.trans (key j hj)

/-- [`N · Var(τ̂_HT) = 1`](goal) for own-treatment outcomes at `p = 1/2` with [`N = n + 1`
nodes](hyp:n). -/
theorem ownY_var (n : ℕ) :
    (bd (U := Fin (n + 1)) (1 / 2) (by norm_num) (by norm_num)).Var
      (fun z => Real.sqrt ((n : ℝ) + 1) * htEst (fun _ => 1 / 2) (ownY n) z) = 1 := by
  have hN : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hpt : (fun z : Fin (n + 1) → Bool => ∑ i, htSummand (fun _ => (1 / 2 : ℝ)) (ownY n) i z)
      = fun z => ∑ i, (fun (_ : Fin (n + 1)) (b : Bool) => if b then (2 : ℝ) else 0) i (z i) := by
    funext z
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [htSummand, ownY]
    cases z i <;> norm_num
  rw [FiniteDesign.Var_const_mul, htEst_eq_mul_sum, FiniteDesign.Var_const_mul, hpt,
    var_sum_coord (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (fun (_ : Fin (n + 1)) (b : Bool) => if b then (2 : ℝ) else 0)]
  simp only [ite_true, Bool.false_eq_true, ite_false, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  push_cast
  field_simp
  ring

/-- **Non-vacuity of Proposition 2.** For own-treatment circle averages at `p = 1/2`: [the node
counts are `n + 1`, the outcomes are bounded by `1`, each node has at most one partner `j` with
`s_ij = 1`, and `sd(√N τ̂_HT) ≥ 1`; so the standardized HT estimator is asymptotically
normal](goal). -/
theorem witness_tendsto_cdf_std_htEst :
    (∀ n, Fintype.card (Fin (n + 1)) = n + 1)
      ∧ (∀ n i z, |ownY n i z| ≤ 1)
      ∧ (∀ n (i : Fin (n + 1)), (univ.filter (fun j => InterfDep (ownY n) i j)).card ≤ 1)
      ∧ (∀ n : ℕ, (1 : ℝ) ≤ Real.sqrt ((bd (U := Fin (n + 1)) (1 / 2) (by norm_num)
          (by norm_num)).Var (fun z => Real.sqrt ((n : ℝ) + 1)
            * htEst (fun _ => 1 / 2) (ownY n) z)))
      ∧ ∀ x : ℝ, Filter.Tendsto (fun n => (bd (U := Fin (n + 1)) (1 / 2) (by norm_num)
          (by norm_num)).Pr (fun ω =>
            (htEst (fun _ => 1 / 2) (ownY n) ω
              - EATE (bd (U := Fin (n + 1)) (1 / 2) (by norm_num) (by norm_num)) (ownY n))
              / Real.sqrt ((bd (U := Fin (n + 1)) (1 / 2) (by norm_num) (by norm_num)).Var
                (htEst (fun _ => 1 / 2) (ownY n))) ≤ x))
          Filter.atTop (nhds (ProbabilityTheory.stdNormalCDF x)) := by
  have hcard : ∀ n, Fintype.card (Fin (n + 1)) = n + 1 := fun n => Fintype.card_fin _
  have hY : ∀ n i z, |ownY n i z| ≤ 1 := fun n i z => by
    simp only [ownY]; split_ifs <;> norm_num
  have hc : ∀ n (i : Fin (n + 1)), (univ.filter (fun j => InterfDep (ownY n) i j)).card ≤ 1 :=
    fun n i => by
      refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_singleton i).le
      exact Finset.mem_singleton.mpr (ownY_interfDep (Finset.mem_filter.mp hj).2).symm
  have hσ : ∀ n : ℕ, (1 : ℝ) ≤ Real.sqrt ((bd (U := Fin (n + 1)) (1 / 2) (by norm_num)
      (by norm_num)).Var (fun z => Real.sqrt ((n : ℝ) + 1) * htEst (fun _ => 1 / 2) (ownY n) z)) :=
    fun n => by rw [ownY_var, Real.sqrt_one]
  exact ⟨hcard, hY, hc, hσ, tendsto_cdf_std_htEst (U := fun n => Fin (n + 1)) hcard (by norm_num)
    (by norm_num) ownY 1 hY 1 hc 1 one_pos (Filter.Eventually.of_forall hσ)⟩

/-- [The two-node schedule `twoNodeY` reads only each node's own coin, so a node shares an
interfering node only with itself](goal). -/
theorem eq_of_interfDep_twoNodeY {i j : Fin 2} (h : InterfDep twoNodeY i j) : i = j := by
  obtain ⟨ℓ, hi, hj⟩ := h
  have key : ∀ k, Interferes twoNodeY ℓ k → ℓ = k := by
    intro k hk
    rcases hk with hk | ⟨z, hz⟩
    · exact hk
    · by_contra hne
      apply hz
      simp only [twoNodeY, Function.update_of_ne (Ne.symm hne)]
  exact (key i hi).symm.trans (key j hj)

/-- **Non-vacuity of Proposition 6 (corrected).** For the two-node schedule `twoNodeY` at `p = 1/2`
with `B(i) = {i}` and `m₁ = m₀ = 0` (the arm means): [the neighborhoods are symmetric and contain
every dependent node, and the corrected bound gives `Var = 9/2 ≤ 5`](goal). The printed bound
is `2` (`printedVbar_counterexample`). -/
theorem witness_var_htEst_two_node :
    (∀ i j : Fin 2, j ∈ ({i} : Finset (Fin 2)) → i ∈ ({j} : Finset (Fin 2)))
      ∧ (∀ i j : Fin 2, InterfDep twoNodeY i j → j ∈ ({i} : Finset (Fin 2)))
      ∧ (bd (U := Fin 2) (1 / 2) (by norm_num) (by norm_num)).Var
          (htEst (fun _ => 1 / 2) (shiftY twoNodeY 0 0)) = 9 / 2
      ∧ (bd (U := Fin 2) (1 / 2) (by norm_num) (by norm_num)).Var
          (htEst (fun _ => 1 / 2) (shiftY twoNodeY 0 0))
        ≤ (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 2, (1 : ℝ) *
          ((bd (U := Fin 2) (1 / 2) (by norm_num) (by norm_num)).E
              (fun z => (twoNodeY i (Function.update z i true) - 0) ^ 2) / (1 / 2)
            + (bd (U := Fin 2) (1 / 2) (by norm_num) (by norm_num)).E
              (fun z => (twoNodeY i (Function.update z i false) - 0) ^ 2) / (1 - 1 / 2))
      ∧ (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 2, (1 : ℝ) *
          ((bd (U := Fin 2) (1 / 2) (by norm_num) (by norm_num)).E
              (fun z => (twoNodeY i (Function.update z i true) - 0) ^ 2) / (1 / 2)
            + (bd (U := Fin 2) (1 / 2) (by norm_num) (by norm_num)).E
              (fun z => (twoNodeY i (Function.update z i false) - 0) ^ 2) / (1 - 1 / 2)) = 5 := by
  have hsymm : ∀ i j : Fin 2, j ∈ ({i} : Finset (Fin 2)) → i ∈ ({j} : Finset (Fin 2)) :=
    fun i j h => by rw [Finset.mem_singleton] at h ⊢; exact h.symm
  have hB : ∀ i j : Fin 2, InterfDep twoNodeY i j → j ∈ ({i} : Finset (Fin 2)) :=
    fun i j h => Finset.mem_singleton.mpr (eq_of_interfDep_twoNodeY h).symm
  have h := var_htEst_shiftY_le (U := Fin 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) twoNodeY
    (fun i => {i}) hsymm hB 0 0
  have hc : ∀ i : Fin 2, (({i} : Finset (Fin 2)).card : ℝ) = 1 := fun i => by simp
  simp only [hc, Fintype.card_fin, Nat.cast_ofNat] at h
  exact ⟨hsymm, hB, printedVbar_counterexample.1, h, printedVbar_counterexample.2.2⟩

end Witness
end WangSamiiChangAronow
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.WangSamiiChangAronow.Witness

@[deprecated (since := "2026-12-13")] alias witness_prop2 := witness_tendsto_cdf_std_htEst
@[deprecated (since := "2026-12-13")] alias witness_prop6 := witness_var_htEst_two_node
@[deprecated (since := "2026-12-13")] alias p6y_interfDep := eq_of_interfDep_twoNodeY

end ExperimentLib.WangSamiiChangAronow.Witness
