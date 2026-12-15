/-
Vacuity sweep (M36, Peng, Ye & Zheng, differences-in-neighbors): the hypotheses of the main M36
theorems have models in which the conclusions say something. See
`docs/notes/differences-in-neighbors-proof-check.md`.

* **The triangle** `k3` (every unit has two neighbors) with the extremal outcome
  `tightOutcome k3 ε`: it satisfies neighborhood interference and `|Δⱼₖ fᵢᵇ| ≤ |ε|`
  (`tight_smooth`), so `dn_bias_le_d_sq` applies (`dn_bias_le_d_sq_witness`), and the bias is
  exactly `((1 − p)² + p²) ε`, nonzero for `ε ≠ 0` (`dn_bias_k3`).
* **Singleton clusters on the triangle**: every unit has cut degree `2` (`k3_cut_id`), and the
  hypotheses of `dnCluster_bias_le_cut_sq` hold for the extremal outcome
  (`dnCluster_bias_witness`).
* **The corrected HT estimator** is unbiased for the same outcome (`htClosed_witness`).
* **The CLT** (`dn_clt_witness`): `n + 1` units, no edges, `yᵢ = zᵢ`. Then `d = 0`,
  `(d + 1)¹⁴/(n + 1) → 0`, and `Var(√(n+1) DN) = (1 − p)/p` at every `n` (`var_sqrt_dn_empty`).

Limits: the CLT witness has no interference; it shows the hypotheses are jointly satisfiable, not
that they hold with growing degree.
-/
module

public import ExperimentLib.Papers.DifferencesInNeighbors.DifferencesInNeighborsCLT
@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased
open ExperimentLib.DiffNbrs

namespace ExperimentLib.Witness.DifferencesInNeighbors

/-- The [triangle](goal): three units, each adjacent to the other two. -/
def k3 : Graph (Fin 3) where
  N i := univ.erase i
  symm i j := by simp [ne_comm]
  irrefl i := by simp

lemma k3_card (i : Fin 3) : (k3.N i).card = 2 := by
  simp [k3]

/-- The extremal outcome has second differences of size `|ε|` on every neighbor pair, on any
[graph](hyp:G). -/
lemma tight_smooth {U : Type*} [DecidableEq U] (G : Graph U) (ε : ℝ) :
    ∀ i b, ∀ j ∈ G.N i, ∀ k ∈ G.N i, j ≠ k → ∀ z,
      |sdiff (condOut (tightOutcome G ε) i b) j k z| ≤ |ε| := by
  intro i b j hj k hk hjk z
  rw [sdiff_tight G ε i b hj hk hjk]
  cases b <;> simp

/-- **`dn_bias_le_d_sq` is not vacuous** (the triangle, `d = 2`). -/
theorem dn_bias_le_d_sq_witness {p : ℝ} (hp0' : 0 < p) (hp1' : p < 1) (ε : ℝ) :
    |gate (tightOutcome k3 ε) - (bern (Fin 3) p hp0'.le hp1'.le).E (dn k3 p (tightOutcome k3 ε))|
      ≤ (2 : ℕ) ^ 2 * |ε| :=
  dn_bias_le_d_sq hp0'.le hp1'.le hp0' hp1' k3 _ (tightOutcome_nbr k3 ε) 2
    (fun i => (k3_card i).le) |ε| (abs_nonneg ε) (tight_smooth k3 ε)

/-- On the triangle the bias of DN for the extremal outcome is exactly `((1 − p)² + p²) ε`. -/
theorem dn_bias_k3 {p : ℝ} (hp0' : 0 < p) (hp1' : p < 1) (ε : ℝ) :
    gate (tightOutcome k3 ε) - (bern (Fin 3) p hp0'.le hp1'.le).E (dn k3 p (tightOutcome k3 ε))
      = ((1 - p) ^ 2 + p ^ 2) * ε := by
  rw [dn_bias_tight hp0'.le hp1'.le hp0' hp1' k3 ε]
  simp only [k3_card, Fin.sum_univ_three, Fintype.card_fin]
  ring

lemma k3_cut_id (i : Fin 3) : k3.cut id i = 2 := by
  fin_cases i <;> decide

/-- **`dnCluster_bias_le_cut_sq` is not vacuous**: singleton clusters on the triangle, where every
unit has cut degree `2`. -/
theorem dnCluster_bias_witness {p : ℝ} (hp0' : 0 < p) (hp1' : p < 1) (ε : ℝ) :
    |gate (tightOutcome k3 ε) - (bern (Fin 3) p hp0'.le hp1'.le).E
        (dnCluster (id : Fin 3 → Fin 3) p (tightOutcome k3 ε) (nbrClusters k3 id))|
      ≤ (1 / (Fintype.card (Fin 3) : ℝ)) * ∑ i, ((k3.cut id i : ℝ) ^ 2 * |ε|) :=
  dnCluster_bias_le_cut_sq hp0'.le hp1'.le hp0' hp1' k3 id _ (tightOutcome_nbr k3 ε)
    (fun _ => |ε|) (fun _ => abs_nonneg ε) (tight_smooth k3 ε)

/-- **`htClosed_unbiased` is not vacuous**: the extremal outcome on the triangle. -/
theorem htClosed_witness {p : ℝ} (hp0' : 0 < p) (hp1' : p < 1) (ε : ℝ) :
    (bern (Fin 3) p hp0'.le hp1'.le).E (htClosed k3 p (tightOutcome k3 ε))
      = gate (tightOutcome k3 ε) :=
  htClosed_unbiased hp0'.le hp1'.le hp0' hp1' k3 _ (tightOutcome_nbr k3 ε)

/-! ### The CLT -/

/-- The [graph with no edges](goal) on [a finite set of units](hyp:U). -/
def emptyG (U : Type*) [DecidableEq U] : Graph U where
  N _ := ∅
  symm _ _ := by simp
  irrefl _ := by simp

lemma ownOutcome_nbr (U : Type*) [DecidableEq U] :
    NbrInterference (emptyG U) ownOutcome := by
  intro i z z' h
  simp [ownOutcome, h i (Or.inl rfl)]

/-- Without edges and with `yᵢ = zᵢ`, `Var(√N · DN) = (1 − p)/p`. -/
lemma var_sqrt_dn_empty {p : ℝ} (hp0' : 0 < p) (hp1' : p < 1) (U : Type*) [Fintype U]
    [DecidableEq U] [Nonempty U] :
    (bern U p hp0'.le hp1'.le).Var
        (fun z => Real.sqrt (Fintype.card U : ℝ) * dn (emptyG U) p ownOutcome z)
      = (1 - p) / p := by
  set D := bern U p hp0'.le hp1'.le
  have hN : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hp : p ≠ 0 := hp0'.ne'
  have hterm : ∀ i z, dnTerm (emptyG U) p ownOutcome i z = (if z i then 1 / p else 0) * 1 := by
    intro i z
    simp only [dnTerm, dnWeight, emptyG, Finset.sum_empty, mul_zero, add_zero, ownOutcome, eta]
    cases z i <;> simp
  have hvar1 : ∀ i, D.Var (dnTerm (emptyG U) p ownOutcome i) = (1 - p) / p := by
    intro i
    rw [FiniteDesign.Var_congr _ (hterm i), FiniteDesign.Var_eq]
    have h2 : ∀ z : U → Bool, ((if z i then 1 / p else 0) * (1 : ℝ)) ^ 2
        = (if z i then 1 / p ^ 2 else 0) * 1 := by
      intro z; cases z i <;> simp
    rw [FiniteDesign.E_congr _ h2, E_bool_mul hp0'.le hp1'.le, E_bool_mul hp0'.le hp1'.le]
    simp
    field_simp
  have hcov : ∀ i j, i ≠ j →
      D.Cov (dnTerm (emptyG U) p ownOutcome i) (dnTerm (emptyG U) p ownOutcome j) = 0 := by
    intro i j hij
    refine cov_dnTerm_eq_zero hp0'.le hp1'.le (emptyG U) _ (ownOutcome_nbr U) ?_
    simp [closedNbhd, emptyG, hij]
  rw [FiniteDesign.Var_const_mul, Real.sq_sqrt hN.le, var_dn_eq_sum_cov]
  have hrow : ∀ i, ∑ j, D.Cov (dnTerm (emptyG U) p ownOutcome i) (dnTerm (emptyG U) p ownOutcome j)
      = (1 - p) / p := by
    intro i
    rw [Finset.sum_eq_single i (fun j _ hji => hcov i j (Ne.symm hji)) (by simp),
      FiniteDesign.Cov_self, hvar1]
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **`dn_clt` is not vacuous**: `n + 1` units without edges, `yᵢ = zᵢ`, `d = 0`,
`σ_min = √((1 − p)/p)`. -/
theorem dn_clt_witness {p : ℝ} (hp0' : 0 < p) (hp1' : p < 1) :
    ∀ x : ℝ, Tendsto (fun n => (bern (Fin (n + 1)) p hp0'.le hp1'.le).Pr (fun ω =>
      (dn (emptyG (Fin (n + 1))) p ownOutcome ω
          - (bern (Fin (n + 1)) p hp0'.le hp1'.le).E (dn (emptyG (Fin (n + 1))) p ownOutcome))
        / Real.sqrt ((bern (Fin (n + 1)) p hp0'.le hp1'.le).Var
            (dn (emptyG (Fin (n + 1))) p ownOutcome)) ≤ x))
      atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  refine dn_clt hp0' hp1' (U := fun n => Fin (n + 1)) (fun n => Fintype.card_fin _)
    (fun n => emptyG (Fin (n + 1))) (fun _ => ownOutcome) (fun n => ownOutcome_nbr _) 1
    (fun n i z => by unfold ownOutcome; split_ifs <;> simp) (fun _ => 0)
    (fun n i => by simp [emptyG]) ?_ (Real.sqrt ((1 - p) / p))
    (Real.sqrt_pos.mpr (div_pos (by linarith) hp0')) (fun n => ?_)
  · simp only [Nat.cast_zero, zero_add, one_pow]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · have h := var_sqrt_dn_empty hp0' hp1' (Fin (n + 1))
    rw [Fintype.card_fin] at h
    push_cast at h
    rw [h]
