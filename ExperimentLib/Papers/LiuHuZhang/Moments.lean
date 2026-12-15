/-
Copyright (c) 2026 ExperimentLib contributors. All rights reserved.
-/
module

public import ExperimentLib.Papers.LiuHuZhang.Setting
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Design moments of `(T, ρ)` under ego-cluster randomization

Liu, Hu and Zhang (2026, arXiv:2605.00534), the algebra behind the asymptotic variances of
Theorem 2. Under Assumption 1 the egos are treated independently with probability `1/2`
(`egoDesign`). The regression of `Y` on `(1, T, ρ)` has, after the intercept is partialled out,
the centred sample second-moment matrix of `(T, ρ)` as its Gram matrix. Its design expectation
(to first order) is the matrix `momentMatrix` with entries

* `m_TT = n⁻¹ ∑ E T_i² − (n⁻¹ ∑ E T_i)²`,
* `m_Tρ = n⁻¹ ∑ E T_i ρ_i − (n⁻¹ ∑ E T_i)(n⁻¹ ∑ E ρ_i)`,
* `m_ρρ = n⁻¹ ∑ E ρ_i² − (n⁻¹ ∑ E ρ_i)²`.

With homoskedastic errors independent of `T`, the asymptotic covariance of `√n (β̂ − β, γ̂ − γ)`
is `σ² M⁻¹`. The results here compute `M` exactly and show that the paper's `σ²_{γ,n}` and
`σ²_{τ,n}` are `σ²` times `(M⁻¹)_{ρρ}` and `(1, 1) M⁻¹ (1, 1)ᵀ`. This is not Theorem 2 itself
(the CLT is not formalized), but it confirms its variance formulas.

## Main definitions

* `egoDesign`: independent Bernoulli(1/2) ego assignments.
* `mTT`, `mTrho`, `mrhorho`, `momentMatrix`.

## Main results

* `E_treat`, `E_rho`, `E_treat_mul_rho`, `E_rho_sq`: the unit-level moments.
* `mTT_eq`, `mTrho_eq`, `mrhorho_eq`: `1/4`, `(1 − r̄_n)/4`, `n⁻¹ ∑ ∑_k R_ik² / 4`.
* `det_momentMatrix`: `det M = b_n / 16`.
* `inv_momentMatrix_gamma`: `(M⁻¹)_{ρρ} = 4 / b_n`.
* `inv_momentMatrix_tau`: `(1, 1) M⁻¹ (1, 1)ᵀ = 4 (r̄_n² / b_n + 1)`.

## References

* [liu2026egocluster]
-/

@[expose] public section

set_option linter.unusedSectionVars false

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace LiuHuZhang

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable {G : Graph U} {e : U → C}

/-- Assumption 1's [ego-level design](goal): the ego assignments `T^E_k` are independent
Bernoulli(1/2). -/
noncomputable def egoDesign : FiniteDesign (C → Bool) :=
  clusterDesign (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num)

lemma E_ind (k : C) : (egoDesign (C := C)).E (treatInd k) = 1 / 2 :=
  clusterDesign_E_unitTreatInd (U := C) _ _ _ id k

lemma E_ind_mul (k l : C) :
    (egoDesign (C := C)).E (fun z => treatInd k z * treatInd l z) =
      if k = l then 1 / 2 else 1 / 4 := by
  by_cases h : k = l
  · subst h
    have := clusterDesign_E_unitTreatInd_pair_same (U := C)
      (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num) id (i := k) (j := k) rfl
    simp only [unitTreatInd, id] at this
    rw [ite_eq_left rfl, egoDesign, this]
  · rw [ite_eq_right h]
    have := clusterDesign_E_unitTreatInd_pair_diff (U := C)
      (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num) id (i := k) (j := l) h
    simp only [unitTreatInd, id] at this
    rw [egoDesign, this]; norm_num

/-- `E T_i = 1/2`. -/
theorem E_treat (i : U) : (egoDesign (C := C)).E (fun z => treatInd (e i) z) = 1 / 2 :=
  E_ind (e i)

/-- `E T_i² = 1/2`. -/
theorem E_treat_sq (i : U) :
    (egoDesign (C := C)).E (fun z => treatInd (e i) z * treatInd (e i) z) = 1 / 2 := by
  rw [E_ind_mul, ite_eq_left rfl]

/-- `E ρ_i = 1/2` for a unit with a neighbour. -/
theorem E_rho {i : U} (hi : (G.N i).Nonempty) :
    (egoDesign (C := C)).E (fun z => rho G e z i) = 1 / 2 := by
  simp_rw [rho_eq_sum_R]
  rw [FiniteDesign.E_sum]
  simp_rw [FiniteDesign.E_const_mul, E_ind]
  rw [← Finset.sum_mul, sum_R_eq_one hi]; norm_num

/-- `E T_i ρ_i = (1 − r_i)/2 + r_i/4` for a unit with a neighbour. -/
theorem E_treat_mul_rho {i : U} (hi : (G.N i).Nonempty) :
    (egoDesign (C := C)).E (fun z => treatInd (e i) z * rho G e z i) =
      (1 - lossRate G e i) / 2 + lossRate G e i / 4 := by
  simp_rw [rho_eq_sum_R, Finset.mul_sum]
  rw [FiniteDesign.E_sum]
  have : ∀ k, (egoDesign (C := C)).E (fun z => treatInd (e i) z * (R G e i k * treatInd k z)) =
      R G e i k * (if e i = k then 1 / 2 else 1 / 4) := fun k => by
    rw [← E_ind_mul, ← FiniteDesign.E_const_mul]
    exact FiniteDesign.E_congr _ fun z => by ring
  simp_rw [this]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e i)), ite_eq_left rfl,
    Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk).symm],
    ← Finset.sum_mul, ← lossRate_eq_sum hi, R_self_eq]
  ring

/-- `E ρ_i² = ∑_k R_ik² / 4 + 1/4` for a unit with a neighbour. -/
theorem E_rho_sq {i : U} (hi : (G.N i).Nonempty) :
    (egoDesign (C := C)).E (fun z => rho G e z i * rho G e z i) =
      (∑ k, R G e i k ^ 2) / 4 + 1 / 4 := by
  simp_rw [rho_eq_sum_R, Finset.sum_mul_sum]
  rw [FiniteDesign.E_sum]
  have : ∀ k l, (egoDesign (C := C)).E
      (fun z => R G e i k * treatInd k z * (R G e i l * treatInd l z)) =
      R G e i k * R G e i l * (if k = l then 1 / 2 else 1 / 4) := fun k l => by
    rw [← E_ind_mul, ← FiniteDesign.E_const_mul]
    exact FiniteDesign.E_congr _ fun z => by ring
  simp_rw [FiniteDesign.E_sum, this]
  have hsplit : ∀ k, ∑ l, R G e i k * R G e i l * (if k = l then (1 : ℝ) / 2 else 1 / 4) =
      R G e i k ^ 2 / 4 + R G e i k / 4 := fun k => by
    have : ∑ l, R G e i k * R G e i l * (if k = l then (1 : ℝ) / 2 else 1 / 4) =
        ∑ l, (R G e i k * R G e i l / 4 + if k = l then R G e i k * R G e i l / 4 else 0) :=
      Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
    rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
      ← Finset.sum_div, ← Finset.mul_sum, sum_R_eq_one hi]
    ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, sum_R_eq_one hi]

/-- The unit average `n⁻¹ ∑ᵢ f i`. -/
noncomputable def avg (f : U → ℝ) : ℝ := (1 / (Fintype.card U : ℝ)) * ∑ i, f i

variable (e) in
/-- The [design limit of the centred sample second moment of `T`](goal). -/
noncomputable def mTT : ℝ :=
  avg (fun i => (egoDesign (C := C)).E (fun z => treatInd (e i) z * treatInd (e i) z)) -
    avg (fun i => (egoDesign (C := C)).E (fun z => treatInd (e i) z)) ^ 2

variable (G e) in
/-- The [design limit of the centred sample cross moment of `T` and `ρ`](goal). -/
noncomputable def mTrho : ℝ :=
  avg (fun i => (egoDesign (C := C)).E (fun z => treatInd (e i) z * rho G e z i)) -
    avg (fun i => (egoDesign (C := C)).E (fun z => treatInd (e i) z)) *
      avg (fun i => (egoDesign (C := C)).E (fun z => rho G e z i))

variable (G e) in
/-- The [design limit of the centred sample second moment of `ρ`](goal). -/
noncomputable def mrhorho : ℝ :=
  avg (fun i => (egoDesign (C := C)).E (fun z => rho G e z i * rho G e z i)) -
    avg (fun i => (egoDesign (C := C)).E (fun z => rho G e z i)) ^ 2

variable (G e) in
/-- The [limiting Gram matrix of the regressors `(T, ρ)`](goal) after the intercept is
partialled out; index `0` is `T`, index `1` is `ρ`. -/
noncomputable def momentMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![mTT e, mTrho G e; mTrho G e, mrhorho G e]

lemma avg_const [Nonempty U] (c : ℝ) : avg (fun _ : U => c) = c := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg]

/-- `m_TT = 1/4`. -/
theorem mTT_eq [Nonempty U] : mTT e = 1 / 4 := by
  simp only [mTT, E_treat_sq, E_treat, avg_const]; norm_num

/-- `m_Tρ = (1 − r̄_n)/4`. -/
theorem mTrho_eq [Nonempty U] (hN : ∀ i, (G.N i).Nonempty) : mTrho G e = (1 - rbar G e) / 4 := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mTrho, E_treat, E_rho (hN _), E_treat_mul_rho (hN _), avg, rbar]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
  field_simp
  ring

/-- `m_ρρ = n⁻¹ ∑ᵢ ∑_k R_ik² / 4`. -/
theorem mrhorho_eq [Nonempty U] (hN : ∀ i, (G.N i).Nonempty) :
    mrhorho G e = avg (fun i => ∑ k, R G e i k ^ 2) / 4 := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mrhorho, E_rho (hN _), E_rho_sq (hN _), avg]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_div]
  field_simp
  ring

/-- `n⁻¹ ∑ᵢ ∑_k R_ik² = b_n + (1 − r̄_n)²`. -/
lemma avg_sum_sq_R [Nonempty U] :
    avg (fun i => ∑ k, R G e i k ^ 2) = bN G e + (1 - rbar G e) ^ 2 := by
  have hv := mean_sq_dev_eq (fun i => 1 - lossRate G e i)
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hmean : (1 / (Fintype.card U : ℝ)) * ∑ j, (1 - lossRate G e j) = 1 - rbar G e := by
    simp only [rbar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    field_simp
  have key : ∀ x, (1 - lossRate G e x - (1 - rbar G e)) ^ 2 = (lossRate G e x - rbar G e) ^ 2 :=
    fun x => by ring
  simp only [hmean, key] at hv
  simp only [avg, sum_sq_R_eq, Finset.sum_add_distrib, mul_add, bN]
  linarith

/-- `det M = b_n / 16`: Assumption 4's quantity `b_n` is the determinant of the limiting Gram
matrix, up to the factor 16. -/
theorem det_momentMatrix [Nonempty U] (hN : ∀ i, (G.N i).Nonempty) :
    (momentMatrix G e).det = bN G e / 16 := by
  rw [momentMatrix, Matrix.det_fin_two_of, mTT_eq, mTrho_eq hN, mrhorho_eq hN, avg_sum_sq_R]
  ring

lemma inv_momentMatrix [Nonempty U] (hN : ∀ i, (G.N i).Nonempty) (hb : bN G e ≠ 0) :
    (momentMatrix G e)⁻¹ = (16 / bN G e) •
      !![mrhorho G e, -mTrho G e; -mTrho G e, mTT e] := by
  rw [Matrix.inv_def, det_momentMatrix hN, momentMatrix, Matrix.adjugate_fin_two_of]
  congr 1
  rw [Ring.inverse_eq_inv']
  field_simp

/-- Theorem 2's `σ²_{γ,n} = 4σ²/b_n`: the `ρρ` entry of the inverse limiting Gram matrix is
`4 / b_n`. -/
theorem inv_momentMatrix_gamma [Nonempty U] (hN : ∀ i, (G.N i).Nonempty) (hb : bN G e ≠ 0) :
    (momentMatrix G e)⁻¹ 1 1 = 4 / bN G e := by
  rw [inv_momentMatrix hN hb]
  simp [mTT_eq]
  field_simp
  norm_num

/-- Theorem 2's `σ²_{τ,n} = 4σ²(r̄_n²/b_n + 1)`: for `τ̂ = β̂ + γ̂` the quadratic form
`(1, 1) M⁻¹ (1, 1)ᵀ` is `4 (r̄_n² / b_n + 1)`. -/
theorem inv_momentMatrix_tau [Nonempty U] (hN : ∀ i, (G.N i).Nonempty) (hb : bN G e ≠ 0) :
    (momentMatrix G e)⁻¹ 0 0 + (momentMatrix G e)⁻¹ 0 1 + (momentMatrix G e)⁻¹ 1 0 +
      (momentMatrix G e)⁻¹ 1 1 = 4 * (rbar G e ^ 2 / bN G e + 1) := by
  rw [inv_momentMatrix hN hb]
  simp [mTT_eq, mTrho_eq hN, mrhorho_eq hN, avg_sum_sq_R]
  field_simp
  ring

end LiuHuZhang
end ExperimentLib
