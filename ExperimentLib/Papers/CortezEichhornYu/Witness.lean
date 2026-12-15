/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4): the hypotheses of the main theorems are satisfiable.

The witness has two units, `T = 1`, the schedule `p = (0, 1/2)` (gap `Δ = 1/2`), the direct-effect
model `Y_i(z) = z_i` (degree `β = 1`, network `N i = {i}`, `d_in = d_out = 1`, `Y = 1`), a TTE of
1 and a positive network constant, Rademacher noise with `σ² = 1`, and the staggered CRD with
counts `(0, 1)`. Each theorem below instantiates a main theorem on it.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.ExtraPoints
public import ExperimentLib.Papers.CortezEichhornYu.CRD
public import ExperimentLib.Papers.CortezEichhornYu.Asymptotic

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace CortezEichhornYu

namespace Witness

/-- The schedule `p = (0, 1/2, 1/2, …)`. -/
noncomputable def P : Schedule 1 where
  p t := if t = 0 then 0 else 1 / 2
  p0 := by simp
  p_mono a b h := by
    simp only
    split_ifs with ha hb hb <;> first | (exfalso; omega) | norm_num
  pT := by norm_num

lemma P_p0 : P.p 0 = 0 := rfl
lemma P_p1 : P.p 1 = 1 / 2 := rfl

lemma distinct : Distinct P.p 1 := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  simp only [P] at hab
  interval_cases a <;> interval_cases b <;> first | rfl | norm_num at hab

lemma gap : ∀ t < 1, P.p t + 1 / 2 ≤ P.p (t + 1) := by
  intro t ht
  obtain rfl : t = 0 := by omega
  simp [P]

/-- The direct-effect model `Y_i(z) = z_i` on two units. -/
def M : Model (Fin 2) where
  c i S := if S = {i} then 1 else 0

/-- The network `N i = {i}`. -/
def N : Fin 2 → Finset (Fin 2) := fun i => {i}

lemma degree : M.HasDegree 1 := by
  intro i S h
  simp only [M]
  split_ifs with hS
  · subst hS; simp at h
  · rfl

lemma supported : M.Supported N := by
  intro i S h
  simp only [M] at h
  split_ifs at h with hS
  · subst hS; exact le_rfl
  · exact absurd rfl h

lemma indeg : ∀ i, (N i).card ≤ 1 := by intro i; simp [N]

lemma outdeg : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ 1 := by decide

lemma absSum_le : ∀ i, M.absSum i ≤ 1 := by
  intro i
  simp [Model.absSum, M, apply_ite, Finset.sum_ite_eq']

lemma direct_eq (j : Fin 2) : M.direct j = 1 := by
  simp [Model.direct, M, Finset.singleton_inj]

lemma networkConst_pos : 0 < ∑ j, M.direct j ^ 2 := by
  simp [direct_eq]

/-- The model has TTE 1. -/
theorem tte_eq : M.tte = 1 := by
  simp [Model.tte, Model.Y, M, mono, Finset.sum_ite_eq', ite_mul]

/-- Rademacher noise: `±1` with probability `1/2` each. -/
noncomputable def ν : Noise Bool where
  η := { p := fun _ => 1 / 2, p_nonneg := fun _ => by norm_num, p_sum := by norm_num }
  e b := if b then 1 else -1
  σ2 := 1
  mean := by simp [FiniteDesign.E]
  var := by
    simp only [FiniteDesign.Var, FiniteDesign.E, Fintype.univ_bool]
    norm_num

/-- The CRD counts `k = (0, 1, 1, …)`. -/
def κ : Counts 1 where
  k t := if t = 0 then 0 else 1
  k_mono a b h := by
    simp only
    split_ifs <;> omega

lemma κ_le : κ.k 1 ≤ Fintype.card (Fin 2) := by simp [κ]

lemma κ_distinct : Distinct (fun t => (κ.k t : ℝ) / Fintype.card (Fin 2)) 1 := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  simp only [κ, Fintype.card_fin] at hab
  interval_cases a <;> interval_cases b <;> first | rfl | norm_num at hab

theorem unbiased : (P.design (Fin 2)).E (fun s => est M P.p 1 (fun t => treat t s)) = M.tte :=
  unbiased_bernoulli P distinct M degree le_rfl

theorem variance :
    (P.design (Fin 2)).Var (fun s => est M P.p 1 (fun t => treat t s))
      ≤ 4 * (((1 : ℕ) : ℝ) + 1) ^ 2 * ((1 : ℕ) * (1 : ℕ)) * 1 ^ 2
        / ((Fintype.card (Fin 2) : ℝ) * (1 / 2) ^ (2 * 1)) :=
  var_bernoulli_le P (by norm_num) gap M supported indeg outdeg absSum_le

theorem unbiased_obs :
    (joint (P.design (Fin 2)) ν 1).E
        (fun sε => estObs M P.p 1 (fun t => treat t sε.1) ν.e sε.2) = M.tte :=
  unbiased_bernoulli_obs ν P distinct M degree le_rfl

theorem variance_obs :
    (joint (P.design (Fin 2)) ν 1).Var
        (fun sε => estObs M P.p 1 (fun t => treat t sε.1) ν.e sε.2)
      ≤ 4 * (((1 : ℕ) : ℝ) + 1) ^ 2 * ((1 : ℕ) * (1 : ℕ)) * 1 ^ 2
          / ((Fintype.card (Fin 2) : ℝ) * (1 / 2) ^ (2 * 1))
        + 4 * (((1 : ℕ) : ℝ) + 1) * ν.σ2 / ((Fintype.card (Fin 2) : ℝ) * (1 / 2) ^ (2 * 1)) :=
  var_bernoulli_obs_le ν P (by norm_num) gap M supported indeg outdeg absSum_le (by simp [ν])

theorem linear_exact :
    (P.design (Fin 2)).Var (fun s => est M P.p 1 (fun t => treat t s))
      = (1 - P.p 1) / ((Fintype.card (Fin 2) : ℝ) ^ 2 * P.p 1) * ∑ j, M.direct j ^ 2 :=
  Schedule.var_linear_bernoulli_eq P P_p0 (by rw [P_p1]; norm_num) M degree

theorem extra_points {α : ℕ → ℝ} (hsum : ∑ t ∈ range (1 + 1), α t = 0)
    (hlin : ∑ t ∈ range (1 + 1), α t * P.p t = 1) :
    (P.design (Fin 2)).Var (fun s => estW M P.endpoint 1 (fun t => treat t s))
      ≤ (P.design (Fin 2)).Var (fun s => estW M α 1 (fun t => treat t s)) :=
  P.extra_points_dont_help M degree le_rfl (by rw [P_p0, P_p1]; norm_num) hsum hlin

theorem extra_points_unique' {α : ℕ → ℝ} (hsum : ∑ t ∈ range (1 + 1), α t = 0)
    (hlin : ∑ t ∈ range (1 + 1), α t * P.p t = 1) :
    (P.design (Fin 2)).Var (fun s => estW M α 1 (fun t => treat t s))
        = (P.design (Fin 2)).Var (fun s => estW M P.endpoint 1 (fun t => treat t s))
      ↔ ∀ t ≤ 1, α t = P.endpoint t :=
  P.extra_points_unique M degree le_rfl
    (fun t ht => by obtain rfl : t = 0 := by omega
                    rw [P_p0, zero_add, P_p1]; norm_num)
    networkConst_pos hsum hlin

theorem unbiased_crd' :
    (κ.design (Fin 2) κ_le).E
        (fun s => est M (fun t => (κ.k t : ℝ) / Fintype.card (Fin 2)) 1 (fun t => treat t s))
      = M.tte :=
  unbiased_crd κ κ_le κ_distinct M degree le_rfl

end Witness

end CortezEichhornYu
