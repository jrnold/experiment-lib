/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4): witnesses for the general case and for the
asymptotic results.

* `Deg2`: three units, degree `β = 2`, `T = 3 > β`, the schedule `p = (1/5, 2/5, 3/5, 4/5)`
  with `p_0 > 0` and gap `Δ = 1/5`, and the model `Y_i(z) = z_i + z_i z_{i+1}` (indices mod 3),
  which has nonzero pair coefficients. It instantiates `unbiased_bernoulli` and
  `var_bernoulli_le` in the case of finding 1 (neither `p_0 = 0` nor `T = β`).
* `Seq`: the direct-effect model `Y_i(z) = z_i` on any population (an edgeless network,
  `d_in = d_out = 1`, `Y = 1`). It instantiates `tail_bernoulli` and `tail_bernoulli_obs` on
  two units, and `consistent_bernoulli` along the populations `Fin (k + 1)`, where
  `d_in d_out / n = 1/(k + 1) → 0`.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.Witness
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

namespace Deg2

/-- The schedule `p_t = min(t + 1, 4)/5`, so `p = (1/5, 2/5, 3/5, 4/5)` on stages `0, …, 3`. -/
noncomputable def P : Schedule 3 where
  p t := (min (t + 1) 4 : ℕ) / 5
  p0 := by positivity
  p_mono a b h := by
    simp only
    have : min (a + 1) 4 ≤ min (b + 1) 4 := by omega
    gcongr
  pT := by norm_num

lemma p_eq {t : ℕ} (ht : t ≤ 3) : P.p t = ((t : ℝ) + 1) / 5 := by
  change ((min (t + 1) 4 : ℕ) : ℝ) / 5 = _
  rw [min_eq_left (by omega)]
  push_cast; ring

lemma p0_pos : 0 < P.p 0 := by rw [p_eq (by norm_num)]; norm_num

lemma distinct : Distinct P.p 3 := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  rw [p_eq (by omega), p_eq (by omega)] at hab
  have : (a : ℝ) = b := by linarith
  exact_mod_cast this

lemma gap : ∀ t < 3, P.p t + 1 / 5 ≤ P.p (t + 1) := by
  intro t ht
  rw [p_eq (by omega), p_eq (by omega)]
  push_cast; linarith

/-- The terms of `Y_i`: `{i}` and the pair `{i, i + 1}`. -/
def term (i : Fin 3) (S : Finset (Fin 3)) : Prop := S = {i} ∨ S = {i, i + 1}

instance (i : Fin 3) (S : Finset (Fin 3)) : Decidable (term i S) := by
  unfold term; infer_instance

/-- The model `Y_i(z) = z_i + z_i z_{i+1}`. -/
def M : Model (Fin 3) where
  c i S := if term i S then 1 else 0

/-- The network `N i = {i, i + 1}`. -/
def N : Fin 3 → Finset (Fin 3) := fun i => {i, i + 1}

lemma pair_coef : M.c 0 {0, 1} = 1 := by
  have : term 0 {0, 1} := by decide
  simp [M, this]

lemma term_card : ∀ i S, term i S → S.card ≤ 2 := by decide

lemma term_sub : ∀ i S, term i S → S ⊆ N i := by decide

lemma degree : M.HasDegree 2 := by
  intro i S h
  have : ¬ term i S := fun ht => by have := term_card i S ht; omega
  simp [M, this]

lemma supported : M.Supported N := by
  intro i S h
  by_cases ht : term i S
  · exact term_sub i S ht
  · simp [M, ht] at h

lemma indeg : ∀ i, (N i).card ≤ 2 := by decide

lemma outdeg : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ 2 := by decide

lemma card_terms : ∀ i, (univ.filter fun S => term i S).card = 2 := by decide

lemma absSum_le : ∀ i, M.absSum i ≤ 2 := by
  intro i
  have h : M.absSum i = ∑ S, if term i S then (1 : ℝ) else 0 := by
    unfold Model.absSum
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases ht : term i S <;> simp [M, ht]
  rw [h, Finset.sum_boole, card_terms]
  norm_num

/-- **Theorem `thm:ga_bern_var`, unbiasedness, in the general case:** `β = 2 < T = 3`,
`p_0 = 1/5 > 0`. -/
theorem unbiased : (P.design (Fin 3)).E (fun s => est M P.p 3 (fun t => treat t s)) = M.tte :=
  unbiased_bernoulli P distinct M degree (by norm_num)

/-- **Theorem `thm:ga_bern_var`, variance bound, in the general case.** -/
theorem variance :
    (P.design (Fin 3)).Var (fun s => est M P.p 3 (fun t => treat t s))
      ≤ 4 * (((3 : ℕ) : ℝ) + 1) ^ 2 * ((2 : ℕ) * (2 : ℕ)) * 2 ^ 2
        / ((Fintype.card (Fin 3) : ℝ) * (1 / 5) ^ (2 * 3)) :=
  var_bernoulli_le P (by norm_num) gap M supported indeg outdeg absSum_le

end Deg2

namespace Seq

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The direct-effect model `Y_i(z) = z_i` on any population. -/
def M (U : Type*) [DecidableEq U] : Model U where
  c i S := if S = {i} then 1 else 0

omit [Fintype U] in
lemma degree : (M U).HasDegree 1 := by
  intro i S h
  simp only [M]
  split_ifs with hS
  · subst hS; simp at h
  · rfl

omit [Fintype U] in
lemma supported : (M U).Supported (fun i => {i}) := by
  intro i S h
  simp only [M] at h
  split_ifs at h with hS
  · subst hS; exact le_rfl
  · exact absurd rfl h

omit [Fintype U] [DecidableEq U] in
lemma indeg : ∀ i : U, ({i} : Finset U).card ≤ 1 := by intro i; simp

lemma outdeg : ∀ j : U, (univ.filter fun i => j ∈ ({i} : Finset U)).card ≤ 1 := by
  intro j
  have : (univ.filter fun i => j ∈ ({i} : Finset U)) = {j} := by
    ext i; simp [eq_comm]
  rw [this, Finset.card_singleton]

lemma absSum_le : ∀ i, (M U).absSum i ≤ 1 := by
  intro i
  simp [Model.absSum, M, apply_ite, Finset.sum_ite_eq']

open Classical in
/-- `tail_bernoulli` on two units: the hypotheses are satisfiable. -/
theorem tail :
    (Witness.P.design (Fin 2)).Pr
        (fun s => 1 ≤ |est (M (Fin 2)) Witness.P.p 1 (fun t => treat t s) - (M (Fin 2)).tte|)
      ≤ 4 * (((1 : ℕ) : ℝ) + 1) ^ 2 * ((1 : ℕ) * (1 : ℕ)) * 1 ^ 2
          / ((Fintype.card (Fin 2) : ℝ) * (1 / 2) ^ (2 * 1)) / 1 ^ 2 :=
  tail_bernoulli Witness.P Witness.distinct (by norm_num) Witness.gap (M (Fin 2)) degree le_rfl
    supported indeg outdeg absSum_le one_pos

open Classical in
/-- `tail_bernoulli_obs` on two units with Rademacher noise. -/
theorem tail_obs :
    (joint (Witness.P.design (Fin 2)) Witness.ν 1).Pr
        (fun sε => 1 ≤ |estObs (M (Fin 2)) Witness.P.p 1 (fun t => treat t sε.1) Witness.ν.e sε.2
          - (M (Fin 2)).tte|)
      ≤ (4 * (((1 : ℕ) : ℝ) + 1) ^ 2 * ((1 : ℕ) * (1 : ℕ)) * 1 ^ 2
            / ((Fintype.card (Fin 2) : ℝ) * (1 / 2) ^ (2 * 1))
          + 4 * (((1 : ℕ) : ℝ) + 1) * Witness.ν.σ2
            / ((Fintype.card (Fin 2) : ℝ) * (1 / 2) ^ (2 * 1))) / 1 ^ 2 :=
  tail_bernoulli_obs Witness.ν Witness.P Witness.distinct (by norm_num) Witness.gap (M (Fin 2))
    degree le_rfl supported indeg outdeg absSum_le (by simp [Witness.ν]) one_pos

lemma rate : Tendsto (fun k : ℕ => (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) / Fintype.card (Fin (k + 1)))
    atTop (𝓝 0) := by
  simpa [Fintype.card_fin] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

open Classical in
/-- `consistent_bernoulli` along the populations `Fin (k + 1)` (edgeless networks). -/
theorem consistent {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (Witness.P.design (Fin (k + 1))).Pr
        (fun s => ε ≤ |est (M (Fin (k + 1))) Witness.P.p 1 (fun t => treat t s)
          - (M (Fin (k + 1))).tte|)) atTop (𝓝 0) :=
  consistent_bernoulli Witness.P Witness.distinct (by norm_num) Witness.gap
    (fun k => M (Fin (k + 1))) (fun _ => degree) le_rfl (fun k i => {i}) (fun _ => supported)
    (fun _ => 1) (fun _ => 1) (fun _ => indeg) (fun _ => outdeg) (fun _ => absSum_le) rate hε

end Seq

end CortezEichhornYu
