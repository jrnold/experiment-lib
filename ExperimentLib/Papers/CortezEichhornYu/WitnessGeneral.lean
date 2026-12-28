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
  `d_in d_out / n = 1/(k + 1) → 0`. With Gaussian noise it instantiates `consistent_bernoulli_obs`
  and `consistent_crd_obs` along `Fin (2k + 2)`, and the two theorems of `GrowingDegree.lean` with
  `k + 1` stages on `size k` units.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.Witness
public import ExperimentLib.Papers.CortezEichhornYu.GrowingDegree
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open scoped BigOperators Topology
open Finset Filter MeasureTheory ProbabilityTheory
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

/-- `tail_bernoulli_obs` on two units with standard Gaussian noise. -/
theorem tail_obs :
    (joint (Witness.P.design (Fin 2)) Witness.ν).real
        {p | 1 ≤ |estObs (M (Fin 2)) Witness.P.p 1 (fun t => treat t p.1)
          (fun k => Witness.ν.ε k p.2) - (M (Fin 2)).tte|}
      ≤ (4 * (((1 : ℕ) : ℝ) + 1) ^ 2 * ((1 : ℕ) * (1 : ℕ)) * 1 ^ 2
            / ((Fintype.card (Fin 2) : ℝ) * (1 / 2) ^ (2 * 1))
          + 4 * (((1 : ℕ) : ℝ) + 1) * Witness.ν.σ2
            / ((Fintype.card (Fin 2) : ℝ) * (1 / 2) ^ (2 * 1))) / 1 ^ 2 :=
  tail_bernoulli_obs Witness.ν Witness.P Witness.distinct (by norm_num) Witness.gap (M (Fin 2))
    degree le_rfl supported indeg outdeg absSum_le one_pos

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

/-- Standard Gaussian noise on `Fin (2k + 2)`. -/
noncomputable def ν (k : ℕ) :
    Noise (Fin (2 * k + 2) × Fin (1 + 1)) (Fin (2 * k + 2) × Fin (1 + 1) → ℝ) :=
  Noise.gaussian _ 1

lemma ν_σ2 (k : ℕ) : (ν k).σ2 ≤ 1 := by simp [ν, Noise.gaussian]

/-- The counts `(0, k + 1)`: half of the `2k + 2` units are treated. -/
def κ (k : ℕ) : Counts 1 where
  k t := if t = 0 then 0 else k + 1
  k_mono a b h := by
    simp only
    split_ifs <;> omega

lemma κ_le (k : ℕ) : (κ k).k 1 ≤ Fintype.card (Fin (2 * k + 2)) := by
  simp [κ]; omega

lemma κ_gap (k : ℕ) : ∀ t < 1,
    ((κ k).k t : ℝ) + 1 / 2 * Fintype.card (Fin (2 * k + 2)) ≤ (κ k).k (t + 1) := by
  intro t ht
  obtain rfl : t = 0 := by omega
  simp only [κ, Fintype.card_fin, ↓reduceIte, zero_add, one_ne_zero]
  push_cast
  linarith

lemma card_tendsto :
    Tendsto (fun k : ℕ => (Fintype.card (Fin (2 * k + 2)) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [Fintype.card_fin]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) k]

lemma rate_two : Tendsto (fun k : ℕ => (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))
    / Fintype.card (Fin (2 * k + 2))) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (Fintype.card (Fin (2 * k + 2)) : ℝ)⁻¹) atTop (𝓝 0) :=
    card_tendsto.inv_tendsto_atTop
  simpa only [Nat.cast_one, mul_one, one_div] using h

/-- `consistent_bernoulli_obs` along `Fin (2k + 2)` with Gaussian noise. -/
theorem consistent_obs {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (joint (Witness.P.design (Fin (2 * k + 2))) (ν k)).real
        {p | ε ≤ |estObs (M (Fin (2 * k + 2))) Witness.P.p 1 (fun t => treat t p.1)
          (fun l => (ν k).ε l p.2) - (M (Fin (2 * k + 2))).tte|}) atTop (𝓝 0) :=
  consistent_bernoulli_obs ν ν_σ2 Witness.P Witness.distinct (by norm_num) Witness.gap
    (fun k => M (Fin (2 * k + 2))) (fun _ => degree) le_rfl (fun k i => {i}) (fun _ => supported)
    (fun _ => 1) (fun _ => 1) (fun _ => indeg) (fun _ => outdeg) (fun _ => absSum_le)
    card_tendsto rate_two hε

/-- `consistent_crd_obs` along `Fin (2k + 2)` with half of the units treated and Gaussian noise. -/
theorem consistent_crd {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (joint ((κ k).design (Fin (2 * k + 2)) (κ_le k)) (ν k)).real
        {p | ε ≤ |estObs (M (Fin (2 * k + 2)))
          (fun t => ((κ k).k t : ℝ) / Fintype.card (Fin (2 * k + 2))) 1 (fun t => treat t p.1)
          (fun l => (ν k).ε l p.2) - (M (Fin (2 * k + 2))).tte|}) atTop (𝓝 0) :=
  consistent_crd_obs ν ν_σ2 κ κ_le (c := 1 / 2) (by norm_num) κ_gap
    (fun k => M (Fin (2 * k + 2))) (fun _ => degree) le_rfl (fun k i => {i}) (fun _ => supported)
    (fun _ => 1) (fun _ => 1) (fun _ => indeg) (fun _ => outdeg) (fun _ => absSum_le)
    card_tendsto rate_two hε

/-! ### A growing degree

`growing_bernoulli` and `growing_crd` apply `GrowingDegree.lean` with `T = d = k + 1` stages on
`n = 2 (k + 1) 2^{(k + 1)²}` units, so `log n ≥ (k + 1)² log 2` and `d = o(log n)` while the number
of stages is unbounded. The model is still the direct-effect model. -/

/-- The population size `n = 2 (k + 1) 2^{(k + 1)²}`. -/
def size (k : ℕ) : ℕ := 2 * ((k + 1) * 2 ^ (k + 1) ^ 2)

instance (k : ℕ) : Nonempty (Fin (size k)) :=
  ⟨⟨0, by unfold size; positivity⟩⟩

/-- The probabilities `p_t = min(t, k + 1)/(2(k + 1))`, ending at `1/2`. -/
noncomputable def PG (k : ℕ) : Schedule (k + 1) where
  p t := (min t (k + 1) : ℕ) * (1 / (2 * ((k : ℝ) + 1)))
  p0 := by positivity
  p_mono a b h := by
    simp only
    have : min a (k + 1) ≤ min b (k + 1) := by omega
    gcongr
  pT := by
    rw [min_self, mul_one_div, div_le_one (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]

lemma PG_eq (k : ℕ) : ∀ t ≤ k + 1, (PG k).p t = t * (1 / (2 * ((k : ℝ) + 1))) := by
  intro t ht
  change ((min t (k + 1) : ℕ) : ℝ) * _ = _
  rw [min_eq_left ht]

lemma PG_last (k : ℕ) : 1 / 2 ≤ (PG k).p (k + 1) := by
  rw [PG_eq k _ le_rfl]
  refine le_of_eq ?_
  push_cast
  field_simp

/-- The counts `k_t = min(t, k + 1) 2^{(k + 1)²}`, ending at `n/2`. -/
def κG (k : ℕ) : Counts (k + 1) where
  k t := min t (k + 1) * 2 ^ (k + 1) ^ 2
  k_mono a b h := Nat.mul_le_mul_right _ (by omega)

lemma κG_le (k : ℕ) : (κG k).k (k + 1) ≤ Fintype.card (Fin (size k)) := by
  rw [Fintype.card_fin]
  simp only [κG, min_self, size]
  omega

lemma κG_last (k : ℕ) :
    1 / 2 * (Fintype.card (Fin (size k)) : ℝ) ≤ (κG k).k (k + 1) := by
  rw [Fintype.card_fin]
  simp only [κG, min_self, size]
  push_cast
  linarith

/-- Standard Gaussian noise on `Fin (size k)` with `k + 2` measurements. -/
noncomputable def νG (k : ℕ) :
    Noise (Fin (size k) × Fin (k + 1 + 1)) (Fin (size k) × Fin (k + 1 + 1) → ℝ) :=
  Noise.gaussian _ 1

lemma νG_σ2 (k : ℕ) : (νG k).σ2 ≤ 1 := by simp [νG, Noise.gaussian]

lemma pow_le_size (k : ℕ) : 2 ^ (k + 1) ^ 2 ≤ size k := by
  unfold size
  nlinarith [Nat.one_le_two_pow (n := (k + 1) ^ 2), Nat.zero_le k]

lemma size_tendsto : Tendsto (fun k : ℕ => (Fintype.card (Fin (size k)) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [Fintype.card_fin]
  have h1 : k ≤ size k := by
    unfold size
    nlinarith [Nat.one_le_two_pow (n := (k + 1) ^ 2), Nat.zero_le k]
  exact_mod_cast h1

lemma size_rate : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)
    / Real.log (Fintype.card (Fin (size k)))) atTop (𝓝 0) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlim : Tendsto (fun k : ℕ => (1 / Real.log 2) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / Real.log 2)
  have hlog : ∀ k : ℕ, ((k : ℝ) + 1) ^ 2 * Real.log 2
      ≤ Real.log (Fintype.card (Fin (size k))) := by
    intro k
    rw [Fintype.card_fin]
    have h : ((2 : ℝ)) ^ ((k + 1) ^ 2) ≤ (size k : ℝ) := by exact_mod_cast pow_le_size k
    calc ((k : ℝ) + 1) ^ 2 * Real.log 2 = Real.log ((2 : ℝ) ^ ((k + 1) ^ 2)) := by
          rw [Real.log_pow]; push_cast; ring
      _ ≤ _ := Real.log_le_log (by positivity) h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun k => ?_)
    (fun k => ?_)
  · exact div_nonneg (Nat.cast_nonneg _) (le_trans (by positivity) (hlog k))
  · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc ((k + 1 : ℕ) : ℝ) / Real.log (Fintype.card (Fin (size k)))
        ≤ ((k + 1 : ℕ) : ℝ) / (((k : ℝ) + 1) ^ 2 * Real.log 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (hlog k)
      _ = _ := by push_cast; field_simp

/-- `variance_tendsto_bernoulli_growing` with `T = d = k + 1`. -/
theorem growing_bernoulli :
    Tendsto (fun k => Var[fun p => estObs (M (Fin (size k))) (PG k).p (k + 1)
        (fun t => treat t p.1) (fun l => (νG k).ε l p.2);
        joint ((PG k).design (Fin (size k))) (νG k)]) atTop (𝓝 0) :=
  variance_tendsto_bernoulli_growing (T := fun k => k + 1) νG νG_σ2 PG PG_eq (c := 1 / 2)
    (by norm_num) PG_last (fun k => M (Fin (size k))) (d := fun k => k + 1) (fun _ => le_rfl)
    (fun k i => {i}) (fun _ => supported) (fun k i => (indeg i).trans (by omega))
    (fun k j => (outdeg j).trans (by omega)) (fun _ => absSum_le) size_tendsto size_rate

/-- `variance_tendsto_crd_growing` with `T = d = k + 1`. -/
theorem growing_crd :
    Tendsto (fun k => Var[fun p => estObs (M (Fin (size k)))
        (fun t => ((κG k).k t : ℝ) / Fintype.card (Fin (size k))) (k + 1)
        (fun t => treat t p.1) (fun l => (νG k).ε l p.2);
        joint ((κG k).design (Fin (size k)) (κG_le k)) (νG k)]) atTop (𝓝 0) :=
  variance_tendsto_crd_growing (T := fun k => k + 1) νG νG_σ2 κG κG_le
    (m := fun k => 2 ^ (k + 1) ^ 2) (fun k t ht => by simp [κG, min_eq_left ht]) (c := 1 / 2)
    (by norm_num) κG_last (fun k => M (Fin (size k))) (d := fun k => k + 1) (fun _ => le_rfl)
    (fun k i S h => degree i S (by omega)) (fun k i => {i}) (fun _ => supported)
    (fun k i => (indeg i).trans (by omega)) (fun k j => (outdeg j).trans (by omega))
    (fun _ => absSum_le) size_tendsto size_rate

end Seq

end CortezEichhornYu
