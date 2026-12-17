/-
M13 (audit): the hypotheses of `expHat_clt` and `sigmaHat_consistent` are satisfiable.

As first stated, both theorems assumed non-degeneracy `σmin ≤ sd(kₙ ∑ Xᵢ)` for **every** `n`.
With `n` units at stage `n` the stage-0 sum is empty, so `hσ 0` forces `σmin ≤ 0`,
contradicting `0 < σmin`: the hypotheses were inconsistent and the theorems vacuous. They now
assume non-degeneracy only for all large `n` (Leung's `liminf σₙ > 0`).

This file checks that the repaired hypotheses have a model. Units are `Fin n`; each is its own
cluster and watches only itself (`Γᵢ = {i}`); `Mₙ = n + 1`; the outcome is the unit's own
treatment, `Yᵢ(d) = 1[dᵢ]`. Then `Zᵢ = 1[zᵢ]/p` depends on cluster `i` only, the remainder is
zero, `Var(Zᵢ) = (1−p)/p`, and `Var(kₙ ∑ Zᵢ) = ((n+1)/n)(1−p)/p ≥ (1−p)/p` for `n ≥ 1`.

* `expHat_clt_witness`, `sigmaHat_consistent_witness`: the two theorems applied to this model,
  with every hypothesis discharged.
-/
module

public import ExperimentLib.Papers.Leung2022.LeungVarEst
@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.LeungWitness

/-- The [witness outcome](goal) `Yᵢ(d) = 1[dᵢ]`: no interference. -/
noncomputable def wμ (n : ℕ) (i : Fin n) (d : Fin n → Bool) : ℝ := if d i then 1 else 0

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

lemma expZ_w (n : ℕ) (i : Fin n) (z : Fin n → Bool) :
    expZ p (fun j => j) (fun j => {j}) (wμ n) i z = if z i then 1 / p else 0 := by
  unfold expZ T1 T0 lift wμ
  cases h : z i <;> simp [h]

lemma condZ_w (n : ℕ) (i : Fin n) (z : Fin n → Bool) :
    condZ p hp0 hp1 (fun j => j) (fun j => {j}) (wμ n) i z
      = expZ p (fun j => j) (fun j => {j}) (wμ n) i z := by
  unfold condZ condAvg
  have : (fun z' => expZ p (fun j => j) (fun j => {j}) (wμ n) i (merge {i} z z'))
      = fun _ => expZ p (fun j => j) (fun j => {j}) (wμ n) i z := by
    funext z'
    rw [expZ_w, expZ_w]
    simp [merge]
  rw [this, FiniteDesign.E_const]

lemma remZ_w (n : ℕ) (i : Fin n) (z : Fin n → Bool) :
    remZ p hp0 hp1 (fun j => j) (fun j => {j}) (wμ n) i z = 0 := by
  unfold remZ; rw [condZ_w]; ring

lemma E_coord (n : ℕ) (i : Fin n) (v : Bool → ℝ) :
    (design (C := Fin n) p hp0.le hp1.le).E (fun z => v (z i)) = p * v true + (1 - p)
    * v false := by
  have h := E_prod_coords (C := Fin n) p hp0.le hp1.le (fun c b => if c = i then v b else 1)
  have e : (fun z : Fin n → Bool => ∏ c, (fun c b => if c = i then v b else 1) c (z c))
      = fun z => v (z i) := by
    funext z; simp
  rw [e] at h
  rw [h, Finset.prod_congr rfl (g := fun x => if x = i then p * v true + (1 - p) * v false else 1)
    (fun x _ => by split_ifs <;> ring)]
  simp

lemma var_Z_w (n : ℕ) (i : Fin n) :
    (design (C := Fin n) p hp0.le hp1.le).Var (expZ p (fun j => j) (fun j => {j}) (wμ n) i)
      = (1 - p) / p := by
  have hf : expZ p (fun j => j) (fun j => {j}) (wμ n) i
      = fun z => (fun b : Bool => if b then 1 / p else 0) (z i) := by
    funext z; rw [expZ_w]
  have hE : (design (C := Fin n) p hp0.le hp1.le).E (expZ p (fun j => j) (fun j => {j}) (wμ n) i)
      = 1 := by
    rw [hf, E_coord p hp0 hp1 n i (fun b => if b then 1 / p else 0)]; simp; field_simp
  unfold FiniteDesign.Var
  rw [hE, hf]
  rw [E_coord p hp0 hp1 n i (fun b => ((if b then 1 / p else 0) - 1) ^ 2)]
  simp
  field_simp
  ring

lemma dep_w (n : ℕ) (i : Fin n) (z z' : Fin n → Bool) (h : ∀ c ∈ ({i} : Finset (Fin n)), z c = z' c)
    :
    expZ p (fun j => j) (fun j => {j}) (wμ n) i z
      = expZ p (fun j => j) (fun j => {j}) (wμ n) i z' := by
  rw [expZ_w, expZ_w, h i (Finset.mem_singleton_self i)]

lemma cov_Z_w (n : ℕ) (i j : Fin n) :
    (design (C := Fin n) p hp0.le hp1.le).Cov (expZ p (fun j => j) (fun j => {j}) (wμ n) i)
      (expZ p (fun j => j) (fun j => {j}) (wμ n) j) = if i = j then (1 - p) / p else 0 := by
  split_ifs with h
  · subst h; rw [FiniteDesign.Cov_self, var_Z_w p hp0 hp1]
  · have hd : Disjoint ({i} : Finset (Fin n)) {j} := Finset.disjoint_singleton.mpr h
    unfold design clusterDesign bernoulliDesign
    exact FiniteDesign.Cov_prod_disjoint_zero _ _ _ hd _ _ (dep_w p n i) (dep_w p n j)

lemma var_sum_w (n : ℕ) (k : ℝ) :
    (design (C := Fin n) p hp0.le hp1.le).Var
      (fun z => k * ∑ i, condZ p hp0 hp1 (fun j => j) (fun j => {j}) (wμ n) i z)
      = k ^ 2 * (n * ((1 - p) / p)) := by
  simp only [condZ_w]
  rw [FiniteDesign.Var_const_mul]
  have : (fun z => ∑ i, expZ p (fun j => j) (fun j => {j}) (wμ n) i z)
      = fun z => ∑ i ∈ Finset.univ, (1 : ℝ) * expZ p (fun j => j) (fun j => {j}) (wμ n) i z := by
    simp
  rw [this, FiniteDesign.Var_linear_comb]
  simp only [one_mul, cov_Z_w p hp0 hp1, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The variance bound in the witness: `Var(kₙ ∑ Xᵢ) ≥ (1−p)/p` for `n ≥ 1`. -/
lemma var_ge_w (n : ℕ) (hn : 1 ≤ n) :
    (1 - p) / p ≤ (design (C := Fin n) p hp0.le hp1.le).Var
      (fun z => Real.sqrt ((n : ℝ) + 1) / n *
        ∑ i, condZ p hp0 hp1 (fun j => j) (fun j => {j}) (wμ n) i z) := by
  rw [var_sum_w p hp0 hp1]
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hv : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp0.le
  rw [div_pow, Real.sq_sqrt (by positivity)]
  have : (((n : ℝ) + 1) / (n : ℝ) ^ 2) * (n * ((1 - p) / p)) = ((n + 1) / n) * ((1 - p) / p) := by
    field_simp
  rw [this]
  have : (1 : ℝ) ≤ (n + 1) / n := by rw [le_div_iff₀ (by linarith)]; linarith
  nlinarith

lemma hdeg_w (n : ℕ) (i : Fin n) :
    ((Finset.univ.filter fun j => ¬ Disjoint ({i} : Finset (Fin n)) {j}).card : ℝ)
      ≤ 2 * n / ((n : ℝ) + 1) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact i.elim0
  have : (Finset.univ.filter fun j => ¬ Disjoint ({i} : Finset (Fin n)) {j}) = {i} := by
    ext j; simp [eq_comm]
  rw [this, Finset.card_singleton, Nat.cast_one, le_div_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma sum_depA_w (n : ℕ) (i : Fin n) :
    ∑ j, depA (fun j : Fin n => ({j} : Finset (Fin n))) i j ≤ 2 * n / ((n : ℝ) + 1) := by
  refine le_trans (le_of_eq ?_) (hdeg_w n i)
  unfold depA
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma hσ_w :
    ∀ᶠ n in atTop, Real.sqrt ((1 - p) / p) ≤ Real.sqrt
      ((design (C := Fin n) p hp0.le hp1.le).Var
        (fun z => Real.sqrt ((n : ℝ) + 1) / n *
          ∑ i, condZ p hp0 hp1 (fun j => j) (fun j => {j}) (wμ n) i z)) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact Real.sqrt_le_sqrt (var_ge_w p hp0 hp1 n hn)

lemma hstep1_w :
    Tendsto (fun n : ℕ => (design (C := Fin n) p hp0.le hp1.le).Var
      (fun z => Real.sqrt ((n : ℝ) + 1) / n *
        ∑ i, remZ p hp0 hp1 (fun j => j) (fun j => {j}) (wμ n) i z)) atTop (𝓝 0) := by
  simp only [remZ_w, Finset.sum_const_zero, mul_zero]
  have : ∀ n : ℕ, (design (C := Fin n) p hp0.le hp1.le).Var (fun _ => (0 : ℝ)) = 0 := fun n => by
    simp [FiniteDesign.Var]
  simp only [this]
  exact tendsto_const_nhds

lemma hM_w : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

lemma hY_w (n : ℕ) (k : Fin n) (d : Fin n → Bool) : |wμ n k d| ≤ 1 := by
  unfold wμ; split_ifs <;> simp

/-- **`expHat_clt` is not vacuous.** Its hypotheses hold for the witness model, so its
conclusion is a genuine CLT there. -/
theorem expHat_clt_witness (x : ℝ) :
    Tendsto (fun n => (design (C := Fin n) p hp0.le hp1.le).Pr (fun z =>
      Real.sqrt ((n : ℝ) + 1) * (expHat p (fun j => j) (fun j => {j}) (wμ n) z
          - (design (C := Fin n) p hp0.le hp1.le).E (expHat p (fun j => j) (fun j => {j}) (wμ n)))
        / Real.sqrt ((design (C := Fin n) p hp0.le hp1.le).Var
            (fun z => Real.sqrt ((n : ℝ) + 1) * expHat p (fun j => j) (fun j => {j}) (wμ n) z))
          ≤ x))
      atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) :=
  expHat_clt (U := fun n => Fin n) (C := fun n => Fin n) p hp0 hp1 (fun _ j => j)
    (fun _ j => {j}) wμ (fun n => Fintype.card_fin n) (fun _ i => Finset.mem_singleton_self i)
    (fun _ i => by simp) 1 zero_le_one hY_w (fun n => (n : ℝ) + 1) hM_w
    (fun n => by positivity) 2 (by norm_num) (fun n i => hdeg_w n i)
    (Real.sqrt ((1 - p) / p)) (Real.sqrt_pos.mpr (div_pos (by linarith) hp0))
    (hσ_w p hp0 hp1) (hstep1_w p hp0 hp1) x

/-- **`sigmaHat_consistent` is not vacuous.** Its hypotheses hold for the witness model (with
`εₙ = 0` and `V = 2(1−p)/p`). -/
theorem sigmaHat_consistent_witness (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => (design (C := Fin n) p hp0.le hp1.le).Pr (fun z =>
      η ≤ |(sigmaHat p (fun j => j) (fun j => {j}) (wμ n) ((n : ℝ) + 1) z
            - biasR p hp0 hp1 (fun j => j) (fun j => {j}) (wμ n) ((n : ℝ) + 1))
          / (design (C := Fin n) p hp0.le hp1.le).Var
              (fun z => Real.sqrt ((n : ℝ) + 1) * expHat p (fun j => j) (fun j => {j}) (wμ n) z)
          - 1|))
      atTop (𝓝 0) := by
  have hv : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp0.le
  refine sigmaHat_consistent (U := fun n => Fin n) (C := fun n => Fin n) p hp0 hp1 (fun _ j => j)
    (fun _ j => {j}) wμ (fun n => Fintype.card_fin n) (fun _ i => by simp) 1 zero_le_one hY_w
    (fun n => (n : ℝ) + 1) hM_w (fun n => by positivity) 2 (by norm_num)
    (fun n i => sum_depA_w n i)
    (Real.sqrt ((1 - p) / p)) (Real.sqrt_pos.mpr (div_pos (by linarith) hp0))
    (hσ_w p hp0 hp1) (hstep1_w p hp0 hp1) (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds
    (fun n i z => by rw [remZ_w, abs_zero]) (2 * ((1 - p) / p)) (by positivity) (fun n => ?_)
    η hη
  simp only [cov_Z_w p hp0 hp1, abs_ite, abs_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_of_nonneg hv]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast h0
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn (mul_nonneg hv (by linarith : (0 : ℝ) ≤ n))]

end ExperimentLib.LeungWitness

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LeungWitness

@[deprecated (since := "2026-12-13")] alias leung_theorem3_witness := expHat_clt_witness
@[deprecated (since := "2026-12-13")] alias leung_theorem4_witness := sigmaHat_consistent_witness

end ExperimentLib.LeungWitness
