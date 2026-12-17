/-
JRN-670: a non-vacuity witness for the limits of Theorems 5 and 6 of arXiv:2505.20780v2 at the
corrected scale `n/max_b d₂(b)` (`tendsto_Pr_varHat_dev_ge`, `tendsto_Pr_varHatAdj_le_var_sub`).

The population: a perfect matching on `N = 2m` units, `Fin m × Bool`, where `(k, b)` is matched
with `(k, !b)`. Every matched pair has outcome `1` in both directions under every assignment and
all other pairs have outcome `0`; probabilities are `1/2`. Every counterfactual degree is `1`, so
`d₂(b) = d_∞(b) = 1` and the corrected scale is `N`.

There are no triads, so `σ̂²` and `σ̂²(Δ)` are multiples of `∑ₖ 1{z_{k,0} = z_{k,1}}`
(`varHat_matchY`, `varHatAdj_matchY`), a sum of `m` independent indicators. Hence
`Var ≤ m (C/N²)²` and `N² Var ≤ C²/(4m) → 0`, which is the hypothesis of both limits.

This witness is sparse (`d_∞ = 1`). On the complete graph the same hypothesis holds numerically
(`Var(σ̂²)` and `Var(σ̂²(Δ))` stay bounded while the corrected scale is about `1/n`;
`tests/test_exact_li_miao_asymptotic.py`), but that is not proved here.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Papers.LiMiao.LiMiaoRate
public import ExperimentLib.Papers.LiMiao.LiMiaoVarianceLimits
public import ExperimentLib.Core.Design.SaturationDesign

@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Witness
namespace Dyadic

open ExperimentLib.Dyadic

variable {m : ℕ}

/-- The [partner of a unit in the matching](goal): `(k, b) ↦ (k, !b)`. -/
def partner (i : Fin m × Bool) : Fin m × Bool := (i.1, !i.2)

lemma partner_ne (i : Fin m × Bool) : partner i ≠ i := by
  rcases i with ⟨k, b⟩; cases b <;> simp [partner]

lemma eq_partner_comm (i j : Fin m × Bool) : j = partner i ↔ i = partner j := by
  rcases i with ⟨k, b⟩; rcases j with ⟨l, c⟩
  cases b <;> cases c <;> simp [partner, eq_comm]

/-- [Outcome `1` on matched pairs, `0` elsewhere](goal). -/
noncomputable def matchY : PairOut (Fin m × Bool) := fun i j _ _ => if j = partner i then 1 else 0

lemma obsS_matchY (i j : Fin m × Bool) (z : Fin m × Bool → Bool) :
    obsS matchY i j z = if j = partner i then 2 else 0 := by
  unfold obsS matchY
  by_cases h : j = partner i
  · rw [if_pos h, if_pos ((eq_partner_comm i j).mp h), if_pos h]; norm_num
  · rw [if_neg h, if_neg (fun h' => h ((eq_partner_comm i j).mpr h')), if_neg h]; norm_num

/-- [Both units of pair `k` have the same assignment](goal). -/
def eqInd (k : Fin m) (z : Fin m × Bool → Bool) : ℝ := if z (k, false) = z (k, true) then 1 else 0

lemma both_partner (i : Fin m × Bool) (z : Fin m × Bool → Bool) :
    bothT i (partner i) z + bothC i (partner i) z = eqInd i.1 z := by
  rcases i with ⟨k, b⟩
  unfold bothT bothC treatInd eqInd partner
  rcases Bool.eq_false_or_eq_true (z (k, false)) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (z (k, true)) with h2 | h2 <;>
    cases b <;> simp [h1, h2]

lemma nbrD_matchY (i : Fin m × Bool) (b : Bool) : nbrD (matchY (m := m)) i b = 1 := by
  classical
  unfold nbrD
  rw [Finset.card_eq_one]
  refine ⟨partner i, Finset.ext fun j => ?_⟩
  rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
  simp only [matchY, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨-, h | h⟩
    · by_contra hj; exact h (if_neg hj)
    · by_contra hj; exact h (if_neg fun h' => hj ((eq_partner_comm i j).mpr h'))
  · rintro rfl; exact ⟨partner_ne i, Or.inl (by rw [if_pos rfl]; norm_num)⟩

lemma sqDeg_matchY [NeZero m] (b : Bool) : sqDeg (matchY (m := m)) b = 1 := by
  unfold sqDeg
  simp only [nbrD_matchY, Nat.cast_one, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have : (Fintype.card (Fin m × Bool) : ℝ) ≠ 0 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast
    exact mul_ne_zero (NeZero.ne _ |> Nat.cast_ne_zero.mpr) two_ne_zero
  field_simp

/-- Summing a function of `(i, partner i)` over units sums `eqInd` twice per pair. -/
lemma sum_units_eqInd (z : Fin m × Bool → Bool) (c : ℝ) :
    ∑ i : Fin m × Bool, c * (bothT i (partner i) z + bothC i (partner i) z)
      = 2 * c * ∑ k, eqInd k z := by
  simp only [both_partner, Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- [`σ̂²(Δ)` on the matching is `2(32 + 16Δ)/N² ∑ₖ 1{z_{k,0} = z_{k,1}}`](goal). -/
theorem varHatAdj_matchY (Δ : ℝ) (z : Fin m × Bool → Bool) :
    varHatAdj (fun _ => 1 / 2) Δ matchY z
      = 1 / (Fintype.card (Fin m × Bool) : ℝ) ^ 2 * (2 * (32 + 16 * Δ) * ∑ k, eqInd k z) := by
  unfold varHatAdj
  rw [← sum_units_eqInd]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem (partner i) (Finset.mem_erase.mpr ⟨partner_ne i,
    Finset.mem_univ _⟩)]
  · rw [Finset.sum_eq_zero fun k hk => by
      rw [obsS_matchY i k, if_neg (Finset.ne_of_mem_erase hk), mul_zero, mul_zero]]
    rw [obsS_matchY, if_pos rfl]
    ring
  · intro j _ hj
    simp only [obsS_matchY i j, if_neg hj]
    simp

/-- [`σ̂²` on the matching is `64/N² ∑ₖ 1{z_{k,0} = z_{k,1}}`](goal). -/
theorem varHat_matchY (z : Fin m × Bool → Bool) :
    varHat (fun _ => 1 / 2) matchY z
      = 1 / (Fintype.card (Fin m × Bool) : ℝ) ^ 2 * (2 * 32 * ∑ k, eqInd k z) := by
  unfold varHat
  rw [← sum_units_eqInd]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem (partner i) (Finset.mem_erase.mpr ⟨partner_ne i,
    Finset.mem_univ _⟩)]
  · rw [Finset.sum_eq_zero fun k hk => by
      rw [obsS_matchY i k, if_neg (Finset.ne_of_mem_erase hk), mul_zero, mul_zero]]
    rw [obsS_matchY, if_pos rfl]
    ring
  · intro j _ hj
    simp only [obsS_matchY i j, if_neg hj]
    simp

lemma half_pos'' : ∀ _ : Fin m × Bool, (0 : ℝ) < 1 / 2 := fun _ => by norm_num
lemma half_lt_one'' : ∀ _ : Fin m × Bool, (1 / 2 : ℝ) < 1 := fun _ => by norm_num

/-- [`Var(∑ₖ 1{z_{k,0} = z_{k,1}}) ≤ m`](goal): the indicators read disjoint pairs of units. -/
theorem var_sum_eqInd_le :
    (bd (fun _ : Fin m × Bool => (1 / 2 : ℝ)) half_pos'' half_lt_one'').Var
      (fun z => ∑ k, eqInd k z) ≤ m := by
  set D := bd (fun _ : Fin m × Bool => (1 / 2 : ℝ)) half_pos'' half_lt_one''
  have hlin := D.Var_linear_comb (Finset.univ : Finset (Fin m)) (fun _ => 1) eqInd
  simp only [one_mul] at hlin
  rw [hlin]
  have hblock : ∀ k,
      Statistics.DesignBased.ReadsOnly ({(k, false), (k, true)} : Finset (Fin m × Bool))
        (eqInd k) := fun k z z' h => by
    unfold eqInd
    rw [h (k, false) (by simp), h (k, true) (by simp)]
  have hoff : ∀ k l, k ≠ l → D.Cov (eqInd k) (eqInd l) = 0 := fun k l hkl => by
    have hd : Disjoint ({(k, false), (k, true)} : Finset (Fin m × Bool))
      {(l, false), (l, true)} := by
      simp [Finset.disjoint_left, hkl]
    exact Statistics.DesignBased.Cov_eq_zero_of_disjoint (fun i => coinDesign (1 / 2 : ℝ)
      ((half_pos'' i).le) ((half_lt_one'' i).le)) hd (hblock k) (hblock l)
  have hdiag : ∀ k, D.Cov (eqInd k) (eqInd k) ≤ 1 := fun k => by
    rw [FiniteDesign.Cov_self, FiniteDesign.Var_eq]
    have h1 : D.E (fun z => eqInd k z ^ 2) ≤ 1 :=
      D.E_le_one fun z => by unfold eqInd; split_ifs <;> norm_num
    nlinarith [sq_nonneg (D.E (eqInd k))]
  calc ∑ k, ∑ l, D.Cov (eqInd k) (eqInd l) = ∑ k, D.Cov (eqInd k) (eqInd k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k (fun l _ hl => hoff k l (Ne.symm hl)) (by simp)]
    _ ≤ ∑ _k : Fin m, (1 : ℝ) := Finset.sum_le_sum fun k _ => hdiag k
    _ = m := by simp

/-- The variance of `c ∑ₖ eqInd` with `c = a/N²`, scaled by `N²`, is at most `a²/(4m)`. -/
lemma scaled_var_le [NeZero m] (a : ℝ) :
    (Fintype.card (Fin m × Bool) : ℝ) ^ 2
      * (bd (fun _ : Fin m × Bool => (1 / 2 : ℝ)) half_pos'' half_lt_one'').Var
          (fun z => 1 / (Fintype.card (Fin m × Bool) : ℝ) ^ 2 * (a * ∑ k, eqInd k z))
      ≤ a ^ 2 / (4 * m) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hN : (Fintype.card (Fin m × Bool) : ℝ) = 2 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
  have e : (fun z => 1 / (Fintype.card (Fin m × Bool) : ℝ) ^ 2 * (a * ∑ k, eqInd k z))
      = fun z => (a / (Fintype.card (Fin m × Bool) : ℝ) ^ 2) * ∑ k, eqInd (m := m) k z := by
    funext z; ring
  rw [e, FiniteDesign.Var_const_mul, hN]
  have hv := var_sum_eqInd_le (m := m)
  have hv0 : 0 ≤ (bd (fun _ : Fin m × Bool => (1 / 2 : ℝ)) half_pos'' half_lt_one'').Var
      (fun z => ∑ k, eqInd k z) := FiniteDesign.Var_nonneg _ _
  set V := (bd (fun _ : Fin m × Bool => (1 / 2 : ℝ)) half_pos'' half_lt_one'').Var
      (fun z => ∑ k, eqInd k z)
  have e2 : ((2 : ℝ) * m) ^ 2 * ((a / ((2 : ℝ) * m) ^ 2) ^ 2 * V) = a ^ 2 / (4 * m ^ 2) * V := by
    field_simp; ring
  rw [e2]
  calc a ^ 2 / (4 * m ^ 2) * _ ≤ a ^ 2 / (4 * m ^ 2) * m :=
        mul_le_mul_of_nonneg_left hv (by positivity)
    _ = a ^ 2 / (4 * m) := by field_simp

/-- `a/(4(n + 1)) → 0`. -/
lemma tendsto_div_succ (a : ℝ) : Tendsto (fun n : ℕ => a / (4 * ((n + 1 : ℕ) : ℝ))) atTop
    (𝓝 0) := by
  have : Tendsto (fun n : ℕ => 4 * ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    refine Tendsto.const_mul_atTop (by norm_num) ?_
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  exact tendsto_const_nhds.div_atTop this

/-- The corrected scale `N/max_b d₂(b)` on the matching. -/
noncomputable def corrScale (n : ℕ) : ℝ :=
  (Fintype.card (Fin (n + 1) × Bool) : ℝ)
    / max (sqDeg (matchY (m := n + 1)) true) (sqDeg (matchY (m := n + 1)) false)

lemma corrScale_eq (n : ℕ) : corrScale n = (Fintype.card (Fin (n + 1) × Bool) : ℝ) := by
  unfold corrScale; rw [sqDeg_matchY, sqDeg_matchY, max_self, div_one]

lemma corrScale_pos (n : ℕ) : 0 < corrScale n := by
  rw [corrScale_eq]; exact_mod_cast Fintype.card_pos

/-- **Witness for Theorem 5's limit at the corrected scale.** On the matching of `2(n + 1)` units,
[`(N/max_b d₂(b)) (σ̂² − σ² − bias) → 0` in probability](goal), by `tendsto_Pr_varHat_dev_ge`. -/
theorem witness_tendsto_Pr_varHat_dev_ge {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (bd (fun _ : Fin (n + 1) × Bool => (1 / 2 : ℝ)) half_pos''
        half_lt_one'').Pr (fun z => ε ≤ |corrScale n
          * (varHat (fun _ => 1 / 2) (matchY (m := n + 1)) z
          - (bd (fun _ : Fin (n + 1) × Bool => (1 / 2 : ℝ)) half_pos'' half_lt_one'').Var
              (pairHTb (fun _ => 1 / 2) (matchY (m := n + 1)))
              - biasVarHat (matchY (m := n + 1)))|))
      atTop (𝓝 0) := by
  refine tendsto_Pr_varHat_dev_ge (U := fun n => Fin (n + 1) × Bool) (fun n _ => 1 / 2)
    (fun n => half_pos'') (fun n => half_lt_one'') (fun n => matchY (m := n + 1)) corrScale
    corrScale_pos ?_ hε
  refine squeeze_zero (fun n => mul_nonneg (sq_nonneg _) (FiniteDesign.Var_nonneg _ _))
    (fun n => ?_) (tendsto_div_succ ((2 * 32) ^ 2))
  have e : varHat (fun _ : Fin (n + 1) × Bool => (1 / 2 : ℝ)) matchY
      = fun z => 1 / (Fintype.card (Fin (n + 1) × Bool) : ℝ) ^ 2 * (2 * 32 * ∑ k, eqInd k z) :=
    funext (varHat_matchY)
  simp only [corrScale_eq, e]
  exact scaled_var_le (m := n + 1) (2 * 32)

/-- **Witness for Theorem 6's limit at the corrected scale.** On the matching of `2(n + 1)` units
with [`Δ = 1 = d_∞`](goal), `Pr((N/max_b d₂(b)) (σ̂²(Δ) − σ²) ≤ −ε) → 0`, by
`tendsto_Pr_varHatAdj_le_var_sub`. -/
theorem witness_tendsto_Pr_varHatAdj {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (bd (fun _ : Fin (n + 1) × Bool => (1 / 2 : ℝ)) half_pos''
        half_lt_one'').Pr (fun z => corrScale n
          * (varHatAdj (fun _ => 1 / 2) 1 (matchY (m := n + 1)) z
          - (bd (fun _ : Fin (n + 1) × Bool => (1 / 2 : ℝ)) half_pos'' half_lt_one'').Var
              (pairHTb (fun _ => 1 / 2) (matchY (m := n + 1)))) ≤ -ε))
      atTop (𝓝 0) := by
  refine tendsto_Pr_varHatAdj_le_var_sub (U := fun n => Fin (n + 1) × Bool) (fun n _ => 1 / 2)
    (fun n => half_pos'') (fun n => half_lt_one'') (fun n => matchY (m := n + 1)) (fun _ => 1)
    (fun n i b => by rw [nbrD_matchY]; norm_num) corrScale corrScale_pos ?_ hε
  refine squeeze_zero (fun n => mul_nonneg (sq_nonneg _) (FiniteDesign.Var_nonneg _ _))
    (fun n => ?_) (tendsto_div_succ ((2 * (32 + 16 * 1)) ^ 2))
  have e : varHatAdj (fun _ : Fin (n + 1) × Bool => (1 / 2 : ℝ)) 1 matchY
      = fun z => 1 / (Fintype.card (Fin (n + 1) × Bool) : ℝ) ^ 2
          * (2 * (32 + 16 * 1) * ∑ k, eqInd k z) :=
    funext (varHatAdj_matchY 1)
  simp only [corrScale_eq, e]
  exact scaled_var_le (m := n + 1) (2 * (32 + 16 * 1))

end Dyadic
end Witness
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Witness.Dyadic

@[deprecated (since := "2026-12-13")]
alias witness_theorem5_tendsto := witness_tendsto_Pr_varHat_dev_ge
@[deprecated (since := "2026-12-13")] alias witness_theorem6_tendsto := witness_tendsto_Pr_varHatAdj

end ExperimentLib.Witness.Dyadic
