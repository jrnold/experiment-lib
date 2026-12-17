/-
Witness for the repaired Proposition 6.2 (`htEffect_wald_coverage`): the coin experiments of
`Witness.lean` (`n` units, independent fair coins, each unit's exposure its own coin,
`yᵢ(d) = 1[d]`) satisfy every hypothesis, with `d_k = true`, `d_l = false`, `c₁ = 1`, `c₂ = 2`,
`c₃ = 4`, the empty dependency indicator (`m = 0`) and `N Var τ̂ = 1` (so `c = 1`).

* `depGraphIndicator_coin`: disjoint blocks of coins are independent under the product design.
* `card_mul_Var_htEffect_coin`: `N Var τ̂ = 1` for `n ≥ 1`; `N(τ̂ − τ)` is a sum of `n`
  independent signs.
* `htEffect_wald_coverage_coinExp`: the theorem applied along this sequence.
-/
module

public import ExperimentLib.Papers.AronowSamii.WaldInterval
public import ExperimentLib.Papers.AronowSamii.Witness
public import Causalean.Experimentation.DesignBased.ProductBlock

@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.ExposureMappingInterference
open ExperimentLib.Witness.Deps (fair radX E_sum_sq)

namespace ExperimentLib.Witness.AronowSamii

/-- [Disjoint blocks of coins are independent](goal) under the fair-coin design on [`n`
units](hyp:n), so the empty indicator satisfies Condition 5 read as a dependency graph. -/
theorem depGraphIndicator_coin (n : ℕ) :
    DepGraphIndicator (fair n) (expo (fun (z : Fin n → Bool) t => z t) id)
      (fun _ _ => False) := by
  intro Γ1 Γ2 hdisj _ a b
  have hmul := FiniteDesign.E_prod_block_mul
    (fun _ : Fin n => coinDesign (1 / 2 : ℝ) (by norm_num) (by norm_num)) Γ1
    (FiniteDesign.ind fun z : Fin n → Bool => ∀ i ∈ Γ1, z i = a i)
    (FiniteDesign.ind fun z : Fin n → Bool => ∀ j ∈ Γ2, z j = b j)
    (fun w w' h => by
      unfold FiniteDesign.ind
      have : (∀ i ∈ Γ1, w i = a i) ↔ (∀ i ∈ Γ1, w' i = a i) :=
        ⟨fun hw i hi => (h i hi) ▸ hw i hi, fun hw i hi => (h i hi).symm ▸ hw i hi⟩
      simp only [this])
    (fun w w' h => by
      unfold FiniteDesign.ind
      have h' : ∀ j ∈ Γ2, w j = w' j := fun j hj =>
        h j fun hj1 => Finset.disjoint_left.mp hdisj hj1 hj
      have : (∀ j ∈ Γ2, w j = b j) ↔ (∀ j ∈ Γ2, w' j = b j) :=
        ⟨fun hw j hj => (h' j hj) ▸ hw j hj, fun hw j hj => (h' j hj).symm ▸ hw j hj⟩
      simp only [this])
  unfold FiniteDesign.Pr
  rw [(fair n).E_congr (Y := fun w =>
      FiniteDesign.ind (fun z : Fin n → Bool => ∀ i ∈ Γ1, z i = a i) w
        * FiniteDesign.ind (fun z : Fin n → Bool => ∀ j ∈ Γ2, z j = b j) w) fun z => by
      unfold FiniteDesign.ind expo
      split_ifs <;> simp_all]
  refine hmul.trans ?_
  congr 1 <;> exact (fair n).E_congr fun z => by
    unfold FiniteDesign.ind expo
    split_ifs <;> first | rfl | aesop

lemma propPairCross_coin (n : ℕ) (i j : Fin n) (a b : Bool) :
    propPairCross (fair n) (fun z t => z t) id i j a b
      = (fair n).Pr (fun z => z i = a ∧ z j = b) := by
  unfold propPairCross FiniteDesign.Pr
  refine (fair n).E_congr fun z => ?_
  unfold expoInd FiniteDesign.ind expo
  by_cases h1 : z i = a <;> by_cases h2 : z j = b <;> simp [h1, h2]

/-- The joint exposure probabilities of the coin experiments are `0`, `1/4` or `1/2`, so
[`|1/πᵢⱼ| ≤ 4`](goal). -/
lemma abs_inv_propPairCross_coin_le (n : ℕ) (i j : Fin n) (a b : Bool) :
    |1 / propPairCross (fair n) (fun z t => z t) id i j a b| ≤ 4 := by
  rw [propPairCross_coin]
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab
      rw [(fair n).Pr_congr _ (fun z => z i = a) fun z => and_self_iff, Deps.pr_coord]
      norm_num
    · have h0 : (fair n).Pr (fun z => z i = a ∧ z i = b) = 0 := by
        unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [if_neg fun h => hab (h.1.symm.trans h.2), mul_zero]
      rw [h0]
      norm_num
  · rw [Deps.pr_pair n hij, Deps.pr_coord, Deps.pr_coord]
    norm_num

/-- [`N Var τ̂ = 1`](goal) for the coin experiments on [`n ≥ 1` units](hyp:hn): `N(τ̂ − τ)` is a
sum of `n` independent fair signs. -/
theorem card_mul_Var_htEffect_coin (n : ℕ) (hn : 1 ≤ n) :
    ((coinExp n).N : ℝ) * (coinExp n).D.Var
      (htEffect (coinExp n).D (coinExp n).y (coinExp n).f (coinExp n).θ true false) = 1 := by
  have hk : ∀ i, prop (coinExp n).D (coinExp n).f (coinExp n).θ i true ≠ 0 := fun i => by
    rw [prop_coin]; norm_num
  have hl : ∀ i, prop (coinExp n).D (coinExp n).f (coinExp n).θ i false ≠ 0 := fun i => by
    rw [prop_coin]; norm_num
  have hE := E_sum_htSummand_sq (coinExp n).D (coinExp n).y (coinExp n).f (coinExp n).θ true
    false hk hl
  have hsn : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hn)
  have hX : ∀ z, ∑ i, htSummand (coinExp n).D (coinExp n).y (coinExp n).f (coinExp n).θ true
      false i z = Real.sqrt n * ∑ i, radX n i z := fun z => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold htSummand radX
    rw [prop_coin, prop_coin]
    unfold expoInd FiniteDesign.ind Yobs expo
    by_cases h : z i <;> simp [h] <;> field_simp; norm_num
  rw [(coinExp n).D.E_congr (Y := fun z => (n : ℝ) * (∑ i, radX n i z) ^ 2) fun z => by
    rw [hX, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]] at hE
  rw [FiniteDesign.E_const_mul] at hE
  have h1 : (fair n).E (fun z => (∑ i, radX n i z) ^ 2) = 1 := E_sum_sq n hn
  change (n : ℝ) * (fair n).E (fun z => (∑ i, radX n i z) ^ 2) = _ at hE
  rw [h1, mul_one] at hE
  have hN : ((coinExp n).N : ℝ) = n := by rw [N_coin]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [hN]
  change (n : ℝ) = (Fintype.card (Fin n) : ℝ) ^ 2 * _ at hE
  rw [Fintype.card_fin] at hE
  field_simp at hE ⊢
  linarith

open Classical in
/-- **`htEffect_wald_coverage` is not vacuous.** Along the coin experiments (`n` units, fair
coins, `yᵢ(d) = 1[d]`, no interference) every hypothesis of the repaired Proposition 6.2 holds,
so for [`z ≥ 0` with `Φ(z) = 1 − α/2`](hyp:α,z,hz0,hz) [the Wald interval `τ̂ ± z √V̂` covers
`τ = 1` with liminf probability at least `1 − α`](goal). -/
theorem htEffect_wald_coverage_coinExp (α z : ℝ) (hz0 : 0 ≤ z) (hz : stdNormalCdf z = 1 - α / 2) :
    1 - α ≤ liminf (fun n => (coinExp n).D.Pr (fun ω =>
      |tauTrue (coinExp n).y true false
          - htEffect (coinExp n).D (coinExp n).y (coinExp n).f (coinExp n).θ true false ω|
        ≤ z * Real.sqrt (htEffectVarEstA (coinExp n).D (coinExp n).y (coinExp n).f
          (coinExp n).θ true false ω))) atTop :=
  htEffect_wald_coverage coinExp (fun _ => true) (fun _ => false) (fun _ => by simp)
    (fun n i => by rw [prop_coin]; norm_num) (fun n i => by rw [prop_coin]; norm_num)
    (c1 := 1) (c2 := 2) (c3 := 4) zero_le_one zero_le_two (by norm_num)
    (fun n i d => by cases d <;> simp)
    (fun n i d => by rw [prop_coin]; norm_num)
    (fun n i j => abs_inv_propPairCross_coin_le n i j true true)
    (fun n i j => abs_inv_propPairCross_coin_le n i j false false)
    (fun n i j => abs_inv_propPairCross_coin_le n i j true false)
    (fun _ _ _ => False) (fun _ _ _ h => h) 0 (fun n i => by simp)
    (fun n => depGraphIndicator_coin n)
    (by simp only [N_coin]; exact tendsto_id) one_pos
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn =>
      (card_mul_Var_htEffect_coin n hn).symm))
    α z hz0 hz

end ExperimentLib.Witness.AronowSamii
