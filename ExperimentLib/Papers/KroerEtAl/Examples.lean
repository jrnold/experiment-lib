module

public import ExperimentLib.Papers.KroerEtAl.Lift
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Examples 1, 2, and 3

## Main results

* `unit_market_price_eq_one`: with identical values, equal budgets, and unit supplies, every
  supply-aware equilibrium has unit prices, and every buyer gets as many units as their budget.
* `tightness`: Example 1, where the bounds on regret, envy, strong Pareto improvements, and welfare
  hold with equality.
* `localLift_example`: Example 2.
* `envy_example`: Example 3, where the recursive lift creates envy.

Buyers and items are numbered from 1 in the text, as in the paper; the Lean indices start at 0.

## References

* [kroer2021computing]
-/

open Finset ExperimentLib.Economics.Fisher

@[expose] public section

namespace ExperimentLib.KroerEtAl

/-! ### Example 1 -/

section Tightness

variable {ι κ J : Type*} [Fintype ι] [Fintype κ] [Fintype J]

/-- With [at least two buyers](hyp:hn) who value every item at one, [a common budget `b`](hyp:hb)
with `n b` equal to the number of items, and unit supplies, [every equilibrium of Definition 2 has
all prices equal to one and gives every buyer exactly `b` units](goal). -/
theorem unit_market_price_eq_one {b : ℝ} (hn : 2 ≤ Fintype.card ι)
    (hb : (Fintype.card ι : ℝ) * b = (Fintype.card J : ℝ)) {p : J → ℝ} {x : ι → J → ℝ}
    (h : IsEquilibrium (fun _ _ => 1) (fun _ => b) 1 p x) :
    p = 1 ∧ ∀ i, ∑ j, x i j = b := by
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < Fintype.card ι := by linarith
  have hval : ∀ i z, value (fun (_ : ι) (_ : J) => (1 : ℝ)) i z = ∑ j, z j := fun i z => by
    simp [value]
  have hopt : ∀ i, ∀ z ∈ budgetSet 1 p b, ∑ j, z j ≤ ∑ j, x i j := fun i z hz => by
    simpa only [hval] using (h.mem_demand i).2 z hz
  have heq : ∀ i k, ∑ j, x i j = ∑ j, x k j := fun i k =>
    le_antisymm (hopt k _ (h.mem_demand i).1) (hopt i _ (h.mem_demand k).1)
  have hunits : ∀ i, ∑ j, x i j = b := fun i => by
    have h1 : ∑ k, ∑ j, x k j = Fintype.card J := by
      rw [sum_comm]; simp [h.full]
    rw [sum_congr rfl fun k _ => heq k i, sum_const, card_univ, nsmul_eq_mul, ← hb] at h1
    exact mul_left_cancel₀ hn0.ne' h1
  refine ⟨?_, hunits⟩
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i⟩ := this
  have hbest : ∀ z ∈ budgetSet 1 p b, ∑ j, z j ≤ b := fun z hz => (hopt i z hz).trans
    (hunits i).le
  set N : ℝ := ((Fintype.card J : ℕ) : ℝ) with hN
  set S : ℝ := ∑ j, p j with hS
  have hS0 : 0 ≤ S := sum_nonneg fun j _ => h.price_nonneg j
  have hSN : S ≤ N := by
    have := (isEquilibrium_iff_on.mp h).cost_supply_le
    simpa [cost, hb] using this
  have hinv : (Fintype.card ι : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ two_pos hn'
  have hinv0 : 0 < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr hn0
  have hbN : b = (Fintype.card ι : ℝ)⁻¹ * N := by rw [← hb]; field_simp
  -- the whole supply costs exactly the sum of the budgets, or a larger equal share is affordable
  have hSeq : S = N := by
    by_contra hne
    have hlt : S < N := lt_of_le_of_ne hSN hne
    have hNpos : 0 < N := hS0.trans_lt hlt
    set δ : ℝ := min (1 / 2) ((Fintype.card ι : ℝ)⁻¹ * (N - S) / N) with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num)
      (div_pos (mul_pos hinv0 (by linarith)) hNpos)
    have h1 := hbest (fun _ => (Fintype.card ι : ℝ)⁻¹ + δ)
      ⟨fun _ => by positivity, ?_, fun _ => by
        have := min_le_left (1 / 2) ((Fintype.card ι : ℝ)⁻¹ * (N - S) / N)
        simp only [Pi.one_apply]; linarith⟩
    · rw [sum_const, card_univ, nsmul_eq_mul, ← hN, hbN] at h1
      nlinarith [mul_pos hNpos hδ0]
    · have h2 := min_le_right (1 / 2) ((Fintype.card ι : ℝ)⁻¹ * (N - S) / N)
      rw [← hδ, le_div_iff₀ hNpos] at h2
      rw [cost, ← sum_mul, ← hS, hbN]
      nlinarith [mul_le_mul_of_nonneg_left hSN hδ0.le]
  -- if some price differs from one, trading dear items for cheap ones buys more units
  by_contra hp
  have hvar : 0 < ∑ j, (p j - 1) ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
    exact sum_pos' (fun j _ => sq_nonneg _) ⟨j, mem_univ j, by
      have : p j - 1 ≠ 0 := sub_ne_zero.mpr hj
      positivity⟩
  have hsq : ∑ j, (p j - 1) ^ 2 = ∑ j, p j ^ 2 - N := by
    have : ∀ j, (p j - 1) ^ 2 = p j ^ 2 - 2 * p j + 1 := fun j => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hS, hSeq]
    simp [← hN]; ring
  have hNpos : 0 < N := by
    obtain ⟨j, -⟩ := Function.ne_iff.mp hp
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
  set c : ℝ := (∑ j, p j ^ 2) / N with hc
  have hc1 : 1 < c := by rw [hc, one_lt_div hNpos]; linarith
  have hcN : c * N = ∑ j, p j ^ 2 := div_mul_cancel₀ _ hNpos.ne'
  have hM : 0 < c + S := by linarith
  set δ : ℝ := (Fintype.card ι : ℝ)⁻¹ / (c + S) with hδ
  have hδ0 : 0 < δ := div_pos hinv0 hM
  have hδM : δ * (c + S) = (Fintype.card ι : ℝ)⁻¹ := div_mul_cancel₀ _ hM.ne'
  have hpS : ∀ j, p j ≤ S := fun j => single_le_sum (fun j _ => h.price_nonneg j) (mem_univ j)
  have h1 := hbest (fun j => (Fintype.card ι : ℝ)⁻¹ + δ * (c - p j)) ⟨fun j => ?_, ?_, fun j => ?_⟩
  · simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hN, ← mul_sum,
      sum_sub_distrib, ← hS, hSeq, hbN] at h1
    nlinarith [mul_pos hδ0 (mul_pos hNpos (sub_pos.mpr hc1))]
  · nlinarith [mul_le_mul_of_nonneg_left (hpS j) hδ0.le, mul_pos hδ0 (zero_lt_one.trans hc1)]
  · have e : cost p (fun j => (Fintype.card ι : ℝ)⁻¹ + δ * (c - p j)) =
        (Fintype.card ι : ℝ)⁻¹ * S + δ * (c * S - ∑ j, p j ^ 2) := by
      rw [cost, hS, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e, hSeq, hcN, sub_self, mul_zero, add_zero, ← hbN]
  · have := mul_nonneg hδ0.le (h.price_nonneg j)
    have := mul_nonneg hδ0.le hS0
    simp only [Pi.one_apply]
    nlinarith

variable [DecidableEq ι]

/-- [The values of Example 1](goal): buyer `i` values block `i` at `1 + ε` and other items at 1. -/
def vTight (ε : ℝ) : ι → ι × κ → ℝ := fun i q => if q.1 = i then 1 + ε else 1

/-- [The allocation that gives buyer `i` block `σ i`](goal). -/
def xBlock (σ : ι → ι) : ι → ι × κ → ℝ := fun i q => if q.1 = σ i then 1 else 0

theorem value_xBlock (ε : ℝ) (σ : ι → ι) (i k : ι) :
    value (vTight (κ := κ) ε) i (xBlock σ k) =
      Fintype.card κ * if σ k = i then 1 + ε else 1 := by
  simp only [value, vTight, xBlock, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  by_cases h : σ k = i <;> simp [h, mul_add]

theorem value_vTight_le {ε : ℝ} (hε : 0 ≤ ε) (i : ι) {z : ι × κ → ℝ} (hz : ∀ q, z q ≤ 1) :
    value (vTight ε) i z ≤ ∑ q, z q + Fintype.card κ * ε := by
  have h1 : ∀ q, vTight ε i q * z q ≤ z q + if q.1 = i then ε else 0 := fun q => by
    simp only [vTight]; split_ifs <;> nlinarith [hz q]
  refine (sum_le_sum fun q _ => h1 q).trans (le_of_eq ?_)
  rw [sum_add_distrib, Fintype.sum_prod_type (f := fun q : ι × κ => if q.1 = i then ε else 0),
    sum_comm]
  simp

theorem sum_xBlock (τ : ι → ι) (i : ι) : ∑ q, xBlock (κ := κ) τ i q = Fintype.card κ := by
  simp only [xBlock, Fintype.sum_prod_type]
  rw [sum_comm]
  simp

theorem regret_xBlock {ε : ℝ} (hε : 0 ≤ ε) (σ : ι → ι) (hσ : ∀ i, σ i ≠ i) (i : ι) :
    regret (vTight (κ := κ) ε) (fun _ => (Fintype.card κ : ℝ)) 1 1 0 (xBlock σ) i =
      Fintype.card κ * ε := by
  have hcost : ∀ z : ι × κ → ℝ, cost 1 z = ∑ q, z q := fun z => by simp [cost]
  have hown : value (vTight (κ := κ) ε) i (xBlock σ i) = Fintype.card κ := by
    rw [value_xBlock]; simp [hσ i]
  have hiff := regret_le_iff (v := vTight (κ := κ) ε) (B := fun _ => (Fintype.card κ : ℝ))
    (s := 1) (p := 1) (q := 0) (x := xBlock σ) (i := i) (fun _ => zero_le_one)
    (Nat.cast_nonneg _)
  refine le_antisymm ((hiff _).mpr fun z hz => ?_) ?_
  · rw [util_zero, util_zero, hown]
    have := hz.2.1
    rw [hcost] at this
    linarith [value_vTight_le hε i hz.2.2]
  · have := (hiff _).mp le_rfl (xBlock id i) ⟨fun q => by
      simp only [xBlock]; split_ifs <;> norm_num, by rw [hcost, sum_xBlock], fun q => by
        simp only [xBlock]; split_ifs <;> simp⟩
    rw [util_zero, util_zero, hown, value_xBlock] at this
    simp only [id, ↓reduceIte] at this
    linarith

/-- **Example 1: the bounds on regret, envy, Pareto gains, and welfare are tight.** Items are pairs
(block, position), buyer `i` values block `i` at `1 + ε`, everyone has budget `m`, the block size,
and the approximation values everything at one. `σ` is [a rotation without fixed points](hyp:hσ).
Then [(1) the error is `mε`; (2) every equilibrium of the approximate market has unit prices, and
the allocations that give each buyer `m` units are equilibria at these prices; (3) in particular,
giving buyer `i` block `σ i` is one; there every buyer has (4) envy and (5) regret `mε`; (6)
rotating back is feasible and raises every utility by `mε`, and so weighted welfare by `mε ∑ β`;
and (7) all welfare weights for this allocation under the approximate values are equal](goal). -/
theorem tightness [Nonempty ι] [Nonempty κ] {ε : ℝ} (hε : 0 ≤ ε) (σ : Equiv.Perm ι)
    (hσ : ∀ i, σ i ≠ i) :
    let m : ℝ := Fintype.card κ
    let v : ι → ι × κ → ℝ := vTight ε
    let v' : ι → ι × κ → ℝ := fun _ _ => 1
    let B : ι → ℝ := fun _ => m
    normError v v' = m * ε ∧
    (∀ p x, IsEquilibrium v' B 1 p x → p = 1) ∧
    (∀ x : ι → ι × κ → ℝ, (∀ i q, 0 ≤ x i q) → (∀ q, ∑ i, x i q = 1) → (∀ i, ∑ q, x i q = m) →
      IsEquilibrium v' B 1 1 x) ∧
    IsEquilibrium v' B 1 1 (xBlock σ) ∧
    (∀ i, envy v B 1 0 (xBlock σ) i = m * ε ∧ regret v B 1 1 0 (xBlock σ) i = m * ε) ∧
    (IsFeasible 1 (xBlock (κ := κ) (id : ι → ι)) ∧
      (∀ i, value v i (xBlock id i) = value v i (xBlock σ i) + m * ε) ∧
      ∀ β : ι → ℝ, ∑ i, β i * value v i (xBlock id i) =
        ∑ i, β i * value v i (xBlock σ i) + (∑ i, β i) * (m * ε)) ∧
    ∀ β : ι → ℝ, (∀ y, IsFeasible 1 y →
      ∑ i, β i * value v' i (y i) ≤ ∑ i, β i * value v' i (xBlock σ i)) → ∀ i k, β i = β k := by
  intro m v v' B
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hval' : ∀ i z, value v' i z = ∑ q, z q := fun i z => by simp [value, v']
  have hunits : ∀ (τ : ι → ι) i, ∑ q, xBlock (κ := κ) τ i q = m := fun τ i => sum_xBlock τ i
  have hfull : ∀ (τ : Equiv.Perm ι) q, ∑ i, xBlock (κ := κ) τ i q = 1 := fun τ q => by
    have : ∀ i, (q.1 = τ i) = (τ.symm q.1 = i) := fun i => propext
      ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [← h, Equiv.apply_symm_apply]⟩
    simp [xBlock, this]
  have hnn : ∀ (τ : ι → ι) i q, 0 ≤ xBlock (κ := κ) τ i q := fun τ i q => by
    simp only [xBlock]; split_ifs <;> norm_num
  have hcost : ∀ z : ι × κ → ℝ, cost 1 z = ∑ q, z q := fun z => by simp [cost]
  have heqm : ∀ x : ι → ι × κ → ℝ, (∀ i q, 0 ≤ x i q) → (∀ q, ∑ i, x i q = 1) →
      (∀ i, ∑ q, x i q = m) → IsEquilibrium v' B 1 1 x := fun x h0 h1 h2 => by
    have hle : IsFeasible 1 x := ⟨h0, fun q => (h1 q).le⟩
    refine ⟨fun _ => zero_le_one, fun i => ⟨⟨h0 i, by rw [hcost, h2], hle.le i⟩,
      fun z hz => ?_⟩, h1⟩
    rw [hval', hval', h2, ← hcost]; exact hz.2.1
  have heq := heqm _ (hnn σ) (hfull σ) (hunits σ)
  have hown : ∀ i, value v i (xBlock σ i) = m := fun i => by
    rw [value_xBlock]; simp [hσ i, m]
  refine ⟨le_antisymm (sup'_le _ _ fun i _ => ?_) ?_, fun p x h => ?_, heqm, heq, fun i => ⟨?_, ?_⟩,
    ⟨⟨hnn id, fun q => (hfull (Equiv.refl ι) q).le⟩, ?_⟩, fun β hβ i k => ?_⟩
  · refine le_of_eq ?_
    simp only [rowError, v, v', vTight, Fintype.sum_prod_type]
    rw [sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp [abs_of_nonneg hε, m]
  · obtain ⟨i⟩ := ‹Nonempty ι›
    refine le_trans (le_of_eq ?_) (rowError_le _ _ i)
    simp only [rowError, v, v', vTight, Fintype.sum_prod_type]
    rw [sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp [abs_of_nonneg hε, m]
  · refine (unit_market_price_eq_one ?_ ?_ h).1
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact Fintype.one_lt_card_iff.mpr ⟨_, _, hσ i⟩
    · simp [m]
  · refine le_antisymm ((envy_le_iff i _).mpr fun k => ?_) ?_
    · rw [util_zero, util_zero, hown, value_xBlock]
      split_ifs <;> nlinarith [mul_nonneg hm.le hε]
    · have := (envy_le_iff (v := v) (B := B) (p := 1) (q := 0) (x := xBlock σ) i _).mp le_rfl
        (σ.symm i)
      rw [util_zero, util_zero, hown, value_xBlock] at this
      simp only [Equiv.apply_symm_apply, ↓reduceIte] at this
      linarith
  · exact regret_xBlock hε σ hσ i
  · have hstep : ∀ i, value v i (xBlock id i) = value v i (xBlock σ i) + m * ε := fun i => by
      rw [hown, value_xBlock]; simp only [id, ↓reduceIte]; ring
    refine ⟨hstep, fun β => ?_⟩
    simp only [hstep, mul_add, sum_add_distrib, sum_mul]
  · -- moving the bundle of `k` to `i` must not raise welfare
    have key : ∀ i k, β i ≤ β k := fun i k => by
      by_cases hik : i = k
      · rw [hik]
      have h1 := hβ (fun l q => xBlock σ l q + ((if l = i then 1 else 0) -
          if l = k then 1 else 0) * xBlock σ k q) ⟨fun l q => ?_, fun q => ?_⟩
      · simp only [hval', sum_add_distrib, ← mul_sum, hunits, mul_add] at h1
        have h2 : ∑ l, β l * (((if l = i then (1 : ℝ) else 0) - if l = k then 1 else 0) * m) =
            (β i - β k) * m := by
          simp only [← mul_assoc, ← sum_mul, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
            sum_ite_eq', mem_univ, ↓reduceIte]
        rw [h2] at h1
        nlinarith
      · have a := hnn σ l q
        have b := hnn σ k q
        by_cases h1 : l = k
        · subst h1; simp [Ne.symm hik]
        · simp only [h1, ↓reduceIte, sub_zero]; split_ifs <;> linarith
      · rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, hfull]; simp
    exact le_antisymm (key i k) (key k i)

end Tightness

/-! ### Example 2 -/

/-- **Example 2.** Three buyers and three items with unit budgets and supplies, where buyers 2 and 3
and items 2 and 3 are merged. [If the two representatives split each representative item in half,
then the proportional lift gives buyers 2 and 3 a quarter of every original item, and a local lift
is an allocation in which these two together hold at most half of every item, and buyer 1 at most
half](goal). -/
theorem localLift_example :
    let r : Fin 3 → Fin 2 := ![0, 1, 1]
    let xt : Fin 2 → Fin 2 → ℝ := fun _ l => clusterSum r 1 l / 2
    let xR := itemLift r 1 xt
    (∀ i, i ≠ 0 → ∀ j, propSplit r 1 xR i j = 1 / 4) ∧
    ∀ x : Fin 3 → Fin 3 → ℝ, IsLocalLift r xR x ↔
      (∀ i j, 0 ≤ x i j) ∧ ∀ j, x 0 j ≤ 1 / 2 ∧ x 1 j + x 2 j ≤ 1 / 2 := by
  intro r xt xR
  have h0 : clusterSum r 1 0 = 1 := by
    simp only [clusterSum, sum_filter, Fin.sum_univ_three]; simp [r]
  have h1 : clusterSum r 1 1 = 2 := by
    simp only [clusterSum, sum_filter, Fin.sum_univ_three]; norm_num [r]
  have hxR : ∀ k j, xR k j = 1 / 2 := fun k j => by
    simp only [xR, itemLift, xt]
    have : clusterSum r 1 (r j) ≠ 0 := by
      fin_cases j <;> simp [r] <;> simp [r, h0, h1] at *
    simp only [Pi.one_apply]; field_simp
  refine ⟨fun i hi j => ?_, fun x => ⟨fun h => ⟨h.nonneg, fun j => ⟨?_, ?_⟩⟩, fun h =>
    ⟨h.1, fun k j => ?_⟩⟩⟩
  · have : r i = 1 := by fin_cases i <;> simp [r] at hi ⊢
    rw [propSplit, hxR, this, h1]; norm_num
  · simpa [sum_filter, Fin.sum_univ_three, r, hxR] using h.sum_le 0 j
  · simpa [sum_filter, Fin.sum_univ_three, r, hxR] using h.sum_le 1 j
  · have := h.2 j
    rw [hxR]
    fin_cases k <;> simp [sum_filter, Fin.sum_univ_three, r] <;> linarith

/-! ### Example 3 -/

/-- [The values of the five buyers of Example 3](goal). -/
noncomputable def vEnvy (ε : ℝ) : Fin 5 → Fin 4 → ℝ :=
  ![![3 / 2, 3 / 2, 0, 0], ![3 / 2, 3 / 2, 0, 0], ![0, 0, 1 + ε, 1 - ε], ![0, 0, 1 - ε, 1 + ε],
    ![3 / 2, 3 / 2, 1 + ε, 1 - ε]]

/-- [The clusters of Example 3](goal): buyers 1, 2, and 5, and buyers 3 and 4. -/
def rEnvy : Fin 5 → Fin 2 := ![0, 0, 1, 1, 0]

/-- [The values of the two representatives](goal). -/
noncomputable def vEnvyRep : Fin 2 → Fin 4 → ℝ := ![![3 / 2, 3 / 2, 0, 0], ![0, 0, 3 / 2, 3 / 2]]

/-- [The representative allocation](goal). -/
def xEnvyRep : Fin 2 → Fin 4 → ℝ := ![![1, 1, 0, 0], ![0, 0, 1, 1]]

/-- [The recursive lift](goal): buyers 3 and 4 get items 3 and 4. -/
noncomputable def xEnvy : Fin 5 → Fin 4 → ℝ :=
  ![![1 / 3, 1 / 3, 0, 0], ![1 / 3, 1 / 3, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
    ![1 / 3, 1 / 3, 0, 0]]

theorem clusterSum_rEnvy (f : Fin 5 → ℝ) :
    clusterSum rEnvy f 0 = f 0 + f 1 + f 4 ∧ clusterSum rEnvy f 1 = f 2 + f 3 := by
  constructor <;> simp only [clusterSum, sum_filter, Fin.sum_univ_five] <;> simp [rEnvy]

theorem propSplit_envy : propSplit rEnvy 1 xEnvyRep =
    ![![1 / 3, 1 / 3, 0, 0], ![1 / 3, 1 / 3, 0, 0], ![0, 0, 1 / 2, 1 / 2], ![0, 0, 1 / 2, 1 / 2],
      ![1 / 3, 1 / 3, 0, 0]] := by
  have h0 : clusterSum rEnvy 1 0 = 3 := by rw [(clusterSum_rEnvy 1).1]; norm_num
  have h1 : clusterSum rEnvy 1 1 = 2 := by rw [(clusterSum_rEnvy 1).2]; norm_num
  have hr : ∀ i, clusterSum rEnvy 1 (rEnvy i) = ![3, 3, 2, 2, 3] i := fun i => by
    fin_cases i <;> [exact h0; exact h0; exact h1; exact h1; exact h0]
  funext i j
  rw [propSplit, hr]
  fin_cases i <;> fin_cases j <;> simp [rEnvy, xEnvyRep]

/-- The second local market has [one equilibrium allocation without supply caps](goal). -/
theorem envy_local_unique {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    {y : {i // rEnvy i = 1} → Fin 4 → ℝ}
    (hy : IsEGOptimal (restrict rEnvy (vEnvy ε) 1) (fun _ => 1) (xEnvyRep 1) y)
    (hx : IsEGOptimal (restrict rEnvy (vEnvy ε) 1) (fun _ => 1) (xEnvyRep 1)
      (restrict rEnvy xEnvy 1)) : y = restrict rEnvy xEnvy 1 := by
  have hv : ∀ (i : {i // rEnvy i = 1}) j, 0 ≤ restrict rEnvy (vEnvy ε) 1 i j := by
    rintro ⟨i, hi⟩ j
    fin_cases i <;> fin_cases j <;> simp [restrict, vEnvy, rEnvy] at hi ⊢ <;> linarith
  have hu := hy.value_eq hx hv fun _ => one_pos
  have e2 := hu ⟨2, rfl⟩
  have e3 := hu ⟨3, rfl⟩
  have hsum : ∀ j, y ⟨2, rfl⟩ j + y ⟨3, rfl⟩ j ≤ xEnvyRep 1 j := fun j => by
    have h1 := hy.sum_le j
    have h2 : ∑ i, y i j = ∑ i, restrict rEnvy
        (fun i => if h : rEnvy i = 1 then y ⟨i, h⟩ j else 0) 1 i :=
      sum_congr rfl fun i _ => by simp [restrict, i.2]
    rw [h2, sum_restrict, (clusterSum_rEnvy _).2] at h1
    simpa [rEnvy] using h1
  have s0 := hsum 0
  have s1 := hsum 1
  have s2 := hsum 2
  have s3 := hsum 3
  have n := hy.nonneg
  simp [value, restrict, vEnvy, xEnvy, xEnvyRep, Fin.sum_univ_four] at e2 e3 s0 s1 s2 s3
  have a : 2 ≤ y ⟨2, rfl⟩ 2 + y ⟨3, rfl⟩ 3 := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos hε (sub_pos.mpr hlt)]
  funext i j
  obtain ⟨i, hi⟩ := i
  have n20 := n ⟨2, rfl⟩ 0; have n21 := n ⟨2, rfl⟩ 1; have n22 := n ⟨2, rfl⟩ 2
  have n23 := n ⟨2, rfl⟩ 3; have n30 := n ⟨3, rfl⟩ 0; have n31 := n ⟨3, rfl⟩ 1
  have n32 := n ⟨3, rfl⟩ 2; have n33 := n ⟨3, rfl⟩ 3
  fin_cases i <;> simp [rEnvy] at hi <;> fin_cases j <;> simp [restrict, xEnvy] <;> linarith

/-- **Example 3: the recursive lift can create envy.** For [`0 < ε ≤ 1`](hyp:hε,hε'), [the
representative allocation is an equilibrium at prices `(3/2, 3/2, 1, 1)`; its budget-proportional
split has no envy; `xEnvy` is an RRME, the only one for the cluster of buyers 3 and 4 when demand
has no supply caps; and there buyer 5 has envy exactly `ε`, toward buyer 3](goal). -/
theorem envy_example {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    IsWalrasian vEnvyRep (clusterSum rEnvy 1) 1 ![3 / 2, 3 / 2, 1, 1] xEnvyRep ∧
    (∀ p i, envy (vEnvy ε) 1 p 0 (propSplit rEnvy 1 xEnvyRep) i ≤ 0) ∧
    IsRRME (vEnvy ε) 1 rEnvy xEnvyRep xEnvy ∧
    (∀ y p, IsWalrasian (restrict rEnvy (vEnvy ε) 1) (restrict rEnvy 1 1) (xEnvyRep 1) p y →
      y = restrict rEnvy xEnvy 1) ∧
    ∀ p, envy (vEnvy ε) 1 p 0 xEnvy 4 = ε ∧
      value (vEnvy ε) 4 (xEnvy 2) = value (vEnvy ε) 4 (xEnvy 4) + ε := by
  have h0 : clusterSum rEnvy 1 0 = 3 := by rw [(clusterSum_rEnvy 1).1]; norm_num
  have h1 : clusterSum rEnvy 1 1 = 2 := by rw [(clusterSum_rEnvy 1).2]; norm_num
  have hrow : ∀ i, ∀ z : Fin 4 → ℝ, value (vEnvy ε) i z = vEnvy ε i 0 * z 0 + vEnvy ε i 1 * z 1 +
      vEnvy ε i 2 * z 2 + vEnvy ε i 3 * z 3 := fun i z => by simp [value, Fin.sum_univ_four]
  -- the local markets, without supply caps
  have hw1 : IsWalrasian (restrict rEnvy (vEnvy ε) 1) (restrict rEnvy 1 1) (xEnvyRep 1)
      ![0, 0, 1, 1] (restrict rEnvy xEnvy 1) := by
    refine ⟨fun j => ?_, ?_, ?_, ?_, fun j => ?_⟩
    · fin_cases j <;> simp
    · rintro ⟨i, hi⟩ j
      fin_cases i <;> fin_cases j <;> simp [restrict, xEnvy, rEnvy] at hi ⊢
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp [restrict, xEnvy, rEnvy, cost, Fin.sum_univ_four] at hi ⊢
    · rintro ⟨i, hi⟩ z hz hc
      have a := hz 2
      have b := hz 3
      simp [cost, restrict, Fin.sum_univ_four] at hc
      fin_cases i <;> simp [rEnvy] at hi <;>
        simp [value, restrict, vEnvy, xEnvy, Fin.sum_univ_four] <;> nlinarith
    · refine (sum_restrict rEnvy (fun i => xEnvy i j) 1).trans ?_
      rw [(clusterSum_rEnvy _).2]
      fin_cases j <;> simp [xEnvy, xEnvyRep]
  have hw0 : IsWalrasian (restrict rEnvy (vEnvy ε) 0) (restrict rEnvy 1 0) (xEnvyRep 0)
      ![3 / 2, 3 / 2, 1 + ε, 1 + ε] (restrict rEnvy xEnvy 0) := by
    refine ⟨fun j => ?_, ?_, ?_, ?_, fun j => ?_⟩
    · fin_cases j <;> simp <;> linarith
    · rintro ⟨i, hi⟩ j
      fin_cases i <;> fin_cases j <;> simp [restrict, xEnvy, rEnvy] at hi ⊢
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp [rEnvy] at hi <;>
        norm_num [restrict, xEnvy, cost, Fin.sum_univ_four]
    · rintro ⟨i, hi⟩ z hz hc
      have a := hz 2
      have b := hz 3
      simp [cost, restrict, Fin.sum_univ_four] at hc
      fin_cases i <;> simp [rEnvy] at hi <;>
        simp [value, restrict, vEnvy, xEnvy, Fin.sum_univ_four] <;> nlinarith
    · refine (sum_restrict rEnvy (fun i => xEnvy i j) 0).trans ?_
      rw [(clusterSum_rEnvy _).1]
      fin_cases j <;> norm_num [xEnvy, xEnvyRep]
  have hv : ∀ (i : {i // rEnvy i = 1}) j, 0 ≤ restrict rEnvy (vEnvy ε) 1 i j := by
    rintro ⟨i, hi⟩ j
    fin_cases i <;> fin_cases j <;> simp [restrict, vEnvy, rEnvy] at hi ⊢ <;> linarith
  have hvp : ∀ i : {i // rEnvy i = 1}, ∃ j, 0 < restrict rEnvy (vEnvy ε) 1 i j := by
    rintro ⟨i, hi⟩
    fin_cases i <;> simp [rEnvy] at hi
    · exact ⟨2, by simp [restrict, vEnvy]; linarith⟩
    · exact ⟨3, by simp [restrict, vEnvy]; linarith⟩
  refine ⟨⟨fun j => ?_, fun k j => ?_, fun k => ?_, fun k z hz hc => ?_, fun j => ?_⟩,
    fun p i => ?_, fun k => ?_, fun y p hy => ?_, fun p => ⟨le_antisymm ?_ ?_, ?_⟩⟩
  · fin_cases j <;> norm_num
  · fin_cases k <;> fin_cases j <;> simp [xEnvyRep]
  · fin_cases k <;> simp [xEnvyRep, cost, Fin.sum_univ_four, h0, h1]; norm_num
  · have a := hz 0; have b := hz 1; have c := hz 2; have d := hz 3
    simp [cost, Fin.sum_univ_four] at hc
    fin_cases k <;> simp [h0, h1] at hc <;>
      simp [value, vEnvyRep, xEnvyRep, Fin.sum_univ_four] <;> linarith
  · fin_cases j <;> simp [xEnvyRep, Fin.sum_univ_two]
  · rw [envy_le_iff, propSplit_envy]
    intro k
    simp only [util_zero, hrow, add_zero]
    fin_cases i <;> fin_cases k <;> simp [vEnvy] <;> linarith
  · fin_cases k
    · exact ⟨_, hw0.isEquilibrium⟩
    · exact ⟨_, hw1.isEquilibrium⟩
  · exact envy_local_unique hε hε' (hy.isEGOptimal hv (fun _ => one_pos) hvp)
      (hw1.isEGOptimal hv (fun _ => one_pos) hvp)
  · rw [envy_le_iff]
    intro k
    simp only [util_zero, hrow]
    fin_cases k <;> simp [vEnvy, xEnvy] <;> linarith
  · have := (envy_le_iff (v := vEnvy ε) (B := 1) (p := p) (q := 0) (x := xEnvy) 4 _).mp le_rfl 2
    generalize envy (vEnvy ε) 1 p 0 xEnvy 4 = E at this ⊢
    simp only [util_zero, hrow] at this
    norm_num [vEnvy, xEnvy] at this
    linarith
  · simp only [hrow]
    simp [vEnvy, xEnvy]; ring

end ExperimentLib.KroerEtAl
