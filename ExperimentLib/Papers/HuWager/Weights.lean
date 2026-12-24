/-
Hu & Wager, "Switchback Experiments under Geometric Mixing" (arXiv:2209.00197v5): the `O(1/k)`
term of Theorem 5 (Lemma 16), with an explicit constant.

Without carryover the bias of the bias-corrected estimator is governed by the design averages
`A_i = E[1{Z_i = Z_{i−1} = 1}/k_{11}]` of its burn-in weights (`bc_design_eq`). The paper expands
the ratio to get `A_i = 1/k + O(1/k²)` uniformly in `i`. Here the sum `Σ_i |A_i − 1/k|` is bounded
directly by second moments, with no tail bound on `k_{11}`.

* `allOn`, `Ez_allOn`: the probability that every block of a set `S` is treated is `2^{−|S|}`.
* `Ez_noSwitch`, `Ez_noSwitch_mul_far`: `q_i = 1{Z_i = Z_{i−1} = 1}` has mean `1/4`, and `q_i`,
  `q_j` are uncorrelated for `|i − j| ≥ 2`. So `|Cov(q_i, k_{11})| ≤ 9/16` (`abs_covSum_le`).
* `sq_mul_wb`: with `m = E k_{11}`, `m² q/k_{11} = q (2m − k_{11}) + (q/k_{11}) (k_{11} − m)²`.
  Averaging, and summing the last term over blocks, which gives at most `Var k_{11}`,
  `sum_abs_bcWeight_sub_le` gets `Σ_i |A_i − 1/k| ≤ 38/k`.
* `abs_bc_design_le`: the bias without carryover is at most `78Λ/k`.
* `bc_bias_le_paper` (Theorem 5, bias): `|E τ̂_BC − τ_GATE| ≤ 4Λρ^b/((1 − ρ) l) + 78Λ/k`.
-/
module

public import ExperimentLib.Papers.HuWager.Bias

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

namespace HuWager

open Chain

variable {k : ℕ}

/-! ### Moments of the no-switch indicators -/

/-- [Indicator that every block of `S` is treated](goal). -/
def allOn (S : Finset (Fin k)) (z : Fin k → Bool) : ℝ := if ∀ a ∈ S, z a = true then 1 else 0

lemma allOn_mul (S S' : Finset (Fin k)) (z : Fin k → Bool) :
    allOn S z * allOn S' z = allOn (S ∪ S') z := by
  unfold allOn
  by_cases h : ∀ a ∈ S, z a = true
  · by_cases h' : ∀ a ∈ S', z a = true
    · have hu : ∀ a ∈ S ∪ S', z a = true := fun a ha => (mem_union.mp ha).elim (h a) (h' a)
      rw [ite_eq_left h, ite_eq_left h', ite_eq_left hu, one_mul]
    · have hu : ¬ ∀ a ∈ S ∪ S', z a = true := fun hu => h' fun a ha => hu a (mem_union_right _ ha)
      rw [ite_eq_right h', ite_eq_right hu, mul_zero]
  · have hu : ¬ ∀ a ∈ S ∪ S', z a = true := fun hu => h fun a ha => hu a (mem_union_left _ ha)
    rw [ite_eq_right h, ite_eq_right hu, zero_mul]

/-- [Every block of `S` is treated with probability `2^{−|S|}`](goal). -/
lemma Ez_allOn (S : Finset (Fin k)) : Ez (allOn S) = (1 / 2) ^ S.card := by
  have h : ∀ z : Fin k → Bool,
      allOn S z = ∏ a, (if a ∈ S then (if z a = true then (1 : ℝ) else 0) else 1) := by
    intro z
    rw [Finset.prod_ite_mem, univ_inter, Finset.prod_boole]
    unfold allOn
    split_ifs <;> rfl
  have h2 : ∑ z : Fin k → Bool, allOn S z = 2 ^ k * (1 / 2) ^ S.card := by
    simp_rw [h]
    have hp := Finset.prod_univ_sum (fun _ : Fin k => (univ : Finset Bool))
      (fun a b => if a ∈ S then (if b = true then (1 : ℝ) else 0) else 1)
    rw [Fintype.piFinset_univ] at hp
    rw [← hp]
    have e : ∀ a : Fin k, ∑ b : Bool, (if a ∈ S then (if b = true then (1 : ℝ) else 0) else 1)
        = 2 * (if a ∈ S then 1 / 2 else 1) := by
      intro a
      by_cases ha : a ∈ S <;> simp [ha]
    simp_rw [e, Finset.prod_mul_distrib, Finset.prod_ite_mem, univ_inter, Finset.prod_const,
      card_univ, Fintype.card_fin]
  unfold Ez
  rw [h2, mul_div_cancel_left₀ _ (by positivity)]

lemma Ez_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin k → Bool) → ℝ) :
    Ez (fun z => ∑ j ∈ s, f j z) = ∑ j ∈ s, Ez (f j) := by
  unfold Ez
  rw [Finset.sum_comm, Finset.sum_div]

lemma Ez_nonneg {f : (Fin k → Bool) → ℝ} (h : ∀ z, 0 ≤ f z) : 0 ≤ Ez f :=
  div_nonneg (Finset.sum_nonneg fun z _ => h z) (by positivity)

/-- The [no-switch indicator](goal) `q_i = 1{i ≥ 1, Z_i = Z_{i−1} = 1}`. -/
noncomputable def noSwitch (i : Fin k) (z : Fin k → Bool) : ℝ := if prw true z i then 1 else 0

/-- The [block before `i`](goal) (`0` for `i = 0`). -/
def prev (i : Fin k) : Fin k := ⟨(i : ℕ) - 1, by omega⟩

lemma noSwitch_eq {i : Fin k} (hi : 1 ≤ (i : ℕ)) (z : Fin k → Bool) :
    noSwitch i z = allOn {i, prev i} z := by
  unfold noSwitch allOn
  have hp : zz z ((i : ℕ) - 1) = z (prev i) := zz_fin z (prev i)
  have : prw true z i ↔ ∀ a ∈ ({i, prev i} : Finset (Fin k)), z a = true := by
    unfold prw
    rw [hp]
    simp [hi]
  simp only [this]

lemma noSwitch_zero {i : Fin k} (hi : ¬ 1 ≤ (i : ℕ)) (z : Fin k → Bool) : noSwitch i z = 0 := by
  unfold noSwitch prw
  simp [hi]

lemma noSwitch_nonneg (i : Fin k) (z : Fin k → Bool) : 0 ≤ noSwitch i z := by
  unfold noSwitch; split_ifs <;> norm_num

lemma noSwitch_le_one (i : Fin k) (z : Fin k → Bool) : noSwitch i z ≤ 1 := by
  unfold noSwitch; split_ifs <;> norm_num

lemma kww_eq_sum (z : Fin k → Bool) : kww true z = ∑ i, noSwitch i z := rfl

lemma card_pair {i : Fin k} (hi : 1 ≤ (i : ℕ)) : ({i, prev i} : Finset (Fin k)).card = 2 := by
  refine Finset.card_pair fun h => ?_
  have := congrArg Fin.val h
  simp only [prev] at this
  omega

/-- [`E q_i = 1/4`](goal) for [`i ≥ 1`](hyp:hi). -/
lemma Ez_noSwitch {i : Fin k} (hi : 1 ≤ (i : ℕ)) : Ez (noSwitch i) = 1 / 4 := by
  rw [show noSwitch i = allOn {i, prev i} from funext (noSwitch_eq hi), Ez_allOn, card_pair hi]
  norm_num

/-- [`E q_i q_j = 1/16`](goal) for [blocks at least two apart](hyp:hij). -/
lemma Ez_noSwitch_mul_far {i j : Fin k} (hi : 1 ≤ (i : ℕ)) (hj : 1 ≤ (j : ℕ))
    (hij : ¬ ((j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1)) :
    Ez (fun z => noSwitch i z * noSwitch j z) = 1 / 16 := by
  simp_rw [noSwitch_eq hi, noSwitch_eq hj, allOn_mul]
  have hd : Disjoint ({i, prev i} : Finset (Fin k)) {j, prev j} := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [mem_insert, mem_singleton, prev, Fin.ext_iff] at ha hb
    omega
  rw [Ez_allOn, Finset.card_union_of_disjoint hd, card_pair hi, card_pair hj]
  norm_num

lemma Ez_noSwitch_mul_mem {i j : Fin k} (hi : 1 ≤ (i : ℕ)) :
    |Ez (fun z => noSwitch i z * noSwitch j z) - 1 / 16| ≤ 3 / 16 := by
  have h0 : 0 ≤ Ez (fun z => noSwitch i z * noSwitch j z) :=
    Ez_nonneg fun z => mul_nonneg (noSwitch_nonneg i z) (noSwitch_nonneg j z)
  have h1 : Ez (fun z => noSwitch i z * noSwitch j z) ≤ Ez (noSwitch i) :=
    Ez_mono fun z => mul_le_of_le_one_right (noSwitch_nonneg i z) (noSwitch_le_one j z)
  rw [Ez_noSwitch hi] at h1
  rw [abs_le]
  constructor <;> linarith

/-- The [covariance of `q_i` with `k_{11} = Σ_{j ≥ 1} q_j`](goal), as a sum over the blocks
`j ≥ 1`. -/
noncomputable def covSum (i : Fin k) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin k => 1 ≤ (j : ℕ)),
    (Ez (fun z => noSwitch i z * noSwitch j z) - 1 / 16)

/-- [`|Cov(q_i, k_{11})| ≤ 9/16`](goal): only the blocks `i − 1`, `i`, `i + 1` contribute. -/
lemma abs_covSum_le {i : Fin k} (hi : 1 ≤ (i : ℕ)) : |covSum i| ≤ 9 / 16 := by
  unfold covSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∀ j ∈ univ.filter (fun j : Fin k => 1 ≤ (j : ℕ)),
      |Ez (fun z => noSwitch i z * noSwitch j z) - 1 / 16|
        ≤ if (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1 then (3 / 16 : ℝ) else 0 := by
    intro j hj
    have hj1 : 1 ≤ (j : ℕ) := (mem_filter.mp hj).2
    split_ifs with h
    · exact Ez_noSwitch_mul_mem hi
    · rw [Ez_noSwitch_mul_far hi hj1 h, sub_self, abs_zero]
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (((univ.filter (fun j : Fin k => 1 ≤ (j : ℕ))).filter
      (fun j : Fin k => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1)).card) ≤ 3 := by
    have h := Finset.card_le_card_of_injOn (t := Finset.Icc ((i : ℕ) - 1) (i + 1))
      (s := (univ.filter (fun j : Fin k => 1 ≤ (j : ℕ))).filter
        (fun j : Fin k => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1)) (fun j => (j : ℕ))
      (fun j hj => by
        have h := (mem_filter.mp hj).2
        have h1 : (i : ℕ) - 1 ≤ (j : ℕ) := by omega
        exact mem_coe.mpr (mem_Icc.mpr ⟨h1, h.1⟩))
      (fun a _ b _ hab => Fin.ext hab)
    rw [Nat.card_Icc] at h
    omega
  have hcard' : ((((univ.filter (fun j : Fin k => 1 ≤ (j : ℕ))).filter
      (fun j : Fin k => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1)).card : ℕ) : ℝ) ≤ 3 := by
    exact_mod_cast hcard
  linarith

/-! ### The burn-in weights -/

lemma card_later (hk : 0 < k) :
    ((univ.filter (fun j : Fin k => 1 ≤ (j : ℕ))).card : ℝ) = (k : ℝ) - 1 := by
  have h : univ.filter (fun j : Fin k => 1 ≤ (j : ℕ)) = univ.erase ⟨0, hk⟩ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq, Fin.ext_iff]
    omega
  rw [h, Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    Nat.cast_sub (by omega), Nat.cast_one]

lemma sum_noSwitch_later (z : Fin k → Bool) :
    kww true z = ∑ j ∈ univ.filter (fun j : Fin k => 1 ≤ (j : ℕ)), noSwitch j z := by
  rw [kww_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · exact noSwitch_zero h z

/-- [`E q_i k_{11} = (k − 1)/16 + Cov(q_i, k_{11})`](goal). -/
lemma Ez_noSwitch_mul_kww (hk : 0 < k) (i : Fin k) :
    Ez (fun z => noSwitch i z * kww true z) = ((k : ℝ) - 1) / 16 + covSum i := by
  simp_rw [sum_noSwitch_later, Finset.mul_sum]
  rw [Ez_sum]
  unfold covSum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_later hk]
  ring

lemma Ez_kww (hk : 0 < k) : Ez (k := k) (kww true) = ((k : ℝ) - 1) / 4 := by
  rw [show kww (k := k) true = fun z => ∑ j ∈ univ.filter (fun j : Fin k => 1 ≤ (j : ℕ)),
    noSwitch j z from funext sum_noSwitch_later, Ez_sum]
  rw [Finset.sum_congr rfl fun j hj => Ez_noSwitch (mem_filter.mp hj).2, Finset.sum_const,
    nsmul_eq_mul, card_later hk]
  ring

/-- [The exact second-order expansion of a self-normalized weight](goal) about `m`: with
`q = 1{Z_i = Z_{i−1} = 1}`, `m² q/k_{11} = q (2m − k_{11}) + (q/k_{11}) (k_{11} − m)²`. -/
lemma sq_mul_wb (m : ℝ) (i : Fin k) (z : Fin k → Bool) :
    m ^ 2 * wb true z i
      = noSwitch i z * (2 * m - kww true z) + wb true z i * (kww true z - m) ^ 2 := by
  by_cases h : prw true z i
  · have hK : kww true z ≠ 0 := by
      have h1 : noSwitch i z ≤ kww true z := by
        rw [kww_eq_sum]
        exact Finset.single_le_sum (fun j _ => noSwitch_nonneg j z) (mem_univ i)
      have h2 : noSwitch i z = 1 := ite_eq_left h
      intro h0
      linarith
    have hw : wb true z i = 1 / kww true z := ite_eq_left h
    have hq : noSwitch i z = 1 := ite_eq_left h
    rw [hw, hq]
    field_simp
    ring
  · have hw : wb true z i = 0 := ite_eq_right h
    have hq : noSwitch i z = 0 := ite_eq_right h
    rw [hw, hq]
    ring

/-- With `m = E k_{11} = (k − 1)/4`, [`m² A_i = m/4 − Cov(q_i, k_{11}) + E[(q_i/k_{11}) (k_{11} −
m)²]`](goal). -/
lemma sq_mul_bcWeight (hk : 0 < k) {i : Fin k} (hi : 1 ≤ (i : ℕ)) {m : ℝ}
    (hm : m = ((k : ℝ) - 1) / 4) :
    m ^ 2 * bcWeight k i
      = m / 4 - covSum i + Ez (fun z => wb true z i * (kww true z - m) ^ 2) := by
  unfold bcWeight
  rw [Ez_const_mul]
  simp_rw [sq_mul_wb m i]
  rw [← Ez_add]
  have h : Ez (fun z => noSwitch i z * (2 * m - kww true z)) = m / 4 - covSum i := by
    have e : (fun z : Fin k → Bool => noSwitch i z * (2 * m - kww true z))
        = fun z => 2 * m * noSwitch i z - noSwitch i z * kww true z := by
      funext z; ring
    rw [e, ← Ez_sub, ← Ez_const_mul, Ez_noSwitch_mul_kww hk, Ez_noSwitch hi, hm]
    ring
  rw [h]

/-- [`Var k_{11} = Σ_{i ≥ 1} Cov(q_i, k_{11})`](goal). -/
lemma Ez_kww_sub_sq (hk : 0 < k) {m : ℝ} (hm : m = ((k : ℝ) - 1) / 4) :
    Ez (fun z : Fin k → Bool => (kww true z - m) ^ 2)
      = ∑ i ∈ univ.filter (fun i : Fin k => 1 ≤ (i : ℕ)), covSum i := by
  have e : (fun z : Fin k → Bool => (kww true z - m) ^ 2)
      = fun z => (∑ i ∈ univ.filter (fun i : Fin k => 1 ≤ (i : ℕ)), noSwitch i z * kww true z)
          - (2 * m * kww true z - allOn ∅ z * m ^ 2) := by
    funext z
    rw [← Finset.sum_mul, ← sum_noSwitch_later]
    have : allOn (∅ : Finset (Fin k)) z = 1 := by simp [allOn]
    rw [this]
    ring
  have hc : Ez (fun z : Fin k → Bool => allOn ∅ z * m ^ 2) = m ^ 2 := by
    have h := Ez_const_mul (m ^ 2) (allOn (∅ : Finset (Fin k)))
    rw [Ez_allOn, card_empty, pow_zero, mul_one] at h
    simp_rw [mul_comm _ (m ^ 2)]
    exact h.symm
  rw [e, ← Ez_sub, ← Ez_sub, Ez_sum, hc, ← Ez_const_mul, Ez_kww hk]
  simp_rw [Ez_noSwitch_mul_kww hk]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_later hk, hm]
  ring

/-- **The burn-in weights are `1/k` up to `O(1/k)` in total.** For [`k ≥ 1`](hyp:hk), [`Σ_i |A_i −
1/k| ≤ 38/k`](goal), with `A_i = E[1{Z_i = Z_{i−1} = 1}/k_{11}]`. -/
theorem sum_abs_bcWeight_sub_le (hk : 0 < k) :
    ∑ i : Fin k, |bcWeight k i - 1 / k| ≤ 38 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hA0 : bcWeight k ⟨0, hk⟩ = 0 := by
    unfold bcWeight Ez
    simp [wb_zero hk]
  set S := univ.filter (fun i : Fin k => 1 ≤ (i : ℕ)) with hS
  have hSe : S = univ.erase ⟨0, hk⟩ := by
    ext j
    simp only [hS, mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq, Fin.ext_iff]
    omega
  have hsplit : ∑ i : Fin k, |bcWeight k i - 1 / k|
      = 1 / k + ∑ i ∈ S, |bcWeight k i - 1 / k| := by
    rw [hSe, ← Finset.add_sum_erase _ _ (mem_univ (⟨0, hk⟩ : Fin k)), hA0, zero_sub, abs_neg,
      abs_of_pos (by positivity)]
  rw [hsplit]
  have hcard : (S.card : ℝ) = (k : ℝ) - 1 := card_later hk
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · have hk1 : k = 1 := by omega
    have hSc : S.card = 0 := by
      have : (S.card : ℝ) = 0 := by rw [hcard, hk1]; norm_num
      exact_mod_cast this
    rw [Finset.card_eq_zero.mp hSc, Finset.sum_empty, add_zero]
    exact div_le_div_of_nonneg_right (by norm_num) hk'.le
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast h2
  set N : ℝ := (k : ℝ) - 1 with hN
  have hN0 : 0 < N := by linarith
  set m : ℝ := N / 4 with hm
  have hm0 : 0 < m := by positivity
  set R : Fin k → ℝ := fun i => Ez (fun z => wb true z i * (kww true z - m) ^ 2) with hR
  have hR0 : ∀ i, 0 ≤ R i := fun i => Ez_nonneg fun z => mul_nonneg (wb_nonneg _ _ _) (sq_nonneg _)
  -- each deviation from `1/(k − 1)`
  have hdev : ∀ i ∈ S, m ^ 2 * |bcWeight k i - 1 / N| ≤ R i + 9 / 16 := by
    intro i hi
    have hi1 : 1 ≤ (i : ℕ) := (mem_filter.mp hi).2
    have h := sq_mul_bcWeight hk hi1 (m := m) rfl
    have e : m ^ 2 * (bcWeight k i - 1 / N) = R i - covSum i := by
      rw [mul_sub, h]
      have : m ^ 2 * (1 / N) = m / 4 := by rw [hm]; field_simp
      rw [this]
      ring
    have e2 : m ^ 2 * |bcWeight k i - 1 / N| = |R i - covSum i| := by
      rw [← e, abs_mul, abs_of_nonneg (sq_nonneg m)]
    rw [e2]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (hR0 i)]
    linarith [abs_covSum_le hi1]
  -- the remainders sum to at most the variance of `k_{11}`
  have hRsum : ∑ i ∈ S, R i ≤ N * (9 / 16) := by
    calc ∑ i ∈ S, R i ≤ ∑ i, R i :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hR0 i
      _ = Ez (fun z => ∑ i, wb true z i * (kww true z - m) ^ 2) := (Ez_sum _ _).symm
      _ ≤ Ez (fun z => (kww true z - m) ^ 2) := by
          refine Ez_mono fun z => ?_
          rw [← Finset.sum_mul]
          exact mul_le_of_le_one_left (sq_nonneg _) (sum_wb_le true z)
      _ = ∑ i ∈ S, covSum i := Ez_kww_sub_sq hk rfl
      _ ≤ ∑ i ∈ S, (9 / 16 : ℝ) := Finset.sum_le_sum fun i hi =>
          (le_abs_self _).trans (abs_covSum_le (mem_filter.mp hi).2)
      _ = N * (9 / 16) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hsumN : ∑ i ∈ S, |bcWeight k i - 1 / N| ≤ 18 / N := by
    have h : m ^ 2 * ∑ i ∈ S, |bcWeight k i - 1 / N| ≤ 9 / 8 * N := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum hdev).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      linarith
    have h' : 9 / 8 * N = m ^ 2 * (18 / N) := by rw [hm]; field_simp; norm_num
    rw [h'] at h
    exact le_of_mul_le_mul_left h (by positivity)
  have hshift : ∑ i ∈ S, |bcWeight k i - 1 / k| ≤ 18 / N + 1 / k := by
    have hpt : ∀ i ∈ S, |bcWeight k i - 1 / k| ≤ |bcWeight k i - 1 / N| + (1 / N - 1 / k) := by
      intro i _
      have h0 : 0 ≤ 1 / N - 1 / (k : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hN0 (by linarith))
      calc |bcWeight k i - 1 / k| = |(bcWeight k i - 1 / N) + (1 / N - 1 / k)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_of_nonneg h0])
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    have : N * (1 / N - 1 / (k : ℝ)) = 1 / k := by
      field_simp
      rw [hN]; ring
    rw [this]
    linarith
  have hNk : 18 / N ≤ 36 / k := by
    rw [div_le_div_iff₀ hN0 hk']
    linarith
  calc 1 / (k : ℝ) + ∑ i ∈ S, |bcWeight k i - 1 / k| ≤ 1 / k + (36 / k + 1 / k) := by linarith
    _ = 38 / k := by ring

/-! ### Theorem 5's bias -/

section Bias

variable {St : Type*} [MeasurableSpace St] (C : Chain St) (D D1 D0 : Measure St)

/-- **The `O(1/k)` of Theorem 5.** Under [`|μ_t(S_t, W_t)| ≤ Λ` a.s.](hyp:hΛ), for [`0 < k`, `b <
l`](hyp:hk,hbl), the bias the bias-corrected estimator would have without carryover is [at most
`78Λ/k`](goal). -/
theorem abs_bc_design_le [IsProbabilityMeasure D1] [IsProbabilityMeasure D0] {Λ : ℝ} {l b : ℕ}
    (hΛ : SwitchbackBounded C Λ D D1 D0 k l) (hk : 0 < k) (hbl : b < l) :
    |Ez (k := k) (bcGiven l b (mPure C D1 D0 l)) - gate (C.tau D1 D0) k l| ≤ 78 * Λ / k := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hbl' : (b : ℝ) ≤ l := by exact_mod_cast hbl.le
  have hΛ0 : 0 ≤ Λ := hΛ.nonneg hk (by omega)
  have hτ := hΛ.abs_tau_le
  rw [bc_design_eq C D1 D0 hk hbl]
  refine (abs_add_le _ _).trans ?_
  have h1 : |-(((l : ℝ) - b) / l * ((1 / 2) ^ k * fate (C.tau D1 D0) k l b))| ≤ 2 * Λ / k := by
    have hr0 : 0 ≤ ((l : ℝ) - b) / l := div_nonneg (by linarith) hl.le
    have hr1 : ((l : ℝ) - b) / l ≤ 1 := by
      rw [div_le_one hl]
      linarith [Nat.cast_nonneg (α := ℝ) b]
    have hp : (1 / 2 : ℝ) ^ k ≤ 1 / k := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le hk' (by exact_mod_cast Nat.lt_two_pow_self.le)
    have hf := abs_fate_le (b := b) (l := l) hk hbl hτ
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg (by positivity)]
    calc ((l : ℝ) - b) / l * ((1 / 2) ^ k * |fate (C.tau D1 D0) k l b|)
        ≤ 1 * (1 / k * (2 * Λ)) := by
          refine mul_le_mul hr1 (mul_le_mul hp hf (abs_nonneg _) (by positivity)) ?_ zero_le_one
          positivity
      _ = 2 * Λ / k := by ring
  have h2 : |(∑ i : Fin k, (bcWeight k i - 1 / k) * ∑ s ∈ range b, C.tau D1 D0 (i * l + s)) / l|
      ≤ 76 * Λ / k := by
    rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
    have hin : ∀ i : Fin k, |∑ s ∈ range b, C.tau D1 D0 (i * l + s)| ≤ l * (2 * Λ) := by
      intro i
      calc |∑ s ∈ range b, C.tau D1 D0 (i * l + s)| ≤ ∑ s ∈ range b, 2 * Λ :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs =>
              hτ _ (block_lt i (by have := mem_range.mp hs; omega)))
        _ = b * (2 * Λ) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
        _ ≤ l * (2 * Λ) := mul_le_mul_of_nonneg_right hbl' (by positivity)
    calc |∑ i : Fin k, (bcWeight k i - 1 / k) * ∑ s ∈ range b, C.tau D1 D0 (i * l + s)|
        ≤ ∑ i : Fin k, |bcWeight k i - 1 / k| * (l * (2 * Λ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hin i) (abs_nonneg _)
      _ ≤ 38 / k * (l * (2 * Λ)) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_abs_bcWeight_sub_le hk) (by positivity)
      _ = 76 * Λ / k * l := by ring
  calc _ ≤ 2 * Λ / k + 76 * Λ / k := add_le_add h1 h2
    _ = 78 * Λ / k := by ring

/-- **Theorem 5 / Lemma 16, bias of the bias-corrected estimator.** Under [geometric mixing with
rate `0 ≤ ρ < 1`](hyp:hρ,hρ1,hc) and [`|μ_t(S_t, W_t)| ≤ Λ` a.s.](hyp:hΛ), for [`0 < k`,
`b < l`](hyp:hk,hbl), [`|E τ̂_BC − τ_GATE| ≤ 4Λρ^b/((1 − ρ) l) + 78Λ/k`](goal): the paper's `O(1/k)`
is at most `78Λ/k`. -/
theorem bc_bias_le_paper [IsProbabilityMeasure D] [IsProbabilityMeasure D1]
    [IsProbabilityMeasure D0] {ρ Λ : ℝ} {l b : ℕ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : C.Contraction ρ (k * l)) (hΛ : SwitchbackBounded C Λ D D1 D0 k l) (hk : 0 < k)
    (hbl : b < l) :
    |Ez (k := k) (bcGiven l b (mAct C D l)) - gate (C.tau D1 D0) k l|
      ≤ 4 * Λ * ρ ^ b / ((1 - ρ) * l) + 78 * Λ / k :=
  (bc_bias_le_design C D D1 D0 hρ hρ1 hc hΛ hk hbl).trans
    (add_le_add le_rfl (abs_bc_design_le C D D1 D0 hΛ hk hbl))

end Bias

end HuWager
