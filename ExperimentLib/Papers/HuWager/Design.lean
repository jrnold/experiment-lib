/-
Hu & Wager, "Switchback Experiments under Geometric Mixing" (arXiv:2209.00197v5), Definition 2:
the regular Bernoulli switchback design, and the counting identities behind the self-normalized
(Hájek) weights of the difference-in-means and bias-corrected estimators.

* `zz z i`, `path l z t`: the block assignment `Z_i` (extended by control past block `k − 1`) and
  the treatment path `W_t = Z_{⌊t/l⌋}`. `path_block`: `W_{il+s} = Z_i` for `s < l`.
* `k1`, `k0`: the numbers of treated and control blocks. `Ez f = 2^{−k} Σ_z f(z)`: the expectation
  under i.i.d. Bernoulli(1/2) block assignments.
* `sum_ind_div_k1` (the key Hájek identity): `Σ_z 1{Z_i = 1}/k_1 = (2^k − 1)/k` for every block,
  so `E[Z_i k/k_1; k_1 ≥ 1] = 1 − 2^{−k}`. `sum_ind_div_k0`: the same for control.
* `prw w`, `kww w`: the "no switch into block `i ≥ 1`" event `Z_i = Z_{i−1} = w` and its count
  (eq. (IPW)'s `k_{ww}`, summed over the paper's `i = 2, …, k`). `wb`, `sum_wb_le`: the
  self-normalized burn-in weights `1{Z_i = Z_{i−1} = w}/k_{ww}` (`0/0 = 0`) sum to at most one.
-/
module

public import ExperimentLib.Papers.HuWager.Model
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

namespace HuWager

variable {k : ℕ}

/-- The [assignment of block `i`](goal), [`Z_i`](hyp:z), as a function on `ℕ` (control past the
last block). -/
def zz (z : Fin k → Bool) (i : ℕ) : Bool := if h : i < k then z ⟨i, h⟩ else false

/-- The [treatment path](goal) `W_t = Z_{⌊t/l⌋}` of [the block assignment `z`](hyp:z) with [block
length `l`](hyp:l). -/
def path (l : ℕ) (z : Fin k → Bool) (t : ℕ) : Bool := zz z (t / l)

@[simp] lemma zz_fin (z : Fin k → Bool) (i : Fin k) : zz z i = z i := by simp [zz, i.isLt]

/-- [`W_{il+s} = Z_i`](goal) for [a position `s < l`](hyp:hs). -/
lemma path_block {l : ℕ} (z : Fin k → Bool) (i : ℕ) {s : ℕ} (hs : s < l) :
    path l z (i * l + s) = zz z i := by
  unfold path
  rw [show i * l + s = s + l * i by ring, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hs, zero_add]

/-- The [number of treated blocks](goal) `k_1`. -/
noncomputable def k1 (z : Fin k → Bool) : ℝ := ∑ i, if z i then 1 else 0

/-- The [number of control blocks](goal) `k_0`. -/
noncomputable def k0 (z : Fin k → Bool) : ℝ := ∑ i, if z i then 0 else 1

/-- The [expectation under i.i.d. Bernoulli(1/2) block assignments](goal). -/
noncomputable def Ez (f : (Fin k → Bool) → ℝ) : ℝ := (∑ z, f z) / 2 ^ k

lemma card_assign : ((Finset.univ : Finset (Fin k → Bool)).card : ℝ) = 2 ^ k := by
  simp

/-- The [block-permutation map](goal) `z ↦ z ∘ σ`. -/
def permAssign (σ : Equiv.Perm (Fin k)) : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun z := z ∘ σ
  invFun z := z ∘ σ.symm
  left_inv z := by funext x; simp
  right_inv z := by funext x; simp

/-- The [label-flip map](goal) `z ↦ ¬z`. -/
def flipAssign : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun z := fun i => !z i
  invFun z := fun i => !z i
  left_inv z := by funext x; simp
  right_inv z := by funext x; simp

lemma k1_perm (σ : Equiv.Perm (Fin k)) (z : Fin k → Bool) : k1 (permAssign σ z) = k1 z := by
  unfold k1
  exact Equiv.sum_comp σ (fun i => if z i then (1 : ℝ) else 0)

lemma k0_flip (z : Fin k → Bool) : k0 (flipAssign z) = k1 z := by
  unfold k0 k1 flipAssign
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : z i <;> simp [h]

lemma k1_eq_zero_iff (z : Fin k → Bool) : k1 z = 0 ↔ z = fun _ => false := by
  unfold k1
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)]
  constructor
  · intro h; funext i
    have := h i (mem_univ _)
    cases hz : z i <;> simp_all
  · rintro rfl i _; simp

lemma sum_ind_div_k1_eq (i j : Fin k) :
    ∑ z : Fin k → Bool, (if z i then 1 / k1 z else 0)
      = ∑ z : Fin k → Bool, (if z j then 1 / k1 z else 0) := by
  rw [← Equiv.sum_comp (permAssign (Equiv.swap i j))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [k1_perm]
  simp [permAssign]

lemma sum_blocks_ind_div_k1 (z : Fin k → Bool) :
    ∑ i, (if z i then 1 / k1 z else 0) = if z = (fun _ => false) then 0 else 1 := by
  have : ∑ i, (if z i then 1 / k1 z else 0) = k1 z * (1 / k1 z) := by
    unfold k1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [this]
  split_ifs with h
  · rw [(k1_eq_zero_iff z).mpr h, zero_mul]
  · rw [mul_one_div_cancel ((k1_eq_zero_iff z).not.mpr h)]

/-- **The Hájek identity.** For [every block `i`](hyp:i) of [`k ≥ 1` blocks](hyp:hk),
[`Σ_z 1{Z_i = 1}/k_1 = (2^k − 1)/k`](goal), i.e. `E[Z_i k/k_1; k_1 ≥ 1] = 1 − 2^{−k}`. -/
theorem sum_ind_div_k1 (hk : 0 < k) (i : Fin k) :
    ∑ z : Fin k → Bool, (if z i then 1 / k1 z else 0) = (2 ^ k - 1) / k := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have htot : ∑ j : Fin k, ∑ z : Fin k → Bool, (if z j then 1 / k1 z else 0) = 2 ^ k - 1 := by
    rw [Finset.sum_comm]
    simp_rw [sum_blocks_ind_div_k1]
    have e : ∀ z : Fin k → Bool, (if z = (fun _ => false) then (0 : ℝ) else 1)
        = 1 - (if z = (fun _ => false) then 1 else 0) := fun z => by split_ifs <;> norm_num
    simp only [e, Finset.sum_sub_distrib]
    simp
  simp_rw [sum_ind_div_k1_eq _ i, Finset.sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at htot
  field_simp
  linarith

/-- [The same identity for control](goal): `Σ_z 1{Z_i = 0}/k_0 = (2^k − 1)/k`. -/
theorem sum_ind_div_k0 (hk : 0 < k) (i : Fin k) :
    ∑ z : Fin k → Bool, (if z i then 0 else 1 / k0 z) = (2 ^ k - 1) / k := by
  rw [← sum_ind_div_k1 hk i, ← Equiv.sum_comp flipAssign]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [k0_flip]
  cases h : z i <;> simp [flipAssign, h]

/-! ### No-switch events for the bias-corrected estimator -/

/-- [Block `i ≥ 1` and its predecessor both get treatment `w`](goal): `Z_i = Z_{i−1} = w`. -/
def prw (w : Bool) (z : Fin k → Bool) (i : Fin k) : Prop :=
  1 ≤ (i : ℕ) ∧ z i = w ∧ zz z ((i : ℕ) - 1) = w

instance (w : Bool) (z : Fin k → Bool) (i : Fin k) : Decidable (prw w z i) := by
  unfold prw; infer_instance

/-- The [number of blocks `i ≥ 1` with `Z_i = Z_{i−1} = w`](goal) (`k_{ww}`). -/
noncomputable def kww (w : Bool) (z : Fin k → Bool) : ℝ := ∑ i, if prw w z i then 1 else 0

/-- The [self-normalized burn-in weight](goal) `1{Z_i = Z_{i−1} = w}/k_{ww}`. -/
noncomputable def wb (w : Bool) (z : Fin k → Bool) (i : Fin k) : ℝ :=
  if prw w z i then 1 / kww w z else 0

lemma wb_nonneg (w : Bool) (z : Fin k → Bool) (i : Fin k) : 0 ≤ wb w z i := by
  unfold wb
  split_ifs
  · exact div_nonneg zero_le_one (Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num)
  · exact le_rfl

/-- [The burn-in weights of an assignment sum to at most one](goal). -/
lemma sum_wb_le (w : Bool) (z : Fin k → Bool) : ∑ i, wb w z i ≤ 1 := by
  have : ∑ i, wb w z i = kww w z * (1 / kww w z) := by
    rw [show kww w z * (1 / kww w z)
        = ∑ i, (if prw w z i then (1 : ℝ) else 0) * (1 / kww w z) from by
      rw [← Finset.sum_mul]; rfl]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wb; split_ifs <;> simp
  rw [this]
  rcases eq_or_ne (kww w z) 0 with h | h
  · rw [h]; norm_num
  · rw [mul_one_div_cancel h]

end HuWager
