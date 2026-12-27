module

public import ExperimentLib.Papers.KroerEtAl.Bounds
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Counterexamples to statements of Sections 3 and 4

## Main results

* `equilibrium_not_pareto`, `equilibrium_no_negishi_weights`, `equilibrium_not_nsw_max`: a
  supply-aware equilibrium (Definition 2) can be Pareto dominated.
* `multiple_equilibria`: supply-aware equilibria with different prices.
* `envy_mms_unequal_budgets`: Theorems 3 and 7 fail for envy and MMS when budgets differ.
* `nsw_true_values_counterexample`, `nsw_unequal_budgets_counterexample`: Theorem 5.
* `global_printed_weight_counterexample`: the weight `w₁` printed in Theorem 1.
* `paretoGap_example`: the example of Section 4.3, corrected.
* `allocation_not_continuous`: equilibrium allocations are not continuous in the values (Remark 1).

Buyers and items are numbered from 1 in the text, as in the paper; the Lean indices start at 0.

## References

* [kroer2021computing]
-/

open Finset Filter Topology ExperimentLib.Economics.Fisher

@[expose] public section

namespace ExperimentLib.KroerEtAl

/-! ### A supply-aware equilibrium that is not efficient -/

/-- [Values of two buyers who each want one of two items](goal). -/
def vId : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- [Buyer 1 holds item 1 and half of item 2, which is worthless to them](goal). -/
noncomputable def xWaste : Fin 2 → Fin 2 → ℝ := ![![1, 1 / 2], ![0, 1 / 2]]

theorem isEquilibrium_xWaste : IsEquilibrium vId 1 1 ![0, 2] xWaste := by
  refine ⟨fun j => ?_, fun i => ⟨⟨fun j => ?_, ?_, fun j => ?_⟩, fun z hz => ?_⟩, fun j => ?_⟩
  · fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> norm_num [xWaste]
  · fin_cases i <;> norm_num [xWaste, cost, Fin.sum_univ_two]
  · fin_cases i <;> fin_cases j <;> norm_num [xWaste]
  · obtain ⟨-, h1, h2⟩ := hz
    have a := h2 0
    simp only [cost, Fin.sum_univ_two] at h1
    fin_cases i <;> simp [value, vId, xWaste, Fin.sum_univ_two] at h1 a ⊢ <;> linarith
  · fin_cases j <;> norm_num [xWaste, Fin.sum_univ_two]

theorem isWalrasian_vId : IsWalrasian vId 1 1 1 vId := by
  refine ⟨fun j => zero_le_one, fun i j => ?_, fun i => ?_, fun i z hz hc => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [vId]
  · fin_cases i <;> simp [vId, cost, Fin.sum_univ_two]
  · have a := hz 0
    have b := hz 1
    simp only [cost, Fin.sum_univ_two] at hc
    fin_cases i <;> simp [value, vId, Fin.sum_univ_two] at hc a b ⊢ <;> linarith
  · fin_cases j <;> simp [vId, Fin.sum_univ_two]

/-- [An equilibrium of Definition 2 can have a Pareto improvement](goal). -/
theorem equilibrium_not_pareto : ∃ (v x y : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → ℝ),
    IsEquilibrium v 1 1 p x ∧ IsFeasible 1 y ∧ (∀ i, value v i (x i) ≤ value v i (y i)) ∧
      ∃ i, value v i (x i) < value v i (y i) := by
  refine ⟨vId, xWaste, vId, _, isEquilibrium_xWaste, isWalrasian_vId.isFeasible, fun i => ?_, 1, ?_⟩
  · fin_cases i <;> norm_num [value, vId, xWaste, Fin.sum_univ_two]
  · norm_num [value, vId, xWaste, Fin.sum_univ_two]

/-- [An equilibrium of Definition 2 need not maximize weighted welfare for any positive
weights](goal). -/
theorem equilibrium_no_negishi_weights : ∃ (v x : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → ℝ),
    IsEquilibrium v 1 1 p x ∧ ∀ β : Fin 2 → ℝ, (∀ i, 0 < β i) → ¬ ∀ y, IsFeasible 1 y →
      ∑ i, β i * value v i (y i) ≤ ∑ i, β i * value v i (x i) := by
  refine ⟨vId, xWaste, _, isEquilibrium_xWaste, fun β hβ h => ?_⟩
  have := h vId isWalrasian_vId.isFeasible
  norm_num [value, vId, xWaste, Fin.sum_univ_two] at this
  linarith [hβ 1]

/-- [An equilibrium of Definition 2 with equal budgets need not maximize Nash welfare](goal). -/
theorem equilibrium_not_nsw_max : ∃ (v x y : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → ℝ),
    IsEquilibrium v 1 1 p x ∧ IsFeasible 1 y ∧ nsw v x < nsw v y := by
  refine ⟨vId, xWaste, vId, _, isEquilibrium_xWaste, isWalrasian_vId.isFeasible, ?_⟩
  norm_num [nsw, value, vId, xWaste, Fin.sum_univ_two, Fin.prod_univ_two]

/-- **Several equilibria.** [A market with supply-aware buyers can have equilibria with different
prices and different utilities](goal). -/
theorem multiple_equilibria : ∃ (v x x' : Fin 2 → Fin 2 → ℝ) (p p' : Fin 2 → ℝ),
    IsEquilibrium v 1 1 p x ∧ IsEquilibrium v 1 1 p' x' ∧ p ≠ p' ∧
      ∃ i, value v i (x i) ≠ value v i (x' i) := by
  refine ⟨vId, xWaste, vId, _, 1, isEquilibrium_xWaste, isWalrasian_vId.isEquilibrium,
    fun h => ?_, 1, ?_⟩
  · simpa using congrFun h 0
  · norm_num [value, vId, xWaste, Fin.sum_univ_two]

/-! ### Theorems 3 and 7 with unequal budgets -/

/-- **Theorems 3 and 7 need equal budgets.** One item worth 6 to both buyers, budgets 2 and 1,
price 3: [at this equilibrium, in the linear and in the quasi-linear market, buyer 2 has positive
envy and a positive MMS gap, although `V = V̂`](goal). -/
theorem envy_mms_unequal_budgets {q : ℝ} (hq : q = 0 ∨ q = 1) :
    ∃ (v : Fin 2 → Fin 1 → ℝ) (B : Fin 2 → ℝ) (p : Fin 1 → ℝ) (x : Fin 2 → Fin 1 → ℝ),
      IsEquilibriumOn Set.univ q v B 1 p x ∧ (∀ i, 0 < B i) ∧ normError v v = 0 ∧
        0 < envy v B p q x 1 ∧ 0 < mmsGap v B 1 p q x 1 := by
  have hq0 : 0 ≤ q := by rcases hq with rfl | rfl <;> norm_num
  have hq2 : q < 2 := by rcases hq with rfl | rfl <;> norm_num
  refine ⟨fun _ _ => 6, ![2, 1], fun _ => 3, ![fun _ => 2 / 3, fun _ => 1 / 3],
    ⟨fun _ => by norm_num, fun _ => Set.mem_univ _, fun i => ⟨fun j => ?_, ?_, fun j => ?_⟩,
      fun i z _ hz => ?_, fun j => ?_⟩, fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num [cost]
  · fin_cases i <;> norm_num
  · have h1 := hz.2.1
    fin_cases i <;> simp [util, value, cost] at h1 ⊢ <;> nlinarith
  · norm_num [Fin.sum_univ_two]
  · fin_cases i <;> norm_num
  · refine le_antisymm (sup'_le _ _ fun i _ => by simp [rowError]) ?_
    exact (rowError_nonneg _ _ 0).trans (rowError_le _ _ 0)
  · rw [← not_le, envy_le_iff]
    intro h
    have := h 0
    simp [util, value, cost] at this
    linarith
  · rw [← not_le, mmsGap_le_iff (s := (1 : Fin 1 → ℝ)) (fun _ => zero_le_one) _ le_rfl]
    intro h
    obtain ⟨k, hk⟩ := h (fun _ _ => 1 / 2)
      ⟨fun _ _ => by norm_num, fun _ => by norm_num [Fin.sum_univ_two]⟩
    simp [util, value, cost] at hk
    linarith

/-! ### Theorem 5 -/

/-- [Approximate values that make each buyer prefer the item that is worthless to them](goal). -/
noncomputable def vSwap : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1], ![1, 1 / 2]]

/-- [Each buyer holds the other buyer's item](goal). -/
def xSwap : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]

theorem isWalrasian_xSwap : IsWalrasian vSwap 1 1 1 xSwap := by
  refine ⟨fun j => zero_le_one, fun i j => ?_, fun i => ?_, fun i z hz hc => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [xSwap]
  · fin_cases i <;> simp [xSwap, cost, Fin.sum_univ_two]
  · have a := hz 0
    have b := hz 1
    simp only [cost, Fin.sum_univ_two] at hc
    fin_cases i <;> simp [value, vSwap, xSwap, Fin.sum_univ_two] at hc a b ⊢ <;> linarith
  · fin_cases j <;> simp [xSwap, Fin.sum_univ_two]

theorem isEGOptimal_vId : IsEGOptimal vId 1 1 vId :=
  isWalrasian_vId.isEGOptimal (fun i j => by fin_cases i <;> fin_cases j <;> simp [vId])
    (fun _ => one_pos) fun i => ⟨i, by fin_cases i <;> simp [vId]⟩

theorem isEGOptimal_xSwap : IsEGOptimal vSwap 1 1 xSwap :=
  isWalrasian_xSwap.isEGOptimal
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [vSwap])
    (fun _ => one_pos) fun i => ⟨i, by fin_cases i <;> norm_num [vSwap]⟩

/-- **Theorem 5 fails with Nash welfare as defined**, that is, under the true values: [with equal
budgets there are Eisenberg–Gale solutions `xs` for `v` and `x` for `v'`, with positive approximate
utilities at `xs`, for which the right side is zero and the left side is one](goal). -/
theorem nsw_true_values_counterexample : ∃ v v' xs x : Fin 2 → Fin 2 → ℝ,
    (∀ i j, 0 ≤ v i j ∧ 0 ≤ v' i j) ∧ IsEGOptimal v 1 1 xs ∧ IsEGOptimal v' 1 1 x ∧
      (∀ i, 0 < value v' i (xs i)) ∧
      (∏ i, (1 + rowError v v' i / value v' i (xs i))) * nsw v x < nsw v xs := by
  refine ⟨vId, vSwap, vId, xSwap, fun i j => ?_, isEGOptimal_vId, isEGOptimal_xSwap,
    fun i => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [vId, vSwap]
  · fin_cases i <;> norm_num [value, vId, vSwap, Fin.sum_univ_two]
  · norm_num [nsw, value, vId, vSwap, xSwap, Fin.sum_univ_two, Fin.prod_univ_two]

/-- **Theorem 5 fails with unequal budgets even as its proof reads it**, with Nash welfare of the
approximate solution under the approximate values: [with budgets 15 and 1, the right side is `15/16`
and the left side is one](goal). -/
theorem nsw_unequal_budgets_counterexample : ∃ (v v' xs x : Fin 2 → Fin 2 → ℝ) (B : Fin 2 → ℝ),
    (∀ i j, 0 ≤ v i j ∧ 0 ≤ v' i j) ∧ (∀ i, 0 < B i) ∧ IsEGOptimal v B 1 xs ∧
      IsEGOptimal v' B 1 x ∧ (∀ i, 0 < value v' i (xs i)) ∧
      (∏ i, (1 + rowError v v' i / value v' i (xs i))) * nsw v' x < nsw v xs := by
  have hB : ∀ i, 0 < (![15, 1] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> norm_num
  have h1 : IsWalrasian vId ![15, 1] 1 ![15, 1] vId := by
    refine ⟨fun j => (hB j).le, isWalrasian_vId.nonneg, fun i => ?_, fun i z hz hc => ?_,
      isWalrasian_vId.full⟩
    · fin_cases i <;> simp [vId, cost, Fin.sum_univ_two]
    · have a := hz 0
      have b := hz 1
      simp only [cost, Fin.sum_univ_two] at hc
      fin_cases i <;> simp [value, vId, Fin.sum_univ_two] at hc a b ⊢ <;> linarith
  have h2 : IsWalrasian (fun _ _ => 1) ![15, 1] 1 (fun _ : Fin 2 => 8)
      ![fun _ => 15 / 16, fun _ => 1 / 16] := by
    refine ⟨fun j => by norm_num, fun i j => ?_, fun i => ?_, fun i z hz hc => ?_, fun j => ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num [cost, Fin.sum_univ_two]
    · simp only [cost, Fin.sum_univ_two] at hc
      fin_cases i <;> simp [value, Fin.sum_univ_two] at hc ⊢ <;> linarith
    · norm_num [Fin.sum_univ_two]
  have hv0 : ∀ i j, 0 ≤ vId i j := isWalrasian_vId.nonneg
  refine ⟨vId, fun _ _ => 1, vId, ![fun _ => 15 / 16, fun _ => 1 / 16], ![15, 1],
    fun i j => ⟨hv0 i j, zero_le_one⟩, hB,
    h1.isEGOptimal hv0 hB fun i => ⟨i, by fin_cases i <;> simp [vId]⟩,
    h2.isEGOptimal (fun _ _ => zero_le_one) hB fun i => ⟨0, one_pos⟩, fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [value, vId, Fin.sum_univ_two]
  · norm_num [nsw, rowError, value, vId, Fin.sum_univ_two, Fin.prod_univ_two]

/-! ### Theorem 1: a misprinted weight -/

/-- **The weight `w₁` printed in the global display of Theorem 1 must be `wᵢ`.** [With one item,
values 1 and 3, weights 1 and 0, and `V = V̂`, the property holds and the printed inequality
fails](goal). -/
theorem global_printed_weight_counterexample : ∃ (v : Fin 2 → Fin 1 → ℝ) (w : Fin 2 → ℝ)
    (x x' : Fin 2 → Fin 1 → ℝ), (∀ i, 0 ≤ w i) ∧ IsFeasible 1 x ∧ IsFeasible 1 x' ∧
      ∑ i, w i * value v i (x' i) ≤ ∑ i, w i * value v i (x i) ∧
      ¬ ∑ i, w 0 * value v i (x' i) - ∑ i, w i * rowError v v i ≤
        ∑ i, w i * value v i (x i) := by
  refine ⟨![fun _ => 1, fun _ => 3], ![1, 0], ![fun _ => 1, fun _ => 0], fun _ _ => 1 / 2,
    fun i => ?_, ⟨fun i j => ?_, fun j => ?_⟩, ⟨fun i j => ?_, fun j => ?_⟩, ?_, ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_two]
  · norm_num
  · norm_num [Fin.sum_univ_two]
  · norm_num [value, Fin.sum_univ_two]
  · norm_num [value, rowError, Fin.sum_univ_two]

/-! ### Section 4.3: a large Pareto gap from a small error -/

/-- [The true values of the example in Section 4.3](goal). -/
def vGap (ε : ℝ) : Fin 2 → Fin 3 → ℝ := ![![1, ε, ε], ![0, 1, ε]]

/-- [The approximate values of the example in Section 4.3](goal). -/
def vGap' (ε : ℝ) : Fin 2 → Fin 3 → ℝ := ![![1, ε, 0], ![0, 1, ε]]

/-- [The printed equilibrium allocation](goal): item 2 is split. -/
noncomputable def xGap : Fin 2 → Fin 3 → ℝ := ![![1, 1 / 2, 0], ![0, 1 / 2, 1]]

/-- [The improving allocation](goal): item 3 is split instead. -/
noncomputable def yGap : Fin 2 → Fin 3 → ℝ := ![![1, 0, 1 / 2], ![0, 1, 1 / 2]]

/-- [The equilibrium allocation without supply caps](goal). -/
def zGap : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 1]]

/-- **The example of Section 4.3, corrected.** For [`0 < ε ≤ 1/2`](hyp:hε,hε'), [the error is `ε`;
the printed prices `(0, 2, 0)` and allocation are an equilibrium of the approximate market;
splitting item 3 instead of item 2 is a Pareto improvement under the true values that raises total
utility by `1/2 − ε/2`; and the printed equilibrium is not unique, since prices
`(1, 1/(1+ε), ε/(1+ε))` support another](goal). -/
theorem paretoGap_example {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    normError (vGap ε) (vGap' ε) = ε ∧ IsEquilibrium (vGap' ε) 1 1 ![0, 2, 0] xGap ∧
      (IsFeasible 1 yGap ∧ (∀ i, value (vGap ε) i (xGap i) ≤ value (vGap ε) i (yGap i)) ∧
        ∑ i, (value (vGap ε) i (yGap i) - value (vGap ε) i (xGap i)) = 1 / 2 - ε / 2) ∧
      IsEquilibrium (vGap' ε) 1 1 ![1, 1 / (1 + ε), ε / (1 + ε)] zGap := by
  have h1 : 0 < 1 + ε := by linarith
  refine ⟨le_antisymm (sup'_le _ _ fun i _ => ?_) ?_, ?_, ⟨⟨fun i j => ?_, fun j => ?_⟩,
    fun i => ?_, ?_⟩, ?_⟩
  · fin_cases i <;> simp [rowError, vGap, vGap', Fin.sum_univ_three, abs_of_pos hε, hε.le]
  · refine le_trans (le_of_eq ?_) (rowError_le _ _ 0)
    simp [rowError, vGap, vGap', Fin.sum_univ_three, abs_of_pos hε]
  · refine ⟨fun j => ?_, fun i => ⟨⟨fun j => ?_, ?_, fun j => ?_⟩, fun z hz => ?_⟩, fun j => ?_⟩
    · fin_cases j <;> simp
    · fin_cases i <;> fin_cases j <;> norm_num [xGap]
    · fin_cases i <;> norm_num [xGap, cost, Fin.sum_univ_three]
    · fin_cases i <;> fin_cases j <;> norm_num [xGap]
    · obtain ⟨-, hc, h2⟩ := hz
      have a := h2 0
      have b := h2 2
      simp only [cost, Fin.sum_univ_three] at hc
      fin_cases i <;> simp [value, vGap', xGap, Fin.sum_univ_three] at hc a b ⊢ <;> nlinarith
    · fin_cases j <;> norm_num [xGap, Fin.sum_univ_two]
  · fin_cases i <;> fin_cases j <;> norm_num [yGap]
  · fin_cases j <;> norm_num [yGap, Fin.sum_univ_two]
  · fin_cases i <;> simp [value, vGap, xGap, yGap, Fin.sum_univ_three]; linarith
  · simp [value, vGap, xGap, yGap, Fin.sum_univ_three, Fin.sum_univ_two]; ring
  · refine ⟨fun j => ?_, fun i => ⟨⟨fun j => ?_, ?_, fun j => ?_⟩, fun z hz => ?_⟩, fun j => ?_⟩
    · fin_cases j <;> simp <;> positivity
    · fin_cases i <;> fin_cases j <;> norm_num [zGap]
    · fin_cases i
      · simp [zGap, cost, Fin.sum_univ_three]
      · simp only [cost, Fin.sum_univ_three]
        simp [zGap]
        field_simp
        exact le_rfl
    · fin_cases i <;> fin_cases j <;> norm_num [zGap]
    · obtain ⟨h0, hc, h2⟩ := hz
      have a := h0 0
      have b := h0 1
      have c := h0 2
      have d := h2 1
      simp only [cost, Fin.sum_univ_three] at hc
      have hc' : (1 + ε) * z 0 + z 1 + ε * z 2 ≤ 1 + ε := by
        simp at hc
        have := mul_le_mul_of_nonneg_left hc h1.le
        field_simp at this
        linarith
      have e : 0 ≤ (1 - ε * (1 + ε)) * z 1 := mul_nonneg (by nlinarith) b
      have f : z 0 + ε * z 1 ≤ 1 := le_of_mul_le_mul_left (by nlinarith) h1
      fin_cases i <;> simp [value, vGap', zGap, Fin.sum_univ_three] at a b c d ⊢ <;> nlinarith
    · fin_cases j <;> norm_num [zGap, Fin.sum_univ_two]

/-! ### Remark 1: equilibrium allocations jump -/

/-- [Values near one with the larger ones on the diagonal](goal). -/
def vDiag (δ : ℝ) : Fin 2 → Fin 2 → ℝ := ![![1 + δ, 1], ![1, 1 + δ]]

/-- [Values near one with the larger ones off the diagonal](goal). -/
def vOff (δ : ℝ) : Fin 2 → Fin 2 → ℝ := ![![1, 1 + δ], ![1 + δ, 1]]

/-- In [an Eisenberg–Gale allocation](hyp:hx) for the values `vDiag δ` with [`δ > 0`](hyp:hδ),
[buyer 1 gets all of item 1](goal). -/
theorem eq_vId_of_isEGOptimal {δ : ℝ} (hδ : 0 < δ) {x : Fin 2 → Fin 2 → ℝ}
    (hx : IsEGOptimal (vDiag δ) 1 1 x) : x 0 0 = 1 := by
  have hv : ∀ i j, 0 < vDiag δ i j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [vDiag] <;> linarith
  have hw : IsWalrasian (vDiag δ) 1 1 1 vId := by
    refine ⟨fun j => zero_le_one, isWalrasian_vId.nonneg, isWalrasian_vId.cost_le,
      fun i z hz hc => ?_, isWalrasian_vId.full⟩
    have a := hz 0
    have b := hz 1
    simp [cost, Fin.sum_univ_two] at hc
    fin_cases i <;> simp [value, vDiag, vId, Fin.sum_univ_two] <;> nlinarith
  have hu := hx.value_eq (hw.isEGOptimal (fun i j => (hv i j).le) (fun _ => one_pos)
    fun i => ⟨0, hv i 0⟩) (fun i j => (hv i j).le) fun _ => one_pos
  have e0 := hu 0
  have e1 := hu 1
  have s0 := hx.sum_le 0
  have s1 := hx.sum_le 1
  simp [value, vDiag, vId, Fin.sum_univ_two] at e0 e1 s0 s1
  have n10 := hx.nonneg 1 0
  have n01 := hx.nonneg 0 1
  have h2 : 2 ≤ x 0 0 + x 1 1 := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos hδ (sub_pos.mpr hlt)]
  linarith

/-- In [an Eisenberg–Gale allocation](hyp:hx) for the values `vOff δ` with [`δ > 0`](hyp:hδ),
[buyer 1 gets none of item 1](goal). -/
theorem eq_xSwap_of_isEGOptimal {δ : ℝ} (hδ : 0 < δ) {x : Fin 2 → Fin 2 → ℝ}
    (hx : IsEGOptimal (vOff δ) 1 1 x) : x 0 0 = 0 := by
  have hv : ∀ i j, 0 < vOff δ i j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [vOff] <;> linarith
  have hw : IsWalrasian (vOff δ) 1 1 1 xSwap := by
    refine ⟨fun j => zero_le_one, isWalrasian_xSwap.nonneg, isWalrasian_xSwap.cost_le,
      fun i z hz hc => ?_, isWalrasian_xSwap.full⟩
    have a := hz 0
    have b := hz 1
    simp [cost, Fin.sum_univ_two] at hc
    fin_cases i <;> simp [value, vOff, xSwap, Fin.sum_univ_two] <;> nlinarith
  have hu := hx.value_eq (hw.isEGOptimal (fun i j => (hv i j).le) (fun _ => one_pos)
    fun i => ⟨0, hv i 0⟩) (fun i j => (hv i j).le) fun _ => one_pos
  have e0 := hu 0
  have e1 := hu 1
  have s0 := hx.sum_le 0
  have s1 := hx.sum_le 1
  simp [value, vOff, xSwap, Fin.sum_univ_two] at e0 e1 s0 s1
  have n00 := hx.nonneg 0 0
  have n11 := hx.nonneg 1 1
  have h2 : 2 ≤ x 0 1 + x 1 0 := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos hδ (sub_pos.mpr hlt)]
  linarith

/-- **Equilibrium allocations are not continuous in the values.** With two buyers, two items, and
unit budgets and supplies, [no choice of an Eisenberg–Gale allocation for every positive value
matrix is continuous at the matrix of ones](goal): arbitrarily small changes of the values swap the
two buyers' items. -/
theorem allocation_not_continuous :
    ¬ ∃ X : (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ,
      (∀ v, (∀ i j, 0 < v i j) → IsEGOptimal v 1 1 (X v)) ∧ ContinuousAt X 1 := by
  rintro ⟨X, hX, hc⟩
  have hlim : ∀ A : ℝ → Fin 2 → Fin 2 → ℝ, Continuous A → A 0 = 1 →
      Tendsto (fun δ => X (A δ) 0 0) (𝓝[>] 0) (𝓝 (X 1 0 0)) := fun A hA h0 => by
    have h1 : Tendsto A (𝓝[>] 0) (𝓝 1) := by
      rw [← h0]; exact hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Continuous fun x : Fin 2 → Fin 2 → ℝ => x 0 0 := by fun_prop
    exact (h2.tendsto _).comp (hc.tendsto.comp h1)
  have hd : Continuous vDiag := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [vDiag] <;> fun_prop
  have ho : Continuous vOff := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [vOff] <;> fun_prop
  have h1 : X 1 0 0 = 1 := by
    refine tendsto_nhds_unique (hlim vDiag hd ?_) (tendsto_const_nhds.congr' ?_)
    · funext i j; fin_cases i <;> fin_cases j <;> simp [vDiag]
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact (eq_vId_of_isEGOptimal hδ (hX _ fun i j => by
        fin_cases i <;> fin_cases j <;> simp [vDiag] <;> linarith)).symm
  have h2 : X 1 0 0 = 0 := by
    refine tendsto_nhds_unique (hlim vOff ho ?_) (tendsto_const_nhds.congr' ?_)
    · funext i j; fin_cases i <;> fin_cases j <;> simp [vOff]
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact (eq_xSwap_of_isEGOptimal hδ (hX _ fun i j => by
        fin_cases i <;> fin_cases j <;> simp [vOff] <;> linarith)).symm
  exact one_ne_zero (h1.symm.trans h2)

end ExperimentLib.KroerEtAl
