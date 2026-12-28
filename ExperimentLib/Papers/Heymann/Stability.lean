module

public import ExperimentLib.Papers.Heymann.Model
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Heymann (2025): a corrected error bound

Two activation paths that both stop campaigns close to their budgets have close spends, if the
spend rule is smooth in both directions: removing a campaign changes the others' spend, up or down,
by at most `γ` times its own spend, plus `ε`. This is the deterministic part of the corrected main
theorem.

## Main definitions

* `SmoothTwo`: two-sided smoothness.
* `pathSpend`: the spend along a path of active sets.
* `BudgetPath`: a decreasing path that stops campaigns within `η` of their budgets.

## Main results

* `abs_pathSpend_sub_le`: the error bound.

## References

* [heymann2025counterfactual]
-/

@[expose] public section

namespace ExperimentLib.Heymann

open Finset

variable {E C : Type*} [Fintype C] [DecidableEq C]

/-- **Two-sided smoothness** along the event sequence `e`: [removing campaign `c` from any active
set changes the spend of another campaign over any interval, up or down, by at most `γ` times the
spend of `c`, plus `ε`](goal). -/
def SmoothTwo (f : E → Finset C → C → ℝ) (e : ℕ → E) (N : ℕ) (γ ε : ℝ) : Prop :=
  ∀ c' c, c' ≠ c → ∀ m n, m ≤ n → n ≤ N → ∀ A,
    |blockSpend f e (A.erase c) m n c' - blockSpend f e A m n c'| ≤
      γ * blockSpend f e A m n c + ε

/-- [The spend after `n` events along a path of active sets](goal). -/
def pathSpend (f : E → Finset C → C → ℝ) (e : ℕ → E) (A : ℕ → Finset C) (n : ℕ) (c : C) : ℝ :=
  ∑ i ∈ range n, f (e i) (A i) c

/-- [A decreasing path of active sets on which a campaign is stopped only when its spend is at
least its budget minus `η`, and no spend exceeds the budget by more than `η`](goal). -/
structure BudgetPath (f : E → Finset C → C → ℝ) (e : ℕ → E) (N : ℕ) (b : C → ℝ) (η : ℝ)
    (A : ℕ → Finset C) : Prop where
  anti : Antitone A
  lower : ∀ n < N, ∀ c ∉ A n, b c - η ≤ pathSpend f e A n c
  upper : ∀ n ≤ N, ∀ c, pathSpend f e A n c ≤ b c + η

variable {f : E → Finset C → C → ℝ} {e : ℕ → E} {N : ℕ} {b : C → ℝ} {γ ε η : ℝ}
  {A B : ℕ → Finset C}

omit [Fintype C] [DecidableEq C] in
theorem blockSpend_nonneg (hf : ∀ e A c, 0 ≤ f e A c) (S : Finset C) (m n : ℕ) (c : C) :
    0 ≤ blockSpend f e S m n c := sum_nonneg fun _ _ => hf _ _ _

omit [Fintype C] in
/-- Removing a set `U` of campaigns one at a time: [the spend of any other campaign changes by at
most `(1 + γ)^|U| (γ · (spend of U) + |U| ε)`](goal). -/
theorem abs_blockSpend_sdiff_le (hf : ∀ e A c, 0 ≤ f e A c) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (h : SmoothTwo f e N γ ε) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ N) (S U : Finset C) :
    ∀ c ∉ U, |blockSpend f e (S \ U) m n c - blockSpend f e S m n c| ≤
      (1 + γ) ^ #U * (γ * ∑ u ∈ U, blockSpend f e S m n u + #U * ε) := by
  induction U using Finset.induction_on with
  | empty => intro c _; simp
  | insert u U hu ih =>
    intro c hc
    rw [mem_insert, not_or] at hc
    have h1 := h c u hc.1 m n hmn hn (S \ U)
    have h2 := ih c hc.2
    have h3 := (abs_le.mp (ih u hu)).2
    set P := (1 + γ) ^ #U * (γ * ∑ u ∈ U, blockSpend f e S m n u + #U * ε)
    have he : (S \ U).erase u = S \ insert u U := by ext x; simp; tauto
    rw [he] at h1
    have hy := blockSpend_nonneg (e := e) hf S m n u
    have hpow : (1 : ℝ) ≤ (1 + γ) ^ (#U + 1) := one_le_pow₀ (by linarith)
    rw [card_insert_of_notMem hu, sum_insert hu]
    calc _ ≤ |blockSpend f e (S \ insert u U) m n c - blockSpend f e (S \ U) m n c| +
          |blockSpend f e (S \ U) m n c - blockSpend f e S m n c| := abs_sub_le _ _ _
      _ ≤ (γ * (blockSpend f e S m n u + P) + ε) + P := by
          have := mul_le_mul_of_nonneg_left (show blockSpend f e (S \ U) m n u ≤
            blockSpend f e S m n u + P by linarith) hγ
          linarith
      _ = (1 + γ) * P + 1 * (γ * blockSpend f e S m n u + ε) := by ring
      _ ≤ (1 + γ) * P + (1 + γ) ^ (#U + 1) * (γ * blockSpend f e S m n u + ε) := by gcongr
      _ = _ := by simp only [P]; push_cast; ring

/-- [The spend of `j` on event `i` along the path where it is active, if it is active on exactly
one of the two paths](goal). -/
def gapSpend (f : E → Finset C → C → ℝ) (e : ℕ → E) (A B : ℕ → Finset C) (i : ℕ) (j : C) : ℝ :=
  (if j ∈ A i \ B i then f (e i) (A i) j else 0) + if j ∈ B i \ A i then f (e i) (B i) j else 0

omit [Fintype C] in
theorem gapSpend_nonneg (hf : ∀ e A c, 0 ≤ f e A c) (i : ℕ) (j : C) :
    0 ≤ gapSpend f e A B i j := by
  unfold gapSpend; refine add_nonneg ?_ ?_ <;> split_ifs <;> simp [hf]

/-- Comparison on one interval where both active sets are constant. -/
theorem abs_blockSpend_sub_le (hf : ∀ e A c, 0 ≤ f e A c) (hf0 : ∀ e A c, c ∉ A → f e A c = 0)
    (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (h : SmoothTwo f e N γ ε) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ N)
    (S T : Finset C) {c : C} (hc : c ∈ S ↔ c ∈ T) :
    |blockSpend f e S m n c - blockSpend f e T m n c| ≤
      (1 + γ) ^ Fintype.card C * (γ * (∑ u ∈ S \ T, blockSpend f e S m n u +
        ∑ u ∈ T \ S, blockSpend f e T m n u) + Fintype.card C * ε) := by
  have hy1 := sum_nonneg fun u (_ : u ∈ S \ T) => blockSpend_nonneg (e := e) hf S m n u
  have hy2 := sum_nonneg fun u (_ : u ∈ T \ S) => blockSpend_nonneg (e := e) hf T m n u
  by_cases hcS : c ∈ S
  · have h1 := abs_blockSpend_sdiff_le hf hγ hε h hmn hn S (S \ T) c (by simp [hc.mp hcS])
    have h2 := abs_blockSpend_sdiff_le hf hγ hε h hmn hn T (T \ S) c (by simp [hcS])
    rw [sdiff_sdiff_right_self] at h1 h2
    rw [inf_comm] at h2
    have hcard : #(S \ T) + #(T \ S) ≤ Fintype.card C := by
      rw [← card_union_of_disjoint (disjoint_sdiff_sdiff)]; exact card_le_univ _
    have e1 : (1 + γ) ^ #(S \ T) ≤ (1 + γ) ^ Fintype.card C :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have e2 : (1 + γ) ^ #(T \ S) ≤ (1 + γ) ^ Fintype.card C :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hc' : (#(S \ T) : ℝ) + #(T \ S) ≤ Fintype.card C := by exact_mod_cast hcard
    calc _ ≤ |blockSpend f e S m n c - blockSpend f e (S ⊓ T) m n c| +
          |blockSpend f e (S ⊓ T) m n c - blockSpend f e T m n c| := abs_sub_le _ _ _
      _ ≤ (1 + γ) ^ Fintype.card C * (γ * ∑ u ∈ S \ T, blockSpend f e S m n u + #(S \ T) * ε) +
          (1 + γ) ^ Fintype.card C * (γ * ∑ u ∈ T \ S, blockSpend f e T m n u + #(T \ S) * ε) := by
          rw [abs_sub_comm (blockSpend f e S m n c)]
          exact add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))
      _ = (1 + γ) ^ Fintype.card C * (γ * (∑ u ∈ S \ T, blockSpend f e S m n u +
            ∑ u ∈ T \ S, blockSpend f e T m n u) + (#(S \ T) + #(T \ S)) * ε) := by ring
      _ ≤ _ := by gcongr
  · have hcT : c ∉ T := fun h => hcS (hc.mpr h)
    rw [show blockSpend f e S m n c = 0 from sum_eq_zero fun i _ => hf0 _ _ _ hcS,
      show blockSpend f e T m n c = 0 from sum_eq_zero fun i _ => hf0 _ _ _ hcT]
    simp only [sub_zero, abs_zero]
    positivity

theorem sum_ite_mem_univ_aux (S : Finset C) (g : C → ℝ) :
    (∑ j, if j ∈ S then g j else 0) = ∑ j ∈ S, g j := by simp

/-- Comparison of two decreasing paths for a campaign on whose activity they agree: [the spends
differ by at most a multiple of the spends made in disagreement](goal). -/
theorem abs_pathSpend_sub_le_gap (hf : ∀ e A c, 0 ≤ f e A c) (hf0 : ∀ e A c, c ∉ A → f e A c = 0)
    (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (h : SmoothTwo f e N γ ε) (hA : Antitone A) (hB : Antitone B)
    {n : ℕ} (hn : n ≤ N) {c : C} (hc : ∀ i < n, (c ∈ A i ↔ c ∈ B i)) :
    |pathSpend f e A n c - pathSpend f e B n c| ≤ (1 + γ) ^ Fintype.card C *
      (γ * ∑ j, ∑ i ∈ range n, gapSpend f e A B i j +
        (2 * Fintype.card C + 1) * (Fintype.card C * ε)) := by
  set K := Fintype.card C
  let key : ℕ → ℕ := fun i => #(A i) + #(B i)
  have hkey : ∀ i ∈ range n, key i ∈ range (2 * K + 1) := fun i _ => by
    have := card_le_univ (A i); have := card_le_univ (B i); simp only [key, mem_range]; omega
  have hpiece : ∀ v, |∑ i ∈ range n with key i = v, (f (e i) (A i) c - f (e i) (B i) c)| ≤
      (1 + γ) ^ K * (γ * ∑ j, ∑ i ∈ range n with key i = v, gapSpend f e A B i j + K * ε) := by
    intro v
    rcases (({i ∈ range n | key i = v} : Finset ℕ)).eq_empty_or_nonempty with h0 | h0
    · rw [h0]; simp only [sum_empty, abs_zero, sum_const_zero]; positivity
    set I := ({i ∈ range n | key i = v} : Finset ℕ) with hI
    have hl := I.min'_mem h0
    have hu := I.max'_mem h0
    set l := I.min' h0
    set u := I.max' h0
    have hl' := mem_filter.mp hl
    have hu' := mem_filter.mp hu
    have hsets : ∀ i, l ≤ i → i ≤ u → A i = A l ∧ B i = B l := fun i h1 h2 => by
      have a1 := card_le_card (hA h1); have a2 := card_le_card (hA h2)
      have b1 := card_le_card (hB h1); have b2 := card_le_card (hB h2)
      have := hl'.2; have := hu'.2; simp only [key] at *
      exact ⟨eq_of_subset_of_card_le (hA h1) (by omega),
        eq_of_subset_of_card_le (hB h1) (by omega)⟩
    have hIco : I = Ico l (u + 1) := by
      ext i
      rw [mem_Ico, Nat.lt_succ_iff]
      refine ⟨fun hi => ⟨I.min'_le _ hi, I.le_max' _ hi⟩, fun ⟨h1, h2⟩ => ?_⟩
      have hs := hsets i h1 h2
      refine mem_filter.mpr ⟨mem_range.mpr (h2.trans_lt (mem_range.mp hu'.1)), ?_⟩
      simp only [key, hs.1, hs.2]; exact hl'.2
    have hlu : l ≤ u := I.min'_le _ hu
    have hun : u + 1 ≤ N := (mem_range.mp hu'.1).trans_le hn
    have hb := abs_blockSpend_sub_le hf hf0 hγ hε h (hlu.trans (Nat.le_succ u)) hun (A l) (B l)
      (hc l (mem_range.mp hl'.1))
    have hin : ∀ i ∈ Ico l (u + 1), A i = A l ∧ B i = B l := fun i hi =>
      hsets i (mem_Ico.mp hi).1 (Nat.lt_succ_iff.mp (mem_Ico.mp hi).2)
    have e1 : ∑ i ∈ I, (f (e i) (A i) c - f (e i) (B i) c) =
        blockSpend f e (A l) l (u + 1) c - blockSpend f e (B l) l (u + 1) c := by
      rw [hIco, blockSpend, blockSpend, ← sum_sub_distrib]
      exact sum_congr rfl fun i hi => by rw [(hin i hi).1, (hin i hi).2]
    have e2 : ∑ j, ∑ i ∈ I, gapSpend f e A B i j =
        ∑ j ∈ A l \ B l, blockSpend f e (A l) l (u + 1) j +
          ∑ j ∈ B l \ A l, blockSpend f e (B l) l (u + 1) j := by
      rw [← sum_ite_mem_univ_aux (A l \ B l), ← sum_ite_mem_univ_aux (B l \ A l),
        ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [hIco]
      have : ∀ i ∈ Ico l (u + 1), gapSpend f e A B i j =
          (if j ∈ A l \ B l then f (e i) (A l) j else 0) +
            if j ∈ B l \ A l then f (e i) (B l) j else 0 := fun i hi => by
        rw [gapSpend, (hin i hi).1, (hin i hi).2]
      rw [sum_congr rfl this, sum_add_distrib]
      congr 1 <;> split_ifs <;> simp [blockSpend]
    rw [e1, e2]; exact hb
  calc _ = |∑ v ∈ range (2 * K + 1), ∑ i ∈ range n with key i = v,
        (f (e i) (A i) c - f (e i) (B i) c)| := by
        rw [sum_fiberwise_of_maps_to hkey, sum_sub_distrib]; rfl
    _ ≤ ∑ v ∈ range (2 * K + 1), (1 + γ) ^ K *
        (γ * ∑ j, ∑ i ∈ range n with key i = v, gapSpend f e A B i j + K * ε) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => hpiece v)
    _ = _ := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm]
        simp only [sum_fiberwise_of_maps_to hkey, sum_const, card_range, nsmul_eq_mul]
        push_cast; ring

/-- Summing an increasing function of the rank: [ties only lower the ranks](goal). -/
theorem sum_rank_le {ι : Type*} [DecidableEq ι] (W : Finset ι) (m : ι → ℕ) (g : ℕ → ℝ)
    (hg : Monotone g) : ∑ j ∈ W, g #{l ∈ W | m l < m j} ≤ ∑ i ∈ range #W, g i := by
  induction W using Finset.induction_on_max_value m with
  | empty => simp
  | insert a s ha hmax ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, sum_range_succ, add_comm]
    refine add_le_add ((sum_congr rfl fun j hj => ?_).trans_le ih) (hg ?_)
    · rw [filter_insert, ite_eq_right (not_lt.mpr (hmax j hj))]
    · rw [filter_insert, ite_eq_right (lt_irrefl _)]; exact card_filter_le _ _

omit [Fintype C] in
theorem gapSpend_comm (i : ℕ) (j : C) : gapSpend f e A B i j = gapSpend f e B A i j :=
  add_comm _ _

omit [Fintype C] [DecidableEq C] in
theorem pathSpend_add_sum {m n : ℕ} (hmn : m ≤ n) (c : C) :
    pathSpend f e A n c = pathSpend f e A m c + ∑ i ∈ Ico m n, f (e i) (A i) c :=
  (sum_range_add_sum_Ico _ hmn).symm

omit [Fintype C] in
/-- After the first disagreement, at which `c` is stopped on the path `B` only, [its spend on `B`
stays put and its remaining spend on `A` is at most `2 η` plus the difference so far](goal). -/
theorem gap_after (hf0 : ∀ e A c, c ∉ A → f e A c = 0) (hA : BudgetPath f e N b η A)
    (hB : BudgetPath f e N b η B) {m n : ℕ} (hmn : m < n) (hn : n ≤ N) {c : C}
    (hagree : ∀ i < m, (c ∈ A i ↔ c ∈ B i)) (hcB : c ∉ B m) :
    pathSpend f e B n c = pathSpend f e B m c ∧
      ∑ i ∈ range n, gapSpend f e A B i c = pathSpend f e A n c - pathSpend f e A m c ∧
      pathSpend f e A n c - pathSpend f e A m c ≤
        2 * η + |pathSpend f e A m c - pathSpend f e B m c| := by
  have hB' : ∀ i, m ≤ i → c ∉ B i := fun i hi h => hcB (hB.anti hi h)
  refine ⟨?_, ?_, ?_⟩
  · rw [pathSpend_add_sum hmn.le, sum_eq_zero fun i hi => hf0 _ _ _ (hB' i (mem_Ico.mp hi).1),
      add_zero]
  · rw [← sum_range_add_sum_Ico _ hmn.le, pathSpend_add_sum hmn.le,
      sum_eq_zero fun i hi => ?_]
    · rw [zero_add, add_sub_cancel_left]
      refine sum_congr rfl fun i hi => ?_
      have := hB' i (mem_Ico.mp hi).1
      by_cases h : c ∈ A i <;> simp [gapSpend, this, h, hf0]
    · have := hagree i (mem_range.mp hi)
      by_cases h : c ∈ A i <;> simp [gapSpend, h, this.mp, ← this]
  · have h1 := hA.upper n hn c
    have h2 := hB.lower m (hmn.trans_le hn) c hcB
    have h3 := neg_abs_le (pathSpend f e A m c - pathSpend f e B m c)
    linarith

omit [Fintype C] in
/-- Both cases of `gap_after`: [after the first disagreement `m`, the spends in disagreement, and
the change of the difference, are at most `2 η` plus the difference at `m`](goal). -/
theorem gap_after' (hf0 : ∀ e A c, c ∉ A → f e A c = 0) (hf : ∀ e A c, 0 ≤ f e A c)
    (hA : BudgetPath f e N b η A) (hB : BudgetPath f e N b η B) {m n : ℕ} (hmn : m < n)
    (hn : n ≤ N) {c : C} (hagree : ∀ i < m, (c ∈ A i ↔ c ∈ B i)) (hm : ¬ (c ∈ A m ↔ c ∈ B m)) :
    ∑ i ∈ range n, gapSpend f e A B i c ≤
        2 * η + |pathSpend f e A m c - pathSpend f e B m c| ∧
      |pathSpend f e A n c - pathSpend f e B n c| ≤
        2 * η + 2 * |pathSpend f e A m c - pathSpend f e B m c| := by
  have hmono : ∀ D : ℕ → Finset C, 0 ≤ pathSpend f e D n c - pathSpend f e D m c := fun D => by
    rw [pathSpend_add_sum hmn.le, add_sub_cancel_left]; exact sum_nonneg fun _ _ => hf _ _ _
  by_cases hcB : c ∈ B m
  · have hcA : c ∉ A m := fun h => hm ⟨fun _ => hcB, fun _ => h⟩
    obtain ⟨h1, h2, h3⟩ := gap_after hf0 hB hA hmn hn (fun i hi => (hagree i hi).symm) hcA
    rw [abs_sub_comm (pathSpend f e B m c)] at h3
    refine ⟨by simp only [gapSpend_comm (A := A)]; linarith, ?_⟩
    have := hmono B
    rw [h1, abs_le]
    have a := abs_le.mp (le_refl |pathSpend f e A m c - pathSpend f e B m c|)
    constructor <;> linarith [a.1, a.2]
  · obtain ⟨h1, h2, h3⟩ := gap_after hf0 hA hB hmn hn hagree hcB
    refine ⟨by linarith, ?_⟩
    have := hmono A
    rw [h1, abs_le]
    have a := abs_le.mp (le_refl |pathSpend f e A m c - pathSpend f e B m c|)
    constructor <;> linarith [a.1, a.2]

/-- **Stability of budget paths.** [Two decreasing paths that stop every campaign within `η` of its
budget](hyp:hA,hB) have final spends that [differ by at most
`2 (1 + G γ)^K (2 η + G (2 K + 1) K ε)`, with `G = (1 + γ)^K` and `K` campaigns](goal), when the
spend rule is [smooth in both directions](hyp:h). -/
theorem abs_pathSpend_sub_le (hf : ∀ e A c, 0 ≤ f e A c) (hf0 : ∀ e A c, c ∉ A → f e A c = 0)
    (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hη : 0 ≤ η) (h : SmoothTwo f e N γ ε)
    (hA : BudgetPath f e N b η A) (hB : BudgetPath f e N b η B) (c : C) :
    |pathSpend f e A N c - pathSpend f e B N c| ≤
      2 * (1 + (1 + γ) ^ Fintype.card C * γ) ^ Fintype.card C *
        (2 * η + (1 + γ) ^ Fintype.card C *
          ((2 * Fintype.card C + 1) * (Fintype.card C * ε))) := by
  classical
  set K := Fintype.card C
  set G := (1 + γ) ^ K
  set X := 2 * η + G * ((2 * K + 1) * (K * ε))
  have hG : 0 ≤ G := by positivity
  have hX : 0 ≤ X := by positivity
  have hβ : 0 ≤ G * γ := by positivity
  let W : ℕ → Finset C := fun n => {j | ∃ i < n, ¬ (j ∈ A i ↔ j ∈ B i)}
  have hW : ∀ n j, j ∈ W n ↔ ∃ i < n, ¬ (j ∈ A i ↔ j ∈ B i) := fun n j => by simp [W]
  let m : C → ℕ := fun j => if hj : ∃ i, ¬ (j ∈ A i ↔ j ∈ B i) then Nat.find hj else 0
  have hm : ∀ n, ∀ j ∈ W n, m j < n ∧ ¬ (j ∈ A (m j) ↔ j ∈ B (m j)) ∧
      ∀ i < m j, (j ∈ A i ↔ j ∈ B i) := fun n j hj => by
    obtain ⟨i, hi, hd⟩ := (hW n j).mp hj
    have he : ∃ i, ¬ (j ∈ A i ↔ j ∈ B i) := ⟨i, hd⟩
    simp only [m, dite_eq_left he]
    exact ⟨(Nat.find_le hd).trans_lt hi, Nat.find_spec he,
      fun i hi => not_not.mp (Nat.find_min he hi)⟩
  have main : ∀ n ≤ N, ∀ c ∉ W n,
      |pathSpend f e A n c - pathSpend f e B n c| + 2 * η ≤ X * (1 + G * γ) ^ #(W n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn c hc
      have hagree : ∀ i < n, (c ∈ A i ↔ c ∈ B i) := fun i hi => by
        by_contra hd; exact hc ((hW n c).mpr ⟨i, hi, hd⟩)
      have h1 := abs_pathSpend_sub_le_gap hf hf0 hγ hε h hA.anti hB.anti hn hagree
      have h2 : ∑ j, ∑ i ∈ range n, gapSpend f e A B i j ≤
          ∑ j ∈ W n, X * (1 + G * γ) ^ #{l ∈ W n | m l < m j} := by
        rw [← sum_subset (subset_univ (W n)) fun j _ hj => sum_eq_zero fun i hi => ?_]
        · refine sum_le_sum fun j hj => ?_
          obtain ⟨hlt, hd, hag⟩ := hm n j hj
          have hj' : j ∉ W (m j) := fun hj' => by
            obtain ⟨i, hi, hd'⟩ := (hW _ j).mp hj'; exact hd' (hag i hi)
          have hWm : W (m j) = {l ∈ W n | m l < m j} := by
            refine Finset.ext fun l => Iff.trans ?_ mem_filter.symm
            refine ⟨fun hl => ⟨?_, (hm _ l hl).1⟩, fun ⟨hl, hlt'⟩ => ?_⟩
            · obtain ⟨i, hi, hd'⟩ := (hW _ l).mp hl
              exact (hW _ l).mpr ⟨i, hi.trans hlt, hd'⟩
            · exact (hW _ l).mpr ⟨m l, hlt', (hm n l hl).2.1⟩
          have := ih (m j) hlt (hlt.le.trans hn) j hj'
          rw [hWm] at this
          have := (gap_after' hf0 hf hA hB hlt hn hag hd).1
          linarith
        · have : (j ∈ A i ↔ j ∈ B i) := by
            by_contra hd; exact hj ((hW n j).mpr ⟨i, mem_range.mp hi, hd⟩)
          by_cases hjA : j ∈ A i <;> simp [gapSpend, hjA, this.mp, ← this]
      have h3 := sum_rank_le (W n) m (fun k => X * (1 + G * γ) ^ k) fun a b hab =>
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hab) hX
      have h4 := geom_sum_mul (1 + G * γ) #(W n)
      rw [← mul_sum (range _)] at h3
      calc _ ≤ G * (γ * (X * ∑ i ∈ range #(W n), (1 + G * γ) ^ i) +
            (2 * K + 1) * (K * ε)) + 2 * η := by
            have := h2.trans h3
            have := h1.trans (mul_le_mul_of_nonneg_left (add_le_add_left
              (mul_le_mul_of_nonneg_left this hγ) _) hG)
            linarith
        _ = X + X * ((∑ i ∈ range #(W n), (1 + G * γ) ^ i) * (1 + G * γ - 1)) := by
            simp only [X]; ring
        _ = _ := by rw [h4]; ring
  have hpow : ∀ n, X * (1 + G * γ) ^ #(W n) ≤ X * (1 + G * γ) ^ K := fun n =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (card_le_univ _)) hX
  by_cases hc : c ∈ W N
  · obtain ⟨hlt, hd, hag⟩ := hm N c hc
    have hc' : c ∉ W (m c) := fun hj' => by
      obtain ⟨i, hi, hd'⟩ := (hW _ c).mp hj'; exact hd' (hag i hi)
    have h1 := (main (m c) hlt.le c hc').trans (hpow _)
    have h2 := (gap_after' hf0 hf hA hB hlt le_rfl hag hd).2
    linarith
  · have h1 := (main N le_rfl c hc).trans (hpow _)
    have := abs_nonneg (pathSpend f e A N c - pathSpend f e B N c)
    linarith

end ExperimentLib.Heymann
