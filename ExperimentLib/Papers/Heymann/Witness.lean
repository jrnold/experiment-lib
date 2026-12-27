module

public import ExperimentLib.Papers.Heymann.Counterexample
public import ExperimentLib.Papers.Heymann.RandomOrder
public import ExperimentLib.Papers.Heymann.SmallClaims

/-!
# Heymann (2025): concrete instances

Instances that show the hypotheses of the formalized results can hold together. The main one is a
first-price auction with two campaigns.

## Main results

* `fpaRule_smoothTwo`: the auction is smooth in both directions, with `γ = 1` and `ε = 0`.
* `corrected_main_theorem_fpa`: the corrected main theorem for it.

## References

* [heymann2025counterfactual]
-/

@[expose] public section

namespace ExperimentLib.Heymann

open Finset

/-- [A first-price auction in which campaign 1 bids `2 / N` and campaign 2 bids `1 / N` on every
event](goal): campaign 1 wins while it is active, and then campaign 2. -/
noncomputable def fpaRule (N : ℕ) (_ : Unit) (A : Finset (Fin 2)) : Fin 2 → ℝ :=
  ![if 0 ∈ A then 2 / N else 0, if 0 ∉ A ∧ 1 ∈ A then 1 / N else 0]

theorem fpaRule_nonneg (N : ℕ) (e : Unit) (A : Finset (Fin 2)) (c : Fin 2) :
    0 ≤ fpaRule N e A c := by
  fin_cases c <;> simp only [fpaRule] <;> simp <;> split_ifs <;> positivity

theorem fpaRule_le (N : ℕ) (e : Unit) (A : Finset (Fin 2)) (c : Fin 2) :
    fpaRule N e A c ≤ 2 / N := by
  have h1 : (1 : ℝ) / N ≤ 2 / N := by gcongr; norm_num
  have h2 : (0 : ℝ) ≤ 2 / N := by positivity
  fin_cases c <;> simp only [fpaRule] <;> simp <;> split_ifs <;> simp_all

theorem fpaRule_eq_zero (N : ℕ) (e : Unit) (A : Finset (Fin 2)) (c : Fin 2) (hc : c ∉ A) :
    fpaRule N e A c = 0 := by
  fin_cases c <;> simp_all [fpaRule]

/-- The auction is [smooth in both directions with `γ = 1` and `ε = 0`](goal). -/
theorem fpaRule_smoothTwo (N : ℕ) (e : ℕ → Unit) : SmoothTwo (fpaRule N) e N 1 0 := by
  intro c' c hne m n _ _ A
  have h1 : (1 : ℝ) / N ≤ 2 / N := by gcongr; norm_num
  have h0 : (0 : ℝ) ≤ 1 / N := by positivity
  have key : |fpaRule N () (A.erase c) c' - fpaRule N () A c'| ≤ fpaRule N () A c := by
    fin_cases c <;> fin_cases c' <;> simp_all [fpaRule] <;> split_ifs <;> simp_all; positivity
  have hs : ∀ B d, blockSpend (fpaRule N) e B m n d = (n - m : ℕ) * fpaRule N () B d :=
    fun B d => by
      have h : ∀ i, fpaRule N (e i) B d = fpaRule N () B d := fun _ => rfl
      simp [blockSpend, h]
  rw [hs, hs, hs, ← mul_sub, abs_mul, Nat.abs_cast, one_mul, add_zero]
  exact mul_le_mul_of_nonneg_left key (Nat.cast_nonneg _)

theorem fpaRule_smooth_prob (N : ℕ) [NeZero N] (x : Fin N → Unit) :
    1 - (0 : ℝ) ≤ orderProb fun π => SmoothTwo (fpaRule N) (eventAt x π) N 1 0 := by
  rw [orderProb_not]
  have : orderProb (fun π => ¬ SmoothTwo (fpaRule N) (eventAt x π) N 1 0) = 0 := by
    simp [orderProb, fpaRule_smoothTwo]
  rw [this]

/-- [The corrected main theorem for the auction, with budgets 1/2](goal). -/
theorem corrected_main_theorem_fpa (N : ℕ) [NeZero N] (x : Fin N → Unit) {t : ℝ} (ht : 0 < t) :
    type_of% (corrected_main_theorem x (b := fun _ => 1 / 2) two_pos (fpaRule_nonneg N)
      (fpaRule_eq_zero N) (fpaRule_le N) ht zero_le_one le_rfl (fun _ => by norm_num)
      (fpaRule_smooth_prob N x)) :=
  corrected_main_theorem x two_pos (fpaRule_nonneg N) (fpaRule_eq_zero N)
    (fpaRule_le N) ht zero_le_one le_rfl (fun _ => by norm_num) (fpaRule_smooth_prob N x)

/-- [The corrected corollary for the auction, with `D = 2`](goal). -/
theorem corrected_corollary_fpa (N : ℕ) [NeZero N] (x : Fin N → Unit) {t : ℝ} (ht : 0 < t) :
    type_of% (corrected_corollary x (b := fun _ => 1 / 2) (D := 2) two_pos (fpaRule_nonneg N)
      (fpaRule_eq_zero N) (fpaRule_le N) ht zero_le_one (by simp) le_rfl (fun _ => by norm_num)
      (fpaRule_smooth_prob N x)) :=
  corrected_corollary x two_pos (fpaRule_nonneg N) (fpaRule_eq_zero N) (fpaRule_le N) ht
    zero_le_one (by simp) le_rfl (fun _ => by norm_num) (fpaRule_smooth_prob N x)

/-- [The concentration lemma for the auction](goal). -/
theorem orderProb_block_le_fpa (N : ℕ) [NeZero N] (x : Fin N → Unit) {t : ℝ} (ht : 0 < t) :
    type_of% (orderProb_block_le x two_pos (fpaRule_nonneg N) (fpaRule_le N) ht (Nat.zero_le N)
      le_rfl univ 0) :=
  orderProb_block_le x two_pos (fpaRule_nonneg N) (fpaRule_le N) ht (Nat.zero_le N) le_rfl univ 0

/-- [The overspend in the auction is below `3 / N`](goal). -/
theorem spend_lt_budget_add_fpa {N : ℕ} (hN : 0 < N) (e : ℕ → Unit) (n : ℕ) (c : Fin 2) :
    spend (fpaRule N) (fun _ => 1 / 2) e n c < 1 / 2 + 3 / N :=
  spend_lt_budget_add (b := fun _ => 1 / 2) (fpaRule_eq_zero N) (fpaRule_nonneg N)
    (fun e A c => (fpaRule_le N e A c).trans_lt (by
      have : (0 : ℝ) < N := by exact_mod_cast hN
      gcongr; norm_num)) (fun _ => by norm_num) e n c

/-- [Algorithm 2 has a run on the auction](goal). -/
theorem exists_parRun_fpa (N : ℕ) (e : ℕ → Unit) :
    ∃ T, ParRun (fpaRule N) (fun _ => 1 / 2) e N 0 univ 0 T :=
  exists_parRun _ _ e N (fpaRule_nonneg N) univ 0 0

/-- [The trivial algorithm with a cap of 5 and terms equal to 1](goal). -/
theorem cappedSum_eq_one (k : ℕ) :
    cappedSum (fun _ => 1) 5 k = min 5 (∑ _i ∈ range k, 1) :=
  cappedSum_eq (fun _ => zero_le_one) (by norm_num) k

end ExperimentLib.Heymann
