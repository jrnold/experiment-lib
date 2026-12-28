module

public import ExperimentLib.Papers.Heymann.Model
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Heymann (2025): smaller claims

Remarks on the model in Section 3, the capped running sum of Section 4, and the variational
inequality of Section 6.

## Main results

* `spend_lt_budget_add`: the overspend is below `C / N`.
* `large_gamma_not_smooth`: a large `γ` does not give smoothness.
* `cappedSum_eq`: the capped running sum is the cap of the sum.
* `complementarity_iff_vi`: complementarity is equivalent to the variational inequality on the cube.
* `vi_not_complementarity`: the condition on the spend at zero is needed.

## References

* [heymann2025counterfactual]
-/

@[expose] public section

namespace ExperimentLib.Heymann

open Finset

/-- [The capped running sum: `S 0 = 0` and `S (k + 1) = min (S k + x k) B`](goal). In the paper,
indices start at 1, so this `S k` is the paper's `S_{k+1}`, and `x k` its `x_{k+1}`. -/
noncomputable def cappedSum (x : ℕ → ℝ) (B : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => min (cappedSum x B k + x k) B

/-- [After `k` steps the capped running sum is the cap of the sum of the first `k` terms](goal),
for [nonnegative terms](hyp:hx) and a [nonnegative cap](hyp:hB). So the paper's `S_T` is the cap of
the first `T - 1` terms, not of all `T` as printed in its Algorithm "Trivial Algorithm". -/
theorem cappedSum_eq {x : ℕ → ℝ} {B : ℝ} (hx : ∀ k, 0 ≤ x k) (hB : 0 ≤ B) (k : ℕ) :
    cappedSum x B k = min B (∑ i ∈ range k, x i) := by
  induction k with
  | zero => simp [cappedSum, hB]
  | succ k ih =>
    rw [cappedSum, ih, sum_range_succ]
    have := hx k
    rcases le_total B (∑ i ∈ range k, x i) with h | h
    · rw [min_eq_left h, min_eq_right (by linarith), min_eq_left (by linarith)]
    · rw [min_eq_right h, min_comm]

/-- [The printed output of the trivial algorithm is wrong for two terms equal to 1 and a cap of 5:
the paper's `S_2` is 1, and the printed output is 2](goal). -/
theorem cappedSum_index_counterexample :
    cappedSum (fun _ => 1) 5 1 = 1 ∧ min (5 : ℝ) (∑ _i ∈ range 2, 1) = 2 := by
  constructor
  · norm_num [cappedSum]
  · norm_num

/-- **The overspend is small**: in the sequential simulation [a campaign ends at most one
contribution, below `K / N`, above its budget](goal). -/
theorem spend_lt_budget_add {E C : Type*} [Fintype C] {f : E → Finset C → C → ℝ} {b : C → ℝ}
    {N : ℕ} {K : ℝ} (hf0 : ∀ e A c, c ∉ A → f e A c = 0) (hf : ∀ e A c, 0 ≤ f e A c)
    (hK : SmallContribution f N K) (hb : ∀ c, 0 < b c) (e : ℕ → E) (n : ℕ) (c : C) :
    spend f b e n c < b c + K / N := by
  induction n with
  | zero =>
    have := (hf (e 0) ∅ c).trans_lt (hK (e 0) ∅ c)
    simp only [spend, Pi.zero_apply]; linarith [hb c]
  | succ n ih =>
    simp only [spend]
    by_cases h : c ∈ active b (spend f b e n)
    · have h1 : spend f b e n c < b c := by simpa [active] using h
      linarith [hK (e n) (active b (spend f b e n)) c]
    · rwa [hf0 _ _ _ h, add_zero]

/-- **A large `γ` does not give smoothness.** [There is a rule with contributions in `[0, 1 / N]`
and two campaigns for which Assumption 3.3 fails for every `γ` and every `ε < 1`](goal): one
campaign keeps the other from spending and spends nothing itself. -/
theorem large_gamma_not_smooth {N : ℕ} (hN : 0 < N) :
    ∃ f : Unit → Finset (Fin 2) → Fin 2 → ℝ, (∀ e A c, 0 ≤ f e A c) ∧ SmallContribution f N 2 ∧
      (∀ e A c, c ∉ A → f e A c = 0) ∧ ∀ e γ ε, ε < 1 → ¬ SmoothOn f e N γ ε := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun _ A => ![0, if 0 ∉ A ∧ 1 ∈ A then 1 / N else 0], fun _ A c => ?_, fun _ A c => ?_,
    fun _ A c hc => ?_, fun e γ ε hε h => ?_⟩
  · fin_cases c
    · exact le_rfl
    · change (0 : ℝ) ≤ if _ then _ else _
      split_ifs <;> positivity
  · have h1 : (1 : ℝ) / N < 2 / N := by gcongr; norm_num
    have h2 : (0 : ℝ) < 2 / N := by positivity
    fin_cases c
    · exact h2
    · change (if _ then _ else _ : ℝ) < _
      split_ifs
      exacts [h1, h2]
  · fin_cases c <;> simp_all
  · have := h 1 0 (by decide) 0 N (Nat.zero_le _) le_rfl univ
    simp [blockSpend] at this
    rw [mul_inv_cancel₀ hN'.ne'] at this
    linarith

variable {C : Type*} [Fintype C]

/-- [The complementarity conditions of Section 6: every campaign is within budget, and one that
stops early has used its budget](goal), where `G` is the expected spend minus the budget. -/
def Complementarity (G : (C → ℝ) → C → ℝ) (p : C → ℝ) : Prop :=
  ∀ c, 0 ≤ 1 - p c ∧ G p c ≤ 0 ∧ (1 - p c) * G p c = 0

/-- [The variational inequality on the unit cube](goal). The printed inequality has the sign of a
minimization problem, `⟨G(p), q - p⟩ ≥ 0`. -/
def SolvesVI (G : (C → ℝ) → C → ℝ) (p : C → ℝ) : Prop :=
  ∀ q : C → ℝ, (∀ c, q c ∈ Set.Icc 0 1) → 0 ≤ ∑ c, G p c * (q c - p c)

/-- On the unit cube, [the complementarity conditions are equivalent to the variational
inequality](goal), if [a campaign that never runs is below its budget](hyp:h0). -/
theorem complementarity_iff_vi {G : (C → ℝ) → C → ℝ} {p : C → ℝ}
    (hp : ∀ c, p c ∈ Set.Icc (0 : ℝ) 1) (h0 : ∀ c, p c = 0 → G p c ≤ 0) :
    Complementarity G p ↔ SolvesVI G p := by
  classical
  constructor
  · intro h q hq
    refine sum_nonneg fun c _ => ?_
    obtain ⟨_, h2, h3⟩ := h c
    have h4 : G p c * (q c - p c) = G p c * (q c - 1) := by linarith
    rw [h4]
    exact mul_nonneg_of_nonpos_of_nonpos h2 (by linarith [(hq c).2])
  · intro h c
    have key : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G p c * (y - p c) := fun y hy => by
      have := h (Function.update p c y) fun d => by
        by_cases hd : d = c
        · subst hd; simpa using hy
        · simpa [hd] using hp d
      rw [sum_eq_single c (fun d _ hd => by simp [hd]) (by simp)] at this
      simpa using this
    have k0 := key 0 ⟨le_rfl, zero_le_one⟩
    have k1 := key 1 ⟨zero_le_one, le_rfl⟩
    have hle : G p c ≤ 0 := by
      rcases (hp c).1.eq_or_lt with h | h
      · exact h0 c h.symm
      · by_contra hpos; push Not at hpos; nlinarith [mul_pos hpos h]
    refine ⟨by linarith [(hp c).2], hle, le_antisymm ?_ (by linarith)⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(hp c).2]) hle

/-- [Without the condition at zero the equivalence fails](goal): one campaign and `G = 1`. -/
theorem vi_not_complementarity :
    ∃ (G : (Unit → ℝ) → Unit → ℝ) (p : Unit → ℝ), (∀ c, p c ∈ Set.Icc (0 : ℝ) 1) ∧
      SolvesVI G p ∧ ¬ Complementarity G p := by
  refine ⟨fun _ _ => 1, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, fun q hq => ?_, fun h => ?_⟩
  · simpa using (hq ()).1
  · have := (h ()).2.1; norm_num at this

end ExperimentLib.Heymann
