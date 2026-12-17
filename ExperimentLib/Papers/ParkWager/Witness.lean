/-
Non-vacuity witness for Park & Wager (arXiv:2603.25032v2), Theorem 1 for HT
(`tendstoInDistribution_htPW_of_var`).

The population: the complete graph `Kₙ`, `π = 1/2`, and the same outcome functions at every unit,
`fᵢ(1, x) = x` and `fᵢ(0, x) = 0`: a treated unit's outcome is the share of its treated neighbors,
a control unit's outcome is `0`. These lie in `ℱ` with `C = 1`. With `ρₙ = 1`, Conditions 1(a), 3(a)
(`C′ = 1`) and 3(b) (`c′ = 1/2`, for `n ≥ 2`) hold. For `n ≥ 2`, `ψᵢ = 1 + (n − 1)/(n − 1) = 2`, so
`π(1 − π)(1/n) ∑ ψᵢ² = 1` and `√n (τ̂_HT − τ̄) → N(0, 1)` (`tendstoInDistribution_htPW_complete`).

The limit matches the paper: `Kₙ` converges to `L ≡ 1`, and for this `f` the paper's `V^HT` is
`π(1 − π) E[(R + Q)²]` with `R = 1`, `Q = 1`, which is `1`.

Two smaller witnesses: the remark after Definition 3 (`edgeDensity_tendsto`) along the graphs of
`gap_sequence`, and Lemma 10(a) (`interpret_a`) at `ρₙ = 2`, `α = 0`.
-/
module

public import ExperimentLib.Papers.ParkWager.Theorem1
public import ExperimentLib.Papers.ParkWager.Gaps
public import ExperimentLib.Papers.ParkWager.Remarks

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

namespace ParkWager

namespace Witness

/-- The witness outcome functions: `f(1, x) = x`, `f(0, x) = 0`. -/
noncomputable def wf (n : ℕ) : Fin n → Bool → ℝ → ℝ := fun _ w x => if w then x else 0

/-- Their derivatives. -/
noncomputable def wf' (n : ℕ) : Fin n → Bool → ℝ → ℝ := fun _ w _ => if w then 1 else 0

/-- Their second derivatives. -/
noncomputable def wf'' (n : ℕ) : Fin n → Bool → ℝ → ℝ := fun _ _ _ => 0

lemma wf_classF (n : ℕ) (i : Fin n) (w : Bool) : ClassF 1 (wf n i w) (wf' n i w) (wf'' n i w) := by
  have e2 : wf'' n i w = fun _ => (0 : ℝ) := rfl
  cases w
  · have e0 : wf n i false = fun _ => (0 : ℝ) := by funext y; simp [wf]
    have e1 : wf' n i false = fun _ => (0 : ℝ) := by funext y; simp [wf']
    rw [e0, e1, e2]
    exact ⟨fun x _ => hasDerivWithinAt_const _ _ _, fun x _ => hasDerivWithinAt_const _ _ _,
      fun x _ => by simp, fun x _ => by simp, fun x _ => by simp⟩
  · have e0 : wf n i true = fun y => y := by funext y; simp [wf]
    have e1 : wf' n i true = fun _ => (1 : ℝ) := by funext y; simp [wf']
    rw [e0, e1, e2]
    exact ⟨fun x _ => hasDerivWithinAt_id x _, fun x _ => hasDerivWithinAt_const _ _ _,
      fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2, fun x _ => by simp,
      fun x _ => by simp⟩

lemma card_N_complete (n : ℕ) (i : Fin n) : ((complete (Fin n)).N i).card = n - 1 := by
  simp [complete, Finset.card_erase_of_mem]

lemma psi_complete (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    psi (complete (Fin n)) (wf n) (fun i w => wf' n i w (1 / 2)) (1 / 2) i = 2 := by
  have hd : ∀ j : Fin n, (complete (Fin n)).degC j = ((n - 1 : ℕ) : ℝ) := by
    intro j
    rw [Graph.degC, card_N_complete]
    have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    exact max_eq_right this
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  unfold psi rPart qPart
  simp only [wf, wf', ↓reduceIte, Bool.false_eq_true, hd]
  rw [Finset.sum_const, card_N_complete, nsmul_eq_mul]
  field_simp
  norm_num

/-- **Witness for Theorem 1 (HT).** On `Kₙ` with `π = 1/2` and `fᵢ(1, x) = x`, `fᵢ(0, x) = 0`,
[`√n (τ̂_HT − τ̄) → N(0, 1)`](goal). -/
theorem tendstoInDistribution_htPW_complete (hπ0 : (0 : ℝ) < 1 / 2) (hπ1 : (1 / 2 : ℝ) < 1) :
    TendstoInDistribution (fun (n : ℕ) z => Real.sqrt (n : ℝ) *
        (htPW (1 / 2) (share (complete (Fin n))) (wf n) z
          - adePW (bern (Fin n) (1 / 2) hπ0.le hπ1.le) (share (complete (Fin n))) (wf n)))
      atTop id (fun n => (bern (Fin n) (1 / 2) hπ0.le hπ1.le).toMeasure) (gaussianReal 0 1) := by
  refine tendstoInDistribution_htPW_of_var (1 / 2) hπ0 hπ1 (fun n => complete (Fin n)) wf wf' wf''
    1 zero_le_one wf_classF (fun _ => 1) (fun _ => one_pos) ?_ 1 (1 / 2) zero_le_one (by norm_num)
    ?_ ?_ 1 ?_ HasLaw.id
  · simpa using tendsto_natCast_atTop_atTop
  · refine Eventually.of_forall fun n => ?_
    simp only [card_N_complete, one_pow, mul_one, one_mul]
    calc ∑ _i : Fin n, (((n - 1 : ℕ) : ℝ)) ^ 4 ≤ ∑ _i : Fin n, (n : ℝ) ^ 4 :=
          Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by exact_mod_cast Nat.sub_le n 1) 4
      _ = (n : ℝ) ^ 5 := by simp [Finset.card_univ]; ring
  · filter_upwards [eventually_ge_atTop 2] with n hn i
    rw [card_N_complete, Nat.cast_sub (by omega : 1 ≤ n)]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [psi_complete n hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, NNReal.coe_one]
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    field_simp
    norm_num

/-- **Witness for the remark after Definition 3.** Along the graphs `Bₙ` of `gap_sequence`
(`Kₙ₊₁` with every edge at unit `0` deleted), which converge to `L ≡ 1` in cut norm at `ρ = 1`,
[the edge densities converge to `1`](goal). -/
theorem edgeDensity_tendsto_gap :
    Tendsto (fun n : ℕ => (1 : ℝ)⁻¹ * ((∑ i, ∑ j, adj (isolate (complete (Fin (n + 1))) 0) i j)
        / (Fintype.card (Fin (n + 1)) : ℝ) ^ 2)
      - (∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), (1 : ℝ)) / (Fintype.card (Fin (n + 1)) : ℝ) ^ 2)
      atTop (𝓝 0) :=
  edgeDensity_tendsto (ι := fun n => Fin (n + 1))
    (fun n => isolate (complete (Fin (n + 1))) 0) (fun _ _ _ => 1) (fun _ => 1) gap_sequence.1

/-- **Witness for Lemma 10(a).** With `ρₙ = 2` and `α = 0`, `log ρₙ / log n > 0` for `n ≥ 2`, so
[eventually `n⁰ ≤ 2`](goal). -/
theorem interpret_a_const_two :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (0 : ℝ) ≤ (fun _ : ℕ => (2 : ℝ)) n :=
  interpret_a (fun _ => 2) (fun _ => two_pos) 0 <| by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact div_pos (Real.log_pos one_lt_two) (Real.log_pos hn1)

end Witness

end ParkWager

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.ParkWager.Witness

@[deprecated (since := "2026-12-13")] alias witness_thm1 := tendstoInDistribution_htPW_complete

end ExperimentLib.ParkWager.Witness
