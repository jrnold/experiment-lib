/-
Vacuity sweep (M13): the hypotheses of `ringOut_bias_var_ge` and `ringOut_bias_var_ge_powerLaw` have
a model. See `docs/notes/vacuity-sweep.md`.

`ringOut_bias_var_ge` assumes `r, k ≥ 1`, `p ∈ (0, 1)`, `ψ ≥ 0` nonincreasing, and a uniform bound
`Sψ` on the partial sums `∑_{s<N} (s+1) ψ(s/6)`. Leung's power law `ψ(s) = min(s^{−3}, 1/2)`
(`psiPow 3`) satisfies them with `Sψ = 36(2 ∑ s ψ(s) + ψ(0))`, and its bias window
`ψ(2r − ⌊r/2⌋) − ψ(rk + 1)` is positive at `r = 4`, `k = 2`, so the bias lower bound is not
trivially zero.

* `ringOut_bias_var_ge_witness`: `ringOut_bias_var_ge` at `r = 4`, `k = 2`, `p = 1/2`,
  `ψ = psiPow 3`.
* `psiPow_bias_window_pos`: the bias window is positive there.
* `ringOut_bias_var_ge_powerLaw_witness`: `ringOut_bias_var_ge_powerLaw` at `γ = 3`, `p = 1/2`,
  `r = 4`, `k = 2` (its hypotheses are numeric).
* `not_summable_of_const_le_witness`: `not_summable_of_const_le` at `ψ ≡ 1`, `c = 1`.
-/
module

public import ExperimentLib.Papers.Leung2022.LeungLowerBound
@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib.Witness.LeungLowerBound

open ExperimentLib.Leung

/-- The partial-sum bound for `ψ = psiPow 3`. -/
noncomputable abbrev Sψ3 : ℝ := 36 * (2 * ∑' s : ℕ, (s : ℝ) * psiPow 3 s + psiPow 3 0)

lemma hS3 (N : ℕ) : ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * psiPow 3 (s / 6) ≤ Sψ3 :=
  partial_sum_le_of_summable (psiPow 3) (psiPow_nonneg 3) (psiPow_antitone (by norm_num))
    (summable_psiPow (by norm_num)) N

/-- **`ringOut_bias_var_ge` is not vacuous.** Its hypotheses hold at `r = 4`, `k = 2`, `p = 1/2` for
the power law `ψ = psiPow 3`; the conclusion's first conjunct (`ε > 0`) is shown as a sample. -/
theorem ringOut_bias_var_ge_witness : 0 < perturbSize (1 / 2) (psiPow 3 0) Sψ3 :=
  (ringOut_bias_var_ge 4 2 (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
    (psiPow_nonneg 3) (psiPow_antitone (by norm_num)) Sψ3 hS3).1

/-- At `r = 4`, `k = 2` [the bias window `ψ(2r − ⌊r/2⌋) − ψ(rk + 1)` of `psiPow 3` is
positive](goal), so `ringOut_bias_var_ge`'s bias bound is not trivially zero there. -/
theorem psiPow_bias_window_pos :
    0 < psiPow 3 ((2 * 4 - 4 / 2 : ℕ) : ℝ) - psiPow 3 ((4 * 2 + 1 : ℕ) : ℝ) := by
  refine lt_of_lt_of_le ?_ (psiPow_gap (γ := 3) (by norm_num) 4 2 le_rfl le_rfl)
  have hψ : 0 < psiPow 3 (3 / 2 * (4 : ℕ)) :=
    lt_min (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _) (by norm_num)
  exact mul_pos (mul_pos (powGap_pos (by norm_num)) (by positivity)) hψ

/-- **`ringOut_bias_var_ge_powerLaw` is not vacuous**: its numeric hypotheses hold at `γ = 3`,
`p = 1/2`, `r = 4`, `k = 2`; the conclusion's first conjunct is shown as a sample. -/
theorem ringOut_bias_var_ge_powerLaw_witness : 0 < perturbSize (1 / 2) (psiPow 3 0) Sψ3 :=
  (ringOut_bias_var_ge_powerLaw (γ := 3) (by norm_num) (1 / 2) (by norm_num) (by norm_num) 4 2
    le_rfl le_rfl).1

/-- **`not_summable_of_const_le` is not vacuous**: with [`ψ ≡ 1` and `c = 1`](hyp:hc,h),
[`∑ s ψ(s)` diverges](goal). -/
theorem not_summable_of_const_le_witness :
    ¬ Summable (fun s : ℕ => (s : ℝ) * (fun _ : ℕ => (1 : ℝ)) s) :=
  not_summable_of_const_le (fun _ => 1) 1 one_pos (fun _ => le_rfl)

end ExperimentLib.Witness.LeungLowerBound

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Witness.LeungLowerBound

@[deprecated (since := "2026-12-13")] alias leung_theorem2_witness := ringOut_bias_var_ge_witness
@[deprecated (since := "2026-12-13")] alias leung_theorem2_window_pos := psiPow_bias_window_pos
@[deprecated (since := "2026-12-13")]
alias leung_theorem2_powerLaw_witness := ringOut_bias_var_ge_powerLaw_witness

end ExperimentLib.Witness.LeungLowerBound
