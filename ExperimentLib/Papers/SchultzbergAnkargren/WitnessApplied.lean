/-
Satisfiability witnesses for Schultzberg & Ankargren that apply each result to small explicit
inputs, with every hypothesis discharged: the bootstrap counts `pOneOne = (1, 1)` on `N = 2`
original observations with values `y j = j`, and, for Corollary 1, the strictly increasing
`H j = j` with `c = 1/2`, `i_L = 0` and `Q = 1`.
-/
module

public import ExperimentLib.Papers.SchultzbergAnkargren.Multinomial
public import ExperimentLib.Papers.SchultzbergAnkargren.Intervals

@[expose] public section

namespace ExperimentLib
namespace SchultzbergAnkargren
namespace WitnessApplied

/-- Algorithm 1: the first bootstrap order statistic of `(1, 1)` draws on values `y j = j`. -/
theorem boot_quantile_eq_model :
    ((bootList pOneOne 2).map (fun j : ℕ => (j : ℝ))).getD 0 ((2 : ℕ) : ℝ) =
      ((bootIdx pOneOne 2 0 : ℕ) : ℝ) :=
  boot_quantile_eq (fun j => (j : ℝ)) pOneOne 2 0

/-- Theorem 1 (corrected) for rank `1` of `N = 2` with counts `(1, 1)` and `k = 0`. -/
theorem bootIdx_eq_iff_three_model :
    bootIdx pOneOne 2 0 = 1 ↔
      cum pOneOne 1 ≤ 0 ∧ 0 < pOneOne 1 ∧ xgt pOneOne 2 1 + (0 + 1) ≤ cum pOneOne 2 :=
  bootIdx_eq_iff_three pOneOne 0 (by norm_num)

/-- Corollary 1 (corrected) for `H j = j`, `c = 1/2`, `i_L = 0`, `Q = 1`. -/
theorem iL_le_Q_and_Q_le_iL_succ_model : 0 ≤ 1 ∧ 1 ≤ 0 + 1 :=
  iL_le_Q_and_Q_le_iL_succ (fun j : ℕ => (j : ℝ)) Nat.strictMono_cast (1 / 2)
    (iL := 0) (Q := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      norm_num)

end WitnessApplied
end SchultzbergAnkargren
end ExperimentLib
