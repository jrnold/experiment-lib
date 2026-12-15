/-
Theorem 4.3 of Ham, Lindon, Tingley and Bojinov (arXiv:2210.08639v4) extends Theorem 4.1 to
`n` units "by stacking" the unit-level estimators (the proof is omitted as identical). Stacking
treats `Σ_i τ̂_{i,t}` as a sum of martingale differences whose conditional variances are bounded by
`Σ_i σ²_{i,t}`. That needs the assignments within a period to be conditionally independent given
the past, which Assumptions 4.2 to 4.4 do not state: they bound outcomes, impose positivity on each
unit's marginal propensity, and rule out interference.

Counterexample, one period, two units, `p = 1/2`, `Y_i(1) = Y_i(0) = 1` (so `τ_i = 0`,
`τ̂_i = ±2`, `σ²_i = 4`). If one fair coin assigns both units (`coupledDesign`), each unit
satisfies the assumptions and `τ̂_1 + τ̂_2` is unbiased, but its variance is `16 > 8 = σ²_1 + σ²_2`
(`panel_coupled_var`). With independent coins (`indepDesign`) the variance is `8`
(`panel_indep_var`). In the stacked filtration the coupled design also breaks positivity: given
`W_1`, `W_2` is known (`panel_coupled_stacked_propensity`).
-/
module

public import Causalean.Stat.FiniteDesign.DesignCore
public import Mathlib.Tactic.NormNum

@[expose] public section

open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace HamBojinovLindon

/-- The unit-level IPW estimate, eq. (4), with propensity `p` and potential outcomes `a`, `b`. -/
noncomputable def ipwUnit (p a b : ℝ) (w : Bool) : ℝ := if w then a / p else -(b / (1 - p))

/-- The unit-level variance bound `σ² = a²/p + b²/(1 − p)`, eq. (7). -/
noncomputable def sigmaSqUnit (p a b : ℝ) : ℝ := a ^ 2 / p + b ^ 2 / (1 - p)

lemma ipwUnit_half (w : Bool) : ipwUnit (1 / 2) 1 1 w = if w then 2 else -2 := by
  cases w <;> norm_num [ipwUnit]

lemma sigmaSqUnit_half : sigmaSqUnit (1 / 2) 1 1 = 4 := by norm_num [sigmaSqUnit]

/-- One fair coin assigns both units. -/
noncomputable def coupledDesign : FiniteDesign Bool where
  p _ := 1 / 2
  p_nonneg _ := by norm_num
  p_sum := by simp only [Fintype.sum_bool]; norm_num

/-- Two independent fair coins. -/
noncomputable def indepDesign : FiniteDesign (Bool × Bool) where
  p _ := 1 / 4
  p_nonneg _ := by norm_num
  p_sum := by simp only [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num

/-- Each unit's marginal propensity is `1/2` under the coupled design. -/
lemma panel_coupled_marginal : coupledDesign.E (fun w => if w then (1 : ℝ) else 0) = 1 / 2 := by
  simp only [FiniteDesign.E, coupledDesign, Fintype.sum_bool]
  norm_num

/-- The sum of the two unit estimates is unbiased for `τ_1 + τ_2 = 0` under the coupled design. -/
lemma panel_coupled_mean :
    coupledDesign.E (fun w => ipwUnit (1 / 2) 1 1 w + ipwUnit (1 / 2) 1 1 w) = 0 := by
  simp only [FiniteDesign.E, coupledDesign, Fintype.sum_bool, ipwUnit_half]
  norm_num

/-- **Stacking fails without within-period independence.** Under the coupled design the
variance of `τ̂_1 + τ̂_2` is `16`, twice `σ²_1 + σ²_2 = 8`. -/
theorem panel_coupled_var :
    coupledDesign.Var (fun w => ipwUnit (1 / 2) 1 1 w + ipwUnit (1 / 2) 1 1 w) = 16 ∧
      sigmaSqUnit (1 / 2) 1 1 + sigmaSqUnit (1 / 2) 1 1 = 8 := by
  refine ⟨?_, by rw [sigmaSqUnit_half]; norm_num⟩
  simp only [FiniteDesign.Var, FiniteDesign.E, coupledDesign, Fintype.sum_bool, ipwUnit_half]
  norm_num

/-- Under independent assignment the variance is `8 = σ²_1 + σ²_2`. -/
theorem panel_indep_var :
    indepDesign.Var (fun z => ipwUnit (1 / 2) 1 1 z.1 + ipwUnit (1 / 2) 1 1 z.2) = 8 := by
  simp only [FiniteDesign.Var, FiniteDesign.E, indepDesign, Fintype.sum_prod_type,
    Fintype.sum_bool, ipwUnit_half]
  norm_num

/-- In the stacked order (unit 1, then unit 2) the coupled design's propensity for unit 2 given
unit 1's assignment is `P(W_1 = W_2 = 1)/P(W_1 = 1) = 1`, so positivity fails. -/
lemma panel_coupled_stacked_propensity :
    coupledDesign.E (fun w => if w ∧ w then (1 : ℝ) else 0) /
      coupledDesign.E (fun w => if w then (1 : ℝ) else 0) = 1 := by
  simp only [FiniteDesign.E, coupledDesign, Fintype.sum_bool]
  norm_num

end HamBojinovLindon
end ExperimentLib
