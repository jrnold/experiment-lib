/-
Satisfiability witness for Ugander & Yin (2023), Theorem 5.1: the two limit statements applied on
the cycle with sinusoidal outcomes `a = b = τ = 1`, with arcs of length `k = 3` under independent
randomization and `k = 4` under complete randomization.
-/
module

public import ExperimentLib.Papers.UganderYin.UganderYinRing

@[expose] public section

open scoped Topology
open Filter Causalean.Experimentation.DesignBased

namespace ExperimentLib.UganderYin.WitnessApplied

open ExperimentLib.UYCycle

/-- Theorem 5.1 under independent randomization, with `k = 3` and `a = b = τ = 1`. -/
theorem tendsto_indep_model :
    Tendsto (fun m : ℕ => (oDesign (k := 3) (m := m + 2)).Var
        (htExp oDesign oAssign (fullExp (cycleG (3 * (m + 2))) true)
          (fullExp (cycleG (3 * (m + 2))) false)
          (limResp (cycleG (3 * (m + 2))) (sinBase 1 1 (3 * (m + 2))) 1))) atTop
      (𝓝 ((2 * 1 + 1) ^ 2 / ((3 : ℕ) : ℝ)
        + 1 ^ 2 * ((3 : ℕ) : ℝ) * (1 - Real.cos (2 * Real.pi / ((3 : ℕ) : ℝ))) / Real.pi ^ 2)) :=
  tendsto_var_htExp_oDesign 3 le_rfl 1 1 1

/-- Theorem 5.1 under complete randomization, with `k = 4` and `a = b = τ = 1`. -/
theorem tendsto_complete_model :
    Tendsto (fun m : ℕ => (ocDesign (k := 4) (m := m + 2) (by decide)).Var
        (htExp (ocDesign (by decide)) oAssign (fullExp (cycleG (4 * (m + 2))) true)
          (fullExp (cycleG (4 * (m + 2))) false)
          (limResp (cycleG (4 * (m + 2))) (sinBase 1 1 (4 * (m + 2))) 1))) atTop
      (𝓝 (1 ^ 2 * ((4 : ℕ) : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi / ((4 : ℕ) : ℝ)))
        / (Real.pi ^ 2 * (((4 : ℕ) : ℝ) - 1)))) :=
  tendsto_var_htExp_ocDesign 4 (by decide) le_rfl 1 1 1

end ExperimentLib.UganderYin.WitnessApplied
