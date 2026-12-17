module

/-
Satisfiability witness for Munro, Kuang, and Wager that applies Proposition 9 (the
unconditional form, Hu et al. 2022, Theorem 1) to a concrete model: two units whose outcome is
the number of treated units (`wY` of `Witness.lean`), both treated with probability `1/2`.
Switching any unit on raises every outcome by `1`, so the derivative of `E_π[Y₀]` in `π₀` is `1`.
-/
public import ExperimentLib.Papers.MunroKuangWager.Witness

open Filter Topology

@[expose] public section

namespace ExperimentLib.MunroKuangWager.WitnessApplied

open Witness

/-- Proposition 9 on the two-unit model at `π = (1/2, 1/2)`: the derivative of `E_π[Y₀]` in `π₀`
is the expected effect of switching unit `0`, which equals `1`. -/
theorem hasDerivAt_expect_update_model :
    HasDerivAt (fun t : ℝ => expect (Function.update (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 t) (wY 0))
      (expect (fun _ : Fin 2 => (1 / 2 : ℝ)) (flipEffect (wY 0) 0)) (1 / 2)
    ∧ expect (fun _ : Fin 2 => (1 / 2 : ℝ)) (flipEffect (wY 0) 0) = 1 := by
  refine ⟨hasDerivAt_expect_update (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 (wY 0), ?_⟩
  simp only [expect, wY_flip, mul_one, sum_assignProb]

end ExperimentLib.MunroKuangWager.WitnessApplied
