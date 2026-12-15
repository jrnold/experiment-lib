/-
Complete randomization of two units with one treated (paper-independent; first used for Hu, Li &
Wager's §3 counterexample, `Papers/HuLiWager`, and by Wang & Jetsupphasuk).
-/
module

public import Causalean.Experimentation.DesignBased.Designs.Coin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum
@[expose] public section

open Causalean.Experimentation.DesignBased

namespace ExperimentLib

/-- [Two units, exactly one treated](goal), each with probability `1/2` (complete randomization
with `n = 2`, `n₁ = 1`). -/
noncomputable def oneOfTwo : FiniteDesign (Fin 2 → Bool) :=
  (coinDesign (1 / 2) (by norm_num) (by norm_num)).map (fun b => ![b, !b])

end ExperimentLib
