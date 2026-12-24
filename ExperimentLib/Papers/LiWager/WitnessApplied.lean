module

public import ExperimentLib.Papers.LiWager.UnbiasedRate

/-!
# Li and Wager: applied witnesses

The limit that contradicts Proposition 5, applied to a concrete instance: the complete graph `Kₙ`
with treatment probability `π = 1 / 2` and constant outcomes `Yᵢ ≡ 1`.

## Main results

* `witness_prop_5_complete_limit`: `lw_unbiased_rate_complete_tendsto` and `lw_unbiased_rate_ne`
  on this instance: `Var(τ̂ᵁ_IND) / n → 4`, and `4 ≠ 1`.
-/

@[expose] public section

open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace LiWagerWitness

/-- `lw_unbiased_rate_complete_tendsto` and `lw_unbiased_rate_ne` at `π = 1 / 2` and `c = 1`. -/
theorem witness_prop_5_complete_limit :
    Filter.Tendsto (fun n : ℕ => (bernC (U := Fin n) (1 / 2) (by norm_num) (by norm_num)).Var
        (uIndEst (lwComplete (Fin n)) (1 / 2) (fun _ _ => (1 : ℝ))) / ((n : ℝ) * 1 ^ 2))
      Filter.atTop (nhds ((1 : ℝ) ^ 2 / (1 / 2 * (1 - 1 / 2)))) ∧
      (1 : ℝ) ^ 2 / (1 / 2 * (1 - 1 / 2)) ≠ 1 ^ 2 :=
  ⟨lw_unbiased_rate_complete_tendsto (1 / 2) (by norm_num) (by norm_num) 1,
    lw_unbiased_rate_ne (1 / 2) (by norm_num) (by norm_num) 1 one_ne_zero⟩

end LiWagerWitness
end ExperimentLib
