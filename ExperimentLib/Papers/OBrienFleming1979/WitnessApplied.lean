module

public import ExperimentLib.Papers.OBrienFleming1979.Basic

/-!
# O'Brien and Fleming (1979): applied witnesses

The Section 3 results applied to a concrete instance: `N = 2` looks, the first look `k = 0`,
critical value `P = 1`, and the data path `ω i = 1`.

## Main results

* `witness_sec_3_brownian`: `T_eq` and `obf_rule_iff_partialSum` on this instance.
* `witness_sec_3_normal`: `zStat_equalTimes` on this instance.
-/

@[expose] public section

open Finset
open ExperimentLib.Statistics.Sequential.GroupSequential

namespace ExperimentLib.OBrienFleming1979

/-- `T_eq` and `obf_rule_iff_partialSum` at `N = 2`, the first look, `P = 1` and `ω i = 1`. -/
theorem witness_sec_3_brownian :
    (∑ i ∈ range (0 + 1), (fun _ : ℕ => (1 : ℝ)) i) ^ 2 / (2 : ℕ) =
        partialSum (equalTimes 2) 0 (fun _ => 1) ^ 2 ∧
      ((1 : ℝ) ≤ (((0 : Fin 2) : ℕ) + 1 : ℝ) / (2 : ℕ) *
          zStat (equalTimes 2) (0 : Fin 2) (fun _ => 1) ^ 2 ↔
        √1 ≤ |partialSum (equalTimes 2) (0 : Fin 2) (fun _ => 1)|) :=
  ⟨T_eq (N := 2) 0 (fun _ => 1), obf_rule_iff_partialSum (N := 2) 0 zero_le_one (fun _ => 1)⟩

/-- `zStat_equalTimes` at `K = 2`, the first look and `ω i = 1`. -/
theorem witness_sec_3_normal :
    zStat (equalTimes 2) 0 (fun _ => 1) =
      (∑ i ∈ range (0 + 1), (fun _ : ℕ => (1 : ℝ)) i) / √((0 : ℕ) + 1 : ℝ) :=
  zStat_equalTimes (K := 2) two_pos 0 (fun _ => 1)

end ExperimentLib.OBrienFleming1979
