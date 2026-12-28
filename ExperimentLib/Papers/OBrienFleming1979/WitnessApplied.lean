module

public import ExperimentLib.Papers.OBrienFleming1979.Basic
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian

/-!
# O'Brien and Fleming (1979): applied witnesses

The Section 3 results applied to a concrete instance: `N = 2` looks, the first look `k = 0`,
critical value `P = 1`, and the data path `ω i = 1`.

## Main results

* `witness_sec_3_brownian`: `T_eq` and `obf_rule_iff_partialSum` on this instance.
* `max_T_eq_max_brownian_model`: `max_T_eq_max_brownian` for PaperLib's canonical Brownian motion.
* `witness_sec_3_normal`: `zStat_equalTimes` on this instance.
-/

@[expose] public section

open Finset ProbabilityTheory
open scoped NNReal
open ProbabilityTheory.BrownianReal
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

/-- `max_T_eq_max_brownian` at `N = 2`, for the coordinate process under the canonical Gaussian law,
which has the finite-dimensional laws of Brownian motion. -/
theorem max_T_eq_max_brownian_model :
    stdNormalSeq.map (fun ω : ℕ → ℝ => univ.sup' univ_nonempty fun k : Fin 2 =>
        ((∑ i ∈ range ((k : ℕ) + 1), ω i) ^ 2 / (2 : ℕ) : ℝ)) =
      canonicalLaw.map (fun x : ℝ≥0 → ℝ => univ.sup' univ_nonempty fun k : Fin 2 =>
        x ((((k : ℕ) + 1 : ℕ) : ℝ≥0) / (2 : ℕ)) ^ 2) :=
  max_T_eq_max_brownian isPreBrownianReal_eval

/-- `zStat_equalTimes` at `K = 2`, the first look and `ω i = 1`. -/
theorem witness_sec_3_normal :
    zStat (equalTimes 2) 0 (fun _ => 1) =
      (∑ i ∈ range (0 + 1), (fun _ : ℕ => (1 : ℝ)) i) / √((0 : ℕ) + 1 : ℝ) :=
  zStat_equalTimes (K := 2) two_pos 0 (fun _ => 1)

end ExperimentLib.OBrienFleming1979
