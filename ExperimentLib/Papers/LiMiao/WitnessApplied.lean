/-
Satisfiability witnesses for Li & Miao that apply each theorem to a concrete population, with every
hypothesis discharged.

* Eq. (6): the three-unit outcome `Y3` at `p = (1/4, 1/2, 1/2)` (`Core/Dyadic/Witness.lean`).
* Theorems 2(ii) and 3: two units with outcome `1` on every pair (`allOnes`), probabilities `1/2`,
  outcome bound `K = 1`, `P₁ = P₀ = c = 1/2` and `M = 1`.
-/
module

public import ExperimentLib.Papers.LiMiao.WitnessAsymptotic
public import ExperimentLib.Papers.LiMiao.WitnessDyadic

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Witness
namespace Dyadic
namespace Applied

open ExperimentLib.Dyadic

/-- Eq. (6) on the three-unit outcome `Y3`. -/
theorem lm_variance_model : (bd p3 p3_pos p3_lt_one).Var (pairHTb p3 Y3) = sigma2 p3 Y3 :=
  lm_variance p3 p3_pos p3_lt_one Y3

lemma allOnes_le (i j : Fin 2) (b : Bool) : |(allOnes : PairOut (Fin 2)) i j b b| ≤ 1 :=
  (witness_allOnes_sqDeg (U := Fin 2) le_rfl).1 i j b

lemma allOnes_sqDeg_pos :
    0 < max (sqDeg (allOnes : PairOut (Fin 2)) true) (sqDeg (allOnes : PairOut (Fin 2)) false) :=
  (witness_allOnes_sqDeg (U := Fin 2) le_rfl).2.2

lemma allOnes_rateSq_pos : 0 < rateSq (allOnes : PairOut (Fin 2)) (1 / 2) (1 / 2) := by
  unfold rateSq
  refine div_pos ?_ (by norm_num)
  rcases lt_max_iff.1 allOnes_sqDeg_pos with h | h
  · exact lt_max_of_lt_left (lt_max_of_lt_right (div_pos h (by norm_num)))
  · exact lt_max_of_lt_right (lt_max_of_lt_right (div_pos h (by norm_num)))

/-- Theorem 2(ii) for two units with outcome `1` on every pair, `p = 1/2`, `M = 1`. -/
theorem Pr_pairHTb_dev_ge_le_rateSq_model :
    (bd (fun _ : Fin 2 => (1 / 2 : ℝ)) half_pos' half_lt_one').Pr (fun z =>
        1 * Real.sqrt (rateSq (allOnes : PairOut (Fin 2)) (1 / 2) (1 / 2)) ≤
          |pairHTb (fun _ => 1 / 2) (allOnes : PairOut (Fin 2)) z -
            tauP (allOnes : PairOut (Fin 2))|)
      ≤ 32 * 1 ^ 2 / 1 ^ 2 :=
  Pr_pairHTb_dev_ge_le_rateSq (fun _ => 1 / 2) half_pos' half_lt_one' allOnes 1 allOnes_le
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (fun _ => le_rfl) (fun _ => by norm_num)
    one_pos allOnes_rateSq_pos

/-- Theorem 3 for two units with outcome `1` on every pair, `p = c = 1/2`, `M = 1`. -/
theorem Pr_pairHTb_dev_ge_le_sqDeg_model :
    (bd (fun _ : Fin 2 => (1 / 2 : ℝ)) half_pos' half_lt_one').Pr (fun z =>
        1 * Real.sqrt (max (sqDeg (allOnes : PairOut (Fin 2)) true)
            (sqDeg (allOnes : PairOut (Fin 2)) false) / (Fintype.card (Fin 2) : ℝ)) ≤
          |pairHTb (fun _ => 1 / 2) (allOnes : PairOut (Fin 2)) z -
            tauP (allOnes : PairOut (Fin 2))|)
      ≤ 32 * 1 ^ 2 / ((1 / 2) ^ 2 * 1 ^ 2) :=
  Pr_pairHTb_dev_ge_le_sqDeg (fun _ => 1 / 2) half_pos' half_lt_one' allOnes 1 allOnes_le
    (1 / 2) (by norm_num) (fun _ => le_rfl) (fun _ => by norm_num) one_pos allOnes_sqDeg_pos

end Applied
end Dyadic
end Witness
end ExperimentLib
