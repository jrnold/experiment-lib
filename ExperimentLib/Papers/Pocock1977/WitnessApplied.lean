module

public import ExperimentLib.Papers.Pocock1977.Basic

/-!
# Witnesses applying the Section 2 results of Pocock (1977)

The three Section 2 results are pointwise identities in a sequence `ω : ℕ → ℝ` of standardized
group differences. Each witness applies the result to the concrete sequence `ω j = j` at the
last of `N = 4` looks (`k = 3`), with scale `s = 2` and, under the alternative, `δ = 1`.

## Main results

* `zStat_equalTimes_model`: `Z_3 = (0 + 1 + 2 + 3)/√4 = 3`.
* `standardized_null_model`: the statistic with scale `s = 2` is `Z_3`.
* `standardized_alt_model`: under `δ = 1`, `s = 2` it is a function of `δ / s = 1/2`.

## References

* [pocock1977], Section 2.
-/

@[expose] public section

open Finset
open ExperimentLib.Statistics.Sequential.GroupSequential

namespace ExperimentLib.Pocock1977.WitnessApplied

open ExperimentLib.Pocock1977

lemma sqrt_four : √((3 : ℝ) + 1) = 2 := by
  rw [show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Section 2, the test statistic.** With `ω j = j` and `N = 4` equally spaced looks, the
canonical statistic at the last look is `Z_3 = (0 + 1 + 2 + 3)/√4 = 3`. -/
theorem zStat_equalTimes_model : zStat (equalTimes 4) 3 (fun j => (j : ℝ)) = 3 := by
  rw [zStat_equalTimes (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, Nat.cast_ofNat, sqrt_four]
  norm_num

/-- **Section 2, independence of `n`.** With scale `s = 2` (any `σ √(2/n)`), the standardized
cumulative sum of `s ω_j` over four groups is the canonical `Z_3` at `N = 4` looks. -/
theorem standardized_null_model :
    (∑ j ∈ range (3 + 1), 2 * (j : ℝ)) / (2 * √(((3 : ℕ) : ℝ) + 1)) =
      zStat (equalTimes 4) 3 (fun j => (j : ℝ)) :=
  standardized_null (by norm_num) (by norm_num) 3 _

/-- **Section 2, power depends on `Δ`.** With `δ = 1` and `s = 2`, the standardized sum of
`δ + s ω_j` over four groups is the null sum shifted by `4 (δ / s) = 4 · (1/2)`, over `√4`. -/
theorem standardized_alt_model :
    (∑ j ∈ range (3 + 1), (1 + 2 * (j : ℝ))) / (2 * √(((3 : ℕ) : ℝ) + 1)) =
      ((((3 : ℕ) : ℝ) + 1) * (1 / 2) + ∑ j ∈ range (3 + 1), (j : ℝ)) /
        √(((3 : ℕ) : ℝ) + 1) :=
  standardized_alt (by norm_num) 1 3 _

end ExperimentLib.Pocock1977.WitnessApplied
