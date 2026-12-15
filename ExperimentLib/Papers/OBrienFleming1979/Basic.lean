module

public import ExperimentLib.Statistics.Sequential.GroupSequential.Boundary

/-!
# O'Brien and Fleming (1979): the multiple testing procedure

O'Brien and Fleming [obrienfleming1979] test at most `N` times and reject at test `n` when
`(n / N) χ²(n) ≥ P(N, α)`, where `χ²(n) = Z_n²` is the Pearson statistic on all data so far. In
the normal approximation `Z_n = (U₁ + ⋯ + U_n) / √n` with `U_i` independent standard normals,
which is `Z` at equally spaced information times.

## Main results

* `obf_rule_iff`: `(n / N) Z_n² ≥ P` if and only if `|Z_n| ≥ √P √(N / n)`, the boundary shape
  of `obrienFlemingConstant`; `obf_rule_iff_partialSum`: if and only if `|B(n / N)| ≥ √P`.
* `T_eq`: `T_n = (U₁ + ⋯ + U_n)² / N` is `B(n / N)²`, so `max T_n` is `max B(n / N)²`.
* `obf_size`, `obf_unique`, `obf_pos`: the critical value with size `α` exists and is unique.
* `obf_nominal_le`: the final-look nominal level is at most `α`, so `P(N, α)` is at least the
  `1 - α` quantile of `χ²₁`.

## References

* [obrienfleming1979]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open ExperimentLib.Statistics.Sequential.GroupSequential

namespace ExperimentLib.OBrienFleming1979

variable {N : ℕ} {α : ℝ}

/-- The rejection rule `(n / N) Z_n² ≥ P` (looks numbered from `0`, so `n = k + 1`) is the
boundary `√P · √(N / n)` on `|Z_n|`. -/
theorem obf_rule_iff (k : Fin N) {P : ℝ} (hP : 0 ≤ P) (z : ℝ) :
    P ≤ ((k : ℝ) + 1) / N * z ^ 2 ↔ √P * obfShape N k ≤ |z| := by
  rw [obfShape_le_iff_sq k (Real.sqrt_nonneg P), Real.sq_sqrt hP]

/-- The same rule is the flat boundary `√P` for the partial sum `B(n / N)`. -/
theorem obf_rule_iff_partialSum (k : Fin N) {P : ℝ} (hP : 0 ≤ P) (ω : ℕ → ℝ) :
    P ≤ ((k : ℝ) + 1) / N * zStat (equalTimes N) k ω ^ 2 ↔
      √P ≤ |partialSum (equalTimes N) k ω| := by
  rw [obf_rule_iff k hP, obfShape_le_iff]

/-- `T_n = (U₁ + ⋯ + U_n)² / N` is the square of the partial sum `B(n / N)`. -/
theorem T_eq (k : ℕ) (ω : ℕ → ℝ) :
    (∑ i ∈ range (k + 1), ω i) ^ 2 / N = partialSum (equalTimes N) k ω ^ 2 := by
  rw [partialSum_equalTimes, div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- O'Brien and Fleming's constant `√P(N, α)` has size `α`. -/
theorem obf_size (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) :
    crossingProb (equalTimes N) N (obfShape N) (obrienFlemingConstant N α) = α :=
  haveI : NeZero N := ⟨hN.ne'⟩
  crossingProb_boundaryConstant (isInfoTimes_equalTimes hN) obfShape_pos hα0 hα1

theorem obf_unique (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) {c : ℝ}
    (hc : crossingProb (equalTimes N) N (obfShape N) c = α) : c = obrienFlemingConstant N α :=
  haveI : NeZero N := ⟨hN.ne'⟩
  boundaryConstant_unique (isInfoTimes_equalTimes hN) obfShape_pos hα0 hα1 hc

theorem obf_pos (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) : 0 < obrienFlemingConstant N α :=
  haveI : NeZero N := ⟨hN.ne'⟩
  boundaryConstant_pos (isInfoTimes_equalTimes hN) obfShape_pos hα0 hα1

/-- The size is strictly decreasing in the constant on `[0, ∞)`. -/
theorem obf_strictAntiOn (hN : 0 < N) :
    StrictAntiOn (crossingProb (equalTimes N) N (obfShape N)) (Set.Ici 0) :=
  haveI : NeZero N := ⟨hN.ne'⟩
  crossingProb_strictAntiOn (isInfoTimes_equalTimes hN) obfShape_pos

/-- **`P(N, α) ≥ χ²_{1, 1-α}`.** The final test alone rejects with probability
`P(|N(0, 1)| ≥ √P(N, α))`, which is at most `α`. -/
theorem obf_nominal_le (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) :
    nominalLevel (obrienFlemingConstant N α) ≤ α :=
  nominalLevel_obrienFlemingConstant_le hN hα0 hα1

end ExperimentLib.OBrienFleming1979
