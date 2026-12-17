/-
Satisfiability witness for Ugander, Karrer, Backstrom & Kleinberg (KDD 2013), §4.1 cycle
variances: the two non-`O(1/n²)` statements applied with `Ȳ = 1` and blocks of `c = 3`.
-/
module

public import ExperimentLib.Papers.UganderKarrerBackstromKleinberg.UganderAsymptotic

@[expose] public section

open Filter

namespace ExperimentLib.UganderKarrerBackstromKleinberg.WitnessApplied

/-- §4.1 with `Ȳ = 1` and blocks of `c = 3`: neither printed variance is accurate to
`O(1/n²)`. -/
theorem cycle_not_bigO_model :
    (¬ (fun N : ℕ => cycleSingletonVar 1 N - 15 / 2 * 1 ^ 2 / ((N + 5 : ℕ) : ℝ)) =O[atTop]
        (fun N : ℕ => 1 / ((N + 5 : ℕ) : ℝ) ^ 2)) ∧
    ¬ (fun N : ℕ => cycleBlockVar 3 1 N
          - ((3 : ℕ) / 2 + 2 + 4 / (3 : ℕ)) * 1 ^ 2 / (((N + 3) * 3 : ℕ) : ℝ)) =O[atTop]
        (fun N : ℕ => 1 / (((N + 3) * 3 : ℕ) : ℝ) ^ 2) :=
  ⟨not_isBigO_cycleSingletonVar_published 1 one_ne_zero,
    not_isBigO_cycleBlockVar_published 3 (by norm_num) 1 one_ne_zero⟩

end ExperimentLib.UganderKarrerBackstromKleinberg.WitnessApplied
