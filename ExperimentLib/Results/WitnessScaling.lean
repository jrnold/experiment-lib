/-
Vacuity check (the cluster-count planning formula, `Scaling.lean`): every hypothesis of the main
theorems holds in a concrete model. See `docs/notes/vacuity-sweep.md`.

* `mseApprox_optimal_witness`: `φ = c = σ² = n = 1`, `a = ρ = p = 1/2`.
* `optK_double_witness`: `A = β = a = n = 1`.
* `min_plus_minus_witness`: the identity criterion (monotone), `β = −1`, `x = 1`.
-/
module

public import ExperimentLib.Results.Scaling
@[expose] public section

open ExperimentLib.Scaling

namespace ExperimentLib.Witness.Scaling

theorem mseApprox_optimal_witness :
    ∃ φ c a σ2 ρ n p : ℝ, φ ≠ 0 ∧ c ≠ 0 ∧ 0 < a ∧ 0 < σ2 ∧ 0 < ρ ∧ 0 < n ∧ 0 < p ∧ p < 1 ∧
      ∀ m : ℝ, 0 < m →
        mseApprox φ c a σ2 ρ n p
            ((2 * a * c ^ 2 * φ ^ 2 * (n * p * (1 - p)) / (ρ * σ2)) ^ (1 / (2 * a + 1)))
          ≤ mseApprox φ c a σ2 ρ n p m :=
  ⟨1, 1, 1 / 2, 1, 1 / 2, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, fun _ hm =>
      mseApprox_optimal (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm⟩

theorem optK_double_witness :
    2 * 1 / optSize 1 (1 / (2 * 1)) 1
      = 2 ^ (2 * 1 / (2 * 1 + 1) : ℝ) * (1 / optSize 1 (1 / 1) 1) :=
  optK_double (A := 1) (β := 1) (a := 1) (n := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem min_plus_minus_witness :
    min (id ((1 : ℝ) * -1)) (id ((-1 : ℝ) * -1)) = id ((1 : ℝ) * -1) :=
  min_plus_minus (g := id) (β := -1) (x := 1) monotone_id (by norm_num) (by norm_num)

end ExperimentLib.Witness.Scaling
