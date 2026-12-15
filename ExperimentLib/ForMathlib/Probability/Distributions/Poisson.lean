/-
# The Poisson shift identity

For `N ~ Poisson(μ)` and any `g : ℕ → ℝ`, `E[N g(N)] = μ E[g(N + 1)]`. Mathlib has the Poisson
measure and its integral as a weighted series (`integral_poissonMeasure`) but not this identity.

## Main results

* `ProbabilityTheory.integral_natCast_mul_poissonMeasure`: `E[N g(N)] = μ E[g(N + 1)]`, with no
  integrability assumption.

## References

* Bright, Delarue and Lobel, "Reducing Marketplace Interference Bias Via Shadow Prices"
  (arXiv:2205.02274), proof of Theorem 6.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory

/-- **The Poisson shift identity** behind Theorem 6 of Bright, Delarue and Lobel: for
`N ~ Poisson(μ)` and [any `g : ℕ → ℝ`](hyp:g), [`E[N g(N)] = μ E[g(N + 1)]`](goal).
No integrability is assumed: Mathlib's integral is the weighted series, and both sides are
zero when it diverges. -/
theorem integral_natCast_mul_poissonMeasure (μ : NNReal) (g : ℕ → ℝ) :
    ∫ n, (n : ℝ) * g n ∂(poissonMeasure μ) = μ * ∫ n, g (n + 1) ∂(poissonMeasure μ) := by
  rw [integral_poissonMeasure, integral_poissonMeasure]
  set f : ℕ → ℝ := fun n => (Real.exp (-μ) * (μ : ℝ) ^ n / (n.factorial : ℝ)) • ((n : ℝ) * g n)
    with hf
  have hsupp : Function.support f ⊆ Set.range Nat.succ := by
    intro n hn
    rcases n with _ | n
    · exact absurd (by simp [hf]) hn
    · exact ⟨n, rfl⟩
  rw [← Nat.succ_injective.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [hf, smul_eq_mul, Nat.succ_eq_add_one, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, pow_succ]
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end ProbabilityTheory
