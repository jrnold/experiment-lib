/-
Satisfiability witness for Bright, Delarue and Lobel (2025), Lemma 5, that applies
`integral_natCast_mul_poissonMeasure` to a concrete instance: `D ~ Poisson(1)` and `f = 1`,
so `E[D] = E[1] = 1`.
-/
module

public import ExperimentLib.ForMathlib.Probability.Distributions.Poisson

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace BrightDelarueLobel
namespace WitnessApplied

/-- **Lemma 5 for `Poisson(1)` and `f = 1`:** `E[D · 1] = 1 · E[1]`. -/
theorem lemma_5_model :
    ∫ n, (n : ℝ) * (fun _ : ℕ => (1 : ℝ)) n ∂(poissonMeasure 1) =
      ((1 : NNReal) : ℝ) * ∫ n, (fun _ : ℕ => (1 : ℝ)) (n + 1) ∂(poissonMeasure 1) :=
  integral_natCast_mul_poissonMeasure 1 fun _ => 1

end WitnessApplied
end BrightDelarueLobel
end ExperimentLib
