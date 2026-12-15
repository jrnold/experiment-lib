module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The fair coin

The fair coin on `Bool`, `2⁻¹ • (δ_true + δ_false)`, for counterexamples and witnesses.

## Main definitions

* `fairCoin`: the fair coin, a probability measure on `Bool`.

## Main results

* `fairCoin_singleton`: each outcome has probability `1/2`; `fairCoin_real_singleton` as a real.
* `integral_fairCoin`: `∫ g dfairCoin = (g true + g false)/2`.

## Implementation notes

`JohariKoomenPekelisWalsh/Counterexamples.lean`, `HamBojinovLindon/Witness.lean`,
`BergerHsu/IUT.lean` and `KojevnikovMarmerSong/Witness.lean` each defined it, with their own
lemmas; they now use this one.
-/

@[expose] public section

open MeasureTheory

namespace ExperimentLib
namespace Probability

/-- The fair coin on `Bool` (`true` = heads). -/
noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure fairCoin := by
  constructor
  simp [fairCoin, ← two_mul, ENNReal.mul_inv_cancel]

lemma fairCoin_singleton (b : Bool) : fairCoin {b} = 2⁻¹ := by
  cases b <;> simp [fairCoin]

lemma fairCoin_real_singleton (b : Bool) : fairCoin.real {b} = 1 / 2 := by
  rw [measureReal_def, fairCoin_singleton]
  simp [ENNReal.toReal_inv]

lemma integral_fairCoin (g : Bool → ℝ) : ∫ b, g b ∂fairCoin = (g true + g false) / 2 := by
  rw [fairCoin, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac, integral_dirac]
  simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

end Probability
end ExperimentLib


/-! ### Deprecated names from the former `Foundations/` folder -/

namespace ExperimentLib.Foundations.Probability

@[deprecated (since := "2026-12-13")]
alias fairCoin := ExperimentLib.Probability.fairCoin
@[deprecated (since := "2026-12-13")]
alias fairCoin_singleton := ExperimentLib.Probability.fairCoin_singleton
@[deprecated (since := "2026-12-13")]
alias fairCoin_real_singleton := ExperimentLib.Probability.fairCoin_real_singleton
@[deprecated (since := "2026-12-13")]
alias integral_fairCoin := ExperimentLib.Probability.integral_fairCoin

end ExperimentLib.Foundations.Probability
