module

public import ExperimentLib.Statistics.Sequential.GroupSequential.AlphaSpending

/-!
# Lan and DeMets (1983): the first boundary for the O'Brien–Fleming-type function

For `α₁*(t) = 2 - 2Φ(z_{α/2} / √t)`, Lan and DeMets [landemets1983] give the first boundary on
the `B` scale as `b₁ = √t₁ Φ⁻¹(2Φ(z_{α/2} / √t₁) - 1)`. On the `Z` scale this says
`Φ(c₁) = 2Φ(z / √t₁) - 1`.

## Main results

* `obf_first_boundary`: the first one-sided boundary for `obfSpending z` solves
  `Φ(c₁) = 2Φ(z / √t₁) - 1`.

## References

* [landemets1983]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open ExperimentLib.Statistics.Sequential.GroupSequential

namespace ExperimentLib.LanDeMets1983

/-- The first boundary for the O'Brien–Fleming-type spending function. -/
theorem obf_first_boundary {z : ℝ} (hz : 0 < z) {t : ℕ → ℝ} (ht : IsInfoTimes t) (ht0 : t 0 ≤ 1) :
    ∃ x : ℝ, ldBoundary (obfSpending z) t 0 = x ∧
      cdf (gaussianReal 0 1) x = 2 * cdf (gaussianReal 0 1) (z / √(t 0)) - 1 := by
  have hf := isSpendingFunction_obfSpending hz.le
  have hz1 : cdf (gaussianReal 0 1) 0 < cdf (gaussianReal 0 1) z :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hz
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hz1
  have hpos : 0 < obfSpending z (t 0) := by
    have := strictMonoOn_obfSpending hz ⟨le_rfl, zero_le_one⟩
      ⟨(pos_of_isInfoTimes ht 0).le, ht0⟩ (pos_of_isInfoTimes ht 0)
    rwa [obfSpending, ite_eq_left (le_refl 0)] at this
  obtain ⟨x, hx, hΦ⟩ := ldBoundary_zero hf (by linarith) ht ht0 hpos
  refine ⟨x, hx, ?_⟩
  rw [hΦ, obfSpending_of_pos (pos_of_isInfoTimes ht 0)]
  ring

end ExperimentLib.LanDeMets1983
