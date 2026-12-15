module

public import ExperimentLib.Papers.Wald1945.Model

/-!
# Wald (1945): counterexamples

Two places where [wald1945] states more than it proves.

* (3.11), "the test terminates with probability one", needs `z` not almost surely zero, that is
  `f₀ ≠ f₁`. Wald assumes `var z ≠ 0` only later (§3.4). When `f₀ = f₁` the walk is
  identically zero and the SPRT with `log B < 0 < log A` never stops.
* The proof of (4.3) uses `|Z'_N| < 2(log A + |log B|)` when `n > N`, where
  `Z'_N = Z_N - Z_n`. The stopped walk `Z_n` overshoots the boundary by an amount that is not
  bounded when `z` is unbounded, so the bound fails. The conclusion (4.4), Wald's identity, is
  still true (`integral_stoppedSum`).

## Main results

* `sprt_never_stops_of_eq`: with `z ≡ 0` and `a < 0 < b` the SPRT never stops.
* `bernoulli_sprt_eq_never_stops`: in the Bernoulli model with `p₀ = p₁`, `P(N = ∞) = 1`.
* `overshoot_counterexample`: a path with `log A = 1`, `log B = -1`, `n = 2`, `N = 1` and
  `|Z_N - Z_n| = 10 > 4 = 2(log A + |log B|)`.

## References

* [wald1945]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ExperimentLib.Probability
open ExperimentLib.Probability.StoppingRule
open ExperimentLib.Statistics.Sequential

namespace ExperimentLib
namespace Wald1945

/-- With `z ≡ 0` and `a < 0 < b` the walk stays at `0` and the SPRT never stops. -/
theorem sprt_never_stops_of_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ℕ → Ω → α) {z : α → ℝ} (hz : Measurable z) (hz0 : ∀ x, z x = 0) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (ω : Ω) : (exitRule X hz a b).stopTime ω = ⊤ := by
  rw [stopTime_eq_top_iff]
  intro n k _
  simp only [walk, hz0, Finset.sum_const_zero]
  exact ⟨ha, hb⟩

/-- **(3.11) needs `f₀ ≠ f₁`**: in the Bernoulli model with `p₀ = p₁ = p`, `z ≡ 0` and the SPRT
never stops, so `P(N = ∞) = 1`. -/
theorem bernoulli_sprt_eq_never_stops {p a b : ℝ} (hp : 0 < p) (hp1 : p < 1) (ha : a < 0)
    (hb : 0 < b) [IsProbabilityMeasure (bernoulli p)] :
    iidModel (bernoulli p)
      {ω | (exitRule coord (measurable_of_finite (bernoulliLLR p p)) a b).stopTime ω = ⊤} = 1 := by
  have hz0 : ∀ x, bernoulliLLR p p x = 0 := by
    intro x
    cases x <;> simp [bernoulliLLR, div_self hp.ne', div_self (by linarith : (1 - p) ≠ 0)]
  have : {ω | (exitRule coord (measurable_of_finite (bernoulliLLR p p)) a b).stopTime ω = ⊤} =
      Set.univ := by
    ext ω
    simp [sprt_never_stops_of_eq coord _ hz0 ha hb ω]
  rw [this, measure_univ]

/-- The path `z₁ = 1/2`, `z₂ = 10`, then `0`. -/
noncomputable def overshootPath : ℕ → Unit → ℝ
  | 0, _ => 1 / 2
  | 1, _ => 10
  | _, _ => 0

/-- **The bound in Wald's proof of (4.3) fails.** With `log A = 1`, `log B = -1` and the path
`1/2, 10, …`, the SPRT stops at `n = 2`; at `N = 1 < n`,
`|Z_N - Z_n| = 10 > 4 = 2(log A + |log B|)`. -/
theorem overshoot_counterexample :
    (exitRule overshootPath measurable_id (-1) 1).stopTime () = 2 ∧
      2 * (1 + |(-1 : ℝ)|) <
        |walk overshootPath id 1 () - walk overshootPath id 2 ()| := by
  have w0 : walk overshootPath id 0 () = 0 := by simp [walk]
  have w1 : walk overshootPath id 1 () = 1 / 2 := by simp [walk, overshootPath]
  have w2 : walk overshootPath id 2 () = 21 / 2 := by
    simp [walk, Finset.sum_range_succ, overshootPath]; norm_num
  refine ⟨?_, ?_⟩
  · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, stopTime_eq_iff]
    refine ⟨fun h => ?_, fun m hm k hk => ?_⟩
    · have := (h 2 le_rfl).2
      rw [w2] at this; norm_num at this
    · have hk2 : k = 0 ∨ k = 1 := by omega
      rcases hk2 with rfl | rfl
      · rw [w0]; norm_num
      · rw [w1]; norm_num
  · rw [w1, w2]; norm_num [abs_of_neg]

end Wald1945
end ExperimentLib
