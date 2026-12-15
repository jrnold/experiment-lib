module

public import ExperimentLib.Statistics.Sequential.GroupSequential.Boundary

/-!
# Pocock (1977): the normal group-sequential test with a constant nominal level

Pocock's design [pocock1977] analyses `N` equal groups of `2n` patients and stops at the first
group `i` whose two-sided test of all data so far has `P_i < α'`, a constant nominal level chosen
so the overall size is `α`. With known variance this is the boundary `|Z_i| ≥ c` on the
standardized cumulative mean difference, at equally spaced information times.

## Main results

* `pocock_size`, `pocock_unique`, `pocock_pos`: for `α ∈ (0, 1)` there is exactly one critical
  value with size `α`, and it is positive.
* `pocock_nominal_le`: the nominal level `α' = P(|N(0, 1)| ≥ c)` is at most `α`.
* `standardized_null`: the standardized statistic after `i` groups does not depend on `n` or `σ`
  under the null hypothesis, so neither does `α'`.
* `standardized_alt`, `delta_eq`: under `μ_A - μ_B = δ` the statistic depends on `(n, δ, σ)` only
  through `Δ = √n δ / (√2 σ)`, so the power does too.

## References

* [pocock1977]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open ExperimentLib.Statistics.Sequential.GroupSequential

namespace ExperimentLib.Pocock1977

variable {N : ℕ} {α : ℝ}

/-- Pocock's constant has size `α`: the probability under the null hypothesis that some
`|Z_i| ≥ c` among `N` equally spaced looks is `α`. -/
theorem pocock_size (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) :
    crossingProb (equalTimes N) N (fun _ => 1) (pocockConstant N α) = α :=
  haveI : NeZero N := ⟨hN.ne'⟩
  crossingProb_boundaryConstant (isInfoTimes_equalTimes hN) (fun _ => one_pos) hα0 hα1

/-- Pocock's constant is the only critical value with size `α`. -/
theorem pocock_unique (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) {c : ℝ}
    (hc : crossingProb (equalTimes N) N (fun _ => 1) c = α) : c = pocockConstant N α :=
  haveI : NeZero N := ⟨hN.ne'⟩
  boundaryConstant_unique (isInfoTimes_equalTimes hN) (fun _ => one_pos) hα0 hα1 hc

theorem pocock_pos (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) : 0 < pocockConstant N α :=
  haveI : NeZero N := ⟨hN.ne'⟩
  boundaryConstant_pos (isInfoTimes_equalTimes hN) (fun _ => one_pos) hα0 hα1

/-- The size is strictly decreasing in the critical value on `[0, ∞)`. -/
theorem pocock_strictAntiOn (hN : 0 < N) :
    StrictAntiOn (crossingProb (equalTimes N) N (fun _ => 1)) (Set.Ici 0) :=
  haveI : NeZero N := ⟨hN.ne'⟩
  crossingProb_strictAntiOn (isInfoTimes_equalTimes hN) fun _ => one_pos

/-- The nominal level `α'` of each look is at most the overall size `α`. -/
theorem pocock_nominal_le (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) :
    nominalLevel (pocockConstant N α) ≤ α :=
  nominalLevel_pocockConstant_le hN hα0 hα1

/-- Under the null hypothesis, the group mean differences are `s ξ_j` with
`s = σ √(2 / n)`; their standardized cumulative sum after `i = k + 1` groups is `Z_k` at equally
spaced times, whatever `s > 0`. -/
theorem standardized_null (hN : 0 < N) {s : ℝ} (hs : 0 < s) (k : ℕ) (ω : ℕ → ℝ) :
    (∑ j ∈ range (k + 1), s * ω j) / (s * √((k : ℝ) + 1)) = zStat (equalTimes N) k ω := by
  rw [zStat_equalTimes hN, ← mul_sum, mul_div_mul_left _ _ hs.ne']

/-- Under the alternative the group mean differences are `δ + s ξ_j`; the standardized sum is the
null statistic shifted by `(k + 1) (δ / s) / √(k + 1)`, a function of `δ / s` only. -/
theorem standardized_alt {s : ℝ} (hs : 0 < s) (δ : ℝ) (k : ℕ) (ω : ℕ → ℝ) :
    (∑ j ∈ range (k + 1), (δ + s * ω j)) / (s * √((k : ℝ) + 1)) =
      (((k : ℝ) + 1) * (δ / s) + ∑ j ∈ range (k + 1), ω j) / √((k : ℝ) + 1) := by
  have hk : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  field_simp
  push_cast
  ring

/-- With `s = σ √(2 / n)`, `δ / s = √n δ / (√2 σ)`, Pocock's `Δ`. -/
theorem delta_eq {n σ : ℝ} (hn : 0 < n) (hσ : 0 < σ) (δ : ℝ) :
    δ / (σ * √(2 / n)) = √n * δ / (√2 * σ) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hn' : 0 < √n := Real.sqrt_pos.2 hn
  rw [Real.sqrt_div' _ hn.le]
  field_simp

end ExperimentLib.Pocock1977
