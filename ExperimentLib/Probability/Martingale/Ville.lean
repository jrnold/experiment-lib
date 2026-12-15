module

public import PaperLib.Statistics.Sequential.Ville

/-!
# Ville's inequality

Ville's maximal inequality for nonnegative supermartingales [ville1939], in the forms the
sequential-testing papers use.

## Main definitions

* `runMax f n ω = max_{k ≤ n} f k ω`, the running maximum, with `le_runMax_iff`, `runMax_mono`
  and `measurable_runMax`.

## Main results

* `ville_finite`: `ε · μ{ε ≤ max_{k ≤ n} f k} ≤ E[f 0]`.
* `ville`: `ε · μ{∃ n, ε ≤ f n} ≤ E[f 0]`.
* `ville_prob`: if `E[f 0] ≤ 1` and `c > 0`, `μ{∃ n, c ≤ f n} ≤ 1/c` (the test form, `c = 1/α`).
* `ville_real`: `μ.real{∃ n, c ≤ f n} ≤ E[f 0]/c`.

## Implementation notes

All are derived from PaperLib's `MeasureTheory.Supermartingale.mul_measure_exists_ge_le`
(`PaperLib/Statistics/Sequential/Ville.lean`). The statements here take pointwise
nonnegativity `0 ≤ f` and a finite measure; PaperLib needs only a.e. nonnegativity and a
σ-finite filtration. Collected from `Papers/JohariKoomenPekelisWalsh/Ville.lean`, whose
statements `LindonMalek`, `LindonHamTingley` and `HamBojinovLindon` reused.

## References

* [ville1939]
-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace Probability
namespace Martingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  {f : ℕ → Ω → ℝ}

/-! ### The running maximum -/

/-- The running maximum `max_{k ≤ n} f k ω`. -/
noncomputable def runMax (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (range (n + 1)).sup' nonempty_range_add_one fun k => f k ω

lemma le_runMax (f : ℕ → Ω → ℝ) {k n : ℕ} (hk : k ≤ n) (ω : Ω) : f k ω ≤ runMax f n ω :=
  le_sup' (fun k => f k ω) (mem_range.2 (Nat.lt_succ_of_le hk))

lemma le_runMax_iff (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (c : ℝ) :
    c ≤ runMax f n ω ↔ ∃ k ≤ n, c ≤ f k ω := by
  simp only [runMax, le_sup'_iff, mem_range, Nat.lt_succ_iff]

lemma runMax_mono (f : ℕ → Ω → ℝ) (ω : Ω) : Monotone fun n => runMax f n ω := by
  intro n m hnm
  rcases (le_runMax_iff f n ω (runMax f n ω)).1 le_rfl with ⟨k, hk, hfk⟩
  exact hfk.trans (le_runMax f (hk.trans hnm) ω)

lemma measurable_runMax {Ω' : Type*} [MeasurableSpace Ω'] {f : ℕ → Ω' → ℝ} (n : ℕ)
    (hf : ∀ k ≤ n, Measurable (f k)) : Measurable (runMax f n) :=
  Finset.measurable_range_sup'' hf

/-! ### Ville's inequality -/

/-- **Ville's inequality.** For a nonnegative supermartingale `f` and `ε ≥ 0`,
`ε · μ{∃ n, ε ≤ f n} ≤ E[f 0]`. -/
theorem ville [IsFiniteMeasure μ] (hsup : Supermartingale f 𝒢 μ) (hnn : 0 ≤ f) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | ∃ n, (ε : ℝ) ≤ f n ω} ≤ ENNReal.ofReal (μ[f 0]) :=
  hsup.mul_measure_exists_ge_le (fun n => Eventually.of_forall (hnn n)) ε

/-- **Ville's inequality, finite horizon.** For a nonnegative supermartingale `f` and `ε ≥ 0`,
`ε · μ{ε ≤ max_{k ≤ n} f k} ≤ E[f 0]`. -/
theorem ville_finite [IsFiniteMeasure μ] (hsup : Supermartingale f 𝒢 μ) (hnn : 0 ≤ f)
    (ε : ℝ≥0) (n : ℕ) :
    (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ runMax f n ω} ≤ ENNReal.ofReal (μ[f 0]) := by
  have hset : {ω | (ε : ℝ) ≤ runMax f n ω} = {ω | ∃ k ≤ n, (ε : ℝ) ≤ f k ω} := by
    ext ω; exact le_runMax_iff f n ω _
  rw [hset]
  exact hsup.mul_measure_exists_le_ge_le (fun n => Eventually.of_forall (hnn n)) n ε

/-- **Ville's inequality, test form.** For a probability measure, a nonnegative supermartingale
with `E[f 0] ≤ 1` and a threshold `c > 0`, `μ{∃ n, c ≤ f n} ≤ 1/c`. With `c = 1/α` this is the
type I error bound of a test that rejects the first time `f` reaches `1/α`. -/
theorem ville_prob [IsFiniteMeasure μ] (hsup : Supermartingale f 𝒢 μ) (hnn : 0 ≤ f)
    (h0 : μ[f 0] ≤ 1) {c : ℝ} (hc : 0 < c) :
    μ {ω | ∃ n, c ≤ f n ω} ≤ ENNReal.ofReal (1 / c) := by
  have hv : ENNReal.ofReal c * μ {ω | ∃ n, c ≤ f n ω} ≤ 1 := by
    have := ville hsup hnn ⟨c, hc.le⟩
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hc.le]
    exact this.trans (by simpa using ENNReal.ofReal_le_ofReal h0)
  have hcpos : ENNReal.ofReal c ≠ 0 := by simpa using hc
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_one,
    ENNReal.le_div_iff_mul_le (Or.inl hcpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hv

/-- **Ville's inequality, real form.** `μ.real{∃ n, c ≤ f n} ≤ E[f 0]/c` for `c > 0`. -/
theorem ville_real [IsFiniteMeasure μ] (hsup : Supermartingale f 𝒢 μ) (hnn : 0 ≤ f)
    {c : ℝ} (hc : 0 < c) :
    μ.real {ω | ∃ n, c ≤ f n ω} ≤ μ[f 0] / c :=
  hsup.measureReal_exists_ge_le_div (fun n => Eventually.of_forall (hnn n)) hc

end Martingale
end Probability
end ExperimentLib


/-! ### Deprecated names from the former `Foundations/` folder -/

namespace ExperimentLib.Foundations.Sequential

@[deprecated (since := "2026-12-13")]
alias runMax := ExperimentLib.Probability.Martingale.runMax
@[deprecated (since := "2026-12-13")]
alias le_runMax := ExperimentLib.Probability.Martingale.le_runMax
@[deprecated (since := "2026-12-13")]
alias le_runMax_iff := ExperimentLib.Probability.Martingale.le_runMax_iff
@[deprecated (since := "2026-12-13")]
alias runMax_mono := ExperimentLib.Probability.Martingale.runMax_mono
@[deprecated (since := "2026-12-13")]
alias measurable_runMax := ExperimentLib.Probability.Martingale.measurable_runMax
@[deprecated (since := "2026-12-13")]
alias ville := ExperimentLib.Probability.Martingale.ville
@[deprecated (since := "2026-12-13")]
alias ville_finite := ExperimentLib.Probability.Martingale.ville_finite
@[deprecated (since := "2026-12-13")]
alias ville_prob := ExperimentLib.Probability.Martingale.ville_prob
@[deprecated (since := "2026-12-13")]
alias ville_real := ExperimentLib.Probability.Martingale.ville_real

end ExperimentLib.Foundations.Sequential
