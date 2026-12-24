/-
Deng, Lu & Chen (arXiv:1602.05549v1): a two-observation example of Theorem 1 and of the
data-snooping failure of Section 5 ("bad practices").

Two coin flips `(a, b)`. Under `H₀` both are fair; under `H₁` each is heads with probability `3/4`,
independently. So `BF₁ = 3/2` after heads and `1/2` after tails, and `BF₂ ∈ {9/4, 3/4, 1/4}`.

* `stop`: stop after the first flip if it is heads, otherwise after the second (a hitting time,
  `BF₁ ≥ 3/2`). `stop_isStoppingTime`, and `witness_calib`: `P(BF_τ = 3/2 | H₁) = 3/4 =
  (3/2) P(BF_τ = 3/2 | H₀)`, as Theorem 1 says.
* `peek`: stop after the first flip if the *second* is tails. On two flips this is the paper's
  Example 3 rule, "collect all the data, then report the checkpoint `t ∈ {1, 2}` whose Bayes
  factor is largest" (`peek_argmax`; there are no ties). `peek_not_isStoppingTime`, and
  `peek_counterexample`: `P(BF_τ = 3/2 | H₁) = 3/16 ≠ 3/8 = (3/2) P(BF_τ = 3/2 | H₀)`. The
  calibration fails for a rule that looks ahead, as the paper warns.
* `reanalysis_counterexample` (Example 2): re-running the proper rule only on paths where the
  fixed-horizon test failed also breaks calibration, for every threshold `3/4 < K < 9/4` and
  whether the test rejects on `BF₂ ≥ K` or on `BF₂ > K`.
-/
module

public import ExperimentLib.Papers.DengLuChen.Optional
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib
namespace DengLuChen
namespace Coin

/-- Ω: two flips. -/
abbrev Ω2 := Bool × Bool

/-- What has been seen by time `t`: nothing, the first flip, or both. -/
def obs (t : ℕ) (ω : Ω2) : Option Bool × Option Bool :=
  if t = 0 then (none, none) else if t = 1 then (some ω.1, none) else (some ω.1, some ω.2)

/-- Law of one flip under `H₁`. -/
noncomputable def q (b : Bool) : ℝ := if b then 3 / 4 else 1 / 4

/-- `H₀`: two fair flips. -/
noncomputable def μ₀ (_ : Ω2) : ℝ := 1 / 4

/-- `H₁`: two independent `3/4`-coins. -/
noncomputable def μ₁ (ω : Ω2) : ℝ := q ω.1 * q ω.2

/-- A proper rule: stop after the first flip if it is heads. -/
def stop (ω : Ω2) : ℕ := if ω.1 then 1 else 2

/-- An improper rule: stop after the first flip if the second is tails. -/
def peek (ω : Ω2) : ℕ := if ω.2 then 2 else 1

lemma stop_isStoppingTime : IsPathStoppingTime obs stop := by
  unfold IsPathStoppingTime; decide

lemma peek_not_isStoppingTime : ¬ IsPathStoppingTime obs peek := by
  unfold IsPathStoppingTime; decide

lemma μ₀_nonneg : ∀ ω, 0 ≤ μ₀ ω := fun _ => by norm_num [μ₀]

lemma ac : ∀ ω, μ₀ ω = 0 → μ₁ ω = 0 := fun _ h => by norm_num [μ₀] at h

lemma bfStop_stop (ω : Ω2) :
    bfStop obs μ₀ μ₁ stop ω =
      if ω.1 then 3 / 2 else if ω.2 then 3 / 4 else 1 / 4 := by
  obtain ⟨a, b⟩ := ω
  simp only [bfStop, bf, cyl, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  cases a <;> cases b <;> norm_num [stop, obs, μ₀, μ₁, q]

lemma bfStop_peek (ω : Ω2) :
    bfStop obs μ₀ μ₁ peek ω =
      if ω.2 then (if ω.1 then 9 / 4 else 3 / 4) else (if ω.1 then 3 / 2 else 1 / 2) := by
  obtain ⟨a, b⟩ := ω
  simp only [bfStop, bf, cyl, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  cases a <;> cases b <;> norm_num [peek, obs, μ₀, μ₁, q]

lemma bf_one (ω : Ω2) : bf obs μ₀ μ₁ 1 ω = if ω.1 then 3 / 2 else 1 / 2 := by
  obtain ⟨a, b⟩ := ω
  simp only [bf, cyl, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  cases a <;> cases b <;> norm_num [obs, μ₀, μ₁, q]

lemma bf_two (ω : Ω2) :
    bf obs μ₀ μ₁ 2 ω =
      if ω.2 then (if ω.1 then 9 / 4 else 3 / 4) else (if ω.1 then 3 / 4 else 1 / 4) := by
  obtain ⟨a, b⟩ := ω
  simp only [bf, cyl, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  cases a <;> cases b <;> norm_num [obs, μ₀, μ₁, q]

/-- `stop` is continuous monitoring (Example 1) at any threshold `1/2 < K < 3/2`: it stops after
the first flip exactly when `BF₁ ≥ K`, equivalently when `BF₁ > K`. -/
lemma stop_eq_one_iff {K : ℝ} (hlo : 1 / 2 < K) (hhi : K < 3 / 2) (ω : Ω2) :
    (stop ω = 1 ↔ K ≤ bf obs μ₀ μ₁ 1 ω) ∧ (stop ω = 1 ↔ K < bf obs μ₀ μ₁ 1 ω) := by
  obtain ⟨a, b⟩ := ω
  rw [bf_one]
  cases a
  · norm_num [stop]
    constructor <;> linarith
  · simp [stop, hhi.le, hhi]

/-- `peek` is the paper's Example 3 rule on two flips: after seeing both flips, report the
checkpoint `t ∈ {1, 2}` with the largest Bayes factor. The maximizer is unique on every path. -/
lemma peek_argmax (ω : Ω2) :
    (peek ω = 1 ∨ peek ω = 2) ∧
    ∀ t, t = 1 ∨ t = 2 → t ≠ peek ω → bf obs μ₀ μ₁ t ω < bfStop obs μ₀ μ₁ peek ω := by
  obtain ⟨a, b⟩ := ω
  refine ⟨by cases b <;> simp [peek], ?_⟩
  rintro t (rfl | rfl) ht <;> rw [bfStop_peek] <;> cases a <;> cases b <;>
    first
    | exact absurd rfl ht
    | norm_num [bf_one, bf_two]

/-- **Theorem 1 on the example.** Under the proper rule, `P(BF_τ = 3/2 | H₁) = 3/4` and
`P(BF_τ = 3/2 | H₀) = 1/2`, so the ratio is `3/2`. -/
theorem witness_calib :
    IsPathStoppingTime obs stop ∧
    ∑ ω ∈ univ.filter (fun ω => bfStop obs μ₀ μ₁ stop ω = 3 / 2), μ₁ ω = 3 / 4 ∧
    ∑ ω ∈ univ.filter (fun ω => bfStop obs μ₀ μ₁ stop ω = 3 / 2), μ₀ ω = 1 / 2 := by
  refine ⟨stop_isStoppingTime, ?_, ?_⟩ <;>
  · simp only [bfStop_stop, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [μ₀, μ₁, q]

/-- **Example 3, choosing the best checkpoint after seeing all the data.** On two flips the rule
"report the `t ∈ {1, 2}` with the largest Bayes factor" is `peek` (stop after the first flip iff
the second is tails), with a unique maximizer on every path. It is not a stopping time, and
`P(BF_τ = 3/2 | H₁) = 3/16` but `(3/2) P(BF_τ = 3/2 | H₀) = 3/8`: the conclusion of Theorem 1
fails. -/
theorem peek_counterexample :
    (∀ ω, (peek ω = 1 ∨ peek ω = 2) ∧
      ∀ t, t = 1 ∨ t = 2 → t ≠ peek ω → bf obs μ₀ μ₁ t ω < bfStop obs μ₀ μ₁ peek ω) ∧
    ¬ IsPathStoppingTime obs peek ∧
    ∑ ω ∈ univ.filter (fun ω => bfStop obs μ₀ μ₁ peek ω = 3 / 2), μ₁ ω = 3 / 16 ∧
    (3 / 2 : ℝ) * ∑ ω ∈ univ.filter (fun ω => bfStop obs μ₀ μ₁ peek ω = 3 / 2), μ₀ ω = 3 / 8 := by
  refine ⟨peek_argmax, peek_not_isStoppingTime, ?_, ?_⟩
  · simp only [bfStop_peek, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [μ₀, μ₁, q]
  · simp only [bfStop_peek, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [μ₀, μ₁, q]

/-- **Example 2, re-analysis after a failed fixed-horizon test.** Take any threshold
`3/4 < K < 9/4` (`K = 2`, say), so that the fixed-horizon test at `N = 2` rejects on two heads
(`BF₂ = 9/4`) and on no other path, whether "reject" means `BF₂ ≥ K` or `BF₂ > K`. Keep only the
paths where it failed to reject (`BF₂ < K`, or `BF₂ ≤ K` under the strict convention), then apply
the proper rule `stop`. On that subset `P(BF_τ = 3/2, H₁) = 3/16` but
`(3/2) P(BF_τ = 3/2, H₀) = 3/8`: calibration is lost. For `3/4 < K < 3/2` (`K = 1`, say) `stop` is
continuous monitoring at the same threshold `K` (`stop_eq_one_iff`). The bounds on `K` are needed:
at `K = 9/4` with strict rejection no path is rejected, nothing is selected, and Theorem 1 applies
again. -/
theorem reanalysis_counterexample {K : ℝ} (hlo : 3 / 4 < K) (hhi : K < 9 / 4) :
    IsPathStoppingTime obs stop ∧
    (∑ ω ∈ univ.filter (fun ω => bf obs μ₀ μ₁ 2 ω < K ∧ bfStop obs μ₀ μ₁ stop ω = 3 / 2), μ₁ ω
        = 3 / 16 ∧
      (3 / 2 : ℝ) * ∑ ω ∈ univ.filter (fun ω => bf obs μ₀ μ₁ 2 ω < K ∧
        bfStop obs μ₀ μ₁ stop ω = 3 / 2), μ₀ ω = 3 / 8) ∧
    (∑ ω ∈ univ.filter (fun ω => bf obs μ₀ μ₁ 2 ω ≤ K ∧ bfStop obs μ₀ μ₁ stop ω = 3 / 2), μ₁ ω
        = 3 / 16 ∧
      (3 / 2 : ℝ) * ∑ ω ∈ univ.filter (fun ω => bf obs μ₀ μ₁ 2 ω ≤ K ∧
        bfStop obs μ₀ μ₁ stop ω = 3 / 2), μ₀ ω = 3 / 8) := by
  -- under either convention the selected paths with `BF_τ = 3/2` are exactly heads-then-tails
  have key_lt : ∀ ω : Ω2,
      (bf obs μ₀ μ₁ 2 ω < K ∧ bfStop obs μ₀ μ₁ stop ω = 3 / 2) ↔ ω = (true, false) := by
    rintro ⟨a, b⟩
    rw [bf_two, bfStop_stop]
    cases a <;> cases b <;> norm_num <;> linarith
  have key_le : ∀ ω : Ω2,
      (bf obs μ₀ μ₁ 2 ω ≤ K ∧ bfStop obs μ₀ μ₁ stop ω = 3 / 2) ↔ ω = (true, false) := by
    rintro ⟨a, b⟩
    rw [bf_two, bfStop_stop]
    cases a <;> cases b <;> norm_num <;> linarith
  refine ⟨stop_isStoppingTime, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [Finset.sum_filter, key_lt, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [μ₀, μ₁, q]
  · simp only [Finset.sum_filter, key_lt, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [μ₀, μ₁, q]
  · simp only [Finset.sum_filter, key_le, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [μ₀, μ₁, q]
  · simp only [Finset.sum_filter, key_le, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [μ₀, μ₁, q]

end Coin
end DengLuChen
end ExperimentLib
