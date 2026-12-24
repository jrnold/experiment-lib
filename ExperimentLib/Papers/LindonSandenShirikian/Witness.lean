/-
Counterexamples and non-vacuity witnesses for Lindon, Sanden & Shirikian (arXiv:2205.14762v2).

The model: every observation in both arms equals the same constant `c`, so the empirical
distribution functions equal the true one, `F_a = F_b = 1[c ≤ ·]`, at every sample size. The DKW
inequality and every time-uniform band hold with probability one, and the null `A =ᵈ B` is true.

* `ecdf`, `ecdf_unitValued`, `ecdf_const`: the empirical distribution function.
* `dkw_const`, `timeUniform_const`: the model satisfies eqs. (4) and (16), so the probability
  theorems are not vacuous.
* `normLowPrinted_never_covers` (**Corollary 3.3 as printed is false**): the printed interval
  `[max(|inf d^u|, |sup d^l|), u]` misses `‖F_b − F_a‖∞ = 0` with probability one, not at most
  `α`.
* `normLowPrinted_const_rejects` (**Table 1 and eq. (28) with the printed `l`**): the rule "reject
  `A =ᵈ B` when `l > 0`" rejects the true null at every `(n_a, n_b)` with probability one.
* `normLow_const_covers`, `const_not_rejected`: with the corrected `l` the same model is
  covered and never rejected.
-/
module

public import ExperimentLib.Papers.LindonSandenShirikian.Sequential
public import Mathlib.Data.Finset.Card

@[expose] public section

open MeasureTheory Set

namespace ExperimentLib
namespace LindonSandenShirikian

/-- The empirical distribution function of the first `n` observations `xs 0, …, xs (n−1)`:
`F_n(t) = n⁻¹ #{i < n : xs i ≤ t}`. -/
noncomputable def ecdf (xs : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (((Finset.range n).filter fun i => xs i ≤ t).card : ℝ) / n

lemma ecdf_unitValued (xs : ℕ → ℝ) (n : ℕ) : UnitValued (ecdf xs n) := by
  intro t
  unfold ecdf
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)⟩
  have := Finset.card_filter_le (Finset.range n) (fun i => xs i ≤ t)
  rw [Finset.card_range] at this
  exact_mod_cast this

/-- The distribution function of the point mass at `c`. -/
noncomputable def pointCDF (c t : ℝ) : ℝ := if c ≤ t then 1 else 0

lemma pointCDF_unitValued (c : ℝ) : UnitValued (pointCDF c) := by
  intro t
  unfold pointCDF
  split_ifs <;> norm_num

/-- With every observation equal to `c`, the empirical distribution function is `1[c ≤ ·]` once
`n ≥ 1`. -/
theorem ecdf_const (c : ℝ) {n : ℕ} (hn : 1 ≤ n) : ecdf (fun _ => c) n = pointCDF c := by
  funext t
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold ecdf pointCDF
  split_ifs with h
  · rw [Finset.filter_true_of_mem fun _ _ => h, Finset.card_range, div_self hn']
  · rw [Finset.filter_false_of_mem fun _ _ => h, Finset.card_empty, Nat.cast_zero, zero_div]

lemma within_const (c : ℝ) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    Within (ecdf (fun _ => c) n) (pointCDF c) ε := by
  intro t
  rw [ecdf_const c hn, sub_self, abs_zero]
  exact hε

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The constant model satisfies the DKW inequality (4): the band never fails. -/
theorem dkw_const (μ : Measure Ω) (c : ℝ) :
    DKW μ (fun n (_ : Ω) => ecdf (fun _ => c) n) (pointCDF c) := by
  intro n hn ε hε
  have : {ω : Ω | ¬ Within (ecdf (fun _ => c) n) (pointCDF c) ε} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
    exact within_const c hn hε.le
  rw [this, measure_empty]
  exact zero_le

/-- The constant model satisfies every time-uniform band (16) with a nonnegative radius. -/
theorem timeUniform_const (μ : Measure Ω) (c : ℝ) (eps : ℕ → ℝ → ℝ)
    (hrad : ∀ n α, 0 ≤ eps n α) (αmax : ℝ) :
    TimeUniform μ (fun n (_ : Ω) => ecdf (fun _ => c) n) (pointCDF c) eps αmax := by
  intro α _ _
  have : {ω : Ω | ∃ n, 1 ≤ n ∧ ¬ Within (ecdf (fun _ => c) n) (pointCDF c) (eps n α)} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_not]
    exact fun n hn => within_const c hn (hrad n α)
  rw [this, measure_empty]
  exact zero_le

/-- **Corollary 3.3 as printed is false.** In the constant model (where eq. (4) holds and
`‖F_b − F_a‖∞ = 0`), the printed interval `[max(|inf d^u|, |sup d^l|), u]` misses `0` for every
outcome: its failure probability is `1`, stated here as more than `α`. -/
theorem normLowPrinted_never_covers (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) {na nb : ℕ}
    (hna : 1 ≤ na) (hnb : 1 ≤ nb) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ENNReal.ofReal α < μ {_ω : Ω | ¬ (normLowPrinted (ecdf (fun _ => c) na)
        (ecdf (fun _ => c) nb) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) ≤
        supNorm (fun x => pointCDF c x - pointCDF c x) ∧
      supNorm (fun x => pointCDF c x - pointCDF c x) ≤
        normUp (ecdf (fun _ => c) na) (ecdf (fun _ => c) nb) (dkwEps na (α / 2))
          (dkwEps nb (α / 2)))} := by
  have hna' : (0 : ℝ) < na := by exact_mod_cast hna
  have hnb' : (0 : ℝ) < nb := by exact_mod_cast hnb
  have hεa := dkwEps_pos hna' (half_pos hα0) (by linarith)
  have hεb := dkwEps_pos hnb' (half_pos hα0) (by linarith)
  have huniv : {ω : Ω | ¬ (normLowPrinted (ecdf (fun _ => c) na)
        (ecdf (fun _ => c) nb) (dkwEps na (α / 2)) (dkwEps nb (α / 2)) ≤
        supNorm (fun x => pointCDF c x - pointCDF c x) ∧
      supNorm (fun x => pointCDF c x - pointCDF c x) ≤
        normUp (ecdf (fun _ => c) na) (ecdf (fun _ => c) nb) (dkwEps na (α / 2))
          (dkwEps nb (α / 2)))} = univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    rintro ⟨h, -⟩
    rw [ecdf_const c hna, ecdf_const c hnb] at h
    exact absurd h (not_le.2 (supNorm_lt_normLowPrinted (pointCDF_unitValued c) hεa hεb))
  rw [huniv, measure_univ, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hα1

/-- With the corrected `l`, the constant model's interval does cover `‖F_b − F_a‖∞ = 0`. -/
theorem normLow_const_covers (c : ℝ) {na nb : ℕ} (hna : 1 ≤ na) (hnb : 1 ≤ nb) {εa εb : ℝ}
    (hεa : 0 ≤ εa) (hεb : 0 ≤ εb) :
    normLow (ecdf (fun _ => c) na) (ecdf (fun _ => c) nb) εa εb ≤
        supNorm (fun x => pointCDF c x - pointCDF c x) ∧
      supNorm (fun x => pointCDF c x - pointCDF c x) ≤
        normUp (ecdf (fun _ => c) na) (ecdf (fun _ => c) nb) εa εb :=
  supNorm_mem (within_const c hna hεa) (within_const c hnb hεb) (pointCDF_unitValued c)
    (pointCDF_unitValued c)

/-- **Table 1 and eq. (28) with the printed `l`.** In the constant model the null `A =ᵈ B` is
true and every band holds, yet the rule "reject when `l > 0`", with the printed `l`, rejects at
every `(n_a, n_b)`: its error probability is `1`, stated here as more than `α`. Since
`‖F_b − F_a‖∞ = 0`, the intersection over time of the printed intervals (28) misses it. -/
theorem normLowPrinted_const_rejects (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ)
    (eps : ℕ → ℝ → ℝ) {α : ℝ} (hrad : ∀ n, 1 ≤ n → 0 < eps n (α / 2)) (hα1 : α < 1) :
    ENNReal.ofReal α < μ {_ω : Ω | ∀ na nb, 1 ≤ na → 1 ≤ nb →
      0 < normLowPrinted (ecdf (fun _ => c) na) (ecdf (fun _ => c) nb) (eps na (α / 2))
        (eps nb (α / 2))} := by
  have huniv : {ω : Ω | ∀ na nb, 1 ≤ na → 1 ≤ nb →
      0 < normLowPrinted (ecdf (fun _ => c) na) (ecdf (fun _ => c) nb) (eps na (α / 2))
        (eps nb (α / 2))} = univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    intro na nb hna hnb
    rw [ecdf_const c hna, ecdf_const c hnb]
    exact (normLowPrinted_pos_not_reject (pointCDF_unitValued c) (hrad na hna)
      (hrad nb hnb)).1
  rw [huniv, measure_univ, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hα1, one_pos⟩

/-- With the corrected `l` (equivalently, some `d^l > 0` or some `d^u < 0`), the constant model
is never rejected. -/
theorem const_not_rejected (c : ℝ) (eps : ℕ → ℝ → ℝ) (α : ℝ)
    (hrad : ∀ n, 0 ≤ eps n (α / 2)) {na nb : ℕ} (hna : 1 ≤ na) (hnb : 1 ≤ nb) :
    ¬ ∃ x, 0 < diffL (ecdf (fun _ => c) na) (ecdf (fun _ => c) nb) (eps na (α / 2))
        (eps nb (α / 2)) x ∨
      diffU (ecdf (fun _ => c) na) (ecdf (fun _ => c) nb) (eps na (α / 2)) (eps nb (α / 2)) x < 0 :=
  not_reject_two_of_null (within_const c hna (hrad na)) (within_const c hnb (hrad nb))
    (pointCDF_unitValued c) (pointCDF_unitValued c) (fun _ => rfl)

end LindonSandenShirikian
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonSandenShirikian

@[deprecated (since := "2026-12-13")] alias printed_cor33_never_covers
:= normLowPrinted_never_covers
@[deprecated (since := "2026-12-13")] alias cor33_const_covers := normLow_const_covers
@[deprecated (since := "2026-12-13")] alias printed_table1_rejects := normLowPrinted_const_rejects
@[deprecated (since := "2026-12-13")] alias table1_const_no_reject := const_not_rejected

end ExperimentLib.LindonSandenShirikian
