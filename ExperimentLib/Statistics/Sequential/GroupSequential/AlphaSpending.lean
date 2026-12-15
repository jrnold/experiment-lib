module

public import ExperimentLib.Statistics.Sequential.GroupSequential.Spending
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Lan–DeMets alpha-spending for the canonical statistics

The alpha-spending construction of `Spending.lean`, applied to the canonical group-sequential
statistics `Z_k = B(t_k) / √t_k` with cumulative targets `α(t_k)` for a spending function
`α(·)` [landemets1983].

## Main definitions

* `IsSpendingFunction f α`: `f` is nondecreasing on `[0, 1]`, `f 0 = 0`, `f 1 = α`.
* `ldBoundary f t`: the one-sided boundaries for `Z_k`; `ldBoundaryTwoSided f t` those for
  `|Z_k|`.
* `obfSpending z`: `t ↦ 2 - 2Φ(z / √t)`, the O'Brien–Fleming-type function;
  `pocockSpending α`: `t ↦ α log(1 + (e - 1)t)`; `linearSpending α`: `t ↦ α t`.

## Main results

* `measureReal_crossBy_ldBoundary`: at every look with `t_k ≤ 1`, the null probability of
  crossing by look `k` is exactly `α(t_k)`; `measureReal_crossBy_ldBoundary_of_eq_one` gives
  total size `α` at the look with `t_k = 1`.
* `ldBoundary_congr`: the boundaries at looks `0, …, k` depend only on `t₀, …, t_k`.
* `ldBoundary_unique`: they are the only boundaries with these crossing probabilities.
* `ldBoundary_zero`: the first boundary solves `Φ(c₀) = 1 - α(t₀)`.
* `measureReal_crossBy_ldBoundaryTwoSided`: the same exactness for two-sided boundaries.
* `isSpendingFunction_obfSpending`, `strictMonoOn_obfSpending`, `exists_obfSpending_one`,
  `isSpendingFunction_pocockSpending`, `isSpendingFunction_linearSpending`,
  `linearSpending_le_pocockSpending`.

## Implementation notes

The cumulative targets are `α(min t_k 1)`, so that they are defined and nondecreasing at every
look; the theorems are stated at looks with `t_k ≤ 1`, where this is `α(t_k)`.

## References

* [landemets1983]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace ExperimentLib.Statistics.Sequential.GroupSequential

/-- A spending function for level `α`: nondecreasing on `[0, 1]`, `0` at `0` and `α` at `1`. -/
structure IsSpendingFunction (f : ℝ → ℝ) (α : ℝ) : Prop where
  monotoneOn : MonotoneOn f (Icc 0 1)
  map_zero : f 0 = 0
  map_one : f 1 = α

/-- The cumulative targets `α(min t_k 1)`. -/
noncomputable def ldTargets (f : ℝ → ℝ) (t : ℕ → ℝ) (k : ℕ) : ℝ := f (min (t k) 1)

/-- The one-sided Lan–DeMets boundaries for the canonical statistics. -/
noncomputable def ldBoundary (f : ℝ → ℝ) (t : ℕ → ℝ) : ℕ → WithTop ℝ :=
  spendingBoundary stdNormalSeq (zStat t) (ldTargets f t)

section Targets

variable {f : ℝ → ℝ} {α : ℝ} {t : ℕ → ℝ}

theorem min_mem_Icc (ht : IsInfoTimes t) (k : ℕ) : min (t k) 1 ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (pos_of_isInfoTimes ht k).le zero_le_one, min_le_right _ _⟩

theorem monotone_ldTargets (hf : IsSpendingFunction f α) (ht : IsInfoTimes t) :
    Monotone (ldTargets f t) := fun i j hij =>
  hf.monotoneOn (min_mem_Icc ht i) (min_mem_Icc ht j)
    (min_le_min_right _ (ht.strictMono.monotone hij))

theorem ldTargets_nonneg (hf : IsSpendingFunction f α) (ht : IsInfoTimes t) (k : ℕ) :
    0 ≤ ldTargets f t k := by
  have := hf.monotoneOn ⟨le_rfl, zero_le_one⟩ (min_mem_Icc ht k) (min_mem_Icc ht k).1
  rwa [hf.map_zero] at this

theorem ldTargets_le (hf : IsSpendingFunction f α) (ht : IsInfoTimes t) (k : ℕ) :
    ldTargets f t k ≤ α := by
  have := hf.monotoneOn (min_mem_Icc ht k) ⟨zero_le_one, le_rfl⟩ (min_mem_Icc ht k).2
  rwa [hf.map_one] at this

end Targets

section Canonical

variable {f : ℝ → ℝ} {α : ℝ} {t : ℕ → ℝ}

/-- **Exact spending (Lan–DeMets).** For a spending function with `α < 1` and any information
times, the null probability that `Z_j` crosses `c_j` at some look `j ≤ k` is `α(t_k)` whenever
`t_k ≤ 1`. -/
theorem measureReal_crossBy_ldBoundary (hf : IsSpendingFunction f α) (hα : α < 1)
    (ht : IsInfoTimes t) {k : ℕ} (htk : t k ≤ 1) :
    stdNormalSeq.real {ω | CrossesBy (zStat t) (ldBoundary f t) k ω} = f (t k) := by
  rw [ldBoundary, measureReal_crossBy_spendingBoundary (measurable_zStat t)
    (stdNormalSeq_zStat_eq ht) (monotone_ldTargets hf ht) (ldTargets_nonneg hf ht 0)
    (fun k => (ldTargets_le hf ht k).trans_lt hα), ldTargets, min_eq_left htk]

/-- At the final look, `t_k = 1`, the test has size exactly `α`. -/
theorem measureReal_crossBy_ldBoundary_of_eq_one (hf : IsSpendingFunction f α) (hα : α < 1)
    (ht : IsInfoTimes t) {k : ℕ} (htk : t k = 1) :
    stdNormalSeq.real {ω | CrossesBy (zStat t) (ldBoundary f t) k ω} = α := by
  rw [measureReal_crossBy_ldBoundary hf hα ht htk.le, htk, hf.map_one]

/-- **The boundaries depend only on the times seen so far.** If two sequences of information
times agree at looks `0, …, k`, their Lan–DeMets boundaries agree at looks `0, …, k`, whatever
the later times and the number of looks. -/
theorem ldBoundary_congr {t t' : ℕ → ℝ} {k : ℕ} (h : ∀ j ≤ k, t j = t' j) :
    ∀ j ≤ k, ldBoundary f t j = ldBoundary f t' j :=
  spendingBoundary_congr stdNormalSeq (fun j hj => zStat_congr fun i hi => h i (hi.trans hj))
    (fun j hj => by simp only [ldTargets, h j hj])

theorem exists_coe_lt (c : WithTop ℝ) : ∃ r : ℝ, (r : WithTop ℝ) < c := by
  induction c using WithTop.recTopCoe with
  | top => exact ⟨0, WithTop.coe_lt_top 0⟩
  | coe a => exact ⟨a - 1, WithTop.coe_lt_coe.2 (by linarith)⟩

/-- Full support on survival events: under the canonical law, every interval of values of
`Z_k` has positive probability on the event of not having crossed earlier boundaries. -/
theorem stdNormalSeq_survives_pos (ht : IsInfoTimes t) (c : ℕ → WithTop ℝ) (k : ℕ)
    {x x' : ℝ} (hxx : x < x') :
    0 < stdNormalSeq {ω | Survives (zStat t) c k ω ∧ x < zStat t k ω ∧ zStat t k ω < x'} := by
  set U : Set (Fin (k + 1) → ℝ) := {z | (∀ j : Fin (k + 1), (j : ℕ) < k →
    (z j : WithTop ℝ) < c j) ∧ x < z (Fin.last k) ∧ z (Fin.last k) < x'}
  have hset : {ω | Survives (zStat t) c k ω ∧ x < zStat t k ω ∧ zStat t k ω < x'} =
      {ω | (fun j : Fin (k + 1) => zStat t j ω) ∈ U} := by
    ext ω
    simp only [Survives, U, mem_ofPred_eq, Fin.val_last]
    refine and_congr ⟨fun h j hj => h j hj, fun h j hj => h ⟨j, by omega⟩ hj⟩ Iff.rfl
  have hU : IsOpen U := by
    have h1 : IsOpen {z : Fin (k + 1) → ℝ | ∀ j : Fin (k + 1), (j : ℕ) < k →
        (z j : WithTop ℝ) < c j} := by
      have : {z : Fin (k + 1) → ℝ | ∀ j : Fin (k + 1), (j : ℕ) < k →
          (z j : WithTop ℝ) < c j} = ⋂ j : Fin (k + 1), {z | (j : ℕ) < k →
          (z j : WithTop ℝ) < c j} := by ext z; simp
      rw [this]
      refine isOpen_iInter_of_finite fun j => ?_
      by_cases hj : (j : ℕ) < k
      · simpa [hj] using (isOpen_coe_lt (c j)).preimage
          (continuous_apply j : Continuous fun z : Fin (k + 1) → ℝ => z j)
      · simp [hj]
    exact h1.inter ((isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_lt (continuous_apply _) continuous_const))
  obtain ⟨ω, hω⟩ := exists_zStat_eq ht fun j =>
    if j < k then (exists_coe_lt (c j)).choose else (x + x') / 2
  rw [hset]
  refine stdNormalSeq_pos_of_isOpen hU ⟨ω, ?_⟩
  simp only [U, mem_ofPred_eq, hω, Fin.val_last, lt_irrefl, ite_false]
  refine ⟨fun j hj => ?_, by linarith, by linarith⟩
  simp only [hj, ite_true]
  exact (exists_coe_lt (c j)).choose_spec

/-- **Uniqueness (Lan–DeMets).** Any one-sided boundaries whose per-look first-crossing
probabilities are `α(t_k) - α(t_{k-1})` at looks `0, …, n` equal `ldBoundary f t` there. -/
theorem ldBoundary_unique (hf : IsSpendingFunction f α) (hα : α < 1) (ht : IsInfoTimes t)
    {c : ℕ → WithTop ℝ} {n : ℕ}
    (hc : ∀ k ≤ n, stdNormalSeq.real {ω | Survives (zStat t) c k ω ∧
      c k ≤ (zStat t k ω : WithTop ℝ)} = spendInc (ldTargets f t) k) :
    ∀ k ≤ n, c k = ldBoundary f t k :=
  spendingBoundary_unique (measurable_zStat t) (stdNormalSeq_zStat_eq ht)
    (monotone_ldTargets hf ht) (ldTargets_nonneg hf ht 0)
    (fun k => (ldTargets_le hf ht k).trans_lt hα)
    (fun c k _ _ hxx => stdNormalSeq_survives_pos ht c k hxx) hc

/-- **The boundaries are real numbers when there is error to spend.** If
`α(t_k) > α(t_{k-1})` (with `t_k ≤ 1`), the boundary at look `k` is not `⊤`. -/
theorem ldBoundary_ne_top (hf : IsSpendingFunction f α) (hα : α < 1) (ht : IsInfoTimes t)
    {k : ℕ} (hk : 0 < spendInc (ldTargets f t) k) : ldBoundary f t k ≠ ⊤ := by
  intro htop
  have h := measureReal_firstCross_spendingBoundary (P := stdNormalSeq) (measurable_zStat t)
    (stdNormalSeq_zStat_eq ht) (monotone_ldTargets hf ht) (ldTargets_nonneg hf ht 0)
    (fun k => (ldTargets_le hf ht k).trans_lt hα) k
  have hempty : {ω | Survives (zStat t) (spendingBoundary stdNormalSeq (zStat t)
      (ldTargets f t)) k ω ∧ spendingBoundary stdNormalSeq (zStat t) (ldTargets f t) k ≤
      (zStat t k ω : WithTop ℝ)} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ hle
    rw [show spendingBoundary stdNormalSeq (zStat t) (ldTargets f t) k = ⊤ from htop] at hle
    exact absurd hle (not_le.2 (WithTop.coe_lt_top _))
  rw [hempty, measureReal_empty] at h
  linarith

/-- **The first boundary.** If `0 < α(t₀)` and `t₀ ≤ 1`, the first boundary is the real number
`c₀` with `Φ(c₀) = 1 - α(t₀)`. -/
theorem ldBoundary_zero (hf : IsSpendingFunction f α) (hα : α < 1) (ht : IsInfoTimes t)
    (ht0 : t 0 ≤ 1) (hpos : 0 < f (t 0)) :
    ∃ x : ℝ, ldBoundary f t 0 = x ∧ cdf (gaussianReal 0 1) x = 1 - f (t 0) := by
  have h := measureReal_crossBy_ldBoundary hf hα ht ht0
  have hset : {ω | CrossesBy (zStat t) (ldBoundary f t) 0 ω} =
      {ω | ldBoundary f t 0 ≤ (zStat t 0 ω : WithTop ℝ)} := by
    ext ω; simp [CrossesBy]
  rw [hset] at h
  induction hc : ldBoundary f t 0 using WithTop.recTopCoe with
  | top =>
    rw [hc] at h
    have : {ω | (⊤ : WithTop ℝ) ≤ (zStat t 0 ω : WithTop ℝ)} = ∅ := by ext ω; simp
    rw [this, measureReal_empty] at h
    linarith
  | coe x =>
    refine ⟨x, rfl, ?_⟩
    rw [hc] at h
    simp only [WithTop.coe_le_coe] at h
    have hu := upperTail_eq_one_sub_cdf (measurable_zStat t 0) (stdNormalSeq_zStat_eq ht 0) x
    rw [upperTail, h, map_zStat ht 0] at hu
    linarith

/-- The two-sided Lan–DeMets boundaries: spending applied to `|Z_k|`. -/
noncomputable def ldBoundaryTwoSided (f : ℝ → ℝ) (t : ℕ → ℝ) : ℕ → WithTop ℝ :=
  spendingBoundary stdNormalSeq (fun k ω => |zStat t k ω|) (ldTargets f t)

/-- **Exact two-sided spending.** Spending `α(·)` on `|Z_k|` gives two-sided crossing
probability exactly `α(t_k)` by look `k`. -/
theorem measureReal_crossBy_ldBoundaryTwoSided (hf : IsSpendingFunction f α) (hα : α < 1)
    (ht : IsInfoTimes t) {k : ℕ} (htk : t k ≤ 1) :
    stdNormalSeq.real {ω | CrossesBy (fun k ω => |zStat t k ω|) (ldBoundaryTwoSided f t) k ω} =
      f (t k) := by
  have hatom : ∀ k c, stdNormalSeq {ω | |zStat t k ω| = c} = 0 := fun k c =>
    measure_mono_null (t := {ω | zStat t k ω = c} ∪ {ω | zStat t k ω = -c})
      (fun ω hω => by
        rcases abs_eq ((abs_nonneg _).trans_eq hω) |>.1 hω with h | h
        · exact Or.inl h
        · exact Or.inr h)
      (measure_union_null (stdNormalSeq_zStat_eq ht k c) (stdNormalSeq_zStat_eq ht k (-c)))
  rw [ldBoundaryTwoSided, measureReal_crossBy_spendingBoundary
    (fun k => (continuous_zStat t k).abs.measurable) hatom (monotone_ldTargets hf ht)
    (ldTargets_nonneg hf ht 0) (fun k => (ldTargets_le hf ht k).trans_lt hα), ldTargets,
    min_eq_left htk]

end Canonical

/-! ### The spending functions of Lan and DeMets -/

/-- The O'Brien–Fleming-type spending function `t ↦ 2 - 2Φ(z / √t)` (and `0` at `t ≤ 0`), with
`z = z_{α/2}`: the probability that Brownian motion crosses the flat boundary `z` by time `t`. -/
noncomputable def obfSpending (z : ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 2 - 2 * cdf (gaussianReal 0 1) (z / √t)

theorem obfSpending_of_pos {z t : ℝ} (ht : 0 < t) :
    obfSpending z t = 2 - 2 * cdf (gaussianReal 0 1) (z / √t) := ite_eq_right (not_le.2 ht)

theorem obfSpending_nonneg (z t : ℝ) : 0 ≤ obfSpending z t := by
  unfold obfSpending
  split_ifs
  · exact le_rfl
  · linarith [cdf_le_one (gaussianReal 0 1) (z / √t)]

/-- `obfSpending z` is a spending function for level `2 - 2Φ(z)` when `z ≥ 0`. -/
theorem isSpendingFunction_obfSpending {z : ℝ} (hz : 0 ≤ z) :
    IsSpendingFunction (obfSpending z) (2 - 2 * cdf (gaussianReal 0 1) z) where
  monotoneOn := by
    intro s hs u hu hsu
    rcases (hs.1).eq_or_lt with rfl | hs0
    · rw [obfSpending, ite_eq_left le_rfl]
      exact obfSpending_nonneg z u
    · have hu0 : 0 < u := hs0.trans_le hsu
      rw [obfSpending_of_pos hs0, obfSpending_of_pos hu0]
      have : z / √u ≤ z / √s :=
        div_le_div_of_nonneg_left hz (Real.sqrt_pos.2 hs0) (Real.sqrt_le_sqrt hsu)
      linarith [(cdf (gaussianReal 0 1)).mono this]
  map_zero := ite_eq_left le_rfl
  map_one := by rw [obfSpending_of_pos one_pos, Real.sqrt_one, div_one]

/-- For `z > 0`, `obfSpending z` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_obfSpending {z : ℝ} (hz : 0 < z) : StrictMonoOn (obfSpending z) (Icc 0 1) := by
  have hΦ := TauCeti.Probability.strictMono_cdf_gaussianReal 0 (v := 1) one_ne_zero
  intro s hs u hu hsu
  have hu0 : 0 < u := hs.1.trans_lt hsu
  rw [obfSpending_of_pos hu0]
  rcases (hs.1).eq_or_lt with rfl | hs0
  · rw [obfSpending, ite_eq_left le_rfl]
    have : cdf (gaussianReal 0 1) (z / √u) < 1 :=
      (hΦ (lt_add_one (z / √u))).trans_le (cdf_le_one _ _)
    linarith
  · rw [obfSpending_of_pos hs0]
    have : z / √u < z / √s :=
      div_lt_div_of_pos_left hz (Real.sqrt_pos.2 hs0) (Real.sqrt_lt_sqrt hs0.le hsu)
    linarith [hΦ this]

/-- For every `α ∈ (0, 1)` there is `z = z_{α/2} > 0` with `2 - 2Φ(z) = α`, so `obfSpending z`
is a spending function for level `α`. -/
theorem exists_obfSpending_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ z, 0 < z ∧ 2 - 2 * cdf (gaussianReal 0 1) z = α := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcont : Continuous (cdf (gaussianReal 0 1)) := Measure.continuous_cdf_of_noAtoms _
  have hy : 1 - α / 2 < 1 := by linarith
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually
    (lt_mem_nhds hy)).exists_forall_of_atTop
  set b' := max 0 b
  have h0 : cdf (gaussianReal 0 1) 0 ≤ 1 - α / 2 := by
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; linarith
  obtain ⟨z, hz, hzv⟩ := intermediate_value_Icc (le_max_left 0 b) hcont.continuousOn
    ⟨h0, (hb b' (le_max_right _ _)).le⟩
  refine ⟨z, ?_, by rw [hzv]; ring⟩
  rcases hz.1.eq_or_lt with h | h
  · rw [← h, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hzv
    linarith
  · exact h

/-- The Pocock-type spending function `t ↦ α log(1 + (e - 1)t)`. -/
noncomputable def pocockSpending (α : ℝ) (t : ℝ) : ℝ := α * Real.log (1 + (Real.exp 1 - 1) * t)

theorem one_add_exp_sub_mul_pos {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + (Real.exp 1 - 1) * t := by
  have : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
  positivity

theorem isSpendingFunction_pocockSpending {α : ℝ} (hα : 0 ≤ α) :
    IsSpendingFunction (pocockSpending α) α where
  monotoneOn := by
    intro s hs u _ hsu
    have he : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (one_add_exp_sub_mul_pos hs.1)
      (by nlinarith)) hα
  map_zero := by simp [pocockSpending]
  map_one := by simp [pocockSpending]

/-- The linear spending function `t ↦ α t`. -/
def linearSpending (α : ℝ) (t : ℝ) : ℝ := α * t

theorem isSpendingFunction_linearSpending {α : ℝ} (hα : 0 ≤ α) :
    IsSpendingFunction (linearSpending α) α where
  monotoneOn := fun _ _ _ _ hsu => mul_le_mul_of_nonneg_left hsu hα
  map_zero := by simp [linearSpending]
  map_one := by simp [linearSpending]

/-- The Pocock-type function spends at least as fast as the linear one: `α t ≤ α log(1 + (e-1)t)`
on `[0, 1]` (concavity of `log`, through convexity of `exp`). -/
theorem linearSpending_le_pocockSpending {α t : ℝ} (hα : 0 ≤ α) (ht : t ∈ Icc (0 : ℝ) 1) :
    linearSpending α t ≤ pocockSpending α t := by
  refine mul_le_mul_of_nonneg_left ?_ hα
  have hconv := convexOn_exp.2 (mem_univ 0) (mem_univ 1) (sub_nonneg.2 ht.2) ht.1
    (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  calc t = Real.log (Real.exp t) := (Real.log_exp t).symm
    _ ≤ Real.log (1 + (Real.exp 1 - 1) * t) :=
        Real.log_le_log (Real.exp_pos t) (by linarith)

end ExperimentLib.Statistics.Sequential.GroupSequential
