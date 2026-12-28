/-
Theorem 5 of Johari, Pekelis & Walsh (arXiv:1512.04922v3): Benjamini–Hochberg under
independence (BH-I, thresholds `αk/m`) applied to always valid p-values at a stopping time.

BH-I does not commute with always validity (Example 1), but it controls the FDR at stopping
times that satisfy the paper's condition (14). The proof needs no independence once the
condition is granted, so the condition is a hypothesis here.

* `stepUpR_eq_iff`: `R = r` iff `r ≤ #{q ≤ c r}` and `#{q ≤ c k} < k` for `r < k ≤ m`.
* `stepUpR_update_zero_iff` (leave one out): if `q i ≤ c r`, then `R = r` iff the count is `r`
  after setting `q i` to `0`. `stepUpRej_update_zero`, `stepUpRej_update_one`: a rejected
  hypothesis can be moved to `0`, a non-rejected one to `1`, without changing the rejection set.
  So for each `i` the rejection set takes one of two values as `q i` varies. This gives the
  bound the proofs of Theorems 4 and 6 need, in place of their false step "the maximum is
  attained at `ρ = 0` or `ρ = 1`".
* `hitCountZero c p T i r = {T < ∞, R(p_T with p^i_T := 0) = r}`: the modified procedure on the
  other hypotheses rejects `r − 1` of them at `T`. For p-values nonincreasing in `n` this is the
  paper's `(T_{r−1})_0^{−i} ≤ T < (T_{r−1}^+)_0^{−i}` (`looWindow_eq_hitCountZero`).
* `bhi_fdr_sequential` (**Theorem 5**, with the events read at `T`): if
  `∑_r P(hitCountZero i r | T < ∞, p^i_T ≤ αr/m) ≤ 1` for the true nulls outside `I`, then
  `FDR ≤ α(m₀ − |I|)/m + α|I| H_m/m`;
  `bhi_fdr_sequential'` is the printed form `α(m₀/m + |I| ∑_{k=2}^m k⁻¹/m)`.
* `bhi_fdr_of_cond`: with `I = ∅`, `FDR ≤ α`.
* `bhi_fdr_fixed_count`: the condition holds at any stopping time at which the number of
  rejections is a constant `x` (the first time `x` hypotheses are rejected), so BH-I controls
  the FDR there.
* `printed_example_ne_fdr` (**Example 1**): the printed FDR `α + (α/16)(2 − 9α + 45α²)` exceeds
  `1` at `α = 9/10`, so it is not the FDR of any procedure there. `lt_example_fdr_iff` is
  arithmetic about `9α/8 − 3α²/16`, the value found by enumeration in the Python mirror.
-/
module

public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.BHG
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential

variable {m : ℕ}

/-! ### The step-up count -/

lemma stepUpR_le (c : ℕ → ℝ) (q : Fin m → ℝ) : stepUpR c q ≤ m := by
  have := max'_mem ((range (m + 1)).filter fun k => k ≤ cnt q (c k)) ⟨0, by simp⟩
  exact Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 this).1)

/-- The step-up count is `r` iff `r` passes and no larger `k ≤ m` does. -/
lemma stepUpR_eq_iff (c : ℕ → ℝ) (q : Fin m → ℝ) (r : ℕ) :
    stepUpR c q = r ↔ r ≤ m ∧ r ≤ cnt q (c r) ∧ ∀ k, r < k → k ≤ m → cnt q (c k) < k := by
  constructor
  · rintro rfl
    refine ⟨stepUpR_le c q, stepUpR_spec c q, fun k hk hkm => ?_⟩
    by_contra hcon
    exact absurd (le_stepUpR c q hkm (not_lt.1 hcon)) (not_le.2 hk)
  · rintro ⟨hrm, hr, hgt⟩
    refine le_antisymm ?_ (le_stepUpR c q hrm hr)
    by_contra hcon
    have := hgt _ (not_le.1 hcon) (stepUpR_le c q)
    exact absurd (stepUpR_spec c q) (not_le.2 this)

lemma cnt_update_zero {q : Fin m → ℝ} {i : Fin m} {t : ℝ} (hqi : q i ≤ t) (ht : 0 ≤ t) :
    cnt (Function.update q i 0) t = cnt q t := by
  unfold cnt
  congr 1
  refine filter_congr fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    simp [hqi, ht]
  · simp [Function.update_of_ne hj]

lemma cnt_update_one {q : Fin m → ℝ} {i : Fin m} {t : ℝ} (hqi : t < q i) (ht : t < 1) :
    cnt (Function.update q i 1) t = cnt q t := by
  unfold cnt
  congr 1
  refine filter_congr fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    simp [not_le.2 hqi, not_le.2 ht]
  · simp [Function.update_of_ne hj]

lemma cnt_update_one_le {q : Fin m → ℝ} {i : Fin m} (hq1 : q i ≤ 1) (t : ℝ) :
    cnt (Function.update q i 1) t ≤ cnt q t := by
  unfold cnt
  refine card_le_card fun j hj => ?_
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self] at hj
    exact hq1.trans hj
  · rwa [Function.update_of_ne hji] at hj

/-- **Leave one out.** If `q i ≤ c r`, the step-up count is `r` iff it is `r` after setting
`q i` to `0`. -/
lemma stepUpR_update_zero_iff {c : ℕ → ℝ} (hc : Monotone c) (hc0 : ∀ k, 0 ≤ c k)
    (q : Fin m → ℝ) (i : Fin m) {r : ℕ} (hqi : q i ≤ c r) :
    stepUpR c (Function.update q i 0) = r ↔ stepUpR c q = r := by
  have hcnt : ∀ k, r ≤ k → cnt (Function.update q i 0) (c k) = cnt q (c k) := fun k hk =>
    cnt_update_zero (hqi.trans (hc hk)) (hc0 k)
  rw [stepUpR_eq_iff, stepUpR_eq_iff, hcnt r le_rfl]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun k hk hkm => by rw [← hcnt k hk.le]; exact h3 k hk hkm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun k hk hkm => by rw [hcnt k hk.le]; exact h3 k hk hkm⟩

/-- **Leave one out, rejected case.** If `i` is rejected, setting `q i` to `0` changes neither
the count nor the rejection set. -/
lemma stepUpRej_update_zero {c : ℕ → ℝ} (hc : Monotone c) (hc0 : ∀ k, 0 ≤ c k)
    (q : Fin m → ℝ) {i : Fin m} (hi : i ∈ stepUpRej c q) :
    stepUpR c (Function.update q i 0) = stepUpR c q ∧
      stepUpRej c (Function.update q i 0) = stepUpRej c q := by
  have hqi : q i ≤ c (stepUpR c q) := (mem_filter.1 hi).2
  have hR : stepUpR c (Function.update q i 0) = stepUpR c q :=
    (stepUpR_update_zero_iff hc hc0 q i hqi).2 rfl
  refine ⟨hR, ?_⟩
  unfold stepUpRej
  rw [hR]
  refine filter_congr fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    simp [hqi, hc0]
  · simp [Function.update_of_ne hj]

/-- **Leave one out, non-rejected case.** If `i` is not rejected and `q i ≤ 1`, setting `q i` to
`1` changes neither the count nor the rejection set. -/
lemma stepUpRej_update_one {c : ℕ → ℝ} (q : Fin m → ℝ) {i : Fin m} (hq1 : q i ≤ 1)
    (hi : i ∉ stepUpRej c q) :
    stepUpR c (Function.update q i 1) = stepUpR c q ∧
      stepUpRej c (Function.update q i 1) = stepUpRej c q := by
  have hqi : c (stepUpR c q) < q i := by
    by_contra hcon
    exact hi (mem_filter.2 ⟨mem_univ _, not_lt.1 hcon⟩)
  have hlt1 : c (stepUpR c q) < 1 := lt_of_lt_of_le hqi hq1
  obtain ⟨h1, h2, h3⟩ := (stepUpR_eq_iff c q (stepUpR c q)).1 rfl
  have hR : stepUpR c (Function.update q i 1) = stepUpR c q := by
    rw [stepUpR_eq_iff]
    refine ⟨h1, ?_, fun k hk hkm => lt_of_le_of_lt (cnt_update_one_le hq1 _) (h3 k hk hkm)⟩
    rw [cnt_update_one hqi hlt1]
    exact h2
  refine ⟨hR, ?_⟩
  unfold stepUpRej
  rw [hR]
  refine filter_congr fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    simp [not_le.2 hqi, not_le.2 hlt1]
  · simp [Function.update_of_ne hj]

/-! ### Measurability of the step-up count -/

lemma measurable_cnt (t : ℝ) : Measurable fun q : Fin m → ℝ => cnt q t := by
  have h : (fun q : Fin m → ℝ => cnt q t) = fun q => ∑ i, if q i ≤ t then 1 else 0 := by
    funext q
    unfold cnt
    rw [card_filter]
  rw [h]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const) measurable_const
      measurable_const

lemma measurableSet_stepUpR_eq (c : ℕ → ℝ) (r : ℕ) :
    MeasurableSet {q : Fin m → ℝ | stepUpR c q = r} := by
  have h : {q : Fin m → ℝ | stepUpR c q = r} =
      {_q : Fin m → ℝ | r ≤ m} ∩ ({q | r ≤ cnt q (c r)} ∩
        ⋂ k ∈ Ioc r m, {q : Fin m → ℝ | cnt q (c k) < k}) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, mem_Ioc, and_imp]
    exact stepUpR_eq_iff c q r
  rw [h]
  exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const (measurable_cnt _)).inter
    (Finset.measurableSet_biInter _ fun k _ =>
    measurableSet_lt (measurable_cnt _) measurable_const))

/-! ### Theorem 5 -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}

/-- The event `{T < ∞, R(p_T with p^i_T := 0) = r}`: at `T` the step-up count would be `r` if
hypothesis `i` had p-value `0`, so the modified procedure on the other hypotheses rejects `r − 1`
of them at `T`. The paper writes `(T_{r−1})_0^{−i} ≤ T < (T_{r−1}^+)_0^{−i}`, which is the same
event when the p-values are nonincreasing in `n` (`looWindow_eq_hitCountZero`). -/
def hitCountZero (c : ℕ → ℝ) (p : Fin m → ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (i : Fin m) (r : ℕ) :
    Set Ω :=
  {ω | ∃ n : ℕ, T ω = n ∧ stepUpR c (Function.update (fun j => p j n ω) i 0) = r}

lemma measurableSet_hitCountZero (c : ℕ → ℝ) {p : Fin m → ℕ → Ω → ℝ}
    (hp : ∀ j, Adapted 𝒢 (p j)) {T : Ω → WithTop ℕ} (hT : IsStoppingTime 𝒢 T) (i : Fin m)
    (r : ℕ) : MeasurableSet (hitCountZero c p T i r) := by
  have h : hitCountZero c p T i r = ⋃ n : ℕ, ({ω | T ω = n} ∩
      (fun ω => Function.update (fun j => p j n ω) i 0) ⁻¹' {q | stepUpR c q = r}) := by
    ext ω
    simp [hitCountZero]
  rw [h]
  refine MeasurableSet.iUnion fun n => (𝒢.le n _ (hT.measurableSet_eq n)).inter ?_
  refine (measurableSet_stepUpR_eq c r).preimage (measurable_pi_iff.2 fun j => ?_)
  by_cases hj : j = i
  · subst hj
    simp
  · simpa [Function.update_of_ne hj] using (hp j n).mono (𝒢.le n) le_rfl

/-- `P(F ∩ E) = P(F) P(E | F)`. -/
lemma measure_inter_eq_mul_cond [IsFiniteMeasure μ] {F : Set Ω} (hF : MeasurableSet F)
    (E : Set Ω) : μ (F ∩ E) = μ F * μ[E | F] := by
  rw [cond_apply hF]
  by_cases h0 : μ F = 0
  · rw [h0, zero_mul]
    exact measure_mono_null Set.inter_subset_left h0
  · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top μ F), one_mul]

/-- The step shared by Theorems 5 and 6: if `P(F_r) ≤ αr/m` for `1 ≤ r ≤ m` and
`∑_r P(E_r | F_r) ≤ 1`, then `∑_r r⁻¹ P(F_r ∩ E_r) ≤ α/m`. -/
lemma sum_inv_mul_measure_inter_le [IsFiniteMeasure μ] (hm : 0 < m) {α : ℝ}
    (F E : ℕ → Set Ω) (hF : ∀ r, MeasurableSet (F r))
    (hcov : ∀ r ∈ Icc 1 m, μ (F r) ≤ ENNReal.ofReal (α / m * r))
    (hcond : ∑ r ∈ Icc 1 m, μ[E r | F r] ≤ 1) :
    ∑ r ∈ Icc 1 m, ENNReal.ofReal (1 / (r : ℝ)) * μ (F r ∩ E r) ≤ ENNReal.ofReal (α / m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  calc ∑ r ∈ Icc 1 m, ENNReal.ofReal (1 / (r : ℝ)) * μ (F r ∩ E r)
      ≤ ∑ r ∈ Icc 1 m, ENNReal.ofReal (α / m) * μ[E r | F r] := by
        refine sum_le_sum fun r hr => ?_
        obtain ⟨hr1, -⟩ := mem_Icc.1 hr
        have hr' : (0 : ℝ) < r := by exact_mod_cast hr1
        have hmul : ENNReal.ofReal (1 / (r : ℝ)) * ENNReal.ofReal (α / m * r) =
            ENNReal.ofReal (α / m) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        rw [measure_inter_eq_mul_cond (hF r), ← mul_assoc, ← hmul]
        gcongr
        exact hcov r hr
    _ = ENNReal.ofReal (α / m) * ∑ r ∈ Icc 1 m, μ[E r | F r] := by rw [mul_sum]
    _ ≤ ENNReal.ofReal (α / m) * 1 := by gcongr
    _ = ENNReal.ofReal (α / m) := mul_one _

/-- **Theorem 5** (sequential FDR of BH-I). Let the p-value processes be adapted and those of
the true nulls `N₀` always valid, and let `T` be a stopping time. If every true null outside `I`
satisfies the paper's condition with its events read at `T`,
`∑_{r=1}^m P((R_T)_0^{−i} = r − 1 | T < ∞, p^i_T ≤ αr/m) ≤ 1`,
then BH-I at `T` has `FDR ≤ |N₀ \ I| α/m + |N₀ ∩ I| α H_m/m`. No independence is used. -/
theorem bhi_fdr_sequential [IsFiniteMeasure μ] (hm : 0 < m) (p : Fin m → ℕ → Ω → ℝ)
    (N₀ I : Finset (Fin m)) (hadp : ∀ j, Adapted 𝒢 (p j))
    (hp : ∀ i ∈ N₀, IsAlwaysValidPValue 𝒢 μ (p i)) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime 𝒢 T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcond : ∀ i ∈ N₀ \ I, ∑ r ∈ Icc 1 m,
      μ[hitCountZero (fun k => α / m * k) p T i r | hitLe (p i) T (α / m * r)] ≤ 1) :
    stepUpFDR μ (fun k => α / m * k) N₀ p T ≤
      (N₀ \ I).card * ENNReal.ofReal (α / m) +
        (N₀ ∩ I).card * ENNReal.ofReal (α / m * harm m) := by
  classical
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set c : ℕ → ℝ := fun k => α / m * k with hcdef
  have hβ0 : 0 ≤ α / m := by positivity
  have hβ1 : α / m * m ≤ 1 := by rw [div_mul_cancel₀ _ hm'.ne']; exact hα1
  have hc : Monotone c := fun a b h => mul_le_mul_of_nonneg_left (by exact_mod_cast h) hβ0
  have hc0 : ∀ k, 0 ≤ c k := fun k => by simp only [hcdef]; positivity
  -- the two kinds of terms are nonnegative
  have hg1 : ∀ (q : Fin m → ℝ) (i : Fin m), 0 ≤ ∑ r ∈ Icc 1 m,
      (if q i ≤ c r ∧ stepUpR c (Function.update q i 0) = r then 1 / (r : ℝ) else 0) :=
    fun q i => sum_nonneg fun r _ => by split_ifs <;> positivity
  have hg2 : ∀ (q : Fin m → ℝ) (i : Fin m), 0 ≤ ∑ j ∈ range m, bucketW c j (q i) := fun q i =>
    sum_nonneg fun j _ => bucketW_nonneg c j _
  -- pointwise bound in ℝ
  have hreal : ∀ q : Fin m → ℝ, fdp N₀ (stepUpRej c q) ≤
      ∑ i ∈ N₀ \ I, ∑ r ∈ Icc 1 m,
        (if q i ≤ c r ∧ stepUpR c (Function.update q i 0) = r then 1 / (r : ℝ) else 0) +
      ∑ i ∈ N₀ ∩ I, ∑ j ∈ range m, bucketW c j (q i) := by
    intro q
    rcases (stepUpRej c q).eq_empty_or_nonempty with hS | hS
    · unfold fdp
      rw [hS]
      simp only [inter_empty, card_empty, Nat.cast_zero, zero_div]
      exact add_nonneg (sum_nonneg fun i _ => hg1 q i) (sum_nonneg fun i _ => hg2 q i)
    have hcard := stepUp_card hc q
    have hR1 : 1 ≤ stepUpR c q := by rw [← hcard]; exact card_pos.2 hS
    have hRm : stepUpR c q ≤ m := stepUpR_le c q
    have hRpos : (1 : ℝ) ≤ (stepUpRej c q).card := by exact_mod_cast card_pos.2 hS
    have hb1 : ∀ i ∈ stepUpRej c q, 1 / (stepUpR c q : ℝ) ≤ ∑ r ∈ Icc 1 m,
        (if q i ≤ c r ∧ stepUpR c (Function.update q i 0) = r then 1 / (r : ℝ) else 0) := by
      intro i hi
      have hqi : q i ≤ c (stepUpR c q) := (mem_filter.1 hi).2
      have hzero : stepUpR c (Function.update q i 0) = stepUpR c q :=
        (stepUpR_update_zero_iff hc hc0 q i hqi).2 rfl
      have hterm : (if q i ≤ c (stepUpR c q) ∧
          stepUpR c (Function.update q i 0) = stepUpR c q then 1 / (stepUpR c q : ℝ) else 0) =
          1 / (stepUpR c q : ℝ) := ite_eq_left ⟨hqi, hzero⟩
      rw [← hterm]
      exact single_le_sum (f := fun r : ℕ =>
          if q i ≤ c r ∧ stepUpR c (Function.update q i 0) = r then 1 / (r : ℝ) else 0)
        (fun r _ => by split_ifs <;> positivity) (mem_Icc.2 ⟨hR1, hRm⟩)
    have hb2 : ∀ i ∈ stepUpRej c q,
        1 / (stepUpR c q : ℝ) ≤ ∑ j ∈ range m, bucketW c j (q i) := fun i hi =>
      stepUp_bucket_bound hc q hi
    unfold fdp
    rw [max_eq_left hRpos, hcard, ← card_sdiff_add_card_inter (N₀ ∩ stepUpRej c q) I,
      Nat.cast_add, add_div]
    refine add_le_add ?_ ?_
    · calc (((N₀ ∩ stepUpRej c q) \ I).card : ℝ) / (stepUpR c q : ℝ)
          = ∑ _i ∈ (N₀ ∩ stepUpRej c q) \ I, 1 / (stepUpR c q : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ i ∈ (N₀ ∩ stepUpRej c q) \ I, ∑ r ∈ Icc 1 m,
              (if q i ≤ c r ∧ stepUpR c (Function.update q i 0) = r then 1 / (r : ℝ) else 0) :=
            sum_le_sum fun i hi => hb1 i (mem_inter.1 (mem_sdiff.1 hi).1).2
        _ ≤ ∑ i ∈ N₀ \ I, ∑ r ∈ Icc 1 m,
              (if q i ≤ c r ∧ stepUpR c (Function.update q i 0) = r then 1 / (r : ℝ) else 0) :=
            sum_le_sum_of_subset_of_nonneg (fun i hi => mem_sdiff.2
              ⟨(mem_inter.1 (mem_sdiff.1 hi).1).1, (mem_sdiff.1 hi).2⟩) fun i _ _ => hg1 q i
    · calc (((N₀ ∩ stepUpRej c q) ∩ I).card : ℝ) / (stepUpR c q : ℝ)
          = ∑ _i ∈ (N₀ ∩ stepUpRej c q) ∩ I, 1 / (stepUpR c q : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ i ∈ (N₀ ∩ stepUpRej c q) ∩ I, ∑ j ∈ range m, bucketW c j (q i) :=
            sum_le_sum fun i hi => hb2 i (mem_inter.1 (mem_inter.1 hi).1).2
        _ ≤ ∑ i ∈ N₀ ∩ I, ∑ j ∈ range m, bucketW c j (q i) :=
            sum_le_sum_of_subset_of_nonneg (fun i hi => mem_inter.2
              ⟨(mem_inter.1 (mem_inter.1 hi).1).1, (mem_inter.1 hi).2⟩) fun i _ _ => hg2 q i
  -- pointwise bound at the stopping time
  have hpt : ∀ ω, Set.indicator {ω | T ω ≠ ⊤}
      (fun ω => ENNReal.ofReal (fdp N₀ (stepUpRej c fun i => stoppedValue (p i) T ω))) ω ≤
      ∑ i ∈ N₀ \ I, ∑ r ∈ Icc 1 m,
        Set.indicator (hitLe (p i) T (c r) ∩ hitCountZero c p T i r)
          (fun _ => ENNReal.ofReal (1 / (r : ℝ))) ω +
      ∑ i ∈ N₀ ∩ I, ∑ j ∈ range m, Set.indicator (hitBucket c (p i) T j)
        (fun _ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) ω := by
    intro ω
    by_cases hTω : T ω = ⊤
    · simp [Set.indicator, hTω]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hTω
    rw [Set.indicator_of_mem (show ω ∈ {ω | T ω ≠ ⊤} from hTω)]
    have hsv : (fun i => stoppedValue (p i) T ω) = fun i => p i n ω := by
      funext i
      exact congrArg (fun t : WithTop ℕ => p i t.untopA ω) hn.symm
    rw [hsv]
    refine (ENNReal.ofReal_le_ofReal (hreal fun i => p i n ω)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (sum_nonneg fun i _ => hg1 (fun j => p j n ω) i)
      (sum_nonneg fun i _ => hg2 (fun j => p j n ω) i)]
    congr 1
    · rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hg1 (fun j => p j n ω) i]
      refine sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun r _ => by split_ifs <;> positivity]
      refine sum_congr rfl fun r _ => ?_
      have hmem : ω ∈ hitLe (p i) T (c r) ∩ hitCountZero c p T i r ↔
          p i n ω ≤ c r ∧ stepUpR c (Function.update (fun j => p j n ω) i 0) = r := by
        constructor
        · rintro ⟨⟨n1, hn1, h1⟩, ⟨n2, hn2, h2⟩⟩
          rw [← hn] at hn1 hn2
          have e1 := WithTop.coe_injective hn1
          have e2 := WithTop.coe_injective hn2
          subst e1
          subst e2
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨n, hn.symm, h1⟩, ⟨n, hn.symm, h2⟩⟩
      by_cases h : p i n ω ≤ c r ∧ stepUpR c (Function.update (fun j => p j n ω) i 0) = r
      · rw [ite_eq_left h, Set.indicator_of_mem (hmem.2 h)]
      · rw [ite_eq_right h, Set.indicator_of_notMem (fun hh => h (hmem.1 hh)), ENNReal.ofReal_zero]
    · rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hg2 (fun j => p j n ω) i]
      refine sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => bucketW_nonneg c j _]
      refine sum_congr rfl fun j _ => ?_
      by_cases hb : bucket c j (p i n ω)
      · have hmem : ω ∈ hitBucket c (p i) T j := ⟨n, hn.symm, hb⟩
        simp [bucketW, Set.indicator, hb, hmem]
      · have hmem : ω ∉ hitBucket c (p i) T j := by
          rintro ⟨n', hn', hb'⟩
          rw [← hn] at hn'
          have := WithTop.coe_injective hn'
          subst this
          exact hb hb'
        simp [bucketW, Set.indicator, hb, hmem]
  -- measurability
  have hF : ∀ i ∈ N₀, ∀ r, MeasurableSet (hitLe (p i) T (c r)) := fun i hi r =>
    measurableSet_hitLe (hp i hi).adapted hT _
  have hE : ∀ i r, MeasurableSet (hitCountZero c p T i r) := fun i r =>
    measurableSet_hitCountZero c hadp hT i r
  have hB : ∀ i j, MeasurableSet (hitBucket c (p i) T j) := fun i j =>
    measurableSet_hitBucket (hadp i) hT j
  -- the good nulls
  have h1 : ∀ i ∈ N₀ \ I, ∑ r ∈ Icc 1 m, ENNReal.ofReal (1 / (r : ℝ)) *
      μ (hitLe (p i) T (c r) ∩ hitCountZero c p T i r) ≤ ENNReal.ofReal (α / m) := by
    intro i hi
    have hiN : i ∈ N₀ := (mem_sdiff.1 hi).1
    refine sum_inv_mul_measure_inter_le hm (fun r => hitLe (p i) T (c r))
      (fun r => hitCountZero c p T i r) (fun r => hF i hiN r) (fun r hr => ?_) (hcond i hi)
    have hcr1 : c r ≤ 1 := by
      simp only [hcdef]
      exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Icc.1 hr).2) hβ0) hβ1
    exact (hp i hiN).valid T hT (c r) (hc0 r) hcr1
  -- the other nulls, as in BH-G
  have h2 : ∀ i ∈ N₀ ∩ I, ∑ j ∈ range m, ENNReal.ofReal (1 / ((j : ℝ) + 1)) *
      μ (hitBucket c (p i) T j) ≤ ENNReal.ofReal (α / m * harm m) := fun i hi =>
    hitBucket_sum_le (hp i (mem_inter.1 hi).1) T hT hβ0 hβ1
  have hmeas1 : ∀ i ∈ N₀ \ I, ∀ r, Measurable (Set.indicator
      (hitLe (p i) T (c r) ∩ hitCountZero c p T i r)
      (fun _ => ENNReal.ofReal (1 / (r : ℝ)))) := fun i hi r =>
    measurable_const.indicator ((hF i (mem_sdiff.1 hi).1 r).inter (hE i r))
  calc stepUpFDR μ c N₀ p T
      ≤ ∫⁻ ω, (∑ i ∈ N₀ \ I, ∑ r ∈ Icc 1 m,
          Set.indicator (hitLe (p i) T (c r) ∩ hitCountZero c p T i r)
            (fun _ => ENNReal.ofReal (1 / (r : ℝ))) ω +
        ∑ i ∈ N₀ ∩ I, ∑ j ∈ range m, Set.indicator (hitBucket c (p i) T j)
          (fun _ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) ω) ∂μ := lintegral_mono hpt
    _ = ∑ i ∈ N₀ \ I, ∑ r ∈ Icc 1 m, ENNReal.ofReal (1 / (r : ℝ)) *
          μ (hitLe (p i) T (c r) ∩ hitCountZero c p T i r) +
        ∑ i ∈ N₀ ∩ I, ∑ j ∈ range m, ENNReal.ofReal (1 / ((j : ℝ) + 1)) *
          μ (hitBucket c (p i) T j) := by
        rw [lintegral_add_left (Finset.measurable_sum _ fun i hi =>
          Finset.measurable_sum _ fun r _ => hmeas1 i hi r)]
        congr 1
        · rw [lintegral_finsetSum _ fun i hi => Finset.measurable_sum _ fun r _ => hmeas1 i hi r]
          refine sum_congr rfl fun i hi => ?_
          rw [lintegral_finsetSum _ fun r _ => hmeas1 i hi r]
          exact sum_congr rfl fun r _ =>
            lintegral_indicator_const ((hF i (mem_sdiff.1 hi).1 r).inter (hE i r)) _
        · rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ =>
            measurable_const.indicator (hB i j)]
          refine sum_congr rfl fun i _ => ?_
          rw [lintegral_finsetSum _ fun j _ => measurable_const.indicator (hB i j)]
          exact sum_congr rfl fun j _ => lintegral_indicator_const (hB i j) _
    _ ≤ ∑ _i ∈ N₀ \ I, ENNReal.ofReal (α / m) +
          ∑ _i ∈ N₀ ∩ I, ENNReal.ofReal (α / m * harm m) :=
        add_le_add (sum_le_sum h1) (sum_le_sum h2)
    _ = _ := by rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]

/-- **Theorem 5, printed form.** With `I ⊆ N₀` the set of true nulls that fail the condition,
`FDR ≤ α(m₀/m + |I| ∑_{k=2}^m k⁻¹/m)`. -/
theorem bhi_fdr_sequential' [IsFiniteMeasure μ] (hm : 0 < m) (p : Fin m → ℕ → Ω → ℝ)
    (N₀ I : Finset (Fin m)) (hI : I ⊆ N₀) (hadp : ∀ j, Adapted 𝒢 (p j))
    (hp : ∀ i ∈ N₀, IsAlwaysValidPValue 𝒢 μ (p i)) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime 𝒢 T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcond : ∀ i ∈ N₀ \ I, ∑ r ∈ Icc 1 m,
      μ[hitCountZero (fun k => α / m * k) p T i r | hitLe (p i) T (α / m * r)] ≤ 1) :
    stepUpFDR μ (fun k => α / m * k) N₀ p T ≤
      ENNReal.ofReal (α * (N₀.card / m + I.card * (harm m - 1) / m)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hH : 1 ≤ harm m := one_le_harm hm
  refine (bhi_fdr_sequential hm p N₀ I hadp hp T hT hα0 hα1 hcond).trans (le_of_eq ?_)
  have hcardle : I.card ≤ N₀.card := card_le_card hI
  rw [inter_eq_right.2 hI, card_sdiff_of_subset hI, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast (n := I.card), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    Nat.cast_sub hcardle]
  congr 1
  field_simp
  ring

/-- **Theorem 5, last sentence.** If every true null satisfies the condition, BH-I at `T`
controls the FDR at `α`. -/
theorem bhi_fdr_of_cond [IsFiniteMeasure μ] (hm : 0 < m) (p : Fin m → ℕ → Ω → ℝ)
    (N₀ : Finset (Fin m)) (hadp : ∀ j, Adapted 𝒢 (p j))
    (hp : ∀ i ∈ N₀, IsAlwaysValidPValue 𝒢 μ (p i)) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime 𝒢 T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hcond : ∀ i ∈ N₀, ∑ r ∈ Icc 1 m,
      μ[hitCountZero (fun k => α / m * k) p T i r | hitLe (p i) T (α / m * r)] ≤ 1) :
    stepUpFDR μ (fun k => α / m * k) N₀ p T ≤ ENNReal.ofReal α := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h := bhi_fdr_sequential' hm p N₀ ∅ (empty_subset _) hadp hp T hT hα0 hα1
    (fun i hi => hcond i (mem_sdiff.1 hi).1)
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard : (N₀.card : ℝ) ≤ m := by
    exact_mod_cast (card_le_univ N₀).trans_eq (Fintype.card_fin m)
  simp only [card_empty, Nat.cast_zero, zero_mul, zero_div, add_zero]
  calc α * ((N₀.card : ℝ) / m) ≤ α * (m / m) := by gcongr
    _ = α := by rw [div_self hm'.ne', mul_one]

/-- **A stopping time with a fixed number of rejections** (the example after Theorem 5). If the
step-up count at `T` is always `x`, as at the first time `x` hypotheses are rejected, then the
condition holds for every hypothesis and BH-I at `T` controls the FDR at `α`. -/
theorem bhi_fdr_fixed_count [IsFiniteMeasure μ] (hm : 0 < m) (p : Fin m → ℕ → Ω → ℝ)
    (N₀ : Finset (Fin m)) (hadp : ∀ j, Adapted 𝒢 (p j))
    (hp : ∀ i ∈ N₀, IsAlwaysValidPValue 𝒢 μ (p i)) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime 𝒢 T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : ℕ)
    (hx : ∀ ω (n : ℕ), T ω = n → stepUpR (fun k => α / m * k) (fun j => p j n ω) = x) :
    stepUpFDR μ (fun k => α / m * k) N₀ p T ≤ ENNReal.ofReal α := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hβ0 : 0 ≤ α / m := by positivity
  have hc : Monotone fun k : ℕ => α / m * k := fun a b h =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast h) hβ0
  have hc0 : ∀ k : ℕ, 0 ≤ α / m * k := fun k => by positivity
  refine bhi_fdr_of_cond hm p N₀ hadp hp T hT hα0 hα1 fun i hi => ?_
  have hF : ∀ r : ℕ, MeasurableSet (hitLe (p i) T (α / m * r)) := fun r =>
    measurableSet_hitLe (hadp i) hT _
  -- off `r = x` the two events are disjoint
  have hzero : ∀ r ∈ Icc 1 m, r ≠ x →
      μ[hitCountZero (fun k => α / m * k) p T i r | hitLe (p i) T (α / m * r)] = 0 := by
    intro r _ hrx
    rw [cond_apply (hF r)]
    have hempty : hitLe (p i) T (α / m * r) ∩ hitCountZero (fun k => α / m * k) p T i r = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨n1, hn1, h1⟩ ⟨n2, hn2, h2⟩
      rw [hn1] at hn2
      have e := WithTop.coe_injective hn2
      subst e
      have hR := (stepUpR_update_zero_iff hc hc0 (fun j => p j n1 ω) i h1).1 h2
      exact hrx (hR.symm.trans (hx ω n1 hn1))
    rw [hempty, measure_empty, mul_zero]
  have hle1 : ∀ r : ℕ,
      μ[hitCountZero (fun k => α / m * k) p T i r | hitLe (p i) T (α / m * r)] ≤ 1 := by
    intro r
    rw [cond_apply (hF r)]
    calc (μ (hitLe (p i) T (α / m * r)))⁻¹ *
          μ (hitLe (p i) T (α / m * r) ∩ hitCountZero (fun k => α / m * k) p T i r)
        ≤ (μ (hitLe (p i) T (α / m * r)))⁻¹ * μ (hitLe (p i) T (α / m * r)) := by
          gcongr
          exact Set.inter_subset_left
      _ ≤ 1 := ENNReal.inv_mul_le_one _
  by_cases hxm : x ∈ Icc 1 m
  · rw [sum_eq_single_of_mem x hxm fun r hr hrx => hzero r hr hrx]
    exact hle1 x
  · rw [sum_eq_zero fun r hr => hzero r hr fun h => hxm (h ▸ hr)]
    exact zero_le_one

/-! ### Example 1 -/

/-- **Example 1, printed value.** `α + (α/16)(2 − 9α + 45α²)` exceeds `1` at `α = 9/10`, so it
is not an FDR (`printed_example_ne_fdr`). -/
theorem printed_example_fdr_gt_one :
    (1 : ℝ) < 9 / 10 + 9 / 10 / 16 * (2 - 9 * (9 / 10) + 45 * (9 / 10) ^ 2) := by
  norm_num

/-- The false discovery proportion is at most `1`. -/
lemma fdp_le_one (N₀ S : Finset (Fin m)) : fdp N₀ S ≤ 1 := by
  unfold fdp
  rw [div_le_one (lt_of_lt_of_le one_pos (le_max_right _ _))]
  exact le_max_of_le_left (by exact_mod_cast card_le_card inter_subset_right)

/-- The FDR of a step-up procedure is at most `1`. -/
lemma stepUpFDR_le_one [IsProbabilityMeasure μ] (c : ℕ → ℝ) (N₀ : Finset (Fin m))
    (p : Fin m → ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) : stepUpFDR μ c N₀ p T ≤ 1 := by
  calc stepUpFDR μ c N₀ p T ≤ ∫⁻ _, 1 ∂μ := by
        refine lintegral_mono fun ω => ?_
        refine (Set.indicator_le_self _ _ _).trans ?_
        exact (ENNReal.ofReal_le_ofReal (fdp_le_one _ _)).trans_eq ENNReal.ofReal_one
    _ = 1 := by simp

/-- **Example 1's formula is false.** At `α = 9/10` the printed value
`α + (α/16)(2 − 9α + 45α²)` is not the FDR of the BH-I procedure, for any p-value processes, any set
of true nulls, and any stopping rule, because it exceeds `1`. -/
theorem printed_example_ne_fdr [IsProbabilityMeasure μ] (N₀ : Finset (Fin 4))
    (p : Fin 4 → ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) :
    stepUpFDR μ (fun k => 9 / 10 / ((4 : ℕ) : ℝ) * k) N₀ p T ≠
      ENNReal.ofReal (9 / 10 + 9 / 10 / 16 * (2 - 9 * (9 / 10) + 45 * (9 / 10) ^ 2)) := by
  refine ((stepUpFDR_le_one _ N₀ p T).trans_lt ?_).ne
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 printed_example_fdr_gt_one

/-- Arithmetic for Example 1: `9α/8 − 3α²/16` exceeds `α` iff `α < 2/3`. The Python mirror finds
by exact enumeration that this is the example's FDR; Lean does not prove that. -/
theorem lt_example_fdr_iff {α : ℝ} (hα : 0 < α) :
    α < 9 * α / 8 - 3 * α ^ 2 / 16 ↔ α < 2 / 3 := by
  constructor
  · intro h
    by_contra hcon
    nlinarith [not_lt.1 hcon]
  · intro h
    nlinarith

/-- Arithmetic for Example 1, the cell sum behind that value: with `c = α/4`, the
probability `3c` of stopping at
`n = 1` (FDP `1`) and the cells with `4`, `3` and `2` rejections at `n = 2` (FDP `3/4`, `2/3`,
`1/2`) add up to `9c/2 − 3c²`. -/
theorem example_fdr_cell_sum (c : ℝ) :
    3 * c + 3 / 4 * (16 * c ^ 3) + 2 / 3 * (9 * c ^ 2 * (1 - 4 * c)) +
      1 / 2 * (6 * c ^ 2 * (1 - 4 * c) + 3 * c * (1 - 4 * c) ^ 2) =
      9 * (4 * c) / 8 - 3 * (4 * c) ^ 2 / 16 := by
  ring

end JohariKoomenPekelisWalsh
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.JohariKoomenPekelisWalsh

@[deprecated (since := "2026-12-13")] alias example_1_printed_gt_one := printed_example_fdr_gt_one
@[deprecated (since := "2026-12-13")] alias example_1_fdr_gt_iff := lt_example_fdr_iff
@[deprecated (since := "2026-12-13")] alias example_1_cell_sum := example_fdr_cell_sum

end ExperimentLib.JohariKoomenPekelisWalsh
