module

public import ExperimentLib.Statistics.Sequential.GroupSequential.Boundary
public import ExperimentLib.Statistics.Sequential.GroupSequential.Law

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
* `hasLaw_dbar`, `single_look_level`: the law of `d̄_i`, and the level of the test after `i` groups.
* `stop_prob_null_iff`: for every `n` and `σ`, the test on the data has size `α` exactly when its
  critical value is `pocockConstant N α`, so `α'` does not depend on `n`.
* `stop_prob_eq_power`: the probability of stopping depends on `(n, δ, σ)` only through
  `Δ = √n δ / (√2 σ)`.
* `standardized_null`, `standardized_alt`, `delta_eq`: the pointwise identities behind them.

## References

* [pocock1977]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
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

/-! ### The test on the data

`D j` is the difference `x̄_Aj - x̄_Bj` of the two treatment means in group `j`: independent, normal
with mean `δ = μ_A - μ_B` and variance `2 σ² / n`. -/

section Data

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {D : ℕ → Ω → ℝ}

/-- `d̄_i`, the mean of the first `i = k + 1` group differences. -/
noncomputable def dbar (D : ℕ → Ω → ℝ) (k : ℕ) (x : Ω) : ℝ :=
  (∑ j ∈ range (k + 1), D j x) / ((k : ℝ) + 1)

/-- The test statistic `√(i n) d̄_i / (√2 σ)` after `i = k + 1` groups. -/
noncomputable def testStat (n σ : ℝ) (D : ℕ → Ω → ℝ) (k : ℕ) (x : Ω) : ℝ :=
  √(((k : ℝ) + 1) * n) * dbar D k x / (√2 * σ)

/-- The model of the paper's Section 2 for the group differences. -/
structure IsNormalDesign (P : Measure Ω) (n σ δ : ℝ) (D : ℕ → Ω → ℝ) : Prop where
  indep : iIndepFun D P
  law : ∀ j, HasLaw (D j) (gaussianReal δ (2 * σ ^ 2 / n).toNNReal) P

/-- Pocock's `Δ = √n δ / (√2 σ)`. -/
noncomputable def Delta (n σ δ : ℝ) : ℝ := √n * δ / (√2 * σ)

/-- The probability that the test with critical value `c` stops within `N` groups, as a function
of `Δ`. -/
noncomputable def power (N : ℕ) (c Δ : ℝ) : ℝ :=
  stdNormalSeq.real {ω | ∃ k : Fin N, c ≤ |√(((k : ℕ) : ℝ) + 1) * Δ + zStat (equalTimes N) k ω|}

/-- The standardized group differences. -/
noncomputable def stdDiff (n σ δ : ℝ) (D : ℕ → Ω → ℝ) (j : ℕ) (x : Ω) : ℝ :=
  (D j x - δ) / √(2 * σ ^ 2 / n)

variable {n σ δ : ℝ}

theorem hasLaw_stdDiff (hn : 0 < n) (hσ : 0 < σ) (hD : IsNormalDesign P n σ δ D) (j : ℕ) :
    HasLaw (stdDiff n σ δ D j) (gaussianReal 0 1) P := by
  have hv : 0 < 2 * σ ^ 2 / n := by positivity
  have h := gaussianReal_div_const (gaussianReal_sub_const (hD.law j) δ) (√(2 * σ ^ 2 / n))
  have hvar : (2 * σ ^ 2 / n).toNNReal / NNReal.mk (√(2 * σ ^ 2 / n) ^ 2) (sq_nonneg _) = 1 := by
    apply NNReal.eq
    push_cast
    rw [Real.coe_toNNReal _ hv.le]
    change 2 * σ ^ 2 / n / √(2 * σ ^ 2 / n) ^ 2 = 1
    rw [Real.sq_sqrt hv.le, div_self hv.ne']
  rw [sub_self, zero_div, hvar] at h
  exact h

theorem map_stdDiff [IsProbabilityMeasure P] (hn : 0 < n) (hσ : 0 < σ)
    (hD : IsNormalDesign P n σ δ D) :
    P.map (fun x j => stdDiff n σ δ D j x) = stdNormalSeq :=
  map_eq_stdNormalSeq
    (hD.indep.comp (fun _ y => (y - δ) / √(2 * σ ^ 2 / n)) fun _ => by fun_prop)
    (hasLaw_stdDiff hn hσ hD)

/-- The statistic is `√i Δ` plus the canonical null statistic of the standardized differences. -/
theorem testStat_eq (hN : 0 < N) (hn : 0 < n) (hσ : 0 < σ) (k : ℕ) (x : Ω) :
    testStat n σ D k x = √((k : ℝ) + 1) * Delta n σ δ +
      zStat (equalTimes N) k (fun j => stdDiff n σ δ D j x) := by
  have hk : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hk2 : √((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hn' : 0 < √n := Real.sqrt_pos.2 hn
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √(2 * σ ^ 2 / n) = √2 * σ / √n := by
    rw [Real.sqrt_div' _ hn.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ.le]
  have hsum : ∑ j ∈ range (k + 1), stdDiff n σ δ D j x =
      (∑ j ∈ range (k + 1), D j x - ((k : ℝ) + 1) * δ) / (√2 * σ / √n) := by
    simp only [stdDiff, hs]
    rw [← sum_div, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [zStat_equalTimes hN, hsum, testStat, dbar, Delta, Real.sqrt_mul (by positivity)]
  field_simp
  rw [hk2]
  ring

/-- **The law of `d̄_i`**: normal with mean `δ` and variance `2 σ² / (i n)`. -/
theorem hasLaw_dbar [IsProbabilityMeasure P] (hn : 0 < n) (hσ : 0 < σ)
    (hD : IsNormalDesign P n σ δ D) (k : ℕ) :
    HasLaw (dbar D k) (gaussianReal δ (2 * σ ^ 2 / (((k : ℝ) + 1) * n)).toNNReal) P := by
  have hU : HasLaw (fun x j => stdDiff n σ δ D j x) stdNormalSeq P :=
    ⟨AEMeasurable.of_eval fun j => (hasLaw_stdDiff hn hσ hD j).aemeasurable,
      map_stdDiff hn hσ hD⟩
  have hZ : HasLaw (zStat (equalTimes 1) k) (gaussianReal 0 1) stdNormalSeq :=
    ⟨(measurable_zStat _ k).aemeasurable, map_zStat (isInfoTimes_equalTimes one_pos) k⟩
  have h := gaussianReal_const_add
    (gaussianReal_const_mul (hZ.comp hU) (√2 * σ / √(((k : ℝ) + 1) * n))) δ
  have hkn : 0 < ((k : ℝ) + 1) * n := by positivity
  have hr : 0 < √(((k : ℝ) + 1) * n) := Real.sqrt_pos.2 hkn
  have hvar : NNReal.mk ((√2 * σ / √(((k : ℝ) + 1) * n)) ^ 2) (sq_nonneg _) * 1 =
      (2 * σ ^ 2 / (((k : ℝ) + 1) * n)).toNNReal := by
    apply NNReal.eq
    rw [mul_one, Real.coe_toNNReal _ (by positivity)]
    change (√2 * σ / √(((k : ℝ) + 1) * n)) ^ 2 = _
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hkn.le]
  rw [mul_zero, zero_add, hvar] at h
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  have ht := testStat_eq (D := D) (δ := δ) one_pos hn hσ k x
  have h2 : (0 : ℝ) < √2 := by positivity
  have hd : dbar D k x = √2 * σ / √(((k : ℝ) + 1) * n) * testStat n σ D k x := by
    rw [testStat]
    field_simp
  rw [hd, ht, mul_add]
  simp only [Function.comp_apply, Delta]
  rw [Real.sqrt_mul (by positivity)]
  have hk : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hn' : 0 < √n := Real.sqrt_pos.2 hn
  field_simp

/-- The stopping probability on the data is `power N c Δ`: **the power is a function of `Δ`**, for
a given number of groups and critical value. -/
theorem stop_prob_eq_power [IsProbabilityMeasure P] (hN : 0 < N) (hn : 0 < n) (hσ : 0 < σ)
    (hD : IsNormalDesign P n σ δ D) (c : ℝ) :
    P.real {x | ∃ k : Fin N, c ≤ |testStat n σ D k x|} = power N c (Delta n σ δ) := by
  have hm : AEMeasurable (fun x j => stdDiff n σ δ D j x) P :=
    AEMeasurable.of_eval fun j => (hasLaw_stdDiff hn hσ hD j).aemeasurable
  have hS : MeasurableSet {ω : ℕ → ℝ | ∃ k : Fin N,
      c ≤ |√(((k : ℕ) : ℝ) + 1) * Delta n σ δ + zStat (equalTimes N) k ω|} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k => measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_const.add (measurable_zStat _ _)))
  rw [power, ← map_stdDiff hn hσ hD, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hm hS]
  simp only [testStat_eq (δ := δ) hN hn hσ]
  rfl

/-- Under the null hypothesis the overall significance level of the test on the data is the
canonical crossing probability, whatever `n` and `σ`. -/
theorem stop_prob_null [IsProbabilityMeasure P] (hN : 0 < N) (hn : 0 < n) (hσ : 0 < σ)
    (hD : IsNormalDesign P n σ 0 D) (c : ℝ) :
    P.real {x | ∃ k : Fin N, c ≤ |testStat n σ D k x|} =
      crossingProb (equalTimes N) N (fun _ => 1) c := by
  rw [stop_prob_eq_power hN hn hσ hD, power, crossingProb]
  simp [Delta]

/-- **The nominal level does not depend on `n`.** For every `n` and `σ`, the test on the data has
overall level `α` if and only if its critical value is `pocockConstant N α`. -/
theorem stop_prob_null_iff [IsProbabilityMeasure P] {c : ℝ} (hN : 0 < N) (hα0 : 0 < α)
    (hα1 : α < 1) (hn : 0 < n) (hσ : 0 < σ) (hD : IsNormalDesign P n σ 0 D) :
    P.real {x | ∃ k : Fin N, c ≤ |testStat n σ D k x|} = α ↔ c = pocockConstant N α := by
  rw [stop_prob_null hN hn hσ hD]
  exact ⟨pocock_unique hN hα0 hα1, fun h => h ▸ pocock_size hN hα0 hα1⟩

/-- **The test after `i` groups.** Under the null hypothesis `|√(i n) d̄_i / (√2 σ)|` exceeds `c`
with probability `nominalLevel c = P(|N(0, 1)| ≥ c)`. -/
theorem single_look_level [IsProbabilityMeasure P] (hn : 0 < n) (hσ : 0 < σ)
    (hD : IsNormalDesign P n σ 0 D) (k : ℕ) (c : ℝ) :
    P.real {x | c ≤ |testStat n σ D k x|} = nominalLevel c := by
  have hm : AEMeasurable (fun x j => stdDiff n σ 0 D j x) P :=
    AEMeasurable.of_eval fun j => (hasLaw_stdDiff hn hσ hD j).aemeasurable
  have hc : MeasurableSet {y : ℝ | c ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [nominalLevel, ← map_zStat (isInfoTimes_equalTimes one_pos) k, ← map_stdDiff hn hσ hD,
    measureReal_def, measureReal_def, Measure.map_apply (measurable_zStat _ k) hc,
    Measure.map_apply_of_aemeasurable hm (measurable_zStat _ k hc)]
  simp only [testStat_eq (δ := 0) one_pos hn hσ, Delta, mul_zero, zero_div, zero_add]
  rfl

/-- The design is satisfiable for every `n`, `σ > 0`, and `δ`. -/
theorem isNormalDesign_model (hn : 0 < n) (hσ : 0 < σ) (δ : ℝ) :
    IsNormalDesign stdNormalSeq n σ δ (fun j ω => δ + √(2 * σ ^ 2 / n) * ω j) where
  indep := by
    have h : iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) => ω j) stdNormalSeq :=
      iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ => id)
        fun _ => measurable_id
    exact h.comp (fun _ y => δ + √(2 * σ ^ 2 / n) * y) fun _ => by fun_prop
  law j := by
    have hj : HasLaw (fun ω : ℕ → ℝ => ω j) (gaussianReal 0 1) stdNormalSeq :=
      ⟨(measurable_pi_apply j).aemeasurable, by
        rw [stdNormalSeq]
        exact Measure.infinitePi_map_eval (fun _ : ℕ => gaussianReal 0 1) j⟩
    have h := gaussianReal_const_add (gaussianReal_const_mul hj (√(2 * σ ^ 2 / n))) δ
    have hvar : NNReal.mk (√(2 * σ ^ 2 / n) ^ 2) (sq_nonneg _) * 1 =
        (2 * σ ^ 2 / n).toNNReal := by
      apply NNReal.eq
      rw [mul_one, Real.coe_toNNReal _ (by positivity)]
      exact Real.sq_sqrt (by positivity)
    rw [mul_zero, zero_add, hvar] at h
    exact h

end Data

end ExperimentLib.Pocock1977
