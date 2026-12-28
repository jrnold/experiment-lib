module

public import ExperimentLib.Papers.MorganRubin.Asymptotic
public import ExperimentLib.Papers.MorganRubin.Tests
public import ExperimentLib.Statistics.DesignBased.CompleteRandomizationMass

/-!
# Morgan and Rubin (2012): standard errors and finite samples

## Main definitions

* `pooledVar`: the traditional estimate of the variance of the difference in means.
* `additiveVar`: the variance of the difference in means computed under additivity.

## Main results

* `expect_pooledVar`, `pooledVar_increases`: Section 2.2, the expected traditional estimate rises
  exactly when the actual variance falls.
* `additiveVar_conservative`: Section 2.2, with equal groups the variance computed under
  additivity is on average at least the actual one, in every finite sample.
* `additiveVar_not_conservative`: with a quarter of the units treated it can be at most 4/9 of the
  actual one for every assignment and every `n = 4 m`.
* `mahalanobis_increase`: in a finite sample the criterion of Section 3 can increase the variance of
  the difference in the means of a covariate.
* `caliper_increase`: Section 4, separate bounds can increase the variance of a linear combination.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased Causalean.Experimentation.TwoStageInterference
open ExperimentLib.Statistics.DesignBased
open scoped RealInnerProductSpace

namespace ExperimentLib.MorganRubin

section StandardError

variable {ι : Type*} [Fintype ι]

/-- The traditional estimate of the variance of the difference in means, from the pooled variance
within the groups. -/
noncomputable def pooledVar (K : ℕ) (y1 y0 : ι → ℝ) (w : ι → Bool) : ℝ :=
  (∑ i ∈ armSet w true, (y1 i - armMean w y1 true) ^ 2 +
    ∑ i ∈ armSet w false, (y0 i - armMean w y0 false) ^ 2) / ((Fintype.card ι : ℝ) - 2) /
      effSize ι K

variable {K : ℕ} (hK : 0 < K) (hKn : K < Fintype.card ι)

include hK hKn

lemma pooledVar_eq (q : ι → ℝ) (τ : ℝ) {w : ι → Bool} (hw : (armSet w true).card = K) :
    pooledVar K (fun i ↦ q i + τ) q w = (((Fintype.card ι : ℝ) - 1) * (fpVar q / effSize ι K) -
      effectHat q q w ^ 2) / ((Fintype.card ι : ℝ) - 2) := by
  have h1 : (armSet w true).Nonempty := Finset.card_pos.1 (hw ▸ hK)
  have h2 := sum_within hK hKn hw q q
  have h3 := (effSize_pos hK hKn).ne'
  simp only [← sq] at h2
  rw [pooledVar, armMean_add_const h1]
  simp only [add_sub_add_right_eq_sub]
  rw [h2, fpVar_def]
  field_simp

/-- **Section 2.2**: with an additive effect and any distribution over assignments to groups of the
given sizes, the expected estimate is a decreasing function of the mean square of the difference in
means of `Y(0)`, which is the variance of the estimator when it is unbiased. -/
theorem expect_pooledVar (q : ι → ℝ) (τ : ℝ) {Q : Measure (ι → Bool)} [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ w ∂Q, (armSet w true).card = K) :
    ∫ w, pooledVar K (fun i ↦ q i + τ) q w ∂Q =
      (((Fintype.card ι : ℝ) - 1) * (fpVar q / effSize ι K) - ∫ w, effectHat q q w ^ 2 ∂Q) /
        ((Fintype.card ι : ℝ) - 2) := by
  rw [integral_congr_ae (hQ.mono fun w hw ↦ pooledVar_eq hK hKn q τ hw), integral_div,
    integral_sub (integrable_const _) .of_finite, integral_const, probReal_univ, one_smul]

/-- **Section 2.2**: the expected estimate is above its value under pure randomization, which is the
actual variance `S² / (n p_w (1 - p_w))` there, exactly when the actual variance is below that
value. -/
theorem pooledVar_increases (hn : 2 < Fintype.card ι) (q : ι → ℝ) (τ : ℝ)
    {Q : Measure (ι → Bool)} [IsProbabilityMeasure Q] (hQ : ∀ᵐ w ∂Q, (armSet w true).card = K) :
    (∫ w, pooledVar K (fun i ↦ q i + τ) q w ∂creSubsetMeasure ι K = fpVar q / effSize ι K) ∧
      (∫ w, effectHat q q w ^ 2 ∂creSubsetMeasure ι K = fpVar q / effSize ι K) ∧
      (fpVar q / effSize ι K < ∫ w, pooledVar K (fun i ↦ q i + τ) q w ∂Q ↔
        ∫ w, effectHat q q w ^ 2 ∂Q < fpVar q / effSize ι K) := by
  have := isProbabilityMeasure_creSubsetMeasure hKn.le
  have h2 : (0 : ℝ) < (Fintype.card ι : ℝ) - 2 := sub_pos.2 (by exact_mod_cast hn)
  have h3 : ∫ w, effectHat q q w ^ 2 ∂creSubsetMeasure ι K = fpVar q / effSize ι K := by
    simp only [sq, cov_effect hK hKn, fpVar_def]
  refine ⟨?_, h3, ?_⟩
  · rw [expect_pooledVar hK hKn q τ (ae_card_true_creSubsetMeasure ι K), h3]
    field_simp
    ring
  · rw [expect_pooledVar hK hKn q τ hQ, lt_div_iff₀ h2]
    constructor <;> intro h <;> linarith

end StandardError

section Additivity

variable {ι : Type*} [Fintype ι]

/-- The variance of the difference in means computed under additivity with the average effect: the
effect is taken off the outcomes of the treated units, and the result is treated as `Y(0)`. The
effect is the true average effect, as at the value of `θ` that a test inverts, not an estimate. -/
noncomputable def additiveVar (K : ℕ) (y1 y0 : ι → ℝ) (w : ι → Bool) : ℝ :=
  fpVar (fun i ↦ if w i then y1 i - ate y1 y0 else y0 i) / effSize ι K

/-- **Section 2.2, corrected**: with groups of equal size the variance computed under additivity is
on average at least the actual variance, for every finite population. -/
theorem additiveVar_conservative {K : ℕ} (hK : 0 < K) (hn : Fintype.card ι = 2 * K)
    (y1 y0 : ι → ℝ) :
    neymanVar K y1 y0 ≤ ∫ w, additiveVar K y1 y0 w ∂creSubsetMeasure ι K := by
  have hKn : K < Fintype.card ι := by omega
  have : Nonempty ι := Fintype.card_pos_iff.1 (hK.trans hKn)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hn' : (Fintype.card ι : ℝ) = 2 * K := by exact_mod_cast hn
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set a := fun i ↦ y1 i - fpMean y1 with ha
  set b := fun i ↦ y0 i - fpMean y0 with hb
  set c := fun i ↦ a i - b i with hc
  have ha0 : ∑ i, a i = 0 := sum_sub_fpMean y1
  have hb0 : ∑ i, b i = 0 := sum_sub_fpMean y0
  have hc0 : ∑ i, c i = 0 := by rw [hc, Finset.sum_sub_distrib, ha0, hb0, sub_zero]
  have hvar : ∀ q : ι → ℝ, fpVar q = (∑ i, q i ^ 2 - Fintype.card ι * fpMean q ^ 2) /
      ((Fintype.card ι : ℝ) - 1) := fun q ↦ by
    have h0 : (Fintype.card ι : ℝ) ≠ 0 := by rw [hn']; positivity
    rw [fpVar_eq_sum_sq]
    congr 1
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [fpMean_def]
    field_simp
    ring
  have hsum : ∀ (w : ι → Bool) (f g : ι → ℝ), ∑ i, (if w i then f i else g i) =
      ∑ i ∈ armSet w true, (f i - g i) + ∑ i, g i := fun w f g ↦ by
    rw [armSet_def, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have hadd : ∀ w, additiveVar K y1 y0 w = ((∑ i ∈ armSet w true, (a i ^ 2 - b i ^ 2) +
      ∑ i, b i ^ 2) - (∑ i ∈ armSet w true, c i) ^ 2 / Fintype.card ι) /
        ((Fintype.card ι : ℝ) - 1) / effSize ι K := fun w ↦ by
    have e1 : (fun i ↦ if w i then y1 i - ate y1 y0 else y0 i) =
        fun i ↦ (if w i then a i else b i) + fpMean y0 := by
      funext i
      simp only [ha, hb, ate]
      split_ifs <;> ring
    rw [additiveVar, e1, fpVar_def, fpCov_add_const, ← fpVar_def, hvar, fpMean_def, hsum, hb0,
      add_zero, ← hsum]
    have e2 : ∀ i, (if w i then a i else b i) ^ 2 = if w i then a i ^ 2 else b i ^ 2 := fun i ↦ by
      split_ifs <;> rfl
    simp only [e2]
    have h0 : (Fintype.card ι : ℝ) ≠ 0 := by rw [hn']; positivity
    congr 2
    field_simp
    rfl
  have hE1 := integral_sum_armSet_true hKn.le fun i ↦ a i ^ 2 - b i ^ 2
  have hE2 := integral_sq_sum_armSet_true_of_sum_eq_zero hKn.le hc0
  have hprob := isProbabilityMeasure_creSubsetMeasure hKn.le
  have hE : ∫ w, additiveVar K y1 y0 w ∂creSubsetMeasure ι K =
      ((K / Fintype.card ι * ∑ i, (a i ^ 2 - b i ^ 2) + ∑ i, b i ^ 2) -
        (∫ w, (∑ i ∈ armSet w true, c i) ^ 2 ∂creSubsetMeasure ι K) / Fintype.card ι) /
        ((Fintype.card ι : ℝ) - 1) / effSize ι K := by
    simp only [hadd]
    rw [integral_div, integral_div, integral_sub .of_finite .of_finite,
      integral_add .of_finite .of_finite, hE1, integral_div, integral_const, probReal_univ,
      one_smul]
  have hd : fpVar (fun i ↦ y1 i - y0 i) = (∑ i, c i ^ 2) / ((Fintype.card ι : ℝ) - 1) := by
    have e1 : (fun i ↦ y1 i - y0 i) = fun i ↦ c i + (fpMean y1 - fpMean y0) := by
      funext i; simp only [hc, ha, hb]; ring
    rw [e1, fpVar_def, fpCov_add_const, ← fpVar_def, hvar, fpMean_def, hc0]
    simp
  rw [hE, hE2, neymanVar_def, hd, fpVar_eq_sum_sq, fpVar_eq_sum_sq, effSize,
    Nat.cast_sub hKn.le, hn', Finset.sum_sub_distrib]
  change (∑ i, a i ^ 2) / _ / _ + (∑ i, b i ^ 2) / _ / _ - _ ≤ _
  have hC : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : (0 : ℝ) < 2 * K - 1 := by linarith
  rw [← sub_nonneg]
  have key : 0 ≤ (∑ i, c i ^ 2) * (2 * K - 2) / (2 * K * (2 * K - 1) ^ 2) :=
    div_nonneg (mul_nonneg hC (by linarith)) (by positivity)
  refine key.trans_eq ?_
  field_simp
  ring

/-- The treated outcomes of the counterexample, `1` and `-1` in equal numbers. -/
def signs (m : ℕ) : Fin (4 * m) → ℝ := fun i ↦ if (i : ℕ) % 2 = 0 then 1 else -1

lemma fpMean_signs (m : ℕ) : fpMean (signs m) = 0 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range (4 * m), (if i % 2 = 0 then (1 : ℝ) else -1) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h0 : 4 * m % 2 = 0 := by omega
      have h1 : (4 * m + 1) % 2 = 1 := by omega
      have h2 : (4 * m + 1 + 1) % 2 = 0 := by omega
      have h3 : (4 * m + 1 + 1 + 1) % 2 = 1 := by omega
      simp [h0, h1, h2, h3]
  rw [fpMean_def]
  have h1 := Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ if i % 2 = 0 then (1 : ℝ) else -1) (4 * m)
  simp only [signs]
  rw [h1, h, zero_div]

lemma signs_sq (m : ℕ) (i : Fin (4 * m)) : signs m i ^ 2 = 1 := by
  simp only [signs]
  split_ifs <;> norm_num

/-- **Section 2.2, counterexample**: with a quarter of the units treated, `Y(0) = 0`, and
`Y(1) = ±1`, the variance computed under additivity is at most 4/9 of the actual variance, for every
assignment and every number of units. -/
theorem additiveVar_not_conservative {m : ℕ} (hm : 0 < m) {w : Fin (4 * m) → Bool}
    (hw : (armSet w true).card = m) :
    0 < neymanVar m (signs m) 0 ∧
      additiveVar m (signs m) 0 w ≤ 4 / 9 * neymanVar m (signs m) 0 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4 : (0 : ℝ) < 4 * m - 1 := by linarith
  have hv : fpVar (signs m) = 4 * m / (4 * m - 1) := by
    rw [fpVar_eq_sum_sq, fpMean_signs]
    simp only [sub_zero, signs_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    rfl
  have h0 : fpVar (0 : Fin (4 * m) → ℝ) = 0 := by
    simp [fpVar_eq_sum_sq, fpMean_def]
  have hN : neymanVar m (signs m) 0 = 3 / (4 * m - 1) := by
    rw [neymanVar_def, h0]
    simp only [Pi.zero_apply, sub_zero, zero_div, add_zero, Fintype.card_fin]
    rw [show fpVar (fun i ↦ signs m i) = fpVar (signs m) from rfl, hv]
    push_cast
    field_simp
    ring
  refine ⟨hN ▸ by positivity, ?_⟩
  have hate : ate (signs m) 0 = 0 := by rw [ate, fpMean_signs]; simp [fpMean_def]
  have hle : ∀ q : Fin (4 * m) → ℝ, fpVar q ≤ (∑ i, q i ^ 2) / (4 * m - 1) := fun q ↦ by
    have hc : ((Fintype.card (Fin (4 * m)) : ℕ) : ℝ) = 4 * m := by simp
    rw [fpVar_eq_sum_sq, hc]
    refine div_le_div_of_nonneg_right ?_ h4.le
    have e : ∑ i, (q i - fpMean q) ^ 2 = ∑ i, q i ^ 2 - 4 * m * fpMean q ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, hc]
      rw [fpMean_def, hc]
      field_simp
      ring
    rw [e]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * m) (sq_nonneg (fpMean q))]
  have hs :
      ∑ i, (if w i then signs m i - ate (signs m) 0 else (0 : Fin (4 * m) → ℝ) i) ^ 2 = m := by
    have e : ∀ i, (if w i then signs m i - ate (signs m) 0 else (0 : Fin (4 * m) → ℝ) i) ^ 2 =
        if w i = true then 1 else 0 := fun i ↦ by
      by_cases hi : w i <;> simp [hi, hate, signs_sq]
    have hw' : (((armSet w true).card : ℕ) : ℝ) = m := by exact_mod_cast hw
    simp only [e]
    refine Eq.trans ?_ hw'
    rw [armSet_def, Finset.card_filter]
    push_cast
    rfl
  have h1 := hle fun i ↦ if w i then signs m i - ate (signs m) 0 else (0 : Fin (4 * m) → ℝ) i
  rw [hs] at h1
  have heff : effSize (Fin (4 * m)) m = 3 * m / 4 := by
    rw [effSize, Fintype.card_fin]
    push_cast
    field_simp
    ring
  rw [additiveVar, hN, heff]
  refine (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq ?_
  field_simp
  norm_num

end Additivity

section Four

/-- An expectation over the six ways to treat two of four units. -/
lemma expect_four (f : (Fin 4 → Bool) → ℝ) :
    (crdOn (U := Fin 4) 2 (by simp)).E f = (f ![true, true, false, false] +
      f ![true, false, true, false] + f ![true, false, false, true] +
      f ![false, true, true, false] + f ![false, true, false, true] +
      f ![false, false, true, true]) / 6 := by
  have h : creFinset (Fin 4) 2 = {![true, true, false, false], ![true, false, true, false],
      ![true, false, false, true], ![false, true, true, false], ![false, true, false, true],
      ![false, false, true, true]} := by
    rw [creFinset_def]
    simp only [armSet_def]
    decide +kernel
  rw [E_crdOn_eq_integral_creSubsetMeasure, integral_creSubsetMeasure, h]
  repeat rw [Finset.sum_insert (by decide +kernel)]
  rw [Finset.sum_singleton]
  norm_num [Nat.choose]
  ring

/-- The covariates of the finite-sample example. -/
def pop : Fin 2 → Fin 4 → ℝ := ![![1, 0, 0, -1], ![1, -1, -1, 1]]

lemma distance_pop (w : Fin 4 → Bool) : distance 2 pop w =
    3 / 2 * effectHat (pop 0) (pop 0) w ^ 2 + 3 / 4 * effectHat (pop 1) (pop 1) w ^ 2 := by
  have h0 : effSize (Fin 4) 2 = 1 := by rw [effSize, Fintype.card_fin]; norm_num
  have h1 : covX pop = !![2 / 3, 0; 0, 4 / 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [covX, pop, fpCov_def, fpMean_def, Fin.sum_univ_four] <;> norm_num
  rw [distance, h0, inv_one, one_smul, h1, mahalanobis_formula]
  simp only [det_fin_two_of, adjugate_fin_two_of, Fin.sum_univ_two, mulVec, dotProduct,
    diffX_apply]
  simp
  ring

/-- **Theorem 3.1 in finite samples**: with four units, half of them treated, and the criterion `M
≤ 2`, which accepts four of the six assignments, the variance of the difference in the means of the
first covariate goes up from 2/3 to 1. The differences have mean zero before and after. -/
theorem mahalanobis_increase [DecidablePred fun w ↦ distance 2 pop w ≤ 2] :
    ∃ h : 0 < (crdOn (U := Fin 4) 2 (by simp)).Pr (fun w ↦ distance 2 pop w ≤ 2),
      (crdOn (U := Fin 4) 2 (by simp)).Pr (fun w ↦ distance 2 pop w ≤ 2) = 2 / 3 ∧
      (crdOn (U := Fin 4) 2 (by simp)).E (effectHat (pop 0) (pop 0)) = 0 ∧
      (crdOn (U := Fin 4) 2 (by simp)).E (fun w ↦ effectHat (pop 0) (pop 0) w ^ 2) = 2 / 3 ∧
      (rerandomized (crdOn (U := Fin 4) 2 (by simp)) _ h).E (effectHat (pop 0) (pop 0)) = 0 ∧
      (rerandomized (crdOn (U := Fin 4) 2 (by simp)) _ h).E
        (fun w ↦ effectHat (pop 0) (pop 0) w ^ 2) = 1 := by
  have hD : effectHat (pop 0) (pop 0) ![true, true, false, false] = 1 ∧
      effectHat (pop 0) (pop 0) ![true, false, true, false] = 1 ∧
      effectHat (pop 0) (pop 0) ![true, false, false, true] = 0 ∧
      effectHat (pop 0) (pop 0) ![false, true, true, false] = 0 ∧
      effectHat (pop 0) (pop 0) ![false, true, false, true] = -1 ∧
      effectHat (pop 0) (pop 0) ![false, false, true, true] = -1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [-Finset.sum_boole, pop, effectHat, armMean_def, armSet_def, Finset.sum_filter,
        Finset.card_filter, Fin.sum_univ_four] <;> norm_num
  have hE : effectHat (pop 1) (pop 1) ![true, true, false, false] = 0 ∧
      effectHat (pop 1) (pop 1) ![true, false, true, false] = 0 ∧
      effectHat (pop 1) (pop 1) ![true, false, false, true] = 2 ∧
      effectHat (pop 1) (pop 1) ![false, true, true, false] = -2 ∧
      effectHat (pop 1) (pop 1) ![false, true, false, true] = 0 ∧
      effectHat (pop 1) (pop 1) ![false, false, true, true] = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [-Finset.sum_boole, pop, effectHat, armMean_def, armSet_def, Finset.sum_filter,
        Finset.card_filter, Fin.sum_univ_four] <;> norm_num
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hD
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hE
  have hP : (crdOn (U := Fin 4) 2 (by simp)).Pr (fun w ↦ distance 2 pop w ≤ 2) = 2 / 3 := by
    rw [FiniteDesign.Pr, expect_four]
    simp only [FiniteDesign.ind, distance_pop, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]
    norm_num
  refine ⟨hP ▸ by norm_num, hP, ?_, ?_, ?_, ?_⟩
  · rw [expect_four, a1, a2, a3, a4, a5, a6]; norm_num
  · rw [expect_four, a1, a2, a3, a4, a5, a6]; norm_num
  · rw [rerandomized, E_condOnDesign, hP, expect_four]
    simp only [FiniteDesign.ind, distance_pop, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]
    norm_num
  · rw [rerandomized, E_condOnDesign, hP, expect_four]
    simp only [FiniteDesign.ind, distance_pop, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]
    norm_num

/-- The covariates of the example with separate bounds. -/
def pop' : Fin 2 → Fin 4 → ℝ := ![![2, 3, 2, 1], ![4, 3, 4, 1]]

/-- Separate bounds on the two differences in means: `1 / 2` for the first and `2` for the second.
-/
def calipers (w : Fin 4 → Bool) : Prop :=
  |effectHat (pop' 0) (pop' 0) w| ≤ 1 / 2 ∧ |effectHat (pop' 1) (pop' 1) w| ≤ 2

/-- **Section 4**: separate bounds can increase the variance of a linear combination. The variance
of the difference in the means of `x₁ - x₂` goes up from 4/3 to 4. The mean is zero before and
after. -/
theorem caliper_increase [DecidablePred calipers] :
    ∃ h : 0 < (crdOn (U := Fin 4) 2 (by simp)).Pr calipers,
      (crdOn (U := Fin 4) 2 (by simp)).E
        (fun w ↦ effectHat (pop' 0) (pop' 0) w - effectHat (pop' 1) (pop' 1) w) = 0 ∧
      (crdOn (U := Fin 4) 2 (by simp)).E
        (fun w ↦ (effectHat (pop' 0) (pop' 0) w - effectHat (pop' 1) (pop' 1) w) ^ 2) = 4 / 3 ∧
      (rerandomized (crdOn (U := Fin 4) 2 (by simp)) _ h).E
        (fun w ↦ effectHat (pop' 0) (pop' 0) w - effectHat (pop' 1) (pop' 1) w) = 0 ∧
      (rerandomized (crdOn (U := Fin 4) 2 (by simp)) _ h).E
        (fun w ↦ (effectHat (pop' 0) (pop' 0) w - effectHat (pop' 1) (pop' 1) w) ^ 2) = 4 := by
  have hD : effectHat (pop' 0) (pop' 0) ![true, true, false, false] = 1 ∧
      effectHat (pop' 0) (pop' 0) ![true, false, true, false] = 0 ∧
      effectHat (pop' 0) (pop' 0) ![true, false, false, true] = -1 ∧
      effectHat (pop' 0) (pop' 0) ![false, true, true, false] = 1 ∧
      effectHat (pop' 0) (pop' 0) ![false, true, false, true] = 0 ∧
      effectHat (pop' 0) (pop' 0) ![false, false, true, true] = -1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [-Finset.sum_boole, pop', effectHat, armMean_def, armSet_def, Finset.sum_filter,
        Finset.card_filter, Fin.sum_univ_four] <;> norm_num
  have hE : effectHat (pop' 1) (pop' 1) ![true, true, false, false] = 1 ∧
      effectHat (pop' 1) (pop' 1) ![true, false, true, false] = 2 ∧
      effectHat (pop' 1) (pop' 1) ![true, false, false, true] = -1 ∧
      effectHat (pop' 1) (pop' 1) ![false, true, true, false] = 1 ∧
      effectHat (pop' 1) (pop' 1) ![false, true, false, true] = -2 ∧
      effectHat (pop' 1) (pop' 1) ![false, false, true, true] = -1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [-Finset.sum_boole, pop', effectHat, armMean_def, armSet_def, Finset.sum_filter,
        Finset.card_filter, Fin.sum_univ_four] <;> norm_num
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hD
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hE
  have hP : (crdOn (U := Fin 4) 2 (by simp)).Pr calipers = 1 / 3 := by
    rw [FiniteDesign.Pr, expect_four]
    simp only [FiniteDesign.ind, calipers, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]
    norm_num
  refine ⟨hP ▸ by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [expect_four, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]; norm_num
  · rw [expect_four, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]; norm_num
  · rw [rerandomized, E_condOnDesign, hP, expect_four]
    simp only [FiniteDesign.ind, calipers, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]
    norm_num
  · rw [rerandomized, E_condOnDesign, hP, expect_four]
    simp only [FiniteDesign.ind, calipers, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]
    norm_num

end Four

end ExperimentLib.MorganRubin
