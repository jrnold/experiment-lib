module

public import ExperimentLib.Statistics.Regression.RandomizedOLS
public import PaperLib.Probability.CentralLimitTheorem.FinitePopulationCLT
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky

/-!
# Limit theorems for complete randomization under bounded fourth moments

A sequence of finite populations is completely randomized to two arms: `n₁ n` of the
`Fintype.card (ι n)` units, drawn uniformly, go to arm `true`. PaperLib proves the finite-population
central limit theorem under conditions on the largest squared deviation; this file restates it, and
the law of large numbers, under Freedman's conditions: bounded fourth moments, convergent
population moments, and a limiting share `p` of arm `true` strictly between zero and one.

## Main definitions

* `popCov q r`: the population covariance with divisor `n`.
* `boolShare p`: the limiting shares `p` and `1 - p` of the arms `true` and `false`.

## Main results

* `armLLN_creSubsetMeasure`: the law of large numbers within arms.
* `tendstoInDistribution_diffInMeans_of_fourth_moment`: the central limit theorem for the
  difference in means.
* `tendstoInDistribution_of_adjustment`: replacing fixed adjustment coefficients by consistent
  estimates does not change the limit law.

## References

* [lin2013]
* [freedman2008b]
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti
open ExperimentLib.Statistics.Regression
open scoped Topology

namespace ExperimentLib.Statistics.DesignBased

section PopCov

variable {ι : Type*} [Fintype ι]

/-- The covariance of two variables over a finite population, with divisor `n`. -/
noncomputable def popCov (q r : ι → ℝ) : ℝ :=
  fpMean fun i ↦ (q i - fpMean q) * (r i - fpMean r)

lemma fpCov_eq_popCov (q r : ι → ℝ) :
    fpCov q r = popCov q r * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) := by
  rw [fpCov_def, popCov, fpMean_def fun i ↦ (q i - fpMean q) * (r i - fpMean r)]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · have := Fintype.card_eq_zero_iff.mp h
    simp
  · have : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    rw [div_mul_div_comm, mul_comm (Fintype.card ι : ℝ), mul_div_mul_right _ _ this]

lemma fpMean_add (q r : ι → ℝ) : fpMean (fun i ↦ q i + r i) = fpMean q + fpMean r := by
  rw [fpMean_def, Finset.sum_add_distrib, add_div, fpMean_def, fpMean_def]

lemma fpMean_const_mul (c : ℝ) (q : ι → ℝ) : fpMean (fun i ↦ c * q i) = c * fpMean q := by
  simpa only [Pi.smul_def, smul_eq_mul] using fpMean_smul c q

lemma fpMean_const [Nonempty ι] (c : ℝ) : fpMean (fun _ : ι ↦ c) = c := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [fpMean_def, mul_div_cancel_left₀ _ this]

lemma fpMean_finset_sum {κ : Type*} (s : Finset κ) (q : κ → ι → ℝ) :
    fpMean (fun i ↦ ∑ k ∈ s, q k i) = ∑ k ∈ s, fpMean (q k) := by
  simp only [fpMean_def, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- The covariance is the mean product minus the product of the means. -/
lemma popCov_eq (q r : ι → ℝ) :
    popCov q r = fpMean (fun i ↦ q i * r i) - fpMean q * fpMean r := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [popCov, fpMean_def]
  · have : (fun i ↦ (q i - fpMean q) * (r i - fpMean r)) =
        fun i ↦ (q i * r i - (fpMean r * q i + fpMean q * r i)) + fpMean q * fpMean r := by
      ext i; ring
    rw [popCov, this, fpMean_add, fpMean_const, fpMean_sub, fpMean_add, fpMean_const_mul,
      fpMean_const_mul]
    ring

lemma popCov_comm (q r : ι → ℝ) : popCov q r = popCov r q := by
  simp only [popCov, mul_comm]

lemma popCov_self_nonneg (q : ι → ℝ) : 0 ≤ popCov q q := by
  rw [popCov, fpMean_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) (Nat.cast_nonneg _)

lemma popCov_sub_sub (q r : ι → ℝ) :
    popCov (fun i ↦ q i - r i) (fun i ↦ q i - r i) = popCov q q + popCov r r - 2 * popCov q r := by
  simp only [popCov_eq, fpMean_sub]
  have : (fun i ↦ (q i - r i) * (q i - r i)) =
      fun i ↦ (q i * q i + r i * r i) - 2 * (q i * r i) := by ext i; ring
  rw [this, fpMean_sub, fpMean_add, fpMean_const_mul]
  ring

/-- The mean square is at most the root of the mean fourth power, in squared form. -/
lemma fpMean_sq_le (q : ι → ℝ) : fpMean q ^ 2 ≤ fpMean fun i ↦ q i ^ 2 := by
  have h := popCov_self_nonneg q
  rw [popCov_eq] at h
  simp only [← sq] at h
  linarith

lemma fpMean_nonneg {q : ι → ℝ} (h : ∀ i, 0 ≤ q i) : 0 ≤ fpMean q := by
  rw [fpMean_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ h i) (Nat.cast_nonneg _)

/-- Centering multiplies a fourth-moment bound by at most sixteen. -/
lemma fpMean_centered_pow_four_le (q : ι → ℝ) :
    fpMean (fun i ↦ (q i - fpMean q) ^ 4) ≤ 16 * fpMean fun i ↦ q i ^ 4 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [fpMean_def]
  have h1 : fpMean q ^ 4 ≤ fpMean fun i ↦ q i ^ 4 := by
    have a := fpMean_sq_le q
    have b := fpMean_sq_le fun i ↦ q i ^ 2
    simp only [← pow_mul] at b
    calc fpMean q ^ 4 = (fpMean q ^ 2) ^ 2 := by ring
      _ ≤ (fpMean fun i ↦ q i ^ 2) ^ 2 := by gcongr
      _ ≤ _ := b
  have h2 : fpMean (fun i ↦ (q i - fpMean q) ^ 4) ≤
      fpMean fun i ↦ 8 * q i ^ 4 + 8 * fpMean q ^ 4 := by
    refine fpMean_mono fun i ↦ ?_
    nlinarith [sq_nonneg (q i + fpMean q), sq_nonneg (q i - fpMean q),
      sq_nonneg (q i ^ 2 - fpMean q ^ 2), sq_nonneg (q i * fpMean q),
      sq_nonneg ((q i - fpMean q) ^ 2 - (q i + fpMean q) ^ 2),
      mul_nonneg (sq_nonneg (q i + fpMean q)) (sq_nonneg (q i - fpMean q)),
      sq_nonneg ((q i + fpMean q) ^ 2)]
  rw [fpMean_add, fpMean_const, fpMean_const_mul] at h2
  linarith

lemma fpMaxSq_le_sqrt (q : ι → ℝ) :
    fpMaxSq q ≤ √((Fintype.card ι : ℝ) * fpMean fun i ↦ q i ^ 4) := by
  rw [fpMaxSq_le_iff (Real.sqrt_nonneg _)]
  intro i
  refine Real.le_sqrt_of_sq_le ?_
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by
    have : Nonempty ι := ⟨i⟩
    positivity
  rw [fpMean_def, mul_div_cancel₀ _ hc, ← pow_mul]
  exact Finset.single_le_sum (f := fun i ↦ q i ^ 4) (fun j _ ↦ by positivity) (Finset.mem_univ i)

end PopCov

/-- The limiting shares of the two arms. -/
def boolShare (p : ℝ) : Bool → ℝ := fun g ↦ if g then p else 1 - p

@[simp] lemma boolShare_true (p : ℝ) : boolShare p true = p := rfl

@[simp] lemma boolShare_false (p : ℝ) : boolShare p false = 1 - p := rfl

section Limits

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ} {p : ℝ}

lemma tendsto_treated_atTop (hN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hp : Tendsto (fun n ↦ (n₁ n : ℝ) / Fintype.card (ι n)) atTop (𝓝 p)) (h0 : 0 < p) :
    Tendsto n₁ atTop atTop := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hN
  have h2 := hp.pos_mul_atTop h0 h
  refine tendsto_natCast_atTop_iff.mp (h2.congr' ?_)
  filter_upwards [hN.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  field_simp

lemma tendsto_control_share (hN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (hp : Tendsto (fun n ↦ (n₁ n : ℝ) / Fintype.card (ι n)) atTop (𝓝 p)) :
    Tendsto (fun n ↦ ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / Fintype.card (ι n)) atTop
      (𝓝 (1 - p)) := by
  refine (hp.const_sub 1).congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with n hn
  rw [Nat.cast_sub (hle n)]
  field_simp

/-- **Law of large numbers within arms** for complete randomization. -/
theorem armLLN_creSubsetMeasure (hN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (hp : Tendsto (fun n ↦ (n₁ n : ℝ) / Fintype.card (ι n)) atTop (𝓝 p))
    (h0 : 0 < p) (h1 : p < 1) :
    ArmLLN (fun n ↦ creSubsetMeasure (ι n) (n₁ n)) (fun n (Z : ι n → Bool) ↦ Z)
      (boolShare p) := by
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  intro g q K l hK hl
  have hp0 := tendsto_control_share hN hle hp
  have hn1 := tendsto_treated_atTop hN hp h0
  have hn0 := tendsto_treated_atTop hN hp0 (by linarith)
  set m : ℕ → ℕ := fun n ↦ if g then n₁ n else Fintype.card (ι n) - n₁ n with hm
  have hmtop : Tendsto m atTop atTop := by cases g <;> simpa [hm]
  have hmp : Tendsto (fun n ↦ (m n : ℝ) / Fintype.card (ι n)) atTop (𝓝 (boolShare p g)) := by
    cases g <;> simpa [hm]
  have hvar : Tendsto (fun n ↦ fpVar (q n) / (m n : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n ↦ (2 * K) * (m n : ℝ)⁻¹) atTop (𝓝 ((2 * K) * 0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hmtop)).const_mul _
    rw [mul_zero] at hinv
    refine squeeze_zero' (.of_forall fun n ↦ div_nonneg (fpVar_nonneg _) (Nat.cast_nonneg _)) ?_
      hinv
    filter_upwards [hN.eventually_ge_atTop 2] with n hn
    rw [div_eq_mul_inv]
    gcongr
    have hc : (2 : ℝ) ≤ Fintype.card (ι n) := by exact_mod_cast hn
    have hv : popCov (q n) (q n) ≤ K := by
      rw [popCov_eq]
      have := hK n
      simp only [sq] at this
      linarith [mul_self_nonneg (fpMean (q n))]
    have hr : (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [fpVar_def, fpCov_eq_popCov]
    calc popCov (q n) (q n) * ((Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) : ℝ) - 1))
        ≤ popCov (q n) (q n) * 2 := by
          gcongr
          exact popCov_self_nonneg _
      _ ≤ 2 * K := by linarith
  have hmean : TendstoInProbability (fun n ↦ creSubsetMeasure (ι n) (n₁ n))
      (fun n Z ↦ armMean Z (q n) g) atTop l := by
    refine TendstoInProbability.of_tendsto_center hl fun ε hε ↦ ?_
    have h := tendsto_creSubsetMeasure_armMean_sub_ge n₁ q g
      (by simpa [hm] using hmtop.eventually_gt_atTop 0) (.of_forall hle)
      (by simpa [hm] using hvar) hε
    simp only [Real.dist_eq]
    refine (ENNReal.tendsto_toReal_iff (fun n ↦ measure_ne_top _ _) (by simp)).1 ?_
    simpa [Measure.real] using h
  have hprod := ((tendstoInProbability_of_tendsto (P := fun n ↦ creSubsetMeasure (ι n) (n₁ n))
    hmp).prodMk hmean).continuousAt_comp (g := fun x : ℝ × ℝ ↦ x.1 * x.2) (by fun_prop)
  refine tendstoInProbability_congr_ae hprod ?_
  filter_upwards [hmtop.eventually_gt_atTop 0] with n hn
  have hcard : ∀ᵐ Z ∂creSubsetMeasure (ι n) (n₁ n), (armSet Z g).card = m n := by
    cases g
    · simpa [hm] using ae_card_false_creSubsetMeasure (ι n) (n₁ n)
    · simpa [hm] using ae_card_true_creSubsetMeasure (ι n) (n₁ n)
  filter_upwards [hcard] with Z hZ
  have : (m n : ℝ) ≠ 0 := by positivity
  rw [armMean_def, hZ, armShare, armSet_def, Finset.sum_filter]
  field_simp

/-- **Central limit theorem for the difference in means** under complete randomization, bounded
fourth moments, and convergent population covariances. The potential outcomes are `q₁` in arm
`true` and `q₀` in arm `false`. The limiting variance may be zero. -/
theorem tendstoInDistribution_diffInMeans_of_fourth_moment
    (hN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (hp : Tendsto (fun n ↦ (n₁ n : ℝ) / Fintype.card (ι n)) atTop (𝓝 p))
    (h0 : 0 < p) (h1 : p < 1) {q₁ q₀ : ∀ n, ι n → ℝ} {K v₁ v₀ c : ℝ}
    (hK₁ : ∀ n, fpMean (fun i ↦ q₁ n i ^ 4) ≤ K) (hK₀ : ∀ n, fpMean (fun i ↦ q₀ n i ^ 4) ≤ K)
    (hv₁ : Tendsto (fun n ↦ popCov (q₁ n) (q₁ n)) atTop (𝓝 v₁))
    (hv₀ : Tendsto (fun n ↦ popCov (q₀ n) (q₀ n)) atTop (𝓝 v₀))
    (hc : Tendsto (fun n ↦ popCov (q₁ n) (q₀ n)) atTop (𝓝 c)) :
    haveI := fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
    0 ≤ (1 - p) / p * v₁ + p / (1 - p) * v₀ + 2 * c ∧
    TendstoInDistribution (fun n Z ↦ √(Fintype.card (ι n)) *
        (fpDiffInMeans Z (q₁ n) (q₀ n) - (fpMean (q₁ n) - fpMean (q₀ n))))
      atTop (id : ℝ → ℝ) (fun n ↦ creSubsetMeasure (ι n) (n₁ n))
      (gaussianReal 0 ((1 - p) / p * v₁ + p / (1 - p) * v₀ + 2 * c).toNNReal) := by
  have := fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  have hp0 := tendsto_control_share hN hle hp
  have hn1 := tendsto_treated_atTop hN hp h0
  have hn0 := tendsto_treated_atTop hN hp0 (by linarith)
  have hNr : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hratio : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) : ℝ) - 1))
      atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hNr)
    have h' := h.inv₀ (by norm_num)
    rw [sub_zero, inv_one] at h'
    refine h'.congr' ?_
    filter_upwards [hN.eventually_ge_atTop 2] with n hn
    have hc2 : (2 : ℝ) ≤ Fintype.card (ι n) := by exact_mod_cast hn
    have a : (Fintype.card (ι n) : ℝ) ≠ 0 := by linarith
    have b : (Fintype.card (ι n) : ℝ) - 1 ≠ 0 := by linarith
    simp only [Function.comp_apply]
    field_simp
  set v : ℝ := (1 - p) / p * v₁ + p / (1 - p) * v₀ + 2 * c with hv
  have hq : (1 : ℝ) - p ≠ 0 := by linarith
  have hvar : Tendsto (fun n ↦ √(Fintype.card (ι n) : ℝ) ^ 2 *
      neymanVar (n₁ n) (q₁ n) (q₀ n)) atTop (𝓝 v) := by
    have hlim := (((hv₁.mul hratio).mul (hp.inv₀ h0.ne')).add
      ((hv₀.mul hratio).mul (hp0.inv₀ hq))).sub
      (((hv₁.add hv₀).sub (hc.const_mul 2)).mul hratio)
    have hval : v₁ * 1 * p⁻¹ + v₀ * 1 * (1 - p)⁻¹ - (v₁ + v₀ - 2 * c) * 1 = v := by
      rw [hv]; field_simp; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    have hcne : (Fintype.card (ι n) : ℝ) ≠ 0 := by positivity
    rw [Real.sq_sqrt (Nat.cast_nonneg _), neymanVar_def, fpVar_def, fpVar_def, fpVar_def,
      fpCov_eq_popCov, fpCov_eq_popCov, fpCov_eq_popCov, popCov_sub_sub, inv_div, inv_div]
    field_simp
  have hvnn : 0 ≤ v := by
    refine ge_of_tendsto hvar ?_
    filter_upwards [hn1.eventually_gt_atTop 0, hn0.eventually_gt_atTop 0] with n a b
    refine mul_nonneg (sq_nonneg _) ?_
    rw [← integral_sq_sub_diffInMeans_creSubsetMeasure a (by omega)]
    exact integral_nonneg fun Z ↦ sq_nonneg _
  refine ⟨hvnn, ?_⟩
  -- the smaller arm is a fixed fraction of the population
  have hmin : Tendsto (fun n ↦ ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) /
      Fintype.card (ι n)) atTop (𝓝 (min p (1 - p))) := by
    refine (hp.min hp0).congr fun n ↦ ?_
    rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg _)]
  have hminpos : 0 < min p (1 - p) := lt_min h0 (by linarith)
  have hmax : ∀ q : ∀ n, ι n → ℝ, (∀ n, fpMean (fun i ↦ q n i ^ 4) ≤ K) →
      Tendsto (fun n ↦ √(Fintype.card (ι n) : ℝ) ^ 2 *
        fpMaxSq (fun i ↦ q n i - fpMean (q n)) /
        ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    intro q hq4
    have hsqrt : Tendsto (fun n ↦ (√(Fintype.card (ι n) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hNr)
    have hb := (((hmin.pow 2).inv₀ (by positivity)).mul hsqrt).const_mul (√(16 * K))
    simp only [mul_zero] at hb
    refine squeeze_zero' (.of_forall fun n ↦ div_nonneg (mul_nonneg (sq_nonneg _)
      (fpMaxSq_nonneg _)) (sq_nonneg _)) ?_ hb
    filter_upwards [hN.eventually_gt_atTop 0, hn1.eventually_gt_atTop 0,
      hn0.eventually_gt_atTop 0] with n a b c'
    have hNpos : (0 : ℝ) < Fintype.card (ι n) := by exact_mod_cast a
    have hmpos : (0 : ℝ) < ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) := by
      exact_mod_cast lt_min b c'
    set N : ℝ := (Fintype.card (ι n) : ℝ)
    set M : ℝ := ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ)
    have hKnn : 0 ≤ K := (fpMean_nonneg fun i ↦ by positivity).trans (hq4 n)
    have h3 : fpMaxSq (fun i ↦ q n i - fpMean (q n)) ≤ √N * √(16 * K) := by
      rw [← Real.sqrt_mul hNpos.le]
      refine (fpMaxSq_le_sqrt _).trans (Real.sqrt_le_sqrt ?_)
      gcongr
      exact (fpMean_centered_pow_four_le _).trans (by gcongr; exact hq4 n)
    have hs : 0 < √N := Real.sqrt_pos.mpr hNpos
    calc √N ^ 2 * fpMaxSq (fun i ↦ q n i - fpMean (q n)) / M ^ 2
        ≤ √N ^ 2 * (√N * √(16 * K)) / M ^ 2 := by gcongr
      _ = √(16 * K) * (((M / N) ^ 2)⁻¹ * (√N)⁻¹) := by
          have hNs : N = √N ^ 2 := (Real.sq_sqrt hNpos.le).symm
          field_simp
          rw [hNs]
          simp only [Real.sqrt_sq hs.le]
          ring
  have hfin := tendstoInDistribution_diffInMeans_creSubsetMeasure n₁ q₁ q₀
    (fun n ↦ √(Fintype.card (ι n) : ℝ)) hvnn hn1 hn0 hle
    (by filter_upwards [hN.eventually_gt_atTop 0] with n hn
        exact Real.sqrt_pos.mpr (by exact_mod_cast hn))
    hvar (hmax q₁ hK₁) (hmax q₀ hK₀)
  have hnn : NNReal.mk v hvnn = v.toNNReal := by
    ext; simp [hvnn]
  rwa [hnn] at hfin

/-- The scaled deviation of the mean of arm `true` or `false` from the population mean is bounded
in probability. -/
theorem isBoundedInProbabilityAlong_armMean
    (hN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (hp : Tendsto (fun n ↦ (n₁ n : ℝ) / Fintype.card (ι n)) atTop (𝓝 p))
    (h0 : 0 < p) (h1 : p < 1) {q : ∀ n, ι n → ℝ} {K v : ℝ}
    (hK : ∀ n, fpMean (fun i ↦ q n i ^ 4) ≤ K)
    (hv : Tendsto (fun n ↦ popCov (q n) (q n)) atTop (𝓝 v)) (g : Bool) :
    IsBoundedInProbabilityAlong (fun n ↦ creSubsetMeasure (ι n) (n₁ n))
      (fun n Z ↦ √(Fintype.card (ι n)) * (armMean Z (q n) g - fpMean (q n))) atTop := by
  have := fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  have hK0 : ∀ n, fpMean (fun _ : ι n ↦ (0 : ℝ) ^ 4) ≤ K := fun n ↦ by
    refine le_trans ?_ (hK n)
    exact fpMean_mono fun i ↦ by rw [zero_pow (by norm_num)]; positivity
  have hz : ∀ n, fpMean (fun _ : ι n ↦ (0 : ℝ)) = 0 := fun n ↦ by simp [fpMean_def]
  have hzv : Tendsto (fun n ↦ popCov (fun _ : ι n ↦ (0 : ℝ)) (fun _ ↦ 0)) atTop (𝓝 0) := by
    simp [popCov, fpMean_def]
  have hzl : Tendsto (fun n ↦ popCov (fun _ : ι n ↦ (0 : ℝ)) (q n)) atTop (𝓝 0) := by
    simp [popCov, fpMean_def]
  have hzr : Tendsto (fun n ↦ popCov (q n) (fun _ : ι n ↦ (0 : ℝ))) atTop (𝓝 0) := by
    simp [popCov, fpMean_def]
  cases g
  · have h := (tendstoInDistribution_diffInMeans_of_fourth_moment hN hle hp h0 h1
      (q₁ := fun n _ ↦ 0) (q₀ := q) hK0 hK hzv hv hzl).2.isBoundedInProbabilityAlong
    refine h.mono (.of_forall fun n ↦ .of_forall fun Z ↦ le_of_eq ?_)
    rw [fpDiffInMeans_def, hz, show armMean Z (fun _ ↦ (0 : ℝ)) true = 0 by simp [armMean_def],
      ← norm_neg]
    congr 1
    ring
  · have h := (tendstoInDistribution_diffInMeans_of_fourth_moment hN hle hp h0 h1
      (q₁ := q) (q₀ := fun n _ ↦ 0) hK hK0 hv hzv hzr).2.isBoundedInProbabilityAlong
    refine h.mono (.of_forall fun n ↦ .of_forall fun Z ↦ le_of_eq ?_)
    rw [fpDiffInMeans_def, hz, show armMean Z (fun _ ↦ (0 : ℝ)) false = 0 by simp [armMean_def]]
    congr 1
    ring

end Limits

/-- **Estimated adjustments are asymptotically free.** Let `X n` converge in distribution and let
`T n = X n + ∑ k, U n k * δ n k` except on events whose probability tends to zero, where each
`U n k` is bounded in probability and each `δ n k` tends to zero in probability. Then `T n` has
the limit law of `X n`. -/
theorem tendstoInDistribution_of_adjustment {κ : Type*} [Fintype κ] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X T : ∀ n, Ω n → ℝ} {U δ : ∀ n, Ω n → κ → ℝ}
    (hX : TendstoInDistribution X atTop (id : ℝ → ℝ) P ν)
    (hT : ∀ n, AEMeasurable (T n) (P n))
    (hU : ∀ k, IsBoundedInProbabilityAlong P (fun n ω ↦ U n ω k) atTop)
    (hδ : ∀ k, TendstoInProbability P (fun n ω ↦ δ n ω k) atTop 0)
    (heq : Tendsto (fun n ↦ P n {ω | T n ω ≠ X n ω + ∑ k, U n ω k * δ n ω k}) atTop (𝓝 0)) :
    TendstoInDistribution T atTop (id : ℝ → ℝ) P ν := by
  refine hX.of_tendstoInProbability_dist hT ?_
  have h1 : TendstoInProbability P (fun n ω ↦ ∑ k, U n ω k * δ n ω k) atTop 0 := by
    have := tendstoInProbability_finset_sum (P := P) (c := fun _ : κ ↦ (0 : ℝ))
      fun k ↦ (hU k).smul_tendstoInProbability_zero (hδ k)
    simpa using this
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  have h2 := heq.add (tendstoInProbability_iff_dist.1 h1 ε hε)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ bot_le)
    fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  by_cases hω' : T n ω = X n ω + ∑ k, U n ω k * δ n ω k
  · right
    simp only [Set.mem_ofPred_eq, hω'] at hω ⊢
    simpa [Real.dist_eq] using hω
  · exact Or.inl hω'

end ExperimentLib.Statistics.DesignBased
