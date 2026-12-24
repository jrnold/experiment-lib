/-
Eq. (1) of Dimmery, Bakshy & Sekhon (arXiv:1904.12918v1) with unequal standard errors does not
dominate the sample means.

§2 calls Eq. (1) "guaranteed to be both consistent and more accurate than the naïve estimator".
It assumes a common variance and says that unequal variances "will not be addressed here", and in
that setting the guarantee holds for `K ≥ 4` (`GrandMean.lean`). Eq. (1) is nevertheless printed
with an arm-specific `σₖ`, and this file reads it that way. With unequal `σₖ` the factor
`ξₖ = min(σₖ²(K − 3)/s², 1)` compares one arm's noise with a spread `s²` that the precise arms keep
small, so a noisy arm is pulled all the way to `m̄` even when its mean is far from the others.

Counterexample (`K = 20`): arm 0 has `σ₀ = 1` and `μ₀ = 2`; arms 1–19 have `σₖ = 10⁻³` (so
`σₖ² = 10⁻⁶` in the definitions) and `μₖ = 0`. The sample means have compound MSE `1 + 19·10⁻⁶`
(`cx_mle_risk`); Eq. (1) has compound MSE above `8/5` (`cx_js_risk_gt`, `cx_not_dominate`).

Proof: on the event `G = {|m₀ − 2| < 3/2, |mₖ| < 1/10 for k ≥ 1}`, `s² ≤ ∑ₖ mₖ² < 17 = σ₀²(K − 3)`,
so `ξ₀ = 1` and `m₀ᴶˢ = m̄ < 27/100`, an error above `1.73` (`cx_pointwise`). Chebyshev gives
`P(Gᶜ) ≤ 4/9 + 19·10⁻⁴`.
-/
module

public import ExperimentLib.Papers.DimmeryBakshySekhon.Estimator
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace ExperimentLib
namespace DimmeryBakshySekhon

/-! ### Second moments of the coordinates of a multivariate Gaussian -/

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma memLp_eval_multivariateGaussian (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι => x i) 2 (multivariateGaussian μ S) := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) i).comp_memLp'
    (IsGaussian.memLp_two_id (μ := multivariateGaussian μ S))
  simpa using h

lemma integrable_eval_sub_sq (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι => (x i - μ i) ^ 2) (multivariateGaussian μ S) :=
  ((memLp_eval_multivariateGaussian μ S i).sub (memLp_const (μ i))).integrable_sq

lemma integral_eval_sub_sq {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (i : ι) : ∫ x, (x i - μ i) ^ 2 ∂(multivariateGaussian μ S) = S i i := by
  rw [← variance_eval_multivariateGaussian hS i,
    variance_eq_integral (Measurable.aemeasurable (by fun_prop)),
    TauCeti.Probability.integral_eval_multivariateGaussian]

/-- Chebyshev for one coordinate: `t · P((xᵢ − μᵢ)² ≥ t) ≤ Sᵢᵢ`. -/
lemma cheb_eval {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) (t : ℝ) :
    t * (multivariateGaussian μ S).real {x | t ≤ (x i - μ i) ^ 2} ≤ S i i := by
  rw [← integral_eval_sub_sq hS i]
  exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_eval_sub_sq μ S i) t

end Coordinates

/-! ### Algebra of Eq. (1) used on the good event -/

section Algebra

variable {ι : Type*} [Fintype ι]

lemma s2_le_sum_sq [Nonempty ι] (m : ι → ℝ) : s2 m ≤ ∑ k, m k ^ 2 := by
  have hK : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ k, m k = Fintype.card ι * mbar m := by
    unfold mbar; field_simp
  have : s2 m = ∑ k, m k ^ 2 - Fintype.card ι * mbar m ^ 2 := by
    unfold s2
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← sum_mul, ← mul_sum, hsum]
    ring
  rw [this]; nlinarith [sq_nonneg (mbar m)]

lemma s2_pos_of_ne {m : ι → ℝ} {i j : ι} (h : m i ≠ m j) : 0 < s2 m := by
  rcases (s2_nonneg m).lt_or_eq with h' | h'
  · exact h'
  · exfalso
    have hi := sq_sub_mbar_le_s2 m i
    have hj := sq_sub_mbar_le_s2 m j
    rw [← h'] at hi hj
    have : m i - mbar m = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (le_antisymm hi (sq_nonneg _))
    have : m j - mbar m = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (le_antisymm hj (sq_nonneg _))
    exact h (by linarith)

/-- When `s² < σₖ²(K − 3)` (and `s² > 0`), Eq. (1) sets arm `k` to the grand mean. -/
lemma js_eq_mbar {σ2 m : ι → ℝ} {k : ι} (hS : 0 < s2 m)
    (hlt : s2 m < σ2 k * ((Fintype.card ι : ℝ) - 3)) : js σ2 m k = mbar m := by
  have hξ : xi σ2 m k = 1 := by
    unfold xi; rw [min_eq_right]; rw [le_div_iff₀ hS]; linarith
  unfold js; rw [hξ]; ring

end Algebra

/-! ### The counterexample -/

/-- True means: `μ₀ = 2`, `μₖ = 0` for `k ≥ 1`. -/
noncomputable def cxMu : EuclideanSpace ℝ (Fin 20) :=
    WithLp.toLp 2 (fun k => if k = 0 then 2 else 0)

/-- Squared standard errors: `σ₀² = 1`, `σₖ² = 10⁻⁶` for `k ≥ 1`. -/
noncomputable def cxSig : Fin 20 → ℝ := fun k => if k = 0 then 1 else 1 / 1000000

/-- Squared radii of the good event: `9/4` for arm 0, `1/100` for the others. -/
noncomputable def cxRad : Fin 20 → ℝ := fun k => if k = 0 then 9 / 4 else 1 / 100

/-- The sampling law `N(μ, diag σ²)` of the observed means. -/
noncomputable def cxLaw : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 20)) :=
  multivariateGaussian cxMu (Matrix.diagonal cxSig)

lemma cxSig_nonneg : 0 ≤ cxSig := fun k => by unfold cxSig; split_ifs <;> norm_num

lemma cx_posSemidef : (Matrix.diagonal cxSig).PosSemidef := Matrix.PosSemidef.diagonal cxSig_nonneg

/-- On the good event, arm 0 is estimated by `m̄ < 27/100`, an error of more than `1.73`. -/
lemma cx_pointwise (m : Fin 20 → ℝ) (hG : ∀ k, (m k - cxMu k) ^ 2 < cxRad k) :
    29 / 10 ≤ (js cxSig m 0 - cxMu 0) ^ 2 := by
  have h0 := hG 0
  simp only [cxMu, cxRad, ite_true, PiLp.toLp_apply] at h0
  have hr : ∀ i : Fin 19, m i.succ ^ 2 < 1 / 100 := fun i => by
    have := hG i.succ
    simpa [cxMu, cxRad, Fin.succ_ne_zero] using this
  have habs : ∀ i : Fin 19, m i.succ < 1 / 10 := fun i => by nlinarith [hr i]
  have h0lo : 1 / 2 < m 0 := by nlinarith
  have h0hi : m 0 < 7 / 2 := by nlinarith
  have hsq : ∑ k, m k ^ 2 < 49 / 4 + 19 / 100 := by
    rw [Fin.sum_univ_succ]
    have : ∑ i : Fin 19, m i.succ ^ 2 < ∑ _i : Fin 19, (1 / 100 : ℝ) :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => hr i
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    nlinarith
  have hsum : ∑ k, m k < 7 / 2 + 19 / 10 := by
    rw [Fin.sum_univ_succ]
    have : ∑ i : Fin 19, m i.succ < ∑ _i : Fin 19, (1 / 10 : ℝ) :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => habs i
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hne : m 0 ≠ m (1 : Fin 19).succ := by
    have := habs 1; intro h; rw [h] at h0lo; linarith
  have hS := s2_pos_of_ne hne
  have hlt : s2 m < cxSig 0 * ((Fintype.card (Fin 20) : ℝ) - 3) := by
    have := s2_le_sum_sq m
    simp only [cxSig, ite_true, Fintype.card_fin]; push_cast; linarith
  rw [js_eq_mbar hS hlt]
  have hmbar : mbar m < 27 / 100 := by
    unfold mbar; rw [Fintype.card_fin, div_lt_iff₀ (by norm_num)]; push_cast; linarith
  simp only [cxMu, ite_true, PiLp.toLp_apply]
  nlinarith

lemma measurable_js_coord (σ2 : Fin 20 → ℝ) (k : Fin 20) :
    Measurable (fun y : EuclideanSpace ℝ (Fin 20) => js σ2 (fun j => y j) k) := by
  unfold js xi s2 mbar; fun_prop

lemma integrable_js_loss (k : Fin 20) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 20) => (js cxSig (fun j => y j) k - cxMu k) ^ 2)
      cxLaw := by
  refine Integrable.mono' (((integrable_eval_sub_sq cxMu _ k).const_mul 2).add
    (integrable_const (2 * (cxSig k * ((Fintype.card (Fin 20) : ℝ) - 3)))))
    (((measurable_js_coord cxSig k).sub_const _).pow_const 2).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y => ?_
  have hb := sq_js_sub_le (σ2 := cxSig) (fun j => y j) (k := k) (by simp) (cxSig_nonneg k)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have : js cxSig (fun j => y j) k - cxMu k =
      (y k - cxMu k) + (js cxSig (fun j => y j) k - y k) := by ring
  rw [this]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg ((y k - cxMu k) - (js cxSig (fun j => y j) k - y k))]

/-- The sample means' compound MSE: `∑ₖ σₖ² = 1 + 19·10⁻⁶`. -/
theorem cx_mle_risk :
    ∫ y, ∑ k, (y k - cxMu k) ^ 2 ∂cxLaw = 1 + 19 / 1000000 := by
  unfold cxLaw
  rw [integral_finsetSum _ fun k _ => integrable_eval_sub_sq cxMu _ k]
  simp_rw [integral_eval_sub_sq cx_posSemidef, Matrix.diagonal_apply_eq]
  rw [Fin.sum_univ_succ]
  simp [cxSig, Fin.succ_ne_zero]
  norm_num

/-- The good event has probability at least `1 − 4/9 − 19·10⁻⁴`. -/
lemma cx_good_prob :
    1 - (4 / 9 + 19 / 10000) ≤ cxLaw.real {y | ∀ k, (y k - cxMu k) ^ 2 < cxRad k} := by
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin 20) | ∀ k,
    (y k - cxMu k) ^ 2 < cxRad k} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_lt (by fun_prop) (by fun_prop)
  have hcompl : {y : EuclideanSpace ℝ (Fin 20) | ∀ k, (y k - cxMu k) ^ 2 < cxRad k}ᶜ =
      ⋃ k, {y | cxRad k ≤ (y k - cxMu k) ^ 2} := by
    ext y; simp
  have hk : ∀ k, cxLaw.real {y : EuclideanSpace ℝ (Fin 20) | cxRad k ≤ (y k - cxMu k) ^ 2} ≤
      cxSig k / cxRad k := by
    intro k
    have hpos : 0 < cxRad k := by unfold cxRad; split_ifs <;> norm_num
    rw [le_div_iff₀ hpos, mul_comm]
    have := cheb_eval (μ := cxMu) cx_posSemidef k (cxRad k)
    rw [Matrix.diagonal_apply_eq] at this
    exact this
  have hU := measureReal_iUnion_fintype_le (μ := cxLaw)
    (fun k => {y : EuclideanSpace ℝ (Fin 20) | cxRad k ≤ (y k - cxMu k) ^ 2})
  have hsum : ∑ k, cxSig k / cxRad k = 4 / 9 + 19 / 10000 := by
    rw [Fin.sum_univ_succ]; simp [cxSig, cxRad, Fin.succ_ne_zero]; norm_num
  have hprob : IsProbabilityMeasure cxLaw := by unfold cxLaw; infer_instance
  rw [← hsum]
  have := measureReal_compl (μ := cxLaw) hmeas
  rw [hcompl, probReal_univ] at this
  linarith [sum_le_sum fun k (_ : k ∈ univ) => hk k]

/-- Eq. (1) with these standard errors has compound MSE above `8/5`. -/
theorem cx_js_risk_gt :
    8 / 5 < ∫ y, ∑ k, (js cxSig (fun j => y j) k - cxMu k) ^ 2 ∂cxLaw := by
  set G := {y : EuclideanSpace ℝ (Fin 20) | ∀ k, (y k - cxMu k) ^ 2 < cxRad k}
  have hmeas : MeasurableSet G := by
    simp only [G, Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_lt (by fun_prop) (by fun_prop)
  have hprob : IsProbabilityMeasure cxLaw := by unfold cxLaw; infer_instance
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin 20) =>
      ∑ k, (js cxSig (fun j => y j) k - cxMu k) ^ 2) cxLaw :=
    integrable_finsetSum _ fun k _ => integrable_js_loss k
  have hlow : ∫ y, G.indicator (fun _ => (29 / 10 : ℝ)) y ∂cxLaw ≤
      ∫ y, ∑ k, (js cxSig (fun j => y j) k - cxMu k) ^ 2 ∂cxLaw := by
    refine integral_mono ((integrable_const _).indicator hmeas) hint fun y => ?_
    by_cases hy : y ∈ G
    · rw [Set.indicator_of_mem hy]
      calc (29 / 10 : ℝ) ≤ (js cxSig (fun j => y j) 0 - cxMu 0) ^ 2 :=
            cx_pointwise (fun j => y j) hy
        _ ≤ _ := single_le_sum (f := fun k => (js cxSig (fun j => y j) k - cxMu k) ^ 2)
            (fun _ _ => sq_nonneg _) (mem_univ 0)
    · rw [Set.indicator_of_notMem hy]
      exact sum_nonneg fun _ _ => sq_nonneg _
  rw [integral_indicator_const _ hmeas, smul_eq_mul] at hlow
  have := cx_good_prob
  nlinarith

/-- **Eq. (1) with unequal standard errors is not guaranteed to beat the sample means.** The paper's
claim is made under equal variances, so this limits Eq. (1) as printed, not that claim. -/
theorem cx_not_dominate :
    ∫ y, ∑ k, (y k - cxMu k) ^ 2 ∂cxLaw <
      ∫ y, ∑ k, (js cxSig (fun j => y j) k - cxMu k) ^ 2 ∂cxLaw := by
  rw [cx_mle_risk]; linarith [cx_js_risk_gt]

end DimmeryBakshySekhon
end ExperimentLib
