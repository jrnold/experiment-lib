/-
Section 4 and Appendix A.10 of Lindon & Malek (arXiv:2011.03567v2): the density calculations for
which of several inhomogeneous Poisson processes produces the next point.

These are statements about integrals of explicit densities, not about random points. The
statements about Poisson processes are in `PoissonProcess.lean`, which uses the survival functions
of the next points (`FirstPoints.lean`) and not the race density. The integrals here are the ones
the paper computes. Process `k` has intensity `a_k λ(t)` (`a_k = ρ_k e^{δ_k}` in Theorem 4.1). After
time `T` its
first point has density `a_k λ(t) e^{−a_k Λ(t)}` on `(T, ∞)`, `Λ(t) = ∫_T^t λ` (Lemma A.2), and
the processes are independent, so the next point comes from process `j` at time `s` with density
`a_j λ(s) e^{−a_j Λ(s)} ∏_{k ≠ j} e^{−a_k Λ(s)}` (`raceDensity`).

* `mul_exp_div_exp_eq`: the conditional density identity of Lemma A.2.
* `raceDensity_eq`: the race density is `a_j λ(s) e^{−AΛ(s)}`, `A = ∑ a_k`.
* `race_integral`: `∫_T^t raceDensity = (a_j/A)(1 − e^{−AΛ(t)})`.
* `integral_raceDensity_eq_softmaxρ`: if `Λ(t) → ∞`, the race density integrates to
  `a_j/A`, which is `σ_ρ(δ)_j` (eq. (16)) for `a = ρ e^δ`.
* `race_integral_Ioi_of_tendsto`: if `Λ(t) → L < ∞`, that integral is `(a_j/A)(1 − e^{−AL})`.
* `raceDensity_finite_mass_counterexample`: `λ(t) = e^{−t}`, `T = 0`, two processes with
  `a = (1, 1)`: the race density of process 1 integrates to `(1 − e^{−2})/2 < 1/2`.
* `integral_raceDensity_div_sum_eq`: over `(T, t]`, process `j`'s share of the integrated race
  densities is `a_j/A`, for every continuous `λ` and every horizon `t` with `Λ(t) > 0`.
-/
module

public import ExperimentLib.Papers.LindonMalek.Bernoulli
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

open MeasureTheory Finset Real Filter Topology Set

namespace ExperimentLib
namespace LindonMalek

/-! ### Lemma A.2 -/

/-- **The algebra of Lemma A.2.** Dividing the first-point density `λ(t) e^{−∫_{t₀}^t λ}` by the
probability `e^{−∫_{t₀}^T λ}` of no point in `(t₀, T]` gives `λ(t) e^{−∫_T^t λ}`. -/
theorem mul_exp_div_exp_eq {lam : ℝ → ℝ} {t₀ T t : ℝ} (h1 : IntervalIntegrable lam volume t₀ t)
    (h2 : IntervalIntegrable lam volume t₀ T) :
    lam t * exp (-∫ s in t₀..t, lam s) / exp (-∫ s in t₀..T, lam s) =
      lam t * exp (-∫ s in T..t, lam s) := by
  rw [mul_div_assoc, ← Real.exp_sub, ← intervalIntegral.integral_interval_sub_left h1 h2]
  ring_nf

/-! ### The race between independent processes -/

/-- `Λ(T, t] = ∫_T^t λ`. -/
noncomputable def cumInt (lam : ℝ → ℝ) (T t : ℝ) : ℝ :=
  ∫ s in T..t, lam s

lemma hasDerivAt_cumInt {lam : ℝ → ℝ} (hlam : Continuous lam) (T s : ℝ) :
    HasDerivAt (cumInt lam T) (lam s) s :=
  (hlam.integral_hasStrictDerivAt T s).hasDerivAt

lemma continuous_cumInt {lam : ℝ → ℝ} (hlam : Continuous lam) (T : ℝ) :
    Continuous (cumInt lam T) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_cumInt hlam T s).continuousAt

@[simp] lemma cumInt_self (lam : ℝ → ℝ) (T : ℝ) : cumInt lam T T = 0 := by
  simp [cumInt]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The density at time `s` of "the next point after `T` comes from process `j`, at time `s`":
`a_j λ(s) e^{−a_j Λ(s)} ∏_{k ≠ j} e^{−a_k Λ(s)}`. -/
noncomputable def raceDensity (a : ι → ℝ) (lam : ℝ → ℝ) (T : ℝ) (j : ι) (s : ℝ) : ℝ :=
  a j * lam s * exp (-(a j * cumInt lam T s)) *
    ∏ k ∈ univ.erase j, exp (-(a k * cumInt lam T s))

/-- The race density is `a_j λ(s) e^{−AΛ(s)}`, `A = ∑ a_k` (superposition). -/
lemma raceDensity_eq (a : ι → ℝ) (lam : ℝ → ℝ) (T : ℝ) (j : ι) (s : ℝ) :
    raceDensity a lam T j s = a j * lam s * exp (-((∑ k, a k) * cumInt lam T s)) := by
  have h : exp (-(a j * cumInt lam T s)) * ∏ k ∈ univ.erase j, exp (-(a k * cumInt lam T s)) =
      exp (-((∑ k, a k) * cumInt lam T s)) := by
    rw [mul_prod_erase univ (fun k => exp (-(a k * cumInt lam T s))) (mem_univ j),
      ← Real.exp_sum]
    congr 1
    rw [sum_mul, ← sum_neg_distrib]
  rw [raceDensity, mul_assoc, h]

/-- The antiderivative `−(a_j/A) e^{−AΛ(s)}` of the race density. -/
lemma hasDerivAt_race {lam : ℝ → ℝ} (hlam : Continuous lam) (a : ι → ℝ) (hA : ∑ k, a k ≠ 0)
    (T : ℝ) (j : ι) (s : ℝ) :
    HasDerivAt (fun s => -(a j / ∑ k, a k) * exp (-((∑ k, a k) * cumInt lam T s)))
      (raceDensity a lam T j s) s := by
  rw [raceDensity_eq]
  have h := (((hasDerivAt_cumInt hlam T s).const_mul (∑ k, a k)).neg.exp).const_mul
    (-(a j / ∑ k, a k))
  simp only [Pi.neg_apply] at h
  convert h using 1
  field_simp

lemma continuous_raceDensity {lam : ℝ → ℝ} (hlam : Continuous lam) (a : ι → ℝ) (T : ℝ)
    (j : ι) : Continuous (raceDensity a lam T j) := by
  have h : raceDensity a lam T j =
      fun s => a j * lam s * exp (-((∑ k, a k) * cumInt lam T s)) :=
    funext (raceDensity_eq a lam T j)
  rw [h]
  have hc := continuous_cumInt hlam T
  fun_prop

/-- **The race integral.** The next point after `T` comes from process `j` and falls in
`(T, t]` with probability `∫_T^t raceDensity = (a_j/A)(1 − e^{−AΛ(t)})`. -/
theorem race_integral {lam : ℝ → ℝ} (hlam : Continuous lam) (a : ι → ℝ) (hA : ∑ k, a k ≠ 0)
    (T : ℝ) (j : ι) (t : ℝ) :
    ∫ s in T..t, raceDensity a lam T j s =
      a j / (∑ k, a k) * (1 - exp (-((∑ k, a k) * cumInt lam T t))) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_race hlam a hA T j s)
    ((continuous_raceDensity hlam a T j).intervalIntegrable _ _)]
  simp only [cumInt_self, mul_zero, neg_zero, exp_zero, mul_one]
  ring

lemma raceDensity_nonneg {lam : ℝ → ℝ} (hnn : ∀ s, 0 ≤ lam s) {a : ι → ℝ} (ha : ∀ k, 0 ≤ a k)
    (T : ℝ) (j : ι) (s : ℝ) : 0 ≤ raceDensity a lam T j s := by
  rw [raceDensity_eq]
  exact mul_nonneg (mul_nonneg (ha j) (hnn s)) (exp_pos _).le

/-- The improper race integral when `Λ(t) → L`:
`∫_{(T, ∞)} raceDensity = (a_j/A)(1 − e^{−AL})`. -/
theorem race_integral_Ioi_of_tendsto {lam : ℝ → ℝ} (hlam : Continuous lam)
    (hnn : ∀ s, 0 ≤ lam s) {a : ι → ℝ} (ha : ∀ k, 0 ≤ a k) (hA : 0 < ∑ k, a k) (T : ℝ)
    {L : ℝ} (hL : Tendsto (cumInt lam T) atTop (𝓝 L)) (j : ι) :
    ∫ s in Ioi T, raceDensity a lam T j s =
      a j / (∑ k, a k) * (1 - exp (-((∑ k, a k) * L))) := by
  set F : ℝ → ℝ := fun s => -(a j / ∑ k, a k) * exp (-((∑ k, a k) * cumInt lam T s)) with hF
  have hFc : Continuous F := by
    have hc := continuous_cumInt hlam T
    rw [hF]; fun_prop
  have hlim : Tendsto F atTop (𝓝 (-(a j / ∑ k, a k) * exp (-((∑ k, a k) * L)))) := by
    have h1 : Tendsto (fun s => -((∑ k, a k) * cumInt lam T s)) atTop
        (𝓝 (-((∑ k, a k) * L))) := (hL.const_mul _).neg
    exact ((continuous_exp.tendsto _).comp h1).const_mul _
  have hderiv : ∀ s ∈ Ioi T, HasDerivAt F (raceDensity a lam T j s) s :=
    fun s _ => hasDerivAt_race hlam a hA.ne' T j s
  have hint : IntegrableOn (raceDensity a lam T j) (Ioi T) :=
    integrableOn_Ioi_deriv_of_nonneg hFc.continuousWithinAt hderiv
      (fun s _ => raceDensity_nonneg hnn ha T j s) hlim
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hFc.continuousWithinAt hderiv hint hlim]
  simp only [hF, cumInt_self, mul_zero, neg_zero, exp_zero, mul_one]
  ring

/-- The improper race integral when `Λ(t) → ∞`: `∫_{(T, ∞)} raceDensity = a_j/A`. -/
theorem race_integral_Ioi_of_tendsto_top {lam : ℝ → ℝ} (hlam : Continuous lam)
    (hnn : ∀ s, 0 ≤ lam s) {a : ι → ℝ} (ha : ∀ k, 0 ≤ a k) (hA : 0 < ∑ k, a k) (T : ℝ)
    (hΛ : Tendsto (cumInt lam T) atTop atTop) (j : ι) :
    ∫ s in Ioi T, raceDensity a lam T j s = a j / ∑ k, a k := by
  set F : ℝ → ℝ := fun s => -(a j / ∑ k, a k) * exp (-((∑ k, a k) * cumInt lam T s)) with hF
  have hFc : Continuous F := by
    have hc := continuous_cumInt hlam T
    rw [hF]; fun_prop
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun s => -((∑ k, a k) * cumInt lam T s)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (hΛ.const_mul_atTop hA)
    have h2 := (tendsto_exp_atBot.comp h1).const_mul (-(a j / ∑ k, a k))
    rwa [mul_zero] at h2
  have hderiv : ∀ s ∈ Ioi T, HasDerivAt F (raceDensity a lam T j s) s :=
    fun s _ => hasDerivAt_race hlam a hA.ne' T j s
  have hint : IntegrableOn (raceDensity a lam T j) (Ioi T) :=
    integrableOn_Ioi_deriv_of_nonneg hFc.continuousWithinAt hderiv
      (fun s _ => raceDensity_nonneg hnn ha T j s) hlim
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hFc.continuousWithinAt hderiv hint hlim]
  simp only [hF, cumInt_self, mul_zero, neg_zero, exp_zero, mul_one]
  ring

/-- **Theorem 4.1** (with `Λ(T, ∞) = ∞`). For independent inhomogeneous Poisson processes with
intensities `ρ_k e^{δ_k} λ(t)`, the next point after `T` comes from process `j` with probability
`σ_ρ(δ)_j = ρ_j e^{δ_j} / ∑_k ρ_k e^{δ_k}` (eq. (16)). Lemma A.3 is the case of two processes. -/
theorem integral_raceDensity_eq_softmaxρ {lam : ℝ → ℝ} (hlam : Continuous lam) (hnn : ∀ s,
    0 ≤ lam s) {ρ : ι → ℝ}
    (hρ : ∀ k, 0 ≤ ρ k) (δ : ι → ℝ) (hZ : 0 < ∑ k, ρ k * exp (δ k)) (T : ℝ)
    (hΛ : Tendsto (cumInt lam T) atTop atTop) (j : ι) :
    ∫ s in Ioi T, raceDensity (fun k => ρ k * exp (δ k)) lam T j s = softmaxρ ρ δ j :=
  race_integral_Ioi_of_tendsto_top hlam hnn (fun k => mul_nonneg (hρ k) (exp_pos _).le) hZ T
    hΛ j

/-- **Theorem 4.1, conditional form.** Given that some process has a point in `(T, t]`, the
first point has mark `j` with probability `a_j/A`, for every continuous intensity shape `λ` and
every horizon `t` with `Λ(T, t] > 0`. -/
theorem integral_raceDensity_div_sum_eq {lam : ℝ → ℝ} (hlam : Continuous lam) {a : ι → ℝ}
    (hA : 0 < ∑ k, a k) (T t : ℝ) (ht : 0 < cumInt lam T t) (j : ι) :
    (∫ s in T..t, raceDensity a lam T j s) / ∑ k, ∫ s in T..t, raceDensity a lam T k s =
      a j / ∑ k, a k := by
  simp_rw [race_integral hlam a hA.ne' T _ t]
  rw [← sum_mul, ← sum_div, div_self hA.ne', one_mul]
  have hpos : 0 < 1 - exp (-((∑ k, a k) * cumInt lam T t)) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact mul_pos hA ht
  rw [mul_div_assoc, div_self hpos.ne', mul_one]

/-! ### Lemma A.3 needs `Λ(T, ∞) = ∞` -/

lemma cumInt_exp_neg (t : ℝ) : cumInt (fun s => exp (-s)) 0 t = 1 - exp (-t) := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s => -exp (-s)) (exp (-s)) s := by
    intro s _
    have := ((hasDerivAt_neg s).exp).neg
    convert this using 1
    ring
  rw [cumInt, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
  simp only [neg_zero, exp_zero]
  ring

/-- **Lemma A.3 is false without `Λ(T, ∞) = ∞`.** With `λ(t) = e^{−t}`, `T = 0` and two
processes of equal intensity (`δ₀ = δ₁`), the next point comes from process 1 with probability
`(1 − e^{−2})/2 ≈ 0.432`, not `e^{δ₁}/(e^{δ₀} + e^{δ₁}) = 1/2`: with probability `e^{−2}` there
is no next point. -/
theorem raceDensity_finite_mass_counterexample :
    ∫ s in Ioi 0, raceDensity (fun _ : Fin 2 => (1 : ℝ)) (fun s => exp (-s)) 0 1 s =
        (1 - exp (-2)) / 2 ∧
      (1 - exp (-2)) / 2 < (1 : ℝ) / ∑ _k : Fin 2, (1 : ℝ) := by
  have hlam : Continuous fun s : ℝ => exp (-s) := continuous_exp.comp continuous_neg
  have hL : Tendsto (cumInt (fun s => exp (-s)) 0) atTop (𝓝 1) := by
    have h : cumInt (fun s => exp (-s)) 0 = fun t => 1 - exp (-t) := funext cumInt_exp_neg
    rw [h]
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_sub 1
  have hval := race_integral_Ioi_of_tendsto hlam (fun s => (exp_pos _).le)
    (a := fun _ : Fin 2 => (1 : ℝ)) (fun _ => zero_le_one) (by simp) 0 hL 1
  refine ⟨?_, ?_⟩
  · rw [hval]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    ring
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    have : 0 < exp (-2 : ℝ) := exp_pos _
    linarith

end LindonMalek
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonMalek

@[deprecated (since := "2026-12-13")] alias thm_4_1 := integral_raceDensity_eq_softmaxρ
@[deprecated (since := "2026-12-13")] alias thm_4_1_conditional := integral_raceDensity_div_sum_eq

end ExperimentLib.LindonMalek

namespace ExperimentLib.LindonMalek

@[deprecated (since := "2026-12-13")] alias lemma_A_2 := mul_exp_div_exp_eq
@[deprecated (since := "2026-12-13")]
alias lemma_A_3_counterexample := raceDensity_finite_mass_counterexample

end ExperimentLib.LindonMalek
