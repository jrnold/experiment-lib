/-
Symmetric log-concave alternatives in §4.3 of Deng, Li & Lu (arXiv:1910.03788v2).

The paper takes the alternative `H₁` to be log-concave and says that "because of log-concavity",
`E(μ | Δ, H₁) ≤ Δ` and `Var(μ | Δ, H₁) ≤ σ²/N` for positive `Δ`. Log-concavity gives the variance
half only (`postVar_le_of_isLogConcaveMeasure`). The mean half, and with it the inequality of
Eq. (12), fails for the log-concave alternative `Normal(2, 1)` (`logConcave_mean_counterexample`,
`eq12_counterexample`).

With symmetry about zero added, everything holds with no hypothesis on the posterior:
* `postMean_mem_of_symmetric`: `0 ≤ E(μ | Δ, H₁) ≤ Δ` and `Var(μ | Δ, H₁) ≤ v` for `Δ ≥ 0`. The
  marginal is even and log-concave, so `l = log marg` is concave with `l'(0) = 0`, `l'(Δ) ≤ 0` for
  `Δ ≥ 0`, and Tweedie's formula gives the upper bound; pairing `μ` with `−μ` gives the lower one.
* `postMean_symmetric_mixture_le`: Eq. (12), `E(μ | Δ) ≤ P(H₁ | Δ) Δ`.
* `postVar_symmetric_mixture_le`: Eq. (13) with `P(H₁ | Δ)` in place of its cube.
-/
module

public import ExperimentLib.Papers.DengLiLu.ColdStart
public import ExperimentLib.Papers.DengLiLu.Prekopa
public import PaperLib.Statistics.Survival.LogConcaveOrder

@[expose] public section

namespace ExperimentLib
namespace DengLiLu

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

/-- A Gaussian centred at zero is symmetric about zero. -/
instance isNegInvariant_gaussianReal (τ : ℝ≥0) : (gaussianReal 0 τ).IsNegInvariant :=
  ⟨by
    have h := gaussianReal_map_neg (μ := 0) (v := τ)
    rw [neg_zero] at h
    exact h⟩

section Symmetric

variable {P : Measure ℝ} {v : ℝ≥0}

lemma like_neg_neg (v : ℝ≥0) (μ x : ℝ) : like v (-μ) (-x) = like v μ x := by
  unfold like; congr 2; ring

/-- The marginal density under a symmetric prior is even. -/
lemma marg_neg [P.IsNegInvariant] (v : ℝ≥0) (x : ℝ) : marg P v (-x) = marg P v x := by
  unfold marg
  rw [← integral_neg_eq_self (fun μ ↦ like v μ (-x)) P]
  simp only [like_neg_neg]

variable [IsFiniteMeasure P] [NeZero P]

/-- For a symmetric prior with the Prékopa–Leindler property, `l'(Δ) ≤ 0` at every `Δ ≥ 0`. -/
theorem deriv_log_marg_nonpos_of_symmetric [P.IsNegInvariant] (hv : v ≠ 0)
    (hP : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.HasPrekopaLeindler θ) {x : ℝ} (hx : 0 ≤ x) :
    deriv (fun y ↦ Real.log (marg P v y)) x ≤ 0 := by
  have hd : ∀ y ∈ Set.univ, DifferentiableAt ℝ (fun y ↦ Real.log (marg P v y)) y :=
    fun y _ ↦ ((hasDerivAt_marg (P := P) hv y).log (marg_pos hv y).ne').differentiableAt
  have hanti := ConcaveOn.antitoneOn_deriv (concaveOn_log_marg hv hP) hd
  have h0 : deriv (fun y ↦ Real.log (marg P v y)) 0 = 0 := by
    have h := deriv_comp_neg (fun y ↦ Real.log (marg P v y)) 0
    simp only [marg_neg, neg_zero] at h
    linarith
  rw [← h0]
  exact hanti trivial trivial hx

/-- For a symmetric prior the posterior mean is nonnegative at every `Δ ≥ 0`. -/
theorem postMean_nonneg_of_symmetric [P.IsNegInvariant] (hv : v ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ postMean P v x := by
  have hI := integrable_id_mul_like (P := P) hv x
  have hneg := integral_neg_eq_self (fun μ ↦ μ * like v μ x) P
  have hI' : Integrable (fun μ ↦ -μ * like v (-μ) x) P := hI.comp_neg
  have hsum : 0 ≤ ∫ μ, (μ * like v μ x + -μ * like v (-μ) x) ∂P := by
    refine integral_nonneg fun μ ↦ ?_
    have hv' : (0 : ℝ) < v := by positivity
    have hle : ∀ a b : ℝ, (x - a) ^ 2 ≤ (x - b) ^ 2 → like v b x ≤ like v a x := fun a b h ↦ by
      simp only [like_eq_c0]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (c0_nonneg v)
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    change 0 ≤ μ * like v μ x + -μ * like v (-μ) x
    rcases le_total 0 μ with h | h
    · have := hle μ (-μ) (by nlinarith [mul_nonneg h hx])
      nlinarith
    · have := hle (-μ) μ (by nlinarith [mul_nonneg (neg_nonneg.2 h) hx])
      nlinarith
  rw [integral_add hI hI'] at hsum
  unfold postMean postE
  exact div_nonneg (by linarith) (marg_pos hv x).le

end Symmetric

/-- **§4.3, repaired.** If the alternative is log-concave and symmetric about zero, then for every
`Δ ≥ 0`, `0 ≤ E(μ | Δ, H₁) ≤ Δ` and `Var(μ | Δ, H₁) ≤ v`. -/
theorem postMean_mem_of_symmetric {Q : Measure ℝ} (hQ : IsLogConcaveMeasure Q)
    [Q.IsNegInvariant] {v : ℝ≥0} (hv : v ≠ 0) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 ≤ postMean Q v Δ ∧ postMean Q v Δ ≤ Δ ∧ postVar Q v Δ ≤ v := by
  have : IsProbabilityMeasure Q := hQ.1
  exact ⟨postMean_nonneg_of_symmetric hv hΔ,
    postMean_le_of_deriv_nonpos hv Δ (deriv_log_marg_nonpos_of_symmetric hv
      (fun _ h0 h1 ↦ hasPrekopaLeindler_of_isLogConcaveMeasure hQ h0 h1) hΔ),
    postVar_le_of_isLogConcaveMeasure hQ hv Δ⟩

/-- **Eq. (12), repaired.** For the prior `a • δ₀ + b • Q` with `Q` log-concave and symmetric about
zero, `E(μ | Δ) ≤ P(H₁ | Δ) Δ` at every `Δ ≥ 0`. -/
theorem postMean_symmetric_mixture_le {Q : Measure ℝ} (hQ : IsLogConcaveMeasure Q)
    [Q.IsNegInvariant] {v : ℝ≥0} (hv : v ≠ 0) (a b : ℝ≥0) (hab : 0 < (a : ℝ) + b) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) :
    postMean (a • Measure.dirac 0 + b • Q) v Δ ≤ postWeight a b (Measure.dirac 0) Q v Δ * Δ := by
  have : IsProbabilityMeasure Q := hQ.1
  exact postMean_null_mixture_le hv a b hab (postMean_mem_of_symmetric hQ hv hΔ).2.1

/-- **Eq. (13), repaired.** For the prior `a • δ₀ + b • Q` with `Q` log-concave and symmetric about
zero, `Var(μ | Δ) ≤ w v + w(1 − w) Δ²` at every `Δ ≥ 0`, with `w = P(H₁ | Δ)`. -/
theorem postVar_symmetric_mixture_le {Q : Measure ℝ} (hQ : IsLogConcaveMeasure Q)
    [Q.IsNegInvariant] {v : ℝ≥0} (hv : v ≠ 0) (a b : ℝ≥0) (hab : 0 < (a : ℝ) + b) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) :
    postVar (a • Measure.dirac 0 + b • Q) v Δ
      ≤ postWeight a b (Measure.dirac 0) Q v Δ * v
        + postWeight a b (Measure.dirac 0) Q v Δ * (1 - postWeight a b (Measure.dirac 0) Q v Δ)
          * Δ ^ 2 := by
  have : IsProbabilityMeasure Q := hQ.1
  obtain ⟨h0, h1, hV⟩ := postMean_mem_of_symmetric hQ hv hΔ
  exact postVar_null_mixture_le hv a b hab hV (pow_le_pow_left₀ h0 h1 2)

/-- §4.3, counterexample: `Normal(2, 1)` is log-concave, and with `v = 1` and `Δ = 1` its posterior
mean is `3/2 > Δ`. -/
theorem logConcave_mean_counterexample :
    IsLogConcaveMeasure (gaussianReal 2 1) ∧
      postMean (gaussianReal 2 1) 1 1 = 3 / 2 ∧ (1 : ℝ) < postMean (gaussianReal 2 1) 1 1 :=
  ⟨isLogConcaveMeasure_gaussianReal one_ne_zero, postMean_gt_of_shifted⟩

/-- **Eq. (12), counterexample.** The inequality `E(μ | Δ) ≤ P(H₁ | Δ) Δ` fails at `v = 1`, `Δ = 1`
for the log-concave alternative `Normal(2, 1)`, whatever the prior weights `a ≥ 0` on the null and
`b > 0` on the alternative: `E(μ | Δ) = (3/2) P(H₁ | Δ)` and `P(H₁ | Δ) > 0`. -/
theorem eq12_counterexample (a b : ℝ≥0) (hb : b ≠ 0) :
    IsLogConcaveMeasure (gaussianReal 2 1) ∧
      postMean (a • Measure.dirac 0 + b • gaussianReal 2 1) 1 1
        = 3 / 2 * postWeight a b (Measure.dirac 0) (gaussianReal 2 1) 1 1 ∧
      postWeight a b (Measure.dirac 0) (gaussianReal 2 1) 1 1 * 1
        < postMean (a • Measure.dirac 0 + b • gaussianReal 2 1) 1 1 := by
  have hb' : (0 : ℝ) < b := by positivity
  have hab : 0 < (a : ℝ) + b := by positivity
  have hw : 0 < postWeight a b (Measure.dirac 0) (gaussianReal 2 1) 1 1 := by
    have m0 : 0 < marg (Measure.dirac (0 : ℝ)) 1 1 := marg_pos one_ne_zero 1
    have m1 : 0 < marg (gaussianReal 2 1) 1 1 := marg_pos one_ne_zero 1
    unfold postWeight
    positivity
  have h : postMean (a • Measure.dirac 0 + b • gaussianReal 2 1) 1 1
      = 3 / 2 * postWeight a b (Measure.dirac 0) (gaussianReal 2 1) 1 1 := by
    rw [postMean_null_mixture one_ne_zero a b hab, postMean_gt_of_shifted.1]; ring
  exact ⟨isLogConcaveMeasure_gaussianReal one_ne_zero, h, by rw [h]; linarith⟩

end DengLiLu
end ExperimentLib
