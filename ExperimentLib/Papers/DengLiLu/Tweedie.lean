/-
Tweedie's formula, Eq. (2) of Deng, Li & Lu (arXiv:1910.03788v2), for any finite prior measure:

  `E(μ | Δ) = Δ + v l'(Δ)`,   `Var(μ | Δ) = v {1 + v l''(Δ)}`,

where `l = log marg` is the marginal log-likelihood and `v = σ²/N`. The derivatives pass under the
integral because `φ(Δ; μ, v)` and its first two `Δ`-derivatives are bounded uniformly in `μ` and
`Δ` (`Model.lean`), so any finite prior dominates them.

Corollary (§4.2): if the marginal is log-concave at `Δ` (`l''(Δ) ≤ 0`), then `Var(μ | Δ) ≤ v`,
the "variance reduction" claim. The step "a log-concave prior gives a log-concave marginal"
(Prékopa's theorem), cited by the paper, is proved in `Prekopa.lean`.

Corollary (§4.3): `E(μ | Δ) ≤ Δ` exactly when `l'(Δ) ≤ 0`. That is the hypothesis the paper's
"because of log-concavity, `E(μ | Δ, H₁) ≤ Δ`" needs; log-concavity of the prior does not give it.
-/
module

public import ExperimentLib.Papers.DengLiLu.Model
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace ExperimentLib
namespace DengLiLu

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- `∂/∂Δ φ(Δ; μ, v) = (μ − Δ)/v ⋅ φ(Δ; μ, v)`. -/
noncomputable def like1 (v : ℝ≥0) (μ Δ : ℝ) : ℝ := (μ - Δ) / v * like v μ Δ

/-- `∂²/∂Δ² φ(Δ; μ, v) = ((μ − Δ)²/v² − 1/v) φ(Δ; μ, v)`. -/
noncomputable def like2 (v : ℝ≥0) (μ Δ : ℝ) : ℝ := ((μ - Δ) ^ 2 / v ^ 2 - 1 / v) * like v μ Δ

lemma hasDerivAt_like (v : ℝ≥0) (μ x : ℝ) :
    HasDerivAt (fun Δ ↦ like v μ Δ) (like1 v μ x) x := by
  have hg : HasDerivAt (fun Δ : ℝ ↦ -(Δ - μ) ^ 2 / (2 * v)) (-(2 * (x - μ)) / (2 * v)) x := by
    have := (((hasDerivAt_id x).sub_const μ).pow 2).neg.div_const (2 * (v : ℝ))
    simp only [id] at this
    convert this using 1; norm_num
  have := (hg.exp).const_mul (c0 v)
  unfold like1
  rw [show (fun Δ ↦ like v μ Δ) = fun Δ ↦ c0 v * rexp (-(Δ - μ) ^ 2 / (2 * v)) from rfl]
  convert this using 1
  rw [like_eq_c0]
  by_cases hv : (v : ℝ) = 0
  · simp [hv]
  · field_simp; ring

lemma hasDerivAt_like1 (v : ℝ≥0) (μ x : ℝ) :
    HasDerivAt (fun Δ ↦ like1 v μ Δ) (like2 v μ x) x := by
  have h1 : HasDerivAt (fun Δ : ℝ ↦ (μ - Δ) / v) (-1 / v) x := by
    exact ((hasDerivAt_id x).const_sub μ).div_const (v : ℝ)
  have := h1.mul (hasDerivAt_like v μ x)
  unfold like1 like2
  convert this using 1
  unfold like1
  by_cases hv : (v : ℝ) = 0
  · simp [hv]
  · field_simp; ring

lemma abs_like1_le {v : ℝ≥0} (hv : v ≠ 0) (μ x : ℝ) :
    |like1 v μ x| ≤ c0 v * (1 + 2 * v) / v := by
  have hv' : (0 : ℝ) < v := by positivity
  unfold like1
  rw [abs_mul, abs_div, abs_of_pos hv', abs_of_nonneg (like_nonneg _ _ _), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (abs_sub_mul_like_le hv μ x) hv'.le

lemma abs_like2_le {v : ℝ≥0} (hv : v ≠ 0) (μ x : ℝ) :
    |like2 v μ x| ≤ c0 v * (2 * v) / v ^ 2 + c0 v / v := by
  have hv' : (0 : ℝ) < v := by positivity
  have hl := like_nonneg v μ x
  unfold like2
  rw [sub_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (sq_sub_mul_like_le hv μ x) (by positivity)
  · rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (like_le v μ x) hv'.le

/-- `marg'`, the first derivative of the marginal density. -/
noncomputable def margD1 (P : Measure ℝ) (v : ℝ≥0) (Δ : ℝ) : ℝ := ∫ μ, like1 v μ Δ ∂P

/-- `marg''`, the second derivative of the marginal density. -/
noncomputable def margD2 (P : Measure ℝ) (v : ℝ≥0) (Δ : ℝ) : ℝ := ∫ μ, like2 v μ Δ ∂P

variable {P : Measure ℝ} [IsFiniteMeasure P] {v : ℝ≥0}

@[fun_prop] lemma continuous_like1_left (v : ℝ≥0) (Δ : ℝ) : Continuous fun μ ↦ like1 v μ Δ := by
  unfold like1; fun_prop

@[fun_prop] lemma continuous_like2_left (v : ℝ≥0) (Δ : ℝ) : Continuous fun μ ↦ like2 v μ Δ := by
  unfold like2; fun_prop

lemma hasDerivAt_marg (hv : v ≠ 0) (x : ℝ) : HasDerivAt (marg P v) (margD1 P v x) x := by
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (x₀ := x)
    (F := fun Δ μ ↦ like v μ Δ) (F' := fun Δ μ ↦ like1 v μ Δ) (s := Set.univ)
    (bound := fun _ ↦ c0 v * (1 + 2 * v) / v) Filter.univ_mem
    (Filter.Eventually.of_forall fun _ ↦ by fun_prop) (integrable_like v x) (by fun_prop)
    (ae_of_all _ fun μ Δ _ ↦ by rw [Real.norm_eq_abs]; exact abs_like1_le hv μ Δ)
    (integrable_const _) (ae_of_all _ fun μ Δ _ ↦ hasDerivAt_like v μ Δ)
  exact this.2

lemma integrable_like1 (hv : v ≠ 0) (x : ℝ) : Integrable (fun μ ↦ like1 v μ x) P :=
  Integrable.of_bound (by fun_prop) _ (ae_of_all _ fun μ ↦ by
    rw [Real.norm_eq_abs]; exact abs_like1_le hv μ x)

lemma hasDerivAt_margD1 (hv : v ≠ 0) (x : ℝ) : HasDerivAt (margD1 P v) (margD2 P v x) x := by
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (x₀ := x)
    (F := fun Δ μ ↦ like1 v μ Δ) (F' := fun Δ μ ↦ like2 v μ Δ) (s := Set.univ)
    (bound := fun _ ↦ c0 v * (2 * v) / v ^ 2 + c0 v / v) Filter.univ_mem
    (Filter.Eventually.of_forall fun _ ↦ by fun_prop) (integrable_like1 hv x) (by fun_prop)
    (ae_of_all _ fun μ Δ _ ↦ by rw [Real.norm_eq_abs]; exact abs_like2_le hv μ Δ)
    (integrable_const _) (ae_of_all _ fun μ Δ _ ↦ hasDerivAt_like1 v μ Δ)
  exact this.2

lemma margD1_eq (hv : v ≠ 0) (x : ℝ) :
    margD1 P v x = ((∫ μ, μ * like v μ x ∂P) - x * marg P v x) / v := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  unfold margD1 like1 marg
  rw [← integral_const_mul, ← integral_sub (integrable_id_mul_like hv x)
    ((integrable_like v x).const_mul x), ← integral_div]
  congr 1; ext μ; field_simp

lemma margD2_eq (hv : v ≠ 0) (x : ℝ) :
    margD2 P v x = (∫ μ, (μ - x) ^ 2 * like v μ x ∂P) / v ^ 2 - marg P v x / v := by
  unfold margD2 like2 marg
  rw [← integral_div, ← integral_div, ← integral_sub
    ((integrable_sq_sub_mul_like hv x x).div_const _)
    ((integrable_like v x).div_const _)]
  congr 1; ext μ; ring

/-- Eq. (2), first half (Tweedie's formula): `E(μ | Δ) = Δ + v l'(Δ)`. -/
theorem tweedie_mean [NeZero P] (hv : v ≠ 0) (x : ℝ) :
    postMean P v x = x + v * deriv (fun y ↦ Real.log (marg P v y)) x := by
  have hm := (marg_pos (P := P) hv x).ne'
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [((hasDerivAt_marg (P := P) hv x).log hm).deriv, margD1_eq hv]
  unfold postMean postE
  field_simp
  ring

lemma deriv_log_marg [NeZero P] (hv : v ≠ 0) :
    deriv (fun y ↦ Real.log (marg P v y)) = fun y ↦ margD1 P v y / marg P v y := by
  ext y
  exact ((hasDerivAt_marg (P := P) hv y).log (marg_pos hv y).ne').deriv

/-- Eq. (2), second half: `Var(μ | Δ) = v {1 + v l''(Δ)}`. -/
theorem tweedie_var [NeZero P] (hv : v ≠ 0) (x : ℝ) :
    postVar P v x = v * (1 + v * deriv (deriv fun y ↦ Real.log (marg P v y)) x) := by
  have hm := (marg_pos (P := P) hv x).ne'
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [deriv_log_marg hv,
    show (fun y ↦ margD1 P v y / marg P v y) = margD1 P v / marg P v from rfl,
    ((hasDerivAt_margD1 (P := P) hv x).div (hasDerivAt_marg hv x) hm).deriv,
    margD2_eq hv, margD1_eq hv, postVar_eq hv hm]
  have hS2 : (∫ μ, (μ - x) ^ 2 * like v μ x ∂P)
      = (∫ μ, μ ^ 2 * like v μ x ∂P) - 2 * x * (∫ μ, μ * like v μ x ∂P) + x ^ 2 * marg P v x := by
    have hI2 : Integrable (fun μ ↦ μ ^ 2 * like v μ x) P := by
      simpa using integrable_sq_sub_mul_like (P := P) hv x 0
    have hI1 := (integrable_id_mul_like (P := P) hv x).const_mul (2 * x)
    have hI0 := (integrable_like (P := P) v x).const_mul (x ^ 2)
    have e : (fun μ ↦ (μ - x) ^ 2 * like v μ x)
        = fun μ ↦ (μ ^ 2 * like v μ x - 2 * x * (μ * like v μ x)) + x ^ 2 * like v μ x := by
      ext μ; ring
    rw [e, integral_add (f := fun μ ↦ μ ^ 2 * like v μ x - 2 * x * (μ * like v μ x))
      (hI2.sub hI1) hI0, integral_sub hI2 hI1, integral_const_mul, integral_const_mul, marg]
  rw [hS2]
  unfold postMean postE
  field_simp
  ring

/-- §4.2: if the marginal log-likelihood is concave at `Δ` (`l''(Δ) ≤ 0`), the posterior variance
is at most the unadjusted variance `v = σ²/N`. -/
theorem postVar_le_of_logConcave [NeZero P] (hv : v ≠ 0) (x : ℝ)
    (hl : deriv (deriv fun y ↦ Real.log (marg P v y)) x ≤ 0) :
    postVar P v x ≤ v := by
  rw [tweedie_var hv]
  have h0 : (0 : ℝ) ≤ v := v.2
  have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0 h0) hl
  nlinarith

/-- §4.2, strict form: if `l''(Δ) < 0`, the posterior variance is smaller than `v = σ²/N`. -/
theorem postVar_lt_of_deriv2_neg [NeZero P] (hv : v ≠ 0) (x : ℝ)
    (hl : deriv (deriv fun y ↦ Real.log (marg P v y)) x < 0) :
    postVar P v x < v := by
  have hv' : (0 : ℝ) < v := by positivity
  rw [tweedie_var hv]
  have := mul_neg_of_pos_of_neg (mul_pos hv' hv') hl
  nlinarith

/-- §4.3, the hypothesis the mean bound needs: if the marginal log-likelihood is non-increasing at
`Δ` (`l'(Δ) ≤ 0`), then `E(μ | Δ) ≤ Δ`. It holds at every `Δ ≥ 0` for a prior that is log-concave
and symmetric about zero (`deriv_log_marg_nonpos_of_symmetric`); log-concavity alone does not give
it (`postMean_gt_of_shifted`). -/
theorem postMean_le_of_deriv_nonpos [NeZero P] (hv : v ≠ 0) (x : ℝ)
    (hl : deriv (fun y ↦ Real.log (marg P v y)) x ≤ 0) :
    postMean P v x ≤ x := by
  rw [tweedie_mean hv]
  have h0 : (0 : ℝ) ≤ v := v.2
  have := mul_nonpos_of_nonneg_of_nonpos h0 hl
  linarith

/-- The converse direction: `E(μ | Δ) ≤ Δ` forces `l'(Δ) ≤ 0`, so the condition is exact. -/
theorem postMean_le_iff_deriv_nonpos [NeZero P] (hv : v ≠ 0) (x : ℝ) :
    postMean P v x ≤ x ↔ deriv (fun y ↦ Real.log (marg P v y)) x ≤ 0 := by
  have hv' : (0 : ℝ) < v := by positivity
  rw [tweedie_mean hv]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have := mul_pos hv' hc
    linarith
  · intro hl
    have := mul_nonpos_of_nonneg_of_nonpos hv'.le hl
    linarith

end DengLiLu
end ExperimentLib
