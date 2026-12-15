/-
Kojevnikov, Marmer & Song (2021), arXiv:1903.01059v6: real-variable tools for the covariance
inequalities of their Appendix A (censoring, tail bounds, weighted AM–GM, the choice of the
censoring level).
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Censoring and truncation levels

* `censor K x = (−K) ∨ (K ∧ x)`: the paper's censoring function `φ_K` (eq. A.3).
* `abs_sub_censor_le`: `|x − φ_K(x)| ≤ |x|^q K^{1−q}` for `q ≥ 1` (a Markov-type tail bound).
* `young2`, `young3`, `young4`: weighted AM–GM for products `a^{p−r} b c ⋯` of `r + 1` factors,
  the step that replaces Hölder's inequality in the covariance inequalities.
* `le_of_forall_trunc`: if `x ≤ a K^r θ + b K^{r−p}` for every `K ≥ 1`, then
  `x ≤ (a (1 ∨ θ) + b) (θ ∧ 1)^{1 − r/p}`. This is the paper's choice `K = θ^{−1/p}`, and it
  produces the `θ̄ · θ̲^{1 − r/p}` shape of Theorem A.1.
-/

@[expose] public section
noncomputable section

open Real Filter
open scoped Topology

namespace ExperimentLib
namespace KMS

/-- The censoring function `φ_K(x) = (−K) ∨ (K ∧ x)` (KMS eq. A.3). -/
def censor (K x : ℝ) : ℝ := max (-K) (min K x)

lemma abs_censor_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |censor K x| ≤ K := by
  unfold censor; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma abs_censor_le_abs {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |censor K x| ≤ |x| := by
  unfold censor; rw [abs_le]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; constructor
    · exact (neg_nonpos.mpr hx).trans ((le_min hK hx).trans (le_max_right _ _))
    · exact max_le (by linarith) (min_le_right _ _)
  · rw [abs_of_nonpos hx]; constructor
    · simp only [neg_neg]; exact le_max_of_le_right (le_min (by linarith) le_rfl)
    · exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))

lemma abs_censor_sub_censor_le (K x y : ℝ) : |censor K x - censor K y| ≤ |x - y| := by
  unfold censor
  rw [abs_le]
  have h1 := le_abs_self (x - y); have h2 := neg_abs_le (x - y)
  rcases max_cases (-K) (min K x) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
  rcases max_cases (-K) (min K y) with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
  rcases min_cases K x with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
  rcases min_cases K y with ⟨hd, _⟩ | ⟨hd, _⟩ <;>
  · rw [ha, hb]
    constructor <;> linarith

lemma censor_eq_self {K x : ℝ} (hx : |x| ≤ K) : censor K x = x := by
  unfold censor; rw [abs_le] at hx
  rw [min_eq_right hx.2, max_eq_right hx.1]

lemma continuous_censor (K : ℝ) : Continuous (censor K) := by
  unfold censor; fun_prop

/-- Tail bound for censoring: `|x − φ_K(x)| ≤ |x|^q K^{1−q}` for `K > 0`, `q ≥ 1`. -/
lemma abs_sub_censor_le {K : ℝ} (hK : 0 < K) {q : ℝ} (hq : 1 ≤ q) (x : ℝ) :
    |x - censor K x| ≤ |x| ^ q * K ^ (1 - q) := by
  by_cases hx : |x| ≤ K
  · rw [censor_eq_self hx, sub_self, abs_zero]; positivity
  · push Not at hx
    have hxpos : 0 < |x| := hK.trans hx
    have h1 : |x - censor K x| ≤ |x| := by
      unfold censor
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at hx
        rw [min_eq_left hx.le, max_eq_right (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg h0]; linarith
      · rw [abs_of_nonpos h0] at hx
        rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonpos h0]; linarith
    refine h1.trans ?_
    have : |x| ^ q * K ^ (1 - q) = |x| * (|x| / K) ^ (q - 1) := by
      rw [div_rpow hxpos.le hK.le, show (1 : ℝ) - q = -(q - 1) by ring, rpow_neg hK.le,
        show |x| ^ q = |x| * |x| ^ (q - 1) by
          rw [← rpow_one_add' hxpos.le (by linarith)]; congr 1; ring]
      ring
    rw [this]
    have hge : 1 ≤ (|x| / K) ^ (q - 1) :=
      one_le_rpow ((one_le_div hK).mpr hx.le) (by linarith)
    nlinarith

lemma rpow_pow_mul {a p w : ℝ} (ha : 0 ≤ a) : (a ^ p) ^ w = a ^ (p * w) :=
  (rpow_mul ha p w).symm

/-- Weighted AM–GM with two factors: `a^{p−1} b ≤ ((p−1) a^p + b^p)/p`. -/
lemma young2 {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    a ^ (p - 1) * b ≤ ((p - 1) / p) * a ^ p + (1 / p) * b ^ p := by
  have hp0 : 0 < p := by linarith
  have h := geom_mean_le_arith_mean2_weighted (w₁ := (p - 1) / p) (w₂ := 1 / p)
    (p₁ := a ^ p) (p₂ := b ^ p) (div_nonneg (by linarith) hp0.le) (by positivity)
    (by positivity) (by positivity) (by field_simp; ring)
  rw [rpow_pow_mul ha, rpow_pow_mul hb, show p * ((p - 1) / p) = p - 1 by field_simp,
    show p * (1 / p) = 1 by field_simp, rpow_one] at h
  exact h

/-- Weighted AM–GM with three factors: `a^{p−2} b c ≤ ((p−2) a^p + b^p + c^p)/p`. -/
lemma young3 {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 2 ≤ p) :
    a ^ (p - 2) * b * c ≤ ((p - 2) / p) * a ^ p + (1 / p) * b ^ p + (1 / p) * c ^ p := by
  have hp0 : 0 < p := by linarith
  have h := geom_mean_le_arith_mean3_weighted (w₁ := (p - 2) / p) (w₂ := 1 / p) (w₃ := 1 / p)
    (p₁ := a ^ p) (p₂ := b ^ p) (p₃ := c ^ p) (div_nonneg (by linarith) hp0.le) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by field_simp; ring)
  rw [rpow_pow_mul ha, rpow_pow_mul hb, rpow_pow_mul hc,
    show p * ((p - 2) / p) = p - 2 by field_simp, show p * (1 / p) = 1 by field_simp,
    rpow_one, rpow_one] at h
  exact h

/-- Weighted AM–GM with four factors: `a^{p−3} b c e ≤ ((p−3) a^p + b^p + c^p + e^p)/p`. -/
lemma young4 {a b c e p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hp : 3 ≤ p) :
    a ^ (p - 3) * b * c * e ≤
      ((p - 3) / p) * a ^ p + (1 / p) * b ^ p + (1 / p) * c ^ p + (1 / p) * e ^ p := by
  have hp0 : 0 < p := by linarith
  have h := geom_mean_le_arith_mean4_weighted (w₁ := (p - 3) / p) (w₂ := 1 / p) (w₃ := 1 / p)
    (w₄ := 1 / p) (p₁ := a ^ p) (p₂ := b ^ p) (p₃ := c ^ p) (p₄ := e ^ p)
    (div_nonneg (by linarith) hp0.le) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by field_simp; ring)
  rw [rpow_pow_mul ha, rpow_pow_mul hb, rpow_pow_mul hc, rpow_pow_mul he,
    show p * ((p - 3) / p) = p - 3 by field_simp, show p * (1 / p) = 1 by field_simp,
    rpow_one, rpow_one, rpow_one] at h
  exact h

/-- `y ≤ 1 + y^p` for `y ≥ 0`, `p ≥ 1`. -/
lemma le_one_add_rpow {y p : ℝ} (hy : 0 ≤ y) (hp : 1 ≤ p) : y ≤ 1 + y ^ p := by
  rcases le_total y 1 with h | h
  · linarith [rpow_nonneg hy p]
  · have : y ≤ y ^ p := by
      calc y = y ^ (1 : ℝ) := (rpow_one y).symm
        _ ≤ y ^ p := rpow_le_rpow_of_exponent_le h hp
    linarith

/-- `b c ≤ 1 + b^p + c^p` for `b, c ≥ 0`, `p ≥ 2`. -/
lemma mul_le_one_add_rpow_add_rpow {b c p : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 2 ≤ p) :
    b * c ≤ 1 + b ^ p + c ^ p := by
  have h := young3 (a := 1) zero_le_one hb hc hp
  rw [one_rpow, one_mul, one_rpow, mul_one] at h
  have hp0 : 0 < p := by linarith
  have h1 : (p - 2) / p ≤ 1 := by rw [div_le_one hp0]; linarith
  have h2 : 1 / p ≤ 1 := by rw [div_le_one hp0]; linarith
  have hb' := rpow_nonneg hb p; have hc' := rpow_nonneg hc p
  nlinarith

/-- **Choice of the censoring level.** If `x ≤ a K^r θ + b K^{r−p}` for every `K ≥ 1`, then
`x ≤ (a (1 ∨ θ) + b) (θ ∧ 1)^{1 − r/p}`. For `θ < 1` take `K = θ^{−1/p}` (as in the proof of
KMS Theorem A.1); for `θ ≥ 1` take `K = 1`; for `θ = 0` let `K → ∞`. -/
lemma le_of_forall_trunc {r p a b θ x : ℝ} (hr : 0 ≤ r) (hrp : r < p) (hθ : 0 ≤ θ)
    (h : ∀ K : ℝ, 1 ≤ K → x ≤ a * K ^ r * θ + b * K ^ (r - p)) :
    x ≤ (a * max 1 θ + b) * (min θ 1) ^ (1 - r / p) := by
  have hp : 0 < p := hr.trans_lt hrp
  have he : 0 < 1 - r / p := by rw [sub_pos, div_lt_one hp]; exact hrp
  rcases le_or_gt 1 θ with h1 | h1
  · have := h 1 le_rfl
    rw [one_rpow, one_rpow, mul_one, mul_one] at this
    rw [min_eq_right h1, one_rpow, mul_one, max_eq_right h1]; linarith
  · rw [min_eq_left h1.le, max_eq_left h1.le, mul_one]
    rcases hθ.eq_or_lt with h0 | h0
    · -- θ = 0: let K → ∞.
      subst h0
      rw [zero_rpow he.ne']
      simp only [mul_zero, zero_add] at h ⊢
      have ht : Tendsto (fun K : ℝ ↦ b * K ^ (r - p)) atTop (𝓝 0) := by
        have := (tendsto_rpow_neg_atTop (y := p - r) (by linarith)).const_mul b
        simpa only [neg_sub, mul_zero] using this
      exact ge_of_tendsto ht (eventually_atTop.2 ⟨1, fun K hK ↦ h K hK⟩)
    · set K := θ ^ (-(1 / p)) with hK
      have hK1 : 1 ≤ K := by
        rw [hK]; exact one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1.le
          (by rw [neg_nonpos]; positivity)
      have := h K hK1
      have e1 : K ^ r * θ = θ ^ (1 - r / p) := by
        rw [hK, ← rpow_mul h0.le, ← rpow_add_one h0.ne']; congr 1; field_simp; ring
      have e2 : K ^ (r - p) = θ ^ (1 - r / p) := by
        rw [hK, ← rpow_mul h0.le]; congr 1; field_simp; ring
      calc x ≤ a * K ^ r * θ + b * K ^ (r - p) := this
        _ = (a + b) * θ ^ (1 - r / p) := by rw [mul_assoc, e1, e2]; ring

end KMS
end ExperimentLib
