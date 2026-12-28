/-
The plug-in step after Eq. (14) of Deng, Li & Lu (arXiv:1910.03788v2), §4.3.

The paper bounds `P(H₁ | Δ)` by Eq. (14) and then uses "this to bound both posterior mean and
variance" in Eqs. (12) and (13). For the variance the plug-in value is not an upper bound, because
`w v + w(1 − w) Δ²` decreases in `w` once `w > 1/2 + v/(2Δ²)`.

`plugIn_counterexample` takes `z` to be the actual two-sided p-value of `Δ = 4` at `v = 1`, equal
prior odds, and the alternative `Normal(0, 999999)`, which is log-concave, unimodal, and centred at
zero. With `q = −e z log z`:
* the Sellke–Bayarri–Berger bound in its right direction holds here, `w/(1 − w) ≤ 1/q`;
* `Var(μ | Δ) > 2.8`;
* the plug-in value is below `1.3` for the paper's Eq. (13) and for its repaired form, both at the
  weight implied by odds `1/q` (Eq. (14) the right way up) and at the weight implied by odds `q`
  (Eq. (14) as printed).
-/
module

public import ExperimentLib.Papers.DengLiLu.ColdStart
public import Mathlib.Analysis.Complex.ExponentialBounds
public import PaperLib.Statistics.Survival.LogConcaveOrder
public import TauCeti.Probability.Distributions.Gaussian.Cdf

@[expose] public section

namespace ExperimentLib
namespace DengLiLu

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- The two-sided p-value of `Δ` against `μ = 0`: `P(|X| ≥ |Δ|)` for `X ~ Normal(0, v)`. -/
noncomputable def twoSidedP (v : ℝ≥0) (Δ : ℝ) : ℝ := (gaussianReal 0 v).real {x | |Δ| ≤ |x|}

/-- The probability with odds `r`: `r/(1 + r)`. -/
noncomputable def oddsToProb (r : ℝ) : ℝ := r / (1 + r)

/-- `0 < z ≤ e⁻⁸` for the two-sided p-value `z` of `Δ = 4` at `v = 1`. -/
lemma twoSidedP_four : 0 < twoSidedP 1 4 ∧ twoSidedP 1 4 ≤ rexp (-8) := by
  constructor
  · unfold twoSidedP
    refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
    refine (TauCeti.Probability.gaussianReal_Ici_pos 0 one_ne_zero 4).trans_le (measure_mono ?_)
    intro x (hx : 4 ≤ x)
    change |(4 : ℝ)| ≤ |x|
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact hx.trans (le_abs_self x)
  · have h := TauCeti.Probability.measureReal_gaussianReal_abs_sub_ge_le 0 1
      (t := |4|) (abs_nonneg _)
    simp only [sub_zero] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num

lemma exp_seven_gt : (1040 : ℝ) < rexp 7 := by
  have h : rexp 7 = rexp 1 ^ 7 := by rw [← exp_natCast_mul]; norm_num
  rw [h]
  calc (1040 : ℝ) < 2.7182818283 ^ 7 := by norm_num
    _ ≤ rexp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 7

lemma exp_eight_lt : rexp 8 < 2990 := by
  have h : rexp 8 = rexp 1 ^ 8 := by rw [← exp_natCast_mul]; norm_num
  rw [h]
  calc rexp 1 ^ 8 ≤ 2.7182818286 ^ 8 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 8
    _ < 2990 := by norm_num

/-- `0 < −e z log z < 1/100` for the two-sided p-value `z` of `Δ = 4` at `v = 1`. -/
lemma calibration_four :
    0 < -(rexp 1 * twoSidedP 1 4 * Real.log (twoSidedP 1 4)) ∧
      -(rexp 1 * twoSidedP 1 4 * Real.log (twoSidedP 1 4)) < 1 / 100 := by
  obtain ⟨h0, h1⟩ := twoSidedP_four
  set z := twoSidedP 1 4
  have hlog : Real.log z ≤ -8 := by
    have := Real.log_le_log h0 h1
    rwa [Real.log_exp] at this
  have hez : 0 < rexp 1 * z := by positivity
  refine ⟨by nlinarith, ?_⟩
  have h2 := Real.log_le_sub_one_of_pos (show 0 < rexp (-8) / z by positivity)
  rw [Real.log_div (exp_pos _).ne' h0.ne', Real.log_exp] at h2
  have h3 : z * (-Real.log z) ≤ 8 * rexp (-8) := by
    have h4 := mul_le_mul_of_nonneg_left h2 h0.le
    have h5 : z * (rexp (-8) / z - 1) = rexp (-8) - z := by field_simp
    rw [h5] at h4
    nlinarith
  have h6 : rexp 1 * (8 * rexp (-8)) = 8 / rexp 7 := by
    rw [show (-8 : ℝ) = -7 + -1 by norm_num, exp_add, exp_neg 7, exp_neg 1]
    field_simp
  have h7 : 8 / rexp 7 < 1 / 100 := by
    rw [div_lt_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [exp_seven_gt]
  calc -(rexp 1 * z * Real.log z) = rexp 1 * (z * (-Real.log z)) := by ring
    _ ≤ rexp 1 * (8 * rexp (-8)) := mul_le_mul_of_nonneg_left h3 (exp_pos _).le
    _ < 1 / 100 := by rw [h6]; exact h7

/-- The diffuse alternative `Normal(0, 999999)`. With `v = 1` the marginal is `Normal(0, 10⁶)`. -/
noncomputable abbrev widePrior : Measure ℝ := gaussianReal 0 999999

/-- The Bayes factor of `widePrior` against the null at `Δ = 4`, `v = 1` is
`e^{8 − 8/10⁶}/1000`, between `1.04` and `2.99`. -/
lemma bayesFactor_wide :
    1.04 < marg widePrior 1 4 / marg (Measure.dirac 0) 1 4 ∧
      marg widePrior 1 4 / marg (Measure.dirac 0) 1 4 < 2.99 := by
  have hT : (999999 : ℝ≥0) + 1 = 1000000 := by norm_num
  have e : marg widePrior 1 4 / marg (Measure.dirac 0) 1 4 = rexp (8 - 8 / 1000000) / 1000 := by
    rw [marg_gauss (by norm_num) one_ne_zero, hT, marg_dirac]
    simp only [gaussianPDFReal, like]
    have h8 : √(2 * π * ((1000000 : ℝ≥0) : ℝ)) = 1000 * √(2 * π * ((1 : ℝ≥0) : ℝ)) := by
      rw [show (2 : ℝ) * π * ((1000000 : ℝ≥0) : ℝ) = 1000 ^ 2 * (2 * π * ((1 : ℝ≥0) : ℝ)) by
        push_cast; ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]
    have hs : 0 < √(2 * π * ((1 : ℝ≥0) : ℝ)) := by positivity
    have he : rexp (-(4 - 0) ^ 2 / (2 * ((1000000 : ℝ≥0) : ℝ)))
        = rexp (8 - 8 / 1000000) * rexp (-(4 - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) := by
      rw [← exp_add]; congr 1; push_cast; norm_num
    rw [h8, he]
    field_simp
  rw [e]
  have h1 : rexp 7 < rexp (8 - 8 / 1000000) := exp_lt_exp.2 (by norm_num)
  have h2 : rexp (8 - 8 / 1000000) < rexp 8 := exp_lt_exp.2 (by norm_num)
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith [exp_seven_gt]
  · rw [div_lt_iff₀ (by norm_num)]; linarith [exp_eight_lt]

/-- **§4.3, the plug-in variance is not a bound.** Prior `½ δ₀ + ½ Normal(0, 999999)`, `v = 1`,
`Δ = 4`, `z` the two-sided p-value, `q = −e z log z`, and `w = P(H₁ | Δ)`. The calibration in its
right direction holds, `w/(1 − w) ≤ 1/q`, but plugging the implied bound on `w` into Eq. (13),
repaired (`varBound`) or printed (`printedVarBound`), gives less than `1.3`, and
`Var(μ | Δ) > 2.8`. The same is true with Eq. (14) as printed, where the odds bound is `q`. -/
theorem plugIn_counterexample :
    let q := -(rexp 1 * twoSidedP 1 4 * Real.log (twoSidedP 1 4))
    let w := postWeight (1 / 2) (1 / 2) (Measure.dirac 0) widePrior 1 4
    let V := postVar ((1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 2 : ℝ≥0) • widePrior) 1 4
    IsLogConcaveMeasure widePrior ∧ w / (1 - w) ≤ 1 / q ∧ w ≤ oddsToProb (1 / q) ∧ 2.8 < V ∧
      varBound (oddsToProb (1 / q)) 1 4 < 1.3 ∧ printedVarBound (oddsToProb (1 / q)) 1 4 < 1.3 ∧
      varBound (oddsToProb q) 1 4 < 1.3 ∧ printedVarBound (oddsToProb q) 1 4 < 1.3 := by
  intro q w V
  obtain ⟨hq0, hq1⟩ : 0 < q ∧ q < 1 / 100 := calibration_four
  have m0 : 0 < marg (Measure.dirac (0 : ℝ)) 1 4 := marg_pos one_ne_zero 4
  have m1 : 0 < marg widePrior 1 4 := marg_pos one_ne_zero 4
  obtain ⟨hR1, hR2⟩ := bayesFactor_wide
  set R := marg widePrior 1 4 / marg (Measure.dirac 0) 1 4 with hR
  have hR0 : 0 < R := by positivity
  have hw : w = R / (1 + R) := by
    simp only [w, postWeight, hR]; push_cast; field_simp
  have h1w : 1 - w = 1 / (1 + R) := by rw [hw]; field_simp; ring
  have hodds : w / (1 - w) = R := by rw [h1w, hw]; field_simp
  have hinv : 100 < 1 / q := by rw [lt_div_iff₀ hq0]; linarith
  have hww : 0.18 ≤ w * (1 - w) := by
    rw [h1w, hw, div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
    nlinarith [mul_pos (sub_pos.2 hR1) (sub_pos.2 hR2)]
  have hm : postMean widePrior 1 4 = 3.999996 := by
    rw [postMean_gauss (by norm_num) one_ne_zero, postMeanG]; norm_num
  have hV1 : 0 ≤ postVar widePrior 1 4 := by
    rw [postVar_gauss (by norm_num) one_ne_zero]; exact NNReal.coe_nonneg _
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  -- the two implied weights and the size of `w(1 − w)` at each
  have key : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u * (1 - u) ≤ q →
      varBound u 1 4 < 1.3 ∧ printedVarBound u 1 4 < 1.3 := fun u h0 h1 h2 ↦ by
    have h3 : u ^ 3 * (1 - u) ≤ u * (1 - u) :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg h0 h0]) (by linarith)
    unfold varBound printedVarBound
    constructor <;> nlinarith
  have hp1 : oddsToProb (1 / q) = 1 / (1 + q) := by unfold oddsToProb; field_simp; ring
  have hk1 := key (oddsToProb (1 / q)) (by rw [hp1]; positivity)
    (by rw [hp1, div_le_one (by positivity)]; linarith) (by
      rw [hp1, show 1 / (1 + q) * (1 - 1 / (1 + q)) = q / (1 + q) ^ 2 by field_simp; ring,
        div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hq0 hq0, mul_pos (mul_pos hq0 hq0) hq0])
  have hk2 := key (oddsToProb q) (by unfold oddsToProb; positivity)
    (by unfold oddsToProb; rw [div_le_one (by positivity)]; linarith) (by
      unfold oddsToProb
      rw [show q / (1 + q) * (1 - q / (1 + q)) = q / (1 + q) ^ 2 by field_simp; ring,
        div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hq0 hq0, mul_pos (mul_pos hq0 hq0) hq0])
  refine ⟨isLogConcaveMeasure_gaussianReal (by norm_num), by rw [hodds]; linarith, ?_, ?_,
    hk1.1, hk1.2, hk2.1, hk2.2⟩
  · rw [hp1, hw, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hR2 hq0]
  · simp only [V]
    rw [postVar_null_mixture one_ne_zero _ _ (by norm_num), hm]
    change 2.8 < w * postVar widePrior 1 4 + w * (1 - w) * 3.999996 ^ 2
    nlinarith [mul_nonneg hw0 hV1]

end DengLiLu
end ExperimentLib
