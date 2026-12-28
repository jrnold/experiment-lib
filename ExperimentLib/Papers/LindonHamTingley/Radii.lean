/-
Theorem 5.5 of Lindon, Ham, Tingley & Bojinov (arXiv:2210.08589v5): the radius `R(g, n, α)` of the
asymptotic `t` confidence sequence exceeds the Gaussian radius `R^G(g, n, α)`, and their ratio
tends to one (eq. (23)).

With `v = g/(n+g)`, `λ = r/(ν+r)`, and `u = (α^{2/r} v)^λ`, the inequality `R > R^G` is
`(1-λ)(1-u)(1-v) + (u-v) log u > 0` for `u ∈ (v, v^λ)`.

* `mul_sinh_mul_lt`: `λa sinh((1-λ)a) < (1-λ) sinh a sinh(λa)`, from `x < sinh x` and the
  convexity of `sinh`.
* `radius_gap_endpoint_pos`: the step `F(1) > 0` that the paper's proof asserts without argument,
  obtained from `mul_sinh_mul_lt` at `v = e^{-2a}`.
* `radius_gap_pos`: the inequality on the whole interval, by the paper's monotonicity argument and
  Lemma C.3.
* `gaussRadius_lt_tRadius`: `R^G < R` for every `n > k`, with `R = ⊤` before the delayed start.
* `tendsto_tRadius_div_gaussRadius`: `R/R^G → 1`.
-/
module

public import ExperimentLib.Papers.LindonHamTingley.Elementary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.EReal.Basic

@[expose] public section

open Filter Real Set
open scoped Topology

namespace ExperimentLib
namespace LindonHamTingley

/-- `sinh (s a) ≤ s sinh a` for `s ∈ [0, 1]` and `a ≥ 0` (convexity of `sinh` on `[0, ∞)`). -/
lemma sinh_mul_le {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : 0 ≤ a) :
    sinh (s * a) ≤ s * sinh a := by
  have hd : ∀ x, HasDerivAt (fun x => s * sinh x - sinh (s * x))
      (s * cosh x - cosh (s * x) * (s * 1)) x := fun x =>
    ((hasDerivAt_sinh x).const_mul s).sub
      ((hasDerivAt_sinh (s * x)).comp x ((hasDerivAt_id x).const_mul s))
  have hmono : MonotoneOn (fun x => s * sinh x - sinh (s * x)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx : 0 < x := hx
    rw [(hd x).deriv]
    have hc : cosh (s * x) ≤ cosh x := by
      rw [cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_pos hx]
      nlinarith
    nlinarith
  have h := hmono self_mem_Ici ha ha
  simp only [sinh_zero, mul_zero, sub_zero] at h
  linarith

/-- `λa sinh((1-λ)a) < (1-λ) sinh a sinh(λa)`. In terms of `S(x) = sinh x / x` this is
`S((1-λ)a) < S(a) S(λa)`. -/
lemma mul_sinh_mul_lt {l a : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (ha : 0 < a) :
    l * a * sinh ((1 - l) * a) < (1 - l) * sinh a * sinh (l * a) := by
  have h1 := sinh_mul_le (s := 1 - l) (by linarith) (by linarith) ha.le
  have h2 : l * a < sinh (l * a) := self_lt_sinh_iff.2 (by positivity)
  have h3 : 0 < sinh ((1 - l) * a) := sinh_pos_iff.2 (mul_pos (by linarith) ha)
  calc l * a * sinh ((1 - l) * a) < sinh (l * a) * sinh ((1 - l) * a) :=
        mul_lt_mul_of_pos_right h2 h3
    _ ≤ sinh (l * a) * ((1 - l) * sinh a) :=
        mul_le_mul_of_nonneg_left h1 (sinh_pos_iff.2 (by positivity)).le
    _ = _ := by ring

/-- **The step the paper's proof of Theorem 5.5 asserts**: `F(1) > 0`, divided by `ν + r`. -/
theorem radius_gap_endpoint_pos {v l : ℝ} (hv0 : 0 < v) (hv1 : v < 1) (hl0 : 0 < l) (hl1 : l < 1) :
    0 < (1 - l) * (1 - v ^ l) * (1 - v) + (v ^ l - v) * log (v ^ l) := by
  obtain ⟨a, ha⟩ : ∃ a, a = -log v / 2 := ⟨_, rfl⟩
  have hlog : log v = -(2 * a) := by rw [ha]; ring
  have ha0 : 0 < a := by
    have := log_neg hv0 hv1
    linarith
  have hv : v = exp (-a) * exp (-a) := by
    rw [← exp_add, ← exp_log hv0, hlog]; congr 1; ring
  have hvl : v ^ l = exp (-(l * a)) * exp (-(l * a)) := by
    rw [rpow_def_of_pos hv0, hlog, ← exp_add]; congr 1; ring
  have key := mul_sinh_mul_lt hl0 hl1 ha0
  rw [log_rpow hv0, hlog, hvl, hv]
  rw [show (1 - l) * a = a - l * a by ring, sinh_sub, sinh_eq, sinh_eq, cosh_eq, cosh_eq] at key
  have ex : exp a * exp (-a) = 1 := by rw [← exp_add]; simp
  have ey : exp (l * a) * exp (-(l * a)) = 1 := by rw [← exp_add]; simp
  have hx : 0 < exp (-a) := exp_pos _
  have hy : 0 < exp (-(l * a)) := exp_pos _
  generalize exp a = X at *
  generalize exp (-a) = x at *
  generalize exp (l * a) = Y at *
  generalize exp (-(l * a)) = y at *
  have hmul := mul_lt_mul_of_pos_right key (mul_pos hx hy)
  have e1 : l * a * ((X - x) / 2 * ((Y + y) / 2) - (X + x) / 2 * ((Y - y) / 2)) * (x * y) =
      l * a * (y * y - x * x) / 2 := by
    linear_combination (l * a * (y * y) / 2) * ex - (l * a * (x * x) / 2) * ey
  have e2 : (1 - l) * ((X - x) / 2) * ((Y - y) / 2) * (x * y) =
      (1 - l) * (1 - x * x) * (1 - y * y) / 4 := by
    linear_combination ((1 - l) / 4 * (Y - y) * y) * ex + ((1 - l) / 4 * (1 - x * x)) * ey
  rw [e1, e2] at hmul
  nlinarith

/-- **The inequality behind Theorem 5.5** on `u ∈ (v, v^λ]`: the function decreases on this
interval (`log u ≤ u - 1` and Lemma C.3), so its value is at least that at `v^λ`. -/
theorem radius_gap_pos {u v l : ℝ} (hv0 : 0 < v) (hv1 : v < 1) (hl0 : 0 < l) (hl1 : l < 1)
    (hu0 : v < u) (hu1 : u ≤ v ^ l) :
    0 < (1 - l) * (1 - u) * (1 - v) + (u - v) * log u := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun x => (1 - l) * (1 - x) * (1 - v) + (x - v) * log x)
      ((1 - l) * (0 - 1) * (1 - v) + ((1 - 0) * log x + (x - v) * x⁻¹)) x := fun x hx =>
    ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul (1 - l)).mul_const
      (1 - v)).add (((hasDerivAt_id x).sub (hasDerivAt_const x v)).mul (hasDerivAt_log hx.ne'))
  have hanti : AntitoneOn (fun x => (1 - l) * (1 - x) * (1 - v) + (x - v) * log x)
      (Icc v (v ^ l)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hd x (hv0.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => ?_) fun x hx => ?_
    all_goals rw [interior_Icc] at hx
    · exact (hd x (hv0.trans hx.1)).differentiableAt.differentiableWithinAt
    · have hx0 : 0 < x := hv0.trans hx.1
      rw [(hd x hx0).deriv]
      have h1 := log_le_sub_one_of_pos hx0
      have h2 := rpow_sub_rpow_one_sub_le hv0 hv1.le hl0.le hl1.le
      have h3 : v ^ (1 - l) ≤ v / x := by
        rw [le_div_iff₀ hx0, rpow_sub hv0, rpow_one]
        have := rpow_pos_of_pos hv0 l
        calc v / v ^ l * x ≤ v / v ^ l * v ^ l :=
              mul_le_mul_of_nonneg_left hx.2.le (by positivity)
          _ = v := by field_simp
      have h4 : (x - v) * x⁻¹ = 1 - v / x := by field_simp
      rw [h4]
      have := hx.2
      linarith
  have hmem : u ∈ Icc v (v ^ l) := ⟨hu0.le, hu1⟩
  have h := hanti hmem (right_mem_Icc.2 (hu0.le.trans hu1)) hu1
  exact (radius_gap_endpoint_pos hv0 hv1 hl0 hl1).trans_le h

/-- The base `(α^{2/r} g/(n+g))^{r/(ν+r)}` of eq. (23), with `ν = n - k`. -/
noncomputable def radiusLevel (g α r k n : ℝ) : ℝ :=
  (α ^ (2 / r) * g / (n + g)) ^ (r / (n - k + r))

/-- The radius `R(g, n, α)` of eq. (23) with `ν = n - k`. It is infinite while the base is at most
`g/(n+g)`, where the printed denominator `max(0, ·)` vanishes. -/
noncomputable def tRadius (g α r k n : ℝ) : EReal :=
  if g / (n + g) < radiusLevel g α r k n then
    ((n - k) / r * (1 - radiusLevel g α r k n) /
      max 0 (radiusLevel g α r k n - g / (n + g)) : ℝ)
  else ⊤

/-- The Gaussian radius `R^G(g, n, α)` of eq. (23). -/
noncomputable def gaussRadius (g α r n : ℝ) : ℝ :=
  (g + n) / n * log ((g + n) / (α ^ (2 / r) * g))

section

variable {g α r k n : ℝ}

/-- The logarithm of the level is `λ log(α^{2/r} g/(n+g))`. -/
lemma log_radiusLevel (hg : 0 < g) (hα : 0 < α) (hn : 0 < n) :
    log (radiusLevel g α r k n) = r / (n - k + r) * log (α ^ (2 / r) * g / (n + g)) := by
  have := rpow_pos_of_pos hα (2 / r)
  exact log_rpow (by positivity) _

/-- The Gaussian radius in terms of the same logarithm. -/
lemma gaussRadius_eq (hg : 0 < g) (hα : 0 < α) (hn : 0 < n) :
    gaussRadius g α r n = -log (α ^ (2 / r) * g / (n + g)) / (1 - g / (n + g)) := by
  have := rpow_pos_of_pos hα (2 / r)
  have h : (g + n) / (α ^ (2 / r) * g) = (α ^ (2 / r) * g / (n + g))⁻¹ := by
    rw [inv_div, add_comm]
  have h1 : 1 - g / (n + g) = n / (n + g) := by field_simp; ring
  rw [gaussRadius, h, log_inv, h1, add_comm g n]
  field_simp

/-- **Theorem 5.5, first claim.** `R^G(g, n, α) < R(g, n, α)` for every `n > k`. -/
theorem gaussRadius_lt_tRadius (hg : 0 < g) (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) (hk : 0 ≤ k)
    (hn : k < n) : (gaussRadius g α r n : EReal) < tRadius g α r k n := by
  unfold tRadius
  split_ifs with hlt
  swap
  · exact EReal.coe_lt_top _
  have hn0 : 0 < n := hk.trans_lt hn
  have hν : 0 < n - k := by linarith
  set u := radiusLevel g α r k n with hu
  set v := g / (n + g) with hv
  set l := r / (n - k + r) with hl
  have hv0 : 0 < v := by positivity
  have hv1 : v < 1 := by rw [hv, div_lt_one (by positivity)]; linarith
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := by rw [hl, div_lt_one (by positivity)]; linarith
  have hA0 := rpow_pos_of_pos hα0 (2 / r)
  have hA1 : α ^ (2 / r) ≤ 1 := rpow_le_one hα0.le hα1.le (by positivity)
  have hu1 : u ≤ v ^ l := by
    refine rpow_le_rpow (by positivity) ?_ hl0.le
    rw [mul_div_assoc]
    exact mul_le_of_le_one_left hv0.le hA1
  have hgap := radius_gap_pos hv0 hv1 hl0 hl1 hlt hu1
  have hlog := log_radiusLevel (r := r) (k := k) hg hα0 hn0
  rw [← hu, ← hl] at hlog
  rw [EReal.coe_lt_coe_iff, gaussRadius_eq hg hα0 hn0, ← hv, max_eq_right (by linarith),
    div_lt_div_iff₀ (by linarith) (by linarith)]
  have hνr : (n - k) / r = (1 - l) / l := by rw [hl]; field_simp; ring
  have hL : log (α ^ (2 / r) * g / (n + g)) = log u / l := by rw [hlog]; field_simp
  rw [hνr, hL]
  have e : (1 - l) / l * (1 - u) * (1 - v) - -(log u / l) * (u - v) =
      ((1 - l) * (1 - u) * (1 - v) + (u - v) * log u) / l := by field_simp; ring
  have := div_pos hgap hl0
  linarith

end

/-- **Theorem 5.5, second claim.** For large `n` the radius `R(g, n, α)` is finite, and
`R(g, n, α)/R^G(g, n, α) → 1`. -/
theorem tendsto_tRadius_div_gaussRadius {g α r k : ℝ} (hg : 0 < g) (hα0 : 0 < α) (hα1 : α < 1)
    (hr : 0 < r) :
    (∀ᶠ n : ℕ in atTop, tRadius g α r k n ≠ ⊤) ∧
      Tendsto (fun n : ℕ => (tRadius g α r k n).toReal / gaussRadius g α r n) atTop (𝓝 1) := by
  have hA0 := rpow_pos_of_pos hα0 (2 / r)
  have hA1 : α ^ (2 / r) < 1 := rpow_lt_one hα0.le hα1 (by positivity)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hng : Tendsto (fun n : ℕ => (n : ℝ) + g) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hcast
  have hnk : Tendsto (fun n : ℕ => (n : ℝ) - k + r) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ (-k) hcast)
  have hv : Tendsto (fun n : ℕ => g / ((n : ℝ) + g)) atTop (𝓝 0) := hng.const_div_atTop g
  have hl : Tendsto (fun n : ℕ => r / ((n : ℝ) - k + r)) atTop (𝓝 0) := hnk.const_div_atTop r
  -- the exponent `λ log(α^{2/r} g/(n+g))` tends to zero
  have hx : Tendsto (fun n : ℕ => log (radiusLevel g α r k n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => log ((n : ℝ) + g) / ((n : ℝ) + g)) atTop (𝓝 0) :=
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hng
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + g) / ((n : ℝ) - k + r)) atTop (𝓝 1) := by
      have h3 : Tendsto (fun n : ℕ => 1 + (g + k - r) / ((n : ℝ) - k + r)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (hnk.const_div_atTop _)
      rw [add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [hnk.eventually_gt_atTop 0] with n hn
      field_simp
      ring
    have h4 : Tendsto (fun n : ℕ => r / ((n : ℝ) - k + r) * log (α ^ (2 / r) * g) -
        r * (log ((n : ℝ) + g) / ((n : ℝ) + g) * (((n : ℝ) + g) / ((n : ℝ) - k + r)))) atTop
        (𝓝 (0 * log (α ^ (2 / r) * g) - r * (0 * 1))) :=
      (hl.mul_const _).sub ((h1.mul h2).const_mul r)
    simp only [zero_mul, mul_zero, sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [hcast.eventually_gt_atTop 0, hnk.eventually_gt_atTop 0] with n hn hn'
    rw [log_radiusLevel hg hα0 hn, log_div (by positivity) (by positivity)]
    have : (n : ℝ) + g ≠ 0 := by positivity
    field_simp
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < radiusLevel g α r k n := by
    filter_upwards [hcast.eventually_gt_atTop 0] with n hn
    exact rpow_pos_of_pos (by positivity) _
  have hu : Tendsto (fun n : ℕ => radiusLevel g α r k n) atTop (𝓝 1) := by
    have := (continuous_exp.tendsto 0).comp hx
    rw [exp_zero] at this
    refine this.congr' ?_
    filter_upwards [hpos] with n hn using exp_log hn
  have hfin : ∀ᶠ n : ℕ in atTop, g / ((n : ℝ) + g) < radiusLevel g α r k n := by
    filter_upwards [hv.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      hu.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)] with n h1 h2
    exact h1.trans h2
  refine ⟨?_, ?_⟩
  · filter_upwards [hfin] with n hn
    rw [tRadius, ite_eq_left hn]
    exact EReal.coe_ne_top _
  -- `(e^x - 1)/x → 1` along the nonzero exponents
  have hxne : ∀ᶠ n : ℕ in atTop, log (radiusLevel g α r k n) ≠ 0 := by
    filter_upwards [hcast.eventually_gt_atTop 0, hnk.eventually_gt_atTop 0] with n hn hn'
    rw [log_radiusLevel hg hα0 hn]
    refine mul_ne_zero (by positivity) (log_neg (by positivity) ?_).ne
    rw [div_lt_one (by positivity)]
    nlinarith
  have hslope : Tendsto (fun n : ℕ => (radiusLevel g α r k n - 1) / log (radiusLevel g α r k n))
      atTop (𝓝 1) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_exp 0))
    rw [exp_zero] at h
    have h' := h.comp (tendsto_nhdsWithin_iff.2 ⟨hx, hxne⟩)
    refine h'.congr' ?_
    filter_upwards [hpos] with n hn
    simp only [Function.comp_apply, zero_add, exp_log hn, smul_eq_mul]
    rw [div_eq_inv_mul]
  have hmain : Tendsto (fun n : ℕ => (1 - r / ((n : ℝ) - k + r)) * (1 - g / ((n : ℝ) + g)) /
      (radiusLevel g α r k n - g / ((n : ℝ) + g)) *
        ((radiusLevel g α r k n - 1) / log (radiusLevel g α r k n))) atTop
      (𝓝 ((1 - 0) * (1 - 0) / (1 - 0) * 1)) :=
    (((tendsto_const_nhds.sub hl).mul (tendsto_const_nhds.sub hv)).div (hu.sub hv)
      (by norm_num)).mul hslope
  norm_num at hmain
  refine hmain.congr' ?_
  filter_upwards [hfin, hxne, hcast.eventually_gt_atTop 0, hnk.eventually_gt_atTop 0]
    with n h1 h2 hn hn'
  rw [tRadius, ite_eq_left h1, EReal.toReal_coe, max_eq_right (by linarith),
    gaussRadius_eq hg hα0 hn]
  have hL : log (α ^ (2 / r) * g / ((n : ℝ) + g)) =
      log (radiusLevel g α r k n) / (r / ((n : ℝ) - k + r)) := by
    rw [log_radiusLevel hg hα0 hn]; field_simp
  rw [hL]
  have h3 : radiusLevel g α r k n - g / ((n : ℝ) + g) ≠ 0 := by linarith
  have h4 : 1 - g / ((n : ℝ) + g) ≠ 0 := by
    have : g / ((n : ℝ) + g) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have h5 : ((n : ℝ) - k) / r =
      (1 - r / ((n : ℝ) - k + r)) / (r / ((n : ℝ) - k + r)) := by field_simp; ring
  rw [h5]
  have h6 : r / ((n : ℝ) - k + r) ≠ 0 := by positivity
  generalize r / ((n : ℝ) - k + r) = l at *
  generalize g / ((n : ℝ) + g) = v at *
  generalize radiusLevel g α r k n = u at *
  generalize log u = L at *
  field_simp
  ring

end LindonHamTingley
end ExperimentLib
