module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The normal-mean Bayes factors and the two-sample reduction

Deng, Lu & Chen (arXiv:1602.05549v1), Sections 3 and 6 and Appendix A.

## Main definitions

* `gauss x v`: the normal density `N(x; 0, v)`.

## Main results

* `eq_bf1` (eq. (3)): for `x̄ ~ N(μ, 1/N)`, `H₀ : μ = 0` against `H₁ : μ = δ`,
  `BF = exp(N δ(2x̄ − δ)/2)`.
* `bf1_boundary` (eq. (10), corrected): for `δ > 0`, `BF > K ⇔ √N x̄ > (δ/2)√N + log K/(δ√N)`.
  The rule is one-sided; the printed `|√N x̄|` (`bf1_boundary_abs_false`) would reject `H₀` for
  large negative `x̄`, where `BF → 0`.
* `composite_bayes_factor` (eq. (4)): if `μ ~ N(0, s²)` under `H₁` and the observations are
  `N(μ, 1)` given `μ`, the sample mean is `N(0, s² + 1/N)`, and the Bayes factor of the sample
  mean is `N(x̄; 0, s² + 1/N)/N(x̄; 0, 1/N) = exp(z² a/(2(1 + a)))/√(1 + a)`, with `a = N s²` and
  `z = √N x̄`.
* `bfComp_boundary`: `BF > K ⇔ z² > (1 + a)/a · (2 log K + log(1 + a))`, the exact boundary behind
  Section 6. `bfComp_boundary_order`: divided by `√log n`, the boundary on `|z|` tends to 1.
* `z_formula` (eq. (11), corrected): with `Δ = δσ`, `Z = Δ/√(σ²/N_E) = δ√N_E`. The printed
  `Z = δ/√(σ²/N_E)` equals `Z/σ` (`z_formula_printed`), wrong unless `σ = 1` or `δ = 0`.
-/

@[expose] public section

open Real Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ExperimentLib
namespace DengLuChen

/-- The [normal density](goal) `N(x; 0, v)`. -/
noncomputable def gauss (x v : ℝ) : ℝ := Real.exp (-x ^ 2 / (2 * v)) / Real.sqrt (2 * Real.pi * v)

/-- **Eq. (3).** `exp(−(x̄ − δ)²/(2/N))/exp(−x̄²/(2/N)) = exp(N δ(2x̄ − δ)/2)`. -/
theorem eq_bf1 (N x δ : ℝ) (hN : N ≠ 0) :
    Real.exp (-(x - δ) ^ 2 / (2 / N)) / Real.exp (-x ^ 2 / (2 / N))
      = Real.exp (N / 2 * δ * (2 * x - δ)) := by
  rw [← Real.exp_sub]; congr 1; field_simp; ring

/-- **Eq. (10)**, Bayesian line, for `δ > 0`: `BF > K` iff
`√N x̄ > (δ/2)√N + log K/(δ√N)`. -/
theorem bf1_boundary {N x δ K : ℝ} (hN : 0 < N) (hδ : 0 < δ) (hK : 0 < K) :
    K < Real.exp (N / 2 * δ * (2 * x - δ))
      ↔ δ / 2 * Real.sqrt N + Real.log K / (δ * Real.sqrt N) < Real.sqrt N * x := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
  rw [← Real.log_lt_iff_lt_exp hK]
  have hds : 0 < δ * Real.sqrt N := mul_pos hδ hs
  rw [← sub_pos, ← sub_pos (b := δ / 2 * Real.sqrt N + _)]
  have : Real.sqrt N * x - (δ / 2 * Real.sqrt N + Real.log K / (δ * Real.sqrt N))
      = (N / 2 * δ * (2 * x - δ) - Real.log K) / (δ * Real.sqrt N) := by
    field_simp
    have hN2 : N = Real.sqrt N * Real.sqrt N := hss.symm
    set r := Real.sqrt N
    rw [hN2]; ring
  rw [this, div_pos_iff_of_pos_right hds]

/-- **Eq. (10)**: the printed two-sided form `|√N x̄| > (δ/2)√N + log K/(δ√N)` does not give
`BF > K`: with `N = δ = K = 1` and `x̄ = −1` it holds while `BF = e^{−3/2} < 1`. -/
theorem bf1_boundary_abs_false :
    ∃ N x δ K : ℝ, 0 < N ∧ 0 < δ ∧ 0 < K ∧
      δ / 2 * Real.sqrt N + Real.log K / (δ * Real.sqrt N) < |Real.sqrt N * x| ∧
      Real.exp (N / 2 * δ * (2 * x - δ)) < K := by
  refine ⟨1, -1, 1, 1, one_pos, one_pos, one_pos, ?_, ?_⟩
  · simp; norm_num
  · rw [Real.exp_lt_one_iff]; norm_num

/-- **Eq. (4), closed form.** With `a = N s²`:
`N(x̄; 0, s² + 1/N)/N(x̄; 0, 1/N) = exp(N x̄² a/(2(1 + a)))/√(1 + a)`. -/
theorem bfComp_eq {N s2 x : ℝ} (hN : 0 < N) (hs : 0 ≤ s2) :
    gauss x (s2 + 1 / N) / gauss x (1 / N)
      = Real.exp (N * x ^ 2 * (N * s2) / (2 * (1 + N * s2))) / Real.sqrt (1 + N * s2) := by
  have ha : 0 < 1 + N * s2 := by positivity
  have hv1 : 0 < s2 + 1 / N := by positivity
  have hp : 0 < Real.pi := Real.pi_pos
  unfold gauss
  have hsq1 : 0 < Real.sqrt (2 * Real.pi * (s2 + 1 / N)) := Real.sqrt_pos.2 (by positivity)
  have hsq0 : 0 < Real.sqrt (2 * Real.pi * (1 / N)) := Real.sqrt_pos.2 (by positivity)
  have hsqa : 0 < Real.sqrt (1 + N * s2) := Real.sqrt_pos.2 ha
  -- the square-root factor
  have hroot : Real.sqrt (2 * Real.pi * (s2 + 1 / N))
      = Real.sqrt (2 * Real.pi * (1 / N)) * Real.sqrt (1 + N * s2) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp; ring
  -- the exponent
  have hexp : Real.exp (-x ^ 2 / (2 * (s2 + 1 / N))) / Real.exp (-x ^ 2 / (2 * (1 / N)))
      = Real.exp (N * x ^ 2 * (N * s2) / (2 * (1 + N * s2))) := by
    rw [← Real.exp_sub]; congr 1; field_simp; ring
  rw [hroot, ← hexp]
  field_simp

/-- **Section 6.** With `a = N s² > 0` and `z² = N x̄²`, `BF > K` iff
`z² > (1 + a)/a · (2 log K + log(1 + a))`. -/
theorem bfComp_boundary {a z2 K : ℝ} (ha : 0 < a) (hK : 0 < K) :
    K < Real.exp (z2 * a / (2 * (1 + a))) / Real.sqrt (1 + a)
      ↔ (1 + a) / a * (2 * Real.log K + Real.log (1 + a)) < z2 := by
  have h1a : 0 < 1 + a := by linarith
  have hsq : 0 < Real.sqrt (1 + a) := Real.sqrt_pos.2 h1a
  rw [lt_div_iff₀ hsq, ← Real.log_lt_iff_lt_exp (mul_pos hK hsq),
    Real.log_mul hK.ne' hsq.ne', Real.log_sqrt h1a.le]
  have hc : 0 < (1 + a) / a := div_pos h1a ha
  constructor
  · intro h
    have := mul_lt_mul_of_pos_left h (show 0 < 2 * ((1 + a) / a) by positivity)
    have e : 2 * ((1 + a) / a) * (z2 * a / (2 * (1 + a))) = z2 := by field_simp
    rw [e] at this; linarith
  · intro h
    have := mul_lt_mul_of_pos_left h (show 0 < a / (2 * (1 + a)) by positivity)
    have e1 : a / (2 * (1 + a)) * z2 = z2 * a / (2 * (1 + a)) := by ring
    have e2 : a / (2 * (1 + a)) * ((1 + a) / a * (2 * Real.log K + Real.log (1 + a)))
        = Real.log K + Real.log (1 + a) / 2 := by field_simp
    rw [e1, e2] at this; exact this

/-- **Section 6, order of the composite boundary.** Fix the prior variance `V² > 0` and the Bayes
factor threshold `K > 0`. By `bfComp_boundary` the rejection boundary on `|√n x̄|` is
`√((1 + a)/a · (2 log K + log(1 + a)))` with `a = n V²`. Its ratio to `√log n` tends to 1, so it is
of order `√log n`. -/
theorem bfComp_boundary_order {V2 K : ℝ} (hV : 0 < V2) :
    Tendsto (fun n : ℕ => √((1 + n * V2) / (n * V2) * (2 * Real.log K + Real.log (1 + n * V2)))
      / √(Real.log n)) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hn
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact hn.inv_tendsto_atTop
  have hc : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ) * (1 / V2)) atTop (𝓝 1) := by
    simpa using (hinv.mul_const (1 / V2)).const_add 1
  have hl : Tendsto (fun n : ℕ => Real.log (1 / (n : ℝ) + V2)) atTop (𝓝 (Real.log V2)) := by
    have := (hinv.add_const V2)
    rw [zero_add] at this
    exact this.log hV.ne'
  have hr : Tendsto (fun n : ℕ => (2 * Real.log K + Real.log (1 / (n : ℝ) + V2)) / Real.log n + 1)
      atTop (𝓝 1) := by
    simpa using ((hl.const_add (2 * Real.log K)).div_atTop hlog).add_const 1
  have key := (hc.mul hr).sqrt
  rw [one_mul, Real.sqrt_one] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n h1
  have hn1 : (1 : ℝ) < n := by exact_mod_cast h1
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 < Real.log n := Real.log_pos hn1
  rw [← Real.sqrt_div' _ hL.le]
  congr 1
  have e : Real.log (1 + n * V2) = Real.log n + Real.log (1 / (n : ℝ) + V2) := by
    rw [← Real.log_mul hn0.ne' (by positivity)]
    congr 1
    field_simp
  rw [e]
  field_simp
  ring

/-! ### The composite alternative -/

theorem gauss_eq_gaussianPDFReal (x : ℝ) (v : ℝ≥0) : gauss x v = gaussianPDFReal 0 v x := by
  simp only [gauss, gaussianPDFReal, sub_zero]
  ring

/-- The sum of the first `n` of independent `N(0, 1)` variables is `N(0, n)`. -/
theorem hasLaw_sum_range_stdNormal {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {ε : ℕ → Ω → ℝ} (hε : iIndepFun ε Q) (hm : ∀ i, Measurable (ε i))
    (hlaw : ∀ i, Q.map (ε i) = gaussianReal 0 1) (n : ℕ) :
    Q.map (fun ω => ∑ i ∈ Finset.range n, ε i ω) = gaussianReal 0 n := by
  have hQ : IsProbabilityMeasure Q := hε.isProbabilityMeasure
  induction n with
  | zero => simp [Measure.map_const, gaussianReal_zero_var]
  | succ n ih =>
    have hS : Measurable fun ω => ∑ i ∈ Finset.range n, ε i ω :=
      Finset.measurable_sum _ fun i _ => hm i
    have hind : IndepFun (fun ω => ∑ i ∈ Finset.range n, ε i ω) (ε n) Q := by
      have := hε.indepFun_finsetSum_of_notMem hm (Finset.notMem_range_self (n := n))
      convert this using 1
      funext ω
      simp
    have := gaussianReal_add_gaussianReal_of_indepFun hind ⟨hS.aemeasurable, ih⟩
      ⟨(hm n).aemeasurable, hlaw n⟩
    simp only [Finset.sum_range_succ]
    rw [add_zero] at this
    rw [Nat.cast_succ]
    exact this

/-- **Equation (4).** Under `H₁` the mean `M` is drawn from the prior `N(0, s²)` and the
observations are `M + ε i` with `ε i` independent `N(0, 1)` variables, independent of `M`. Then
* the sample mean of `N` observations has law `N(0, s² + 1/N)`;
* its Bayes factor against the law `N(0, 1/N)` it has under `H₀` is the printed ratio of
  densities `N(x̄; 0, s² + 1/N)/N(x̄; 0, 1/N)`;
* the ratio equals `exp(N x̄² a/(2(1 + a)))/√(1 + a)` with `a = N s²`. -/
theorem composite_bayes_factor {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {M : Ω → ℝ}
    {ε : ℕ → Ω → ℝ} {s2 : ℝ≥0} (hM : Measurable M) (hMlaw : Q.map M = gaussianReal 0 s2)
    (hε : iIndepFun ε Q) (hm : ∀ i, Measurable (ε i)) (hlaw : ∀ i, Q.map (ε i) = gaussianReal 0 1)
    (hind : IndepFun M (fun ω i => ε i ω) Q) {N : ℕ} (hN : 0 < N) :
    Q.map (fun ω => (∑ i ∈ Finset.range N, (M ω + ε i ω)) / N) = gaussianReal 0 (s2 + 1 / N) ∧
    (∀ A, MeasurableSet A → gaussianReal 0 (s2 + 1 / N) A
      = ∫⁻ x in A, ENNReal.ofReal
          (gaussianPDFReal 0 (s2 + 1 / N) x / gaussianPDFReal 0 (1 / N) x)
          ∂gaussianReal 0 (1 / N)) ∧
    ∀ x, gaussianPDFReal 0 (s2 + 1 / N) x / gaussianPDFReal 0 (1 / N) x
      = Real.exp (N * x ^ 2 * (N * s2) / (2 * (1 + N * s2))) / √(1 + N * s2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNn : (N : ℝ≥0) ≠ 0 := by exact_mod_cast hN.ne'
  have hv0 : (1 / N : ℝ≥0) ≠ 0 := by simp [hN.ne']
  have hv1 : s2 + 1 / (N : ℝ≥0) ≠ 0 := fun h => hv0 (add_eq_zero.1 h).2
  refine ⟨?_, fun A hA => ?_, fun x => ?_⟩
  · have hS : Measurable fun ω => ∑ i ∈ Finset.range N, ε i ω :=
      Finset.measurable_sum _ fun i _ => hm i
    have hbar : HasLaw (fun ω => (∑ i ∈ Finset.range N, ε i ω) / N) (gaussianReal 0 (1 / N)) Q := by
      have := gaussianReal_div_const
        (⟨hS.aemeasurable, hasLaw_sum_range_stdNormal hε hm hlaw N⟩ :
          HasLaw (fun ω => ∑ i ∈ Finset.range N, ε i ω) (gaussianReal 0 N) Q) (N : ℝ)
      convert this using 2
      · simp
      · ext
        push_cast
        field_simp
    have hi : IndepFun M (fun ω => (∑ i ∈ Finset.range N, ε i ω) / N) Q := by
      have hg : Measurable fun e : ℕ → ℝ => (∑ i ∈ Finset.range N, e i) / N :=
        (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).div_const _
      exact hind.comp measurable_id hg
    have := gaussianReal_add_gaussianReal_of_indepFun hi ⟨hM.aemeasurable, hMlaw⟩ hbar
    rw [add_zero] at this
    rw [← this]
    congr 1
    funext ω
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Pi.add_apply]
    field_simp
  · have hmeas : Measurable fun x => ENNReal.ofReal
        (gaussianPDFReal 0 (s2 + 1 / N) x / gaussianPDFReal 0 (1 / N) x) :=
      ((measurable_gaussianPDFReal _ _).div (measurable_gaussianPDFReal _ _)).ennreal_ofReal
    rw [gaussianReal_of_var_ne_zero _ hv1, gaussianReal_of_var_ne_zero _ hv0,
      withDensity_apply _ hA, setLIntegral_withDensity_eq_setLIntegral_mul _
        (measurable_gaussianPDF _ _) hmeas hA]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, gaussianPDF]
    have hp := gaussianPDFReal_pos 0 _ x hv0
    rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']
  · have := bfComp_eq (N := N) (s2 := s2) (x := x) hN0 s2.2
    rw [← this, ← gauss_eq_gaussianPDFReal, ← gauss_eq_gaussianPDFReal]
    simp

/-! ### The two-sample statistic -/

/-- **Eq. (11), corrected.** With `Δ = δσ`, `σ, N_E > 0`: `Δ/√(σ²/N_E) = δ√N_E`. -/
theorem z_formula {δ σ NE : ℝ} (hσ : 0 < σ) (hN : 0 < NE) :
    δ * σ / Real.sqrt (σ ^ 2 / NE) = δ * Real.sqrt NE := by
  have hsN : 0 < Real.sqrt NE := Real.sqrt_pos.2 hN
  rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le]
  field_simp

/-- **Eq. (11)** as printed, `δ/√(σ²/N_E)`, is `Z/σ`, not `Z`. -/
theorem z_formula_printed {δ σ NE : ℝ} (hσ : 0 < σ) (hN : 0 < NE) :
    δ / Real.sqrt (σ ^ 2 / NE) = (δ * σ / Real.sqrt (σ ^ 2 / NE)) / σ := by
  field_simp

/-- **Eq. (11)**: the printed form differs from `Z` at `δ = 1`, `σ = 2`, `N_E = 1`. -/
theorem z_formula_counterexample :
    (1 : ℝ) / Real.sqrt (2 ^ 2 / 1) ≠ 1 * 2 / Real.sqrt (2 ^ 2 / 1) := by
  rw [div_one, Real.sqrt_sq (by norm_num)]; norm_num

end DengLuChen
end ExperimentLib
